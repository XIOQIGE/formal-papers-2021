module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.InstabilityStratification
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Connected.PathConnected
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Diagonalizable GIT Stability, Kempf's Theorem, and Hesselink Stratification

This module formalizes in Lean with standard axioms Sections 3.2–3.4 of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`), building directly on
`Papers.«arxiv-2102.02686».InstabilityStratification` and
`Papers.«arxiv-2102.02686».RationalConeMinimization`. Section 3.5 (structure of an individual
instability stratum) is formalized in `Papers.«arxiv-2102.02686».StratumStructure`.

## Main declarations

- `Papers.«arxiv-2102.02686».semiInvariantComponent`,
  `Papers.«arxiv-2102.02686».mem_semiInvariantComponent_iff_support_weight`,
  `Papers.«arxiv-2102.02686».DiagSemiInvariantRing`,
  `Papers.«arxiv-2102.02686».diagGITQuotientProj`,
  `Papers.«arxiv-2102.02686».diagSemistableLocus`,
  `Papers.«arxiv-2102.02686».diagUnstableLocus`.
- `Papers.«arxiv-2102.02686».hilbertMumford_affine_diag` (Hilbert–Mumford criterion for arbitrary
  finitely generated diagonalizable groups and finite affine representations) and
  `Papers.«arxiv-2102.02686».diagSemistableLocus_gm_two_example`.
- `Papers.«arxiv-2102.02686».diagSlope`,
  `Papers.«arxiv-2102.02686».diagMinSlope`,
  `Papers.«arxiv-2102.02686».IsAdaptedCochar`,
  `Papers.«arxiv-2102.02686».torusLP`,
  `Papers.«arxiv-2102.02686».diagWorstCochar`,
  `Papers.«arxiv-2102.02686».diagStrataFinset`,
  `Papers.«arxiv-2102.02686».kempf_finiteness_theorem`.
- `Papers.«arxiv-2102.02686».diagStratum`,
  `Papers.«arxiv-2102.02686».diagHesselinkStratification`,
  `Papers.«arxiv-2102.02686».hesselink_affine_diag`,
  `Papers.«arxiv-2102.02686».AreSITEquivalent`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 3.2, Definition 3.2 (`\label{Stability_def}`), Theorem 3.3 (`\label{HilbMumAffine}`),
  and $\mathbb{G}_m$ example: `semiInvariantComponent`, `DiagSemiInvariantRing`,
  `diagGITQuotientProj`, `diagSemistableLocus`, `diagUnstableLocus`,
  `hilbertMumford_affine_diag`, `diagSemistableLocus_gm_two_example`.
- Section 3.3, Definition 3.4 (`\label{worst_one_PS_def}`), Theorem 3.5
  (`\label{finitenesstheorem}`), Lemma 3.6 (`\label{torusLP}`): `diagSlope`, `diagMinSlope`,
  `IsAdaptedCochar`, `torusLP`, `diagWorstCochar`, `diagStrataFinset`,
  `kempf_finiteness_theorem`.
- Section 3.4, Theorem 3.8 (`\label{HesAffine}`), Definition 3.12 (`\label{IIT_equi_class}`):
  `diagStratum`, `diagHesselinkStratification`, `hesselink_affine_diag`,
  `AreSITEquivalent`.

## Formalization notes

None.
-/

public section

open Function Set Filter Topology Multiplicative DirectSum
open scoped Pointwise RealInnerProductSpace TensorProduct DirectSum

namespace Papers.arxiv_2102_02686

/-! ### 1. Semi-Invariants, Semistable/Unstable Loci, and Hilbert–Mumford Criterion (§3.2) -/

section StabilityAndHilbertMumford

variable {A ι : Type*} [AddCommGroup A]

/-- The $\chi$-semi-invariant component $\mathbb{C}[X]_{\chi, d}$ of weight $d \in \mathbb{N}$:
polynomials $f$ satisfying $\hat\sigma(f) = \chi^\sharp(t)^d \otimes f$ in
$\mathbb{C}[G] \otimes_{\mathbb{C}} \mathbb{C}[X]$. -/
@[expose] noncomputable def semiInvariantComponent (w : ι → A) (χ : A) (d : ℕ) :
    Submodule ℂ (MvPolynomial ι ℂ) where
  carrier := {f : MvPolynomial ι ℂ |
    diagCoactionAlgHom w f =
      (MonoidAlgebra.single (Multiplicative.ofAdd (d • χ)) (1 : ℂ)) ⊗ₜ[ℂ] f}
  zero_mem' := by simp
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rw [mem_ofPred_eq] at hf₁ hf₂ ⊢
    rw [map_add, hf₁, hf₂, ← TensorProduct.tmul_add]
  smul_mem' c {f} hf := by
    rw [mem_ofPred_eq] at hf ⊢
    change diagCoactionAlgHom w (c • f) = _
    rw [map_smul, hf, TensorProduct.tmul_smul]

theorem semiInvariantComponent_def (w : ι → A) (χ : A) (d : ℕ) :
    (semiInvariantComponent w χ d : Set (MvPolynomial ι ℂ)) = {f : MvPolynomial ι ℂ |
      diagCoactionAlgHom w f =
        (MonoidAlgebra.single (Multiplicative.ofAdd (d • χ)) (1 : ℂ)) ⊗ₜ[ℂ] f} := rfl

@[simp, grind =]
theorem mem_semiInvariantComponent_iff {w : ι → A} {χ : A} {d : ℕ} {f : MvPolynomial ι ℂ} :
    f ∈ semiInvariantComponent w χ d ↔
      diagCoactionAlgHom w f =
        (MonoidAlgebra.single (Multiplicative.ofAdd (d • χ)) (1 : ℂ)) ⊗ₜ[ℂ] f := Iff.rfl

private noncomputable def diagDualTensorProj (a : A) :
    TensorProduct ℂ (MonoidAlgebra ℂ (Multiplicative A)) (MvPolynomial ι ℂ) →ₗ[ℂ]
      MvPolynomial ι ℂ :=
  TensorProduct.lift
    { toFun := fun φ ↦
        LinearMap.lsmul ℂ (MvPolynomial ι ℂ) (MonoidAlgebra.coeff φ (Multiplicative.ofAdd a))
      map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun p ↦ by simp
      map_smul' := fun c φ ↦ LinearMap.ext fun p ↦ by simp [smul_smul] }

omit [AddCommGroup A] in
@[simp]
private theorem diagDualTensorProj_tmul (a b : A) (c : ℂ) (p : MvPolynomial ι ℂ) :
    diagDualTensorProj (ι := ι) a
      ((MonoidAlgebra.single (Multiplicative.ofAdd b) c) ⊗ₜ[ℂ] p) =
      (let _ := Classical.decEq A; if b = a then c else 0) • p := by
  classical
  change (MonoidAlgebra.coeff (MonoidAlgebra.single (Multiplicative.ofAdd b) c)
    (Multiplicative.ofAdd a)) • p = _
  rw [MonoidAlgebra.coeff_single]
  by_cases h : b = a
  · subst h; simp
  · have h' : ¬ (Multiplicative.ofAdd a = Multiplicative.ofAdd b) :=
      fun he ↦ h (by simpa using he.symm)
    simp [h, h']

/-- A polynomial $f \in \mathbb{C}[X]$ lies in $\mathbb{C}[X]_{\chi, d}$ if and only if every
monomial appearing in $f$ has weight $d \cdot \chi$. -/
theorem mem_semiInvariantComponent_iff_support_weight {w : ι → A} {χ : A} {d : ℕ}
    {f : MvPolynomial ι ℂ} :
    f ∈ semiInvariantComponent w χ d ↔ ∀ m ∈ f.support, monomialWeight w m = d • χ := by
  classical
  rw [mem_semiInvariantComponent_iff]
  have hf_sum : f = ∑ m ∈ f.support, f.coeff m • MvPolynomial.monomial m (1 : ℂ) := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial, mul_one]
  have hco : diagCoactionAlgHom w f =
      ∑ m ∈ f.support,
        (f.coeff m • MonoidAlgebra.single (Multiplicative.ofAdd (monomialWeight w m)) (1 : ℂ)) ⊗ₜ[ℂ]
          MvPolynomial.monomial m (1 : ℂ) := by
    conv_lhs => rw [hf_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, diagCoactionAlgHom_monomial, TensorProduct.smul_tmul']
  have hrhs : (MonoidAlgebra.single (Multiplicative.ofAdd (d • χ)) (1 : ℂ)) ⊗ₜ[ℂ] f =
      ∑ m ∈ f.support,
        (f.coeff m • MonoidAlgebra.single (Multiplicative.ofAdd (d • χ)) (1 : ℂ)) ⊗ₜ[ℂ]
          MvPolynomial.monomial m (1 : ℂ) := by
    conv_lhs => rw [hf_sum]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  constructor
  · intro h m hm
    by_contra hne
    have hproj := congrArg (diagDualTensorProj (ι := ι) (d • χ)) h
    have hlhs : diagDualTensorProj (ι := ι) (d • χ) (diagCoactionAlgHom w f) =
        ∑ m' ∈ f.support,
          (if monomialWeight w m' = d • χ then f.coeff m' else 0) •
            MvPolynomial.monomial m' (1 : ℂ) := by
      rw [hco, map_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      change diagDualTensorProj (ι := ι) (d • χ)
        (MonoidAlgebra.single (ofAdd (monomialWeight w m')) (f.coeff m') ⊗ₜ[ℂ]
          MvPolynomial.monomial m' (1 : ℂ)) = _
      simp
    have hrhs_p : diagDualTensorProj (ι := ι) (d • χ)
        ((MonoidAlgebra.single (Multiplicative.ofAdd (d • χ)) (1 : ℂ)) ⊗ₜ[ℂ] f) = f := by
      rw [diagDualTensorProj_tmul]
      simp
    have heq_f : (∑ m' ∈ f.support,
        (if monomialWeight w m' = d • χ then f.coeff m' else 0) •
          MvPolynomial.monomial m' (1 : ℂ)) = f :=
      hlhs.symm.trans (hproj.trans hrhs_p)
    have hcoeff_m := congrArg (fun p : MvPolynomial ι ℂ ↦ p.coeff m) heq_f
    simp only [MvPolynomial.coeff_sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hm,
      ↓reduceIte, ite_eq_right (fun h ↦ absurd h hne)] at hcoeff_m
    exact (MvPolynomial.mem_support_iff.mp hm) hcoeff_m.symm
  · intro hw
    rw [hco, hrhs]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hw m hm]

/-- Monomials $X^m$ of weight $d \cdot \chi$ belong to $\mathbb{C}[X]_{\chi, d}$. -/
theorem monomial_mem_semiInvariantComponent {w : ι → A} {χ : A} {d : ℕ} {m : ι →₀ ℕ}
    (c : ℂ) (hm : monomialWeight w m = d • χ) :
    MvPolynomial.monomial m c ∈ semiInvariantComponent w χ d := by
  rw [mem_semiInvariantComponent_iff, diagCoactionAlgHom_monomial, hm]

/-- Evaluation at $g \cdot x$ scales a $\chi$-semi-invariant of weight $d$ by $\chi(g)^d$. -/
theorem eval_diagSmul_of_mem_semiInvariantComponent {w : ι → A} {χ : A} {d : ℕ}
    {f : MvPolynomial ι ℂ} (hf : f ∈ semiInvariantComponent w χ d) (g : DiagGroupPoints A)
    (x : ι → ℂ) :
    MvPolynomial.eval (diagSmul w g x) f =
      ((g (Multiplicative.ofAdd χ) : ℂ) ^ d) * MvPolynomial.eval x f := by
  rw [← eval_diagCoactionAlgHom w g x f, mem_semiInvariantComponent_iff.mp hf,
    Algebra.TensorProduct.lift_tmul, evalDiagGroupAlgHom_single, one_mul, ofAdd_nsmul,
    map_pow, Units.val_pow_eq_pow_val]
  rfl

theorem semiInvariantComponent_one_mem (w : ι → A) (χ : A) :
    (1 : MvPolynomial ι ℂ) ∈ semiInvariantComponent w χ 0 := by
  rw [mem_semiInvariantComponent_iff, zero_nsmul, ofAdd_zero, ← MonoidAlgebra.one_def, map_one]
  rfl

theorem semiInvariantComponent_mul_mem {w : ι → A} {χ : A} {d₁ d₂ : ℕ} {f₁ f₂ : MvPolynomial ι ℂ}
    (hf₁ : f₁ ∈ semiInvariantComponent w χ d₁) (hf₂ : f₂ ∈ semiInvariantComponent w χ d₂) :
    f₁ * f₂ ∈ semiInvariantComponent w χ (d₁ + d₂) := by
  rw [mem_semiInvariantComponent_iff] at hf₁ hf₂ ⊢
  rw [map_mul, hf₁, hf₂, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
    mul_one, ← ofAdd_add, ← add_nsmul]

noncomputable scoped instance instSetLikeGradedMonoidSemiInvariant (w : ι → A) (χ : A) :
    SetLike.GradedMonoid (semiInvariantComponent w χ) where
  one_mem := semiInvariantComponent_one_mem w χ
  mul_mem _ _ _ _ hf₁ hf₂ := semiInvariantComponent_mul_mem hf₁ hf₂

/-- The $\mathbb{N}$-graded commutative $\mathbb{C}$-algebra
$\bigoplus_{d \ge 0} \mathbb{C}[X]_{\chi, d}$ of $\chi$-semi-invariants. -/
abbrev DiagSemiInvariantRing (w : ι → A) (χ : A) : Type _ :=
  ⨁ d : ℕ, semiInvariantComponent w χ d

/-- The GIT quotient scheme $X /\!\!/_\chi G := \mathrm{Proj}\bigl(\bigoplus_{d \ge 0}
\mathbb{C}[X]_{\chi, d}\bigr)$ (Definition 3.2). -/
noncomputable def diagGITQuotientProj (w : ι → A) (χ : A) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Proj
    (DirectSum.summand ℂ (fun d : ℕ ↦ semiInvariantComponent w χ d))

/-- The $\chi$-semistable locus $X^{\mathrm{ss}}(\chi)$: points $x \in \mathbb{C}^\iota$ at
which some positive-weight $\chi$-semi-invariant does not vanish. -/
@[expose] def diagSemistableLocus (w : ι → A) (χ : A) : Set (ι → ℂ) :=
  {x : ι → ℂ | ∃ (d : ℕ), 0 < d ∧ ∃ f ∈ semiInvariantComponent w χ d, MvPolynomial.eval x f ≠ 0}

theorem diagSemistableLocus_def (w : ι → A) (χ : A) :
    diagSemistableLocus w χ =
      {x : ι → ℂ | ∃ (d : ℕ), 0 < d ∧
        ∃ f ∈ semiInvariantComponent w χ d, MvPolynomial.eval x f ≠ 0} := rfl

@[simp, grind =]
theorem mem_diagSemistableLocus_iff {w : ι → A} {χ : A} {x : ι → ℂ} :
    x ∈ diagSemistableLocus w χ ↔
      ∃ (d : ℕ), 0 < d ∧ ∃ f ∈ semiInvariantComponent w χ d, MvPolynomial.eval x f ≠ 0 := Iff.rfl

/-- The $\chi$-unstable locus $X^{\mathrm{us}}(\chi) = X \setminus X^{\mathrm{ss}}(\chi)$. -/
@[expose] def diagUnstableLocus (w : ι → A) (χ : A) : Set (ι → ℂ) :=
  (diagSemistableLocus w χ)ᶜ

theorem diagUnstableLocus_def (w : ι → A) (χ : A) :
    diagUnstableLocus w χ = (diagSemistableLocus w χ)ᶜ := rfl

@[simp, grind =]
theorem mem_diagUnstableLocus_iff {w : ι → A} {χ : A} {x : ι → ℂ} :
    x ∈ diagUnstableLocus w χ ↔ x ∉ diagSemistableLocus w χ := Iff.rfl

/-- Both $X^{\mathrm{ss}}(\chi)$ and $X^{\mathrm{us}}(\chi)$ are $G$-invariant. -/
theorem diagSemistableLocus_smul_invariant (w : ι → A) (χ : A) (g : DiagGroupPoints A)
    {x : ι → ℂ} :
    diagSmul w g x ∈ diagSemistableLocus w χ ↔ x ∈ diagSemistableLocus w χ := by
  have hg : (g (Multiplicative.ofAdd χ) : ℂ) ≠ 0 := (g (Multiplicative.ofAdd χ)).ne_zero
  simp only [mem_diagSemistableLocus_iff]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦
    exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  rw [eval_diagSmul_of_mem_semiInvariantComponent hf g x, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero d hg)]

theorem diagUnstableLocus_smul_invariant (w : ι → A) (χ : A) (g : DiagGroupPoints A)
    {x : ι → ℂ} :
    diagSmul w g x ∈ diagUnstableLocus w χ ↔ x ∈ diagUnstableLocus w χ := by
  simp only [mem_diagUnstableLocus_iff, diagSemistableLocus_smul_invariant]

/-- $X^{\mathrm{ss}}(\chi)$ is Zariski open and $X^{\mathrm{us}}(\chi)$ is Zariski closed. -/
theorem isOpen_affineZariski_diagSemistableLocus (w : ι → A) (χ : A) :
    @IsOpen (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (diagSemistableLocus w χ) := by
  let _ : TopologicalSpace (ι → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ ι
  let S : Set (MvPolynomial ι ℂ) :=
    ⋃ d ∈ ({n : ℕ | 0 < n} : Set ℕ), (semiInvariantComponent w χ d : Set (MvPolynomial ι ℂ))
  have heq : diagSemistableLocus w χ = (MvPolynomial.zeroLocus ℂ (Ideal.span S))ᶜ := by
    ext x
    simp only [mem_diagSemistableLocus_iff, mem_compl_iff, MvPolynomial.mem_zeroLocus_iff,
      not_forall]
    constructor
    · rintro ⟨d, hd, f, hf, hfx⟩
      refine ⟨f, Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨d, hd, hf⟩), ?_⟩
      simpa [MvPolynomial.aeval_def] using hfx
    · rintro ⟨p, hp, hpx⟩
      by_contra hnot
      push Not at hnot
      have hp_zero : MvPolynomial.aeval x p = 0 := by
        refine Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval x q = 0)
          (fun q hq ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
        rcases Set.mem_iUnion₂.mp hq with ⟨d, hd, hqd⟩
        simpa [MvPolynomial.aeval_def] using hnot d hd q hqd
      exact hpx hp_zero
  rw [heq]
  exact @IsClosed.isOpen_compl _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
    (AlgebraicGeometry.isClosed_affineZariski_zeroLocus (Ideal.span S))

theorem isClosed_affineZariski_diagUnstableLocus (w : ι → A) (χ : A) :
    @IsClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (diagUnstableLocus w χ) :=
  @IsOpen.isClosed_compl _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
    (isOpen_affineZariski_diagSemistableLocus w χ)

/-- Positive scaling of the character preserves the semistable locus:
$X^{\mathrm{ss}}(\chi) = X^{\mathrm{ss}}(k \cdot \chi)$ for $k > 0$. -/
theorem diagSemistableLocus_nsmul (w : ι → A) (χ : A) {k : ℕ} (hk : 0 < k) :
    diagSemistableLocus w (k • χ) = diagSemistableLocus w χ := by
  classical
  ext x
  simp only [mem_diagSemistableLocus_iff, mem_semiInvariantComponent_iff_support_weight]
  constructor
  · rintro ⟨d, hd, f, hf, hfx⟩
    refine ⟨d * k, Nat.mul_pos hd hk, f, fun m hm ↦ ?_, hfx⟩
    rw [hf m hm, mul_comm d k, mul_nsmul]
  · rintro ⟨d, hd, f, hf, hfx⟩
    refine ⟨d, hd, f ^ k, fun m hm ↦ ?_, by simp [MvPolynomial.eval_pow, pow_ne_zero k hfx]⟩
    have hind : ∀ (n : ℕ) (g : MvPolynomial ι ℂ),
        (∀ m' ∈ g.support, monomialWeight w m' = d • χ) →
        ∀ m' ∈ (g ^ n).support, monomialWeight w m' = n • (d • χ) := by
      intro n g hg m' hm'
      induction n generalizing m' with
      | zero =>
        simp only [pow_zero] at hm'
        have hm0 : m' = 0 := by
          by_contra hne
          have h0 : (1 : MvPolynomial ι ℂ).coeff m' = 0 := by
            change (MvPolynomial.C (1 : ℂ)).coeff m' = 0
            rw [MvPolynomial.coeff_C]; exact ite_eq_right (fun h ↦ absurd h.symm hne)
          exact (MvPolynomial.mem_support_iff.mp hm') h0
        subst hm0; simp
      | succ n ih =>
        rw [pow_succ'] at hm'
        obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul g (g ^ n) hm')
        rw [monomialWeight_add, hg m₁ hm₁, ih m₂ hm₂, succ_nsmul']
    have hwt := hind k f hf m hm
    rw [hwt, ← mul_nsmul, ← mul_nsmul, mul_comm d k]

/-- Monomial characterization of `diagSemistableLocus w χ`: $x \in X^{\mathrm{ss}}(\chi)$ iff
there exist $d > 0$ and a monomial exponent $m$ supported on $S_x$ with weight $d \cdot \chi$. -/
theorem mem_diagSemistableLocus_iff_exists_monomial (w : ι → A) (χ : A) (x : ι → ℂ) :
    x ∈ diagSemistableLocus w χ ↔
      ∃ (d : ℕ) (m : ι →₀ ℕ), 0 < d ∧ (∀ j, m j ≠ 0 → x j ≠ 0) ∧
        monomialWeight w m = d • χ := by
  classical
  constructor
  · rintro ⟨d, hd, f, hf, hfx⟩
    rw [mem_semiInvariantComponent_iff_support_weight] at hf
    have hne : ∃ m ∈ f.support, MvPolynomial.eval x (MvPolynomial.monomial m (f.coeff m)) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hfx
      conv_lhs => rw [f.as_sum]
      rw [map_sum]
      exact Finset.sum_eq_zero fun m hm ↦ hall m hm
    obtain ⟨m, hm, hm_eval⟩ := hne
    refine ⟨d, m, hd, fun j hj ↦ ?_, hf m hm⟩
    intro hxj0
    apply hm_eval
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
    have hj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hj
    rw [← Finset.mul_prod_erase m.support _ hj_mem, hxj0, zero_pow hj, zero_mul, mul_zero]
  · rintro ⟨d, m, hd, hsupp, hwt⟩
    refine ⟨d, hd, MvPolynomial.monomial m (1 : ℂ),
      monomial_mem_semiInvariantComponent (1 : ℂ) hwt, ?_⟩
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero _ (hsupp j (Finsupp.mem_support_iff.mp hj))

private theorem exists_nat_monomial_weight_eq_nsmul_iff_cochar [Finite ι] [Module.Finite ℤ A]
    (w : ι → A) (χ : A) (S : Finset ι) :
    (∃ (d : ℕ) (m : ι →₀ ℕ), 0 < d ∧ (∀ j, m j ≠ 0 → j ∈ S) ∧
        monomialWeight w m = d • χ) ↔
      ∀ lam : DiagCochar A, (∀ j ∈ S, 0 ≤ diagPairing (w j) lam) → 0 ≤ diagPairing χ lam := by
  classical
  have := Fintype.ofFinite ι
  have := isTorsionFree_quotient_zTorsionSubmodule A
  have : Module.Free ℤ (A ⧸ zTorsionSubmodule A) := Module.free_of_finite_type_torsion_free'
  let Q := A ⧸ zTorsionSubmodule A
  let bQ := Module.Free.chooseBasis ℤ Q
  let κ := Module.Free.ChooseBasisIndex ℤ Q
  let _ := Fintype.ofFinite κ
  let eQ : Q ≃ₗ[ℤ] (κ → ℤ) := bQ.equivFun
  let q : A →+ (κ → ℤ) :=
    eQ.toLinearMap.toAddMonoidHom.comp (zTorsionSubmodule A).mkQ.toAddMonoidHom
  have hker_q : ∀ a : A, q a = 0 ↔ a ∈ zTorsionSubmodule A := fun a ↦ by
    change eQ ((zTorsionSubmodule A).mkQ a) = 0 ↔ a ∈ zTorsionSubmodule A
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let r := Fintype.card κ
  let eκ : κ ≃ Fin r := Fintype.equivFin κ
  let qFin : A →+ (Fin r → ℤ) :=
    { toFun := fun a k ↦ q a (eκ.symm k)
      map_zero' := by ext k; simp
      map_add' := fun a b ↦ by ext k; simp }
  have hker_qFin : ∀ a : A, qFin a = 0 ↔ a ∈ zTorsionSubmodule A := fun a ↦ by
    rw [← hker_q a]
    refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ funext fun k ↦ by simp [qFin, h]⟩
    have hkx := congrFun h (eκ x)
    simpa [qFin] using hkx
  let lamOf : (Fin r → ℤ) → DiagCochar A := fun l ↦ (diagCocharQuotEquiv A).symm
    { toFun := fun x ↦ ∑ k : Fin r, eQ x (eκ.symm k) * l k
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_add, add_mul, Finset.sum_add_distrib] }
  have hcochar : ∀ (l : Fin r → ℤ) (a : A), diagPairing a (lamOf l) = ∑ k : Fin r, qFin a k * l k :=
    fun l a ↦ rfl
  constructor
  · rintro ⟨d, m, hd, hsupp, hwt⟩ lam hlam
    have hle : ∑ j ∈ S, (m j : ℤ) * diagPairing (w j) lam = (d : ℤ) * diagPairing χ lam := by
      have hm_sum : monomialWeight w m = ∑ j ∈ S, m j • w j := by
        rw [monomialWeight_eq_sum]
        exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
          have : m j = 0 := by_contra fun hne ↦ hj (hsupp j hne)
          simp [this]).symm
      rw [hm_sum] at hwt
      have hmap := congrArg (fun a ↦ diagPairing a lam) hwt
      simp only [diagPairing_def] at hmap
      rw [map_sum] at hmap
      have hmap_lhs : ∑ x ∈ S, lam (m x • w x) = ∑ x ∈ S, (m x : ℤ) * lam (w x) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← natCast_zsmul, map_zsmul, smul_eq_mul]
      have hmap_rhs : lam (d • χ) = (d : ℤ) * lam χ := by
        rw [← natCast_zsmul, map_zsmul, smul_eq_mul]
      exact hmap_lhs.symm.trans (hmap.trans hmap_rhs)
    have hnn : 0 ≤ ∑ j ∈ S, (m j : ℤ) * diagPairing (w j) lam :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) (hlam j hj)
    rw [hle] at hnn
    have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr hd
    exact nonneg_of_mul_nonneg_right hnn hd_pos
  · intro hlam
    by_cases hS : S.Nonempty
    · let fam : Option S → (Fin r → ℚ) :=
        fun o ↦ match o with
          | none => fun k ↦ -(qFin χ k : ℚ)
          | some j => fun k ↦ (qFin (w j.1) k : ℚ)
      have hnot_strict : ¬ ∃ y : Module.Dual ℚ (Fin r → ℚ),
          0 < y (fam none) ∧ ∀ j : S, 0 ≤ y (fam (some j)) := by
        rintro ⟨y, hy0, hyS⟩
        obtain ⟨⟨E, hE⟩, hEy⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ)
          (fun k : Fin r ↦ y (Pi.single k 1))
        choose l hl using hEy; simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at hl
        have hE_pos : (0 : ℚ) < E := by exact_mod_cast hE
        let lam := lamOf l
        have hval : ∀ a : A,
            ((diagPairing a lam : ℤ) : ℚ) = (E : ℚ) * y (fun k ↦ (qFin a k : ℚ)) := by
          intro a
          rw [hcochar l a]
          conv_rhs => rw [pi_eq_sum_univ' (fun k ↦ (qFin a k : ℚ))]
          simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hl k]; ring
        have hlam_S : ∀ j ∈ S, 0 ≤ diagPairing (w j) lam := fun j hj ↦ by
          have hq : 0 ≤ ((diagPairing (w j) lam : ℤ) : ℚ) := by
            rw [hval]
            exact mul_nonneg hE_pos.le (hyS ⟨j, hj⟩)
          exact_mod_cast hq
        have hχ_lt : diagPairing χ lam < 0 := by
          have hq : ((diagPairing χ lam : ℤ) : ℚ) < 0 := by
            rw [hval]
            have hneg : y (fam none) = -y (fun k ↦ (qFin χ k : ℚ)) := by
              rw [show fam none = -(fun k ↦ (qFin χ k : ℚ)) from rfl, map_neg]
            have hy_neg : y (fun k ↦ (qFin χ k : ℚ)) < 0 := by linarith
            linarith [mul_pos hE_pos (neg_pos.mpr hy_neg)]
          exact_mod_cast hq
        exact (hlam lam hlam_S).not_gt hχ_lt
      obtain ⟨X, Y, hX, hsum, hY, hpos⟩ :=
        TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := ℚ) fam none
      have hXnone_pos : 0 < X none := by
        by_contra! hle
        have hX0 : X none = 0 := le_antisymm hle (hX none)
        rw [hX0, zero_add] at hpos
        exact hnot_strict ⟨Y, hpos, fun j ↦ hY (some j)⟩
      obtain ⟨⟨D, hD⟩, hDX⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) X
      choose z hz using hDX; simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at hz
      have hD_pos : (0 : ℚ) < D := by exact_mod_cast hD
      let d₀ : ℕ := (z none).toNat
      have hd₀_q : (d₀ : ℚ) = (D : ℚ) * X none := by
        have : (0 : ℚ) ≤ z none := hz none ▸ mul_nonneg hD_pos.le (hX none)
        rw [← hz none]; exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast this)
      have hd₀_pos : 0 < d₀ := Nat.cast_pos.mp (hd₀_q ▸ mul_pos hD_pos hXnone_pos)
      let cS : ι → ℕ := fun j ↦ if hj : j ∈ S then (z (some ⟨j, hj⟩)).toNat else 0
      have hcS_q : ∀ j : S, (cS j.1 : ℚ) = (D : ℚ) * X (some j) := fun j ↦ by
        have hc_eq : cS j.1 = (z (some j)).toNat := by simp [cS, j.2]
        rw [hc_eq]
        have : (0 : ℚ) ≤ z (some j) := hz (some j) ▸ mul_nonneg hD_pos.le (hX (some j))
        rw [← hz (some j)]; exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast this)
      let m₀ : ι →₀ ℕ := Finsupp.onFinset S cS fun j hj ↦ by
        by_contra hnot
        have hc0 : cS j = 0 := by simp [cS, hnot]
        exact hj hc0
      have hqFin_diff : qFin (monomialWeight w m₀) = qFin (d₀ • χ) := by
        ext k
        have hk := congrFun hsum k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fintype.sum_option, fam] at hk
        have hq_lhs : (qFin (monomialWeight w m₀) k : ℚ) =
            ∑ j : S, (D : ℚ) * X (some j) * (qFin (w j.1) k : ℚ) := by
          rw [monomialWeight_eq_sum]
          have hsumS : ∑ j : ι, m₀ j • w j = ∑ j ∈ S, cS j • w j := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp [m₀, Finsupp.onFinset_apply]
            · intro j _ hj
              have hc0 : cS j = 0 := by simp [cS, hj]
              simp [m₀, Finsupp.onFinset_apply, hc0]
          rw [hsumS, map_sum]
          have hsum_cast : ((∑ x ∈ S, qFin (cS x • w x)) k : ℚ) =
              ∑ x ∈ S, (cS x : ℚ) * (qFin (w x) k : ℚ) := by
            rw [Finset.sum_apply, Int.cast_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
          rw [hsum_cast, ← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcS_q j]
        have hq_rhs : (qFin (d₀ • χ) k : ℚ) = (D : ℚ) * X none * (qFin χ k : ℚ) := by
          simp [map_nsmul, hd₀_q]
        have heq_q : (qFin (monomialWeight w m₀) k : ℚ) = (qFin (d₀ • χ) k : ℚ) := by
          rw [hq_lhs, hq_rhs]
          have hmul := congrArg ((D : ℚ) * ·) hk
          simp only [mul_zero, mul_add, Finset.mul_sum, mul_neg] at hmul
          have hmul_eq : (∑ x : S, (D : ℚ) * X (some x) * (qFin (w x.1) k : ℚ)) =
              (D : ℚ) * X none * (qFin χ k : ℚ) := by
            have hassoc : (∑ x : S, (D : ℚ) * X (some x) * (qFin (w x.1) k : ℚ)) =
                ∑ x : S, (D : ℚ) * (X (some x) * (qFin (w x.1) k : ℚ)) :=
              Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
            rw [hassoc]; linarith
          exact hmul_eq
        exact_mod_cast heq_q
      have hdiff_tor : monomialWeight w m₀ - d₀ • χ ∈ zTorsionSubmodule A := by
        rw [← hker_qFin, map_sub, hqFin_diff, sub_self]
      obtain ⟨kTor, hkTor_pos, hkTor_eq⟩ := hdiff_tor
      refine ⟨kTor * d₀, kTor • m₀, Nat.mul_pos hkTor_pos hd₀_pos, fun j hj ↦ ?_, ?_⟩
      · by_contra hjS
        have hc0 : cS j = 0 := by simp [cS, hjS]
        have hm0j : m₀ j = 0 := by simp [m₀, Finsupp.onFinset_apply, hc0]
        exact hj (by simp [hm0j])
      · have hzero : kTor • monomialWeight w m₀ - kTor • (d₀ • χ) = 0 := by
          rw [← smul_sub, hkTor_eq]
        have hwt_k : monomialWeight w (kTor • m₀) = kTor • monomialWeight w m₀ := by
          simp only [monomialWeight_eq_sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_nsmul, mul_comm (m₀ j) kTor, mul_nsmul]
        rw [hwt_k, mul_comm kTor d₀, mul_nsmul, sub_eq_zero.mp hzero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have hχ_tor : χ ∈ zTorsionSubmodule A := by
        rw [← hker_qFin]
        funext k
        let lPos : Fin r → ℤ := Pi.single k 1
        let lamPos := lamOf lPos
        have h1 : 0 ≤ diagPairing χ lamPos := hlam lamPos (by simp)
        have h2 : 0 ≤ diagPairing χ (-lamPos) := hlam (-lamPos) (by simp)
        have hpair_pos : diagPairing χ lamPos = qFin χ k := by
          rw [hcochar lPos χ]
          simp [lPos, Pi.single_apply, Finset.sum_ite_eq']
        have hpair_neg : diagPairing χ (-lamPos) = -qFin χ k := by
          change (-lamPos) χ = _
          have hneg : (-lamPos) χ = -lamPos χ := rfl
          rw [hneg]
          change -diagPairing χ lamPos = -qFin χ k
          rw [hpair_pos]
        rw [hpair_pos] at h1
        rw [hpair_neg] at h2
        change qFin χ k = 0
        omega
      obtain ⟨d, hd, hdx⟩ := hχ_tor
      exact ⟨d, 0, hd, fun j hj ↦ absurd rfl hj, by simp [hdx]⟩

/-- **Hilbert–Mumford Numerical Criterion (Theorem 3.3)** for diagonalizable group actions on
affine space $\mathbb{C}^\iota$: a point $x \in \mathbb{C}^\iota$ is $\chi$-semistable iff
$\langle \chi, \lambda \rangle \ge 0$ for every one-parameter subgroup $\lambda \in C_x$. -/
theorem hilbertMumford_affine_diag [Finite ι] [Module.Finite ℤ A]
    (w : ι → A) (χ : A) (x : ι → ℂ) :
    x ∈ diagSemistableLocus w χ ↔
      ∀ lam ∈ limitCocharSet w x, 0 ≤ diagPairing χ lam := by
  have := Fintype.ofFinite ι
  rw [mem_diagSemistableLocus_iff_exists_monomial]
  simpa only [mem_pointState_iff, mem_limitCocharSet_iff] using
    exists_nat_monomial_weight_eq_nsmul_iff_cochar w χ (pointState x)

/-- Hilbert–Mumford criterion for instability: $x \in X^{\mathrm{us}}(\chi)$ iff there exists
$\lambda \in C_x$ with $\langle \chi, \lambda \rangle < 0$. -/
theorem mem_diagUnstableLocus_iff_exists_neg [Finite ι] [Module.Finite ℤ A]
    (w : ι → A) (χ : A) (x : ι → ℂ) :
    x ∈ diagUnstableLocus w χ ↔
      ∃ lam ∈ limitCocharSet w x, diagPairing χ lam < 0 := by
  rw [mem_diagUnstableLocus_iff, hilbertMumford_affine_diag]
  push Not
  rfl

/-- Concrete $\mathbb{G}_m$ example from Section 3.2: for $t \cdot (x, y) = (tx, t^{-1}y)$ on
$\mathbb{A}^2_{\mathbb{C}}$ and $\chi = \mathrm{id}$, $(\mathbb{A}^2_{\mathbb{C}})^{\mathrm{ss}}
(\chi) = D(x)$ and $(\mathbb{A}^2_{\mathbb{C}})^{\mathrm{ss}}(-\chi) = D(y)$. -/
theorem diagSemistableLocus_gm_two_example :
    let w : Fin 2 → ℤ := ![1, -1]
    diagSemistableLocus w (1 : ℤ) = {p : Fin 2 → ℂ | p 0 ≠ 0} ∧
      diagSemistableLocus w (-1 : ℤ) = {p : Fin 2 → ℂ | p 1 ≠ 0} := by
  intro w
  constructor
  · ext p
    rw [hilbertMumford_affine_diag]
    refine ⟨fun h ↦ ?_, fun hp0 lam hlam ↦ ?_⟩
    · by_contra hp0
      let lam : DiagCochar ℤ := -AddMonoidHom.id ℤ
      have hlam : lam ∈ limitCocharSet w p := by
        intro j hne
        fin_cases j
        · exact absurd hne hp0
        · simp [w, lam]
      have h0 := h lam hlam
      simp [lam] at h0
    · simpa [w] using hlam 0 hp0
  · ext p
    rw [hilbertMumford_affine_diag]
    refine ⟨fun h ↦ ?_, fun hp1 lam hlam ↦ ?_⟩
    · by_contra hp1
      let lam : DiagCochar ℤ := AddMonoidHom.id ℤ
      have hlam : lam ∈ limitCocharSet w p := by
        intro j hne
        fin_cases j
        · simp [w, lam]
        · exact absurd hne hp1
      have h0 := h lam hlam
      simp [lam] at h0
    · have h1 := hlam 1 hp1
      simpa [w] using h1

end StabilityAndHilbertMumford

/-! ### 2. Numerical Analysis of Instability and Kempf's Theorem (§3.3) -/

section KempfNumericalInstability

section SlopeAndDual

variable {A ι V : Type*} [AddCommGroup A] [NormedAddCommGroup V]

/-- Normalized slope $\frac{\langle \chi, \lambda \rangle}{\|\lambda\|}$ for a cocharacter
$\lambda \in \boldsymbol{\Gamma}(G)$ with respect to an integral lattice $i_\Gamma :
\boldsymbol{\Gamma}(G) \to_+ V$. -/
@[expose] noncomputable def diagSlope (iΓ : DiagCochar A →+ V) (χ : A) (lam : DiagCochar A) : ℝ :=
  (diagPairing χ lam : ℝ) / ‖iΓ lam‖

theorem diagSlope_def (iΓ : DiagCochar A →+ V) (χ : A) (lam : DiagCochar A) :
    diagSlope iΓ χ lam = (diagPairing χ lam : ℝ) / ‖iΓ lam‖ := rfl

@[simp]
theorem diagSlope_nsmul [NormedSpace ℝ V] (iΓ : DiagCochar A →+ V) (χ : A) {k : ℕ} (hk : 0 < k)
    (lam : DiagCochar A) :
    diagSlope iΓ χ (k • lam) = diagSlope iΓ χ lam := by
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [diagSlope_def, diagSlope_def]
  have hpair : (diagPairing χ (k • lam) : ℝ) = (k : ℝ) * (diagPairing χ lam : ℝ) := by
    simp [← natCast_zsmul]
  have hnorm : ‖iΓ (k • lam)‖ = (k : ℝ) * ‖iΓ lam‖ := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ k (iΓ lam), norm_smul, Real.norm_eq_abs,
      abs_of_pos hk_real]
  rw [hpair, hnorm]
  by_cases h0 : ‖iΓ lam‖ = 0
  · simp [h0]
  · field_simp [hk_real.ne', h0]

/-- Real linear functional $f_\chi(-) = \langle \chi, - \rangle_{\mathbb{R}} : V \to \mathbb{R}$. -/
noncomputable def diagCharDual [InnerProductSpace ℝ V] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (χ : A) : Module.Dual ℝ V :=
  hΓ.realCharacter (evalWeightHom χ)

@[simp, grind =]
theorem diagCharDual_apply [InnerProductSpace ℝ V] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (χ : A) (lam : DiagCochar A) :
    diagCharDual hΓ χ (iΓ lam) = (diagPairing χ lam : ℝ) :=
  hΓ.realCharacter_apply (evalWeightHom χ) lam

theorem diagCharDual_div_norm_eq_diagSlope [InnerProductSpace ℝ V] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (χ : A) (lam : DiagCochar A) :
    diagCharDual hΓ χ (iΓ lam) / ‖iΓ lam‖ = diagSlope iΓ χ lam := by
  rw [diagCharDual_apply, diagSlope_def]

/-- Minimal instability slope $M^\chi(x) = \inf_{\lambda \in C_x \setminus \{0\}}
\frac{\langle \chi, \lambda \rangle}{\|\lambda\|}$ for $x \in \mathbb{C}^\iota$. -/
@[expose] noncomputable def diagMinSlope (iΓ : DiagCochar A →+ V) (w : ι → A) (χ : A)
    (x : ι → ℂ) : ℝ :=
  sInf ((diagSlope iΓ χ) '' (limitCocharSet w x \ {0}))

theorem diagMinSlope_def (iΓ : DiagCochar A →+ V) (w : ι → A) (χ : A) (x : ι → ℂ) :
    diagMinSlope iΓ w χ x = sInf ((diagSlope iΓ χ) '' (limitCocharSet w x \ {0})) := rfl

/-- Definition 3.4 (`worst_one_PS_def`): a cocharacter $\lambda \in \boldsymbol{\Gamma}(G)$ is
$\chi$-adapted to $x$ if $\lambda \in C_x \setminus \{0\}$ and
$\frac{\langle \chi, \lambda \rangle}{\|\lambda\|} = M^\chi(x)$. -/
@[expose] def IsAdaptedCochar (iΓ : DiagCochar A →+ V) (w : ι → A) (χ : A) (x : ι → ℂ)
    (lam : DiagCochar A) : Prop :=
  lam ∈ limitCocharSet w x \ {0} ∧ diagSlope iΓ χ lam = diagMinSlope iΓ w χ x

theorem isAdaptedCochar_def (iΓ : DiagCochar A →+ V) (w : ι → A) (χ : A) (x : ι → ℂ)
    (lam : DiagCochar A) :
    IsAdaptedCochar iΓ w χ x lam =
      (lam ∈ limitCocharSet w x \ {0} ∧ diagSlope iΓ χ lam = diagMinSlope iΓ w χ x) := rfl

/-- Definition 3.4 for a subset $S \subseteq X^{\mathrm{us}}(\chi)$: $\lambda$ is $\chi$-adapted
to every point of $S$. -/
def IsAdaptedCocharOn (iΓ : DiagCochar A →+ V) (w : ι → A) (χ : A)
    (S : Set (ι → ℂ)) (lam : DiagCochar A) : Prop :=
  ∀ x ∈ S, IsAdaptedCochar iΓ w χ x lam

theorem diagMinSlope_eq_of_limitCocharSet_eq (iΓ : DiagCochar A →+ V) (w : ι → A) (χ : A)
    {x y : ι → ℂ} (hC : limitCocharSet w x = limitCocharSet w y) :
    diagMinSlope iΓ w χ x = diagMinSlope iΓ w χ y := by
  simp only [diagMinSlope_def, hC]

theorem diagMinSlope_eq_of_pointState_eq [Fintype ι] (iΓ : DiagCochar A →+ V) (w : ι → A) (χ : A)
    {x y : ι → ℂ} (hxy : pointState x = pointState y) :
    diagMinSlope iΓ w χ x = diagMinSlope iΓ w χ y := by
  refine diagMinSlope_eq_of_limitCocharSet_eq iΓ w χ ?_
  ext lam
  simp only [mem_limitCocharSet_iff, ← mem_pointState_iff, hxy]

end SlopeAndDual

variable {A ι V : Type*} [AddCommGroup A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Lemma 3.6 (`torusLP`): for every $x \in \mathbb{C}^\iota$, the real cone generated by
$C_x$ equals $\sigma_x$, and the lattice points of $\sigma_x$ are precisely $C_x$. -/
theorem torusLP [Fintype ι] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (x : ι → ℂ) :
    PointedCone.hull ℝ (iΓ '' limitCocharSet w x) = pointCone hΓ w x ∧
      ∀ lam : DiagCochar A, iΓ lam ∈ pointCone hΓ w x ↔ lam ∈ limitCocharSet w x :=
  ⟨hull_image_limitCocharSet_eq_pointCone hΓ w x, fun _ ↦ mem_pointCone_iΓ_iff hΓ⟩

omit [FiniteDimensional ℝ V] in
private theorem unstable_exists_neg_on_pointCone [Fintype ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ) (w : ι → A) (χ : A)
    {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) :
    ∃ v ∈ pointCone hΓ w x, diagCharDual hΓ χ v < 0 := by
  obtain ⟨lam, hlam_mem, hlam_neg⟩ := (mem_diagUnstableLocus_iff_exists_neg w χ x).mp hx
  refine ⟨iΓ lam, (mem_pointCone_iΓ_iff hΓ).mpr hlam_mem, ?_⟩
  rw [diagCharDual_apply]
  exact_mod_cast hlam_neg

private theorem kempf_point_spec [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) :
    ∃! lam : DiagCochar A, IsIndivisible lam ∧ IsAdaptedCochar iΓ w χ x lam := by
  let _ := Fintype.ofFinite ι
  let hσ_rat := isRationalPolyhedralCone_pointCone hΓ w x
  let hσ_fg := hσ_rat.fg
  let hf := unstable_exists_neg_on_pointCone hΓ w χ hx
  let f := diagCharDual hΓ χ
  let σ := pointCone hΓ w x
  let s := coneSphereMinimizer f σ hσ_fg hf
  let mmin := coneMinimizer f σ hσ_fg hf
  have hs_spec := coneSphereMinimizer_spec f σ hσ_fg hf
  have hf_int : ∀ m : DiagCochar A, ∃ k : ℤ, f (iΓ m) = k := fun m ↦
    ⟨diagPairing χ m, diagCharDual_apply hΓ χ m⟩
  obtain ⟨lam₀, ⟨hlam₀_indiv, r₀, hr₀_pos, hlam₀_ray⟩, hlam₀_uniq⟩ :=
    unique_cone_min_rational hΓ hσ_rat h_inner hf_int hf hs_spec.1 hs_spec.2
  have hlam₀_cone : iΓ lam₀ ∈ σ := by
    rw [hlam₀_ray]
    exact σ.smul_mem hr₀_pos.le hs_spec.1.2
  have hlam₀_Cx : lam₀ ∈ limitCocharSet w x := (mem_pointCone_iΓ_iff hΓ).mp hlam₀_cone
  have hlam₀_ne : lam₀ ≠ 0 := hlam₀_indiv.1
  have hnorm_s : ‖s‖ = 1 := norm_coneSphereMinimizer f σ hσ_fg hf
  have hlam₀_norm : ‖iΓ lam₀‖ = r₀ := by
    rw [hlam₀_ray, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos, hnorm_s, mul_one]
  have hmmin_spec := coneMinimizer_spec f σ hσ_fg hf
  have hmmin_s : coneSphereMinimizer f σ hσ_fg hf = ‖mmin‖⁻¹ • mmin := hmmin_spec.2.2.1
  have hmmin_norm_pos : 0 < ‖mmin‖ := norm_pos_iff.mpr hmmin_spec.2.1
  have hslope_lam₀ : diagSlope iΓ χ lam₀ = -‖mmin‖ := by
    rw [← diagCharDual_div_norm_eq_diagSlope hΓ χ lam₀, hlam₀_ray, map_smul, smul_eq_mul,
      ← hlam₀_ray, hlam₀_norm, mul_div_cancel_left₀ _ hr₀_pos.ne', hmmin_spec.2.2.2.2.2]
  have hbound : ∀ lam ∈ limitCocharSet w x \ {0}, -‖mmin‖ ≤ diagSlope iΓ χ lam := by
    intro lam hlam
    have hcone : iΓ lam ∈ σ := (mem_pointCone_iΓ_iff hΓ).mpr hlam.1
    have hne : iΓ lam ≠ 0 := by simpa using hΓ.injective.ne hlam.2
    rw [← diagCharDual_div_norm_eq_diagSlope hΓ χ lam]
    exact (neg_norm_coneMinimizer_le_div_norm hσ_fg hf hcone hne).1
  have hinf : diagMinSlope iΓ w χ x = -‖mmin‖ := by
    rw [diagMinSlope_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨-‖mmin‖, by rintro _ ⟨lam, hlam, rfl⟩; exact hbound lam hlam⟩
        ⟨lam₀, ⟨hlam₀_Cx, hlam₀_ne⟩, hslope_lam₀⟩
    · refine le_csInf ⟨diagSlope iΓ χ lam₀, ⟨lam₀, ⟨hlam₀_Cx, hlam₀_ne⟩, rfl⟩⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      exact hbound lam hlam
  refine ⟨lam₀, ⟨hlam₀_indiv, ⟨⟨hlam₀_Cx, hlam₀_ne⟩, hslope_lam₀.trans hinf.symm⟩⟩, ?_⟩
  rintro lam' ⟨hlam'_indiv, hlam'_adapt⟩
  have hcone' : iΓ lam' ∈ σ := (mem_pointCone_iΓ_iff hΓ).mpr hlam'_adapt.1.1
  have hne' : iΓ lam' ≠ 0 := by simpa using hΓ.injective.ne hlam'_adapt.1.2
  have hslope' : f (iΓ lam') / ‖iΓ lam'‖ = -‖mmin‖ := by
    rw [diagCharDual_div_norm_eq_diagSlope, hlam'_adapt.2, hinf]
  obtain ⟨c', hc'_pos, hc'⟩ :=
    (neg_norm_coneMinimizer_le_div_norm hσ_fg hf hcone' hne').2.mp hslope'
  refine hlam₀_uniq lam' ⟨hlam'_indiv, c' * ‖mmin‖, mul_pos hc'_pos hmmin_norm_pos, ?_⟩
  rw [hc', hmmin_s, smul_smul, mul_assoc, mul_inv_cancel₀ hmmin_norm_pos.ne', mul_one]

/-- The canonical indivisible $\chi$-adapted cocharacter $\lambda_{\chi, x}$ of an unstable point
$x \in X^{\mathrm{us}}(\chi)$ (Theorem 3.5(3)). -/
noncomputable def diagWorstCochar [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) : DiagCochar A :=
  (kempf_point_spec hΓ h_inner w χ hx).choose

theorem diagWorstCochar_spec [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) :
    IsIndivisible (diagWorstCochar hΓ h_inner w χ hx) ∧
      IsAdaptedCochar iΓ w χ x (diagWorstCochar hΓ h_inner w χ hx) :=
  (kempf_point_spec hΓ h_inner w χ hx).choose_spec.1

theorem eq_diagWorstCochar_of_isAdaptedCochar [Finite ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) {lam : DiagCochar A}
    (h_indiv : IsIndivisible lam) (h_adapt : IsAdaptedCochar iΓ w χ x lam) :
    lam = diagWorstCochar hΓ h_inner w χ hx :=
  (kempf_point_spec hΓ h_inner w χ hx).choose_spec.2 lam ⟨h_indiv, h_adapt⟩

theorem diagWorstCochar_indivisible [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) :
    IsIndivisible (diagWorstCochar hΓ h_inner w χ hx) :=
  (diagWorstCochar_spec hΓ h_inner w χ hx).1

theorem diagWorstCochar_adapted [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) :
    IsAdaptedCochar iΓ w χ x (diagWorstCochar hΓ h_inner w χ hx) :=
  (diagWorstCochar_spec hΓ h_inner w χ hx).2

theorem diagSlope_diagWorstCochar [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) :
    diagSlope iΓ χ (diagWorstCochar hΓ h_inner w χ hx) = diagMinSlope iΓ w χ x :=
  (diagWorstCochar_adapted hΓ h_inner w χ hx).2

theorem diagMinSlope_lt_zero [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (w : ι → A) (χ : A) {x : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ) :
    diagMinSlope iΓ w χ x < 0 := by
  let _ := Fintype.ofFinite ι
  let hσ_fg := (isRationalPolyhedralCone_pointCone hΓ w x).fg
  let hf := unstable_exists_neg_on_pointCone hΓ w χ hx
  let mmin := coneMinimizer (diagCharDual hΓ χ) (pointCone hΓ w x) hσ_fg hf
  obtain ⟨lam₀, hlam₀_mem, hlam₀_neg⟩ := (mem_diagUnstableLocus_iff_exists_neg w χ x).mp hx
  have hlam₀_ne : lam₀ ≠ 0 := by rintro rfl; simp at hlam₀_neg
  have hlam₀_norm : 0 < ‖iΓ lam₀‖ := norm_pos_iff.mpr (by simpa using hΓ.injective.ne hlam₀_ne)
  have hslope_lt : diagSlope iΓ χ lam₀ < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hlam₀_neg) hlam₀_norm
  have hle_lam₀ : diagMinSlope iΓ w χ x ≤ diagSlope iΓ χ lam₀ := by
    rw [diagMinSlope_def]
    refine csInf_le ⟨-‖mmin‖, by
      rintro _ ⟨l, hl, rfl⟩
      rw [← diagCharDual_div_norm_eq_diagSlope hΓ χ l]
      exact (neg_norm_coneMinimizer_le_div_norm hσ_fg hf
        ((mem_pointCone_iΓ_iff hΓ).mpr hl.1) (by simpa using hΓ.injective.ne hl.2)).1⟩
      ⟨lam₀, ⟨hlam₀_mem, hlam₀_ne⟩, rfl⟩
  exact hle_lam₀.trans_lt hslope_lt

theorem diagWorstCochar_eq_of_limitCocharSet_eq [Finite ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x y : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ)
    (hy : y ∈ diagUnstableLocus w χ) (hC : limitCocharSet w x = limitCocharSet w y) :
    diagWorstCochar hΓ h_inner w χ hx = diagWorstCochar hΓ h_inner w χ hy := by
  have hM : diagMinSlope iΓ w χ x = diagMinSlope iΓ w χ y :=
    diagMinSlope_eq_of_limitCocharSet_eq iΓ w χ hC
  refine eq_diagWorstCochar_of_isAdaptedCochar hΓ h_inner w χ hy
    (diagWorstCochar_indivisible hΓ h_inner w χ hx) ?_
  have hx_adapt := diagWorstCochar_adapted hΓ h_inner w χ hx
  exact ⟨⟨hC ▸ hx_adapt.1.1, hx_adapt.1.2⟩, hx_adapt.2.trans hM⟩

theorem diagWorstCochar_eq_of_pointState_eq [Fintype ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) {x y : ι → ℂ} (hx : x ∈ diagUnstableLocus w χ)
    (hy : y ∈ diagUnstableLocus w χ) (hxy : pointState x = pointState y) :
    diagWorstCochar hΓ h_inner w χ hx = diagWorstCochar hΓ h_inner w χ hy := by
  refine diagWorstCochar_eq_of_limitCocharSet_eq hΓ h_inner w χ hx hy ?_
  ext lam
  simp only [mem_limitCocharSet_iff, ← mem_pointState_iff, hxy]

private def indicatorVec [DecidableEq ι] (S : Finset ι) : ι → ℂ :=
  fun j ↦ if j ∈ S then 1 else 0

private theorem pointState_indicatorVec [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    pointState (indicatorVec S) = S := by
  ext j
  simp only [mem_pointState_iff, indicatorVec]
  split_ifs with hj <;> simp [hj]

/-- The finite set $\Lambda^\chi = \{\lambda_{\chi, x} \mid x \in X^{\mathrm{us}}(\chi)\}$ of
worst cocharacters, constructed explicitly via `Finset.univ` over coordinate subsets $S \subseteq
\iota$. -/
noncomputable def diagStrataFinset [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) : Finset (DiagCochar A) := by
  classical
  let _ := Fintype.ofFinite ι
  exact (Finset.univ.filter
    (fun S : Finset ι ↦ indicatorVec S ∈ diagUnstableLocus w χ)).attach.image fun S ↦
      diagWorstCochar hΓ h_inner w χ ((Finset.mem_filter
        (p := fun T : Finset ι ↦ indicatorVec T ∈ diagUnstableLocus w χ)).mp S.2).2

/-- Membership characterization of `diagStrataFinset`: $\lambda \in \Lambda^\chi$ iff
$\lambda = \lambda_{\chi, x}$ for some $x \in X^{\mathrm{us}}(\chi)$ (Theorem 3.5(2)/(3)). -/
theorem mem_diagStrataFinset_iff [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ : A} {lam : DiagCochar A} :
    lam ∈ diagStrataFinset hΓ h_inner w χ ↔
      ∃ (x : ι → ℂ) (hx : x ∈ diagUnstableLocus w χ),
        diagWorstCochar hΓ h_inner w χ hx = lam := by
  classical
  let _ := Fintype.ofFinite ι
  dsimp only [diagStrataFinset]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨S, -, rfl⟩
    exact ⟨indicatorVec S.1, ((Finset.mem_filter
      (p := fun T : Finset ι ↦ indicatorVec T ∈ diagUnstableLocus w χ)).mp S.2).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    let S := pointState x
    have hxS_eq : pointState (indicatorVec S) = pointState x := pointState_indicatorVec S
    have hCx : limitCocharSet w (indicatorVec S) = limitCocharSet w x := by
      ext l
      simp only [mem_limitCocharSet_iff, ← mem_pointState_iff, hxS_eq]
    have hxS_us : indicatorVec S ∈ diagUnstableLocus w χ := by
      rw [mem_diagUnstableLocus_iff_exists_neg] at hx ⊢
      simpa only [hCx] using hx
    refine ⟨⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hxS_us⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact diagWorstCochar_eq_of_pointState_eq hΓ h_inner w χ hxS_us hx hxS_eq

/-- **Kempf's Finiteness and Uniqueness Theorem (Theorem 3.5)**:
1. $M^\chi(x)$ is finite and attained on `diagWorstCochar`.
2. $M^\chi$ takes finitely many values on $X^{\mathrm{us}}(\chi)$.
3. There exists a unique indivisible cocharacter $\lambda_{\chi, x}$ that is $\chi$-adapted to $x$.
4. $\lambda_{\chi, g \cdot x} = \lambda_{\chi, x}$ for all $g \in G$.
5. $M^\chi(x) = M^\chi(g \cdot x)$ for all $g \in G$. -/
theorem kempf_finiteness_theorem [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) :
    (∀ x ∈ diagUnstableLocus w χ,
      BddBelow ((diagSlope iΓ χ) '' (limitCocharSet w x \ {0})) ∧
        (limitCocharSet w x \ {0}).Nonempty ∧
        diagMinSlope iΓ w χ x ∈ (diagSlope iΓ χ) '' (limitCocharSet w x \ {0})) ∧
    (Set.range fun p : diagUnstableLocus w χ ↦ diagMinSlope iΓ w χ p.1).Finite ∧
    (∀ x ∈ diagUnstableLocus w χ,
      ∃! lam : DiagCochar A, IsIndivisible lam ∧ IsAdaptedCochar iΓ w χ x lam) ∧
    (∀ (g : DiagGroupPoints A) (x : ι → ℂ) (hx : x ∈ diagUnstableLocus w χ),
      diagWorstCochar hΓ h_inner w χ
          ((diagUnstableLocus_smul_invariant w χ g).mpr hx) =
        diagWorstCochar hΓ h_inner w χ hx) ∧
    (∀ (g : DiagGroupPoints A) (x : ι → ℂ),
      diagMinSlope iΓ w χ (diagSmul w g x) = diagMinSlope iΓ w χ x) := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun x hx ↦ ?_, ?_, fun x hx ↦ kempf_point_spec hΓ h_inner w χ hx, ?_, ?_⟩
  · have hadapt := diagWorstCochar_adapted hΓ h_inner w χ hx
    let mmin := coneMinimizer (diagCharDual hΓ χ) (pointCone hΓ w x)
      (isRationalPolyhedralCone_pointCone hΓ w x).fg
      (unstable_exists_neg_on_pointCone hΓ w χ hx)
    refine ⟨⟨-‖mmin‖, by
      rintro _ ⟨l, hl, rfl⟩
      rw [← diagCharDual_div_norm_eq_diagSlope hΓ χ l]
      exact (neg_norm_coneMinimizer_le_div_norm (isRationalPolyhedralCone_pointCone hΓ w x).fg
        (unstable_exists_neg_on_pointCone hΓ w χ hx)
        ((mem_pointCone_iΓ_iff hΓ).mpr hl.1) (by simpa using hΓ.injective.ne hl.2)).1⟩,
      ⟨diagWorstCochar hΓ h_inner w χ hx, hadapt.1⟩,
      ⟨diagWorstCochar hΓ h_inner w χ hx, hadapt.1, hadapt.2⟩⟩
  · have hsub : (Set.range fun p : diagUnstableLocus w χ ↦ diagMinSlope iΓ w χ p.1) ⊆
        (diagSlope iΓ χ) '' (diagStrataFinset hΓ h_inner w χ : Set (DiagCochar A)) := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      refine ⟨diagWorstCochar hΓ h_inner w χ hx, ?_, diagSlope_diagWorstCochar hΓ h_inner w χ hx⟩
      exact Finset.mem_coe.mpr ((mem_diagStrataFinset_iff hΓ h_inner).mpr ⟨x, hx, rfl⟩)
    exact ((diagStrataFinset hΓ h_inner w χ).finite_toSet.image (diagSlope iΓ χ)).subset hsub
  · intro g x hx
    exact diagWorstCochar_eq_of_pointState_eq hΓ h_inner w χ
      ((diagUnstableLocus_smul_invariant w χ g).mpr hx) hx (pointState_diagSmul w g x)
  · intro g x
    exact diagMinSlope_eq_of_pointState_eq iΓ w χ (pointState_diagSmul w g x)

end KempfNumericalInstability

/-! ### 3. Hesselink Stratification and SIT Equivalence (§3.4) -/

section HesselinkStratification

variable {A ι V : Type*} [AddCommGroup A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The Hesselink stratum $S^\chi_\lambda = \{x \in X^{\mathrm{us}}(\chi) \mid
\lambda_{\chi, x} = \lambda\}$ for $\lambda \in \boldsymbol{\Gamma}(G)$. -/
def diagStratum [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) : Set (ι → ℂ) :=
  {x : ι → ℂ | ∃ hx : x ∈ diagUnstableLocus w χ, diagWorstCochar hΓ h_inner w χ hx = lam}

theorem diagStratum_def [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) :
    diagStratum hΓ h_inner w χ lam =
      {x : ι → ℂ | ∃ hx : x ∈ diagUnstableLocus w χ, diagWorstCochar hΓ h_inner w χ hx = lam} := by
  rfl

@[simp, grind =]
theorem mem_diagStratum_iff [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ : A} {lam : DiagCochar A} {x : ι → ℂ} :
    x ∈ diagStratum hΓ h_inner w χ lam ↔
      ∃ hx : x ∈ diagUnstableLocus w χ, diagWorstCochar hΓ h_inner w χ hx = lam := by rfl

theorem diagStratum_subset_unstable [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) :
    diagStratum hΓ h_inner w χ lam ⊆ diagUnstableLocus w χ := fun _ ⟨hx, _⟩ ↦ hx

theorem diagStratum_subset_limitSubspace [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) :
    diagStratum hΓ h_inner w χ lam ⊆ limitSubspace w lam := by
  rintro x ⟨hx, rfl⟩
  exact (diagWorstCochar_adapted hΓ h_inner w χ hx).1.1

theorem diagStratum_nonempty_iff_mem_diagStrataFinset [Finite ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ : A} {lam : DiagCochar A} :
    (diagStratum hΓ h_inner w χ lam).Nonempty ↔ lam ∈ diagStrataFinset hΓ h_inner w χ := by
  rw [mem_diagStrataFinset_iff]
  rfl

theorem diagStratum_smul_invariant [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : DiagCochar A) (g : DiagGroupPoints A) {x : ι → ℂ} :
    diagSmul w g x ∈ diagStratum hΓ h_inner w χ lam ↔ x ∈ diagStratum hΓ h_inner w χ lam := by
  simp only [mem_diagStratum_iff]
  constructor
  · rintro ⟨hgx, heq⟩
    have hx : x ∈ diagUnstableLocus w χ := (diagUnstableLocus_smul_invariant w χ g).mp hgx
    refine ⟨hx, ?_⟩
    rwa [← (kempf_finiteness_theorem hΓ h_inner w χ).2.2.2.1 g x hx]
  · rintro ⟨hx, heq⟩
    refine ⟨(diagUnstableLocus_smul_invariant w χ g).mpr hx, ?_⟩
    rw [(kempf_finiteness_theorem hΓ h_inner w χ).2.2.2.1 g x hx, heq]

/-- Strict partial order on $\Lambda^\chi \sqcup \{\mathbf{e}\}$: $\mathbf{e}$ (`none`) is strictly
below every unstable cocharacter $\lambda \in \Lambda^\chi$ (`some λ`), and `some λ' < some λ`
iff $\frac{\langle \chi, \lambda \rangle}{\|\lambda\|} < \frac{\langle \chi, \lambda'
\rangle}{\|\lambda'\|}$. -/
def diagStrataLt [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) :
    Option (diagStrataFinset hΓ h_inner w χ) →
      Option (diagStrataFinset hΓ h_inner w χ) → Prop
  | none, some _ => True
  | some lam', some lam => diagSlope iΓ χ lam.1 < diagSlope iΓ χ lam'.1
  | _, none => False

@[simp]
theorem diagStrataLt_none_some [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam : diagStrataFinset hΓ h_inner w χ) :
    diagStrataLt hΓ h_inner w χ none (some lam) ↔ True := Iff.rfl

@[simp]
theorem diagStrataLt_some_some [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (lam' lam : diagStrataFinset hΓ h_inner w χ) :
    diagStrataLt hΓ h_inner w χ (some lam') (some lam) ↔
      diagSlope iΓ χ lam.1 < diagSlope iΓ χ lam'.1 := Iff.rfl

@[simp]
theorem diagStrataLt_none [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (a : Option (diagStrataFinset hΓ h_inner w χ)) :
    diagStrataLt hΓ h_inner w χ a none ↔ False := by
  cases a <;> rfl

theorem isStrictOrder_diagStrataLt [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) :
    IsStrictOrder (Option (diagStrataFinset hΓ h_inner w χ))
      (diagStrataLt hΓ h_inner w χ) where
  irrefl a := by cases a <;> simp [diagStrataLt]
  trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [diagStrataLt] at hab hbc ⊢
    · exact hbc.trans hab

private theorem isClosed_affineZariski_limitSubspace (w : ι → A) (lam : DiagCochar A) :
    @IsClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) (limitSubspace w lam) := by
  let _ : TopologicalSpace (ι → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ ι
  let J : Set (MvPolynomial ι ℂ) :=
    {f : MvPolynomial ι ℂ | ∃ j : ι, diagPairing (w j) lam < 0 ∧ f = MvPolynomial.X j}
  have heq : limitSubspace w lam = MvPolynomial.zeroLocus ℂ (Ideal.span J) := by
    ext x
    rw [mem_limitSubspace_iff_eq_zero_of_neg, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hx p hp
      refine Submodule.span_induction (p := fun q _ ↦ MvPolynomial.aeval x q = 0)
        (fun q hq ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
      rcases hq with ⟨j, hj, rfl⟩
      simpa using hx j hj
    · intro h j hj
      have hj_mem : MvPolynomial.X j ∈ Ideal.span J := Ideal.subset_span ⟨j, hj, rfl⟩
      simpa using h (MvPolynomial.X j) hj_mem
  rw [heq]
  exact AlgebraicGeometry.isClosed_affineZariski_zeroLocus (Ideal.span J)

/-- Boundary incidence property in Hesselink's theorem: if $z \in S^\chi_\lambda \cap
\overline{S^\chi_{\lambda'}}$ (in the Zariski topology) with $\lambda \neq \lambda'$, then
$\frac{\langle \chi, \lambda \rangle}{\|\lambda\|} < \frac{\langle \chi, \lambda'
\rangle}{\|\lambda'\|}$. -/
theorem diagStratum_closure_inter_imp_slope_lt [Finite ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ : A} {lam lam' : DiagCochar A} (hne : lam ≠ lam') {z : ι → ℂ}
    (hz : z ∈ diagStratum hΓ h_inner w χ lam)
    (hz_cl : z ∈ @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (diagStratum hΓ h_inner w χ lam')) :
    diagSlope iΓ χ lam < diagSlope iΓ χ lam' := by
  let _ : TopologicalSpace (ι → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ ι
  let _ := Fintype.ofFinite ι
  have hsub_cl : @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (diagStratum hΓ h_inner w χ lam') ⊆ limitSubspace w lam' :=
    @closure_minimal _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
      (diagStratum_subset_limitSubspace hΓ h_inner w χ lam')
      (isClosed_affineZariski_limitSubspace w lam')
  have hz_lim : lam' ∈ limitCocharSet w z := hsub_cl hz_cl
  obtain ⟨hz_us, hlam_eq⟩ := hz
  have hlam'_mem_str : lam' ∈ diagStrataFinset hΓ h_inner w χ := by
    rw [← diagStratum_nonempty_iff_mem_diagStrataFinset]
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl_emp : @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
        (diagStratum hΓ h_inner w χ lam') = ∅ := by
      rw [hemp]
      exact @closure_empty _ (AlgebraicGeometry.affineZariskiTopology ℂ ι)
    rw [hcl_emp] at hz_cl
    exact hz_cl
  obtain ⟨y', hy', hy'_eq⟩ := (mem_diagStrataFinset_iff hΓ h_inner).mp hlam'_mem_str
  have hlam'_indiv : IsIndivisible lam' := hy'_eq ▸ diagWorstCochar_indivisible hΓ h_inner w χ hy'
  have hlam'_ne : lam' ≠ 0 := hlam'_indiv.1
  have hle : diagSlope iΓ χ lam ≤ diagSlope iΓ χ lam' := by
    rw [← hlam_eq, diagSlope_diagWorstCochar hΓ h_inner w χ hz_us, diagMinSlope_def]
    let hσ_fg := (isRationalPolyhedralCone_pointCone hΓ w z).fg
    let hf := unstable_exists_neg_on_pointCone hΓ w χ hz_us
    let mmin := coneMinimizer (diagCharDual hΓ χ) (pointCone hΓ w z) hσ_fg hf
    refine csInf_le ⟨-‖mmin‖, by
      rintro _ ⟨l, hl, rfl⟩
      rw [← diagCharDual_div_norm_eq_diagSlope hΓ χ l]
      exact (neg_norm_coneMinimizer_le_div_norm hσ_fg hf
        ((mem_pointCone_iΓ_iff hΓ).mpr hl.1) (by simpa using hΓ.injective.ne hl.2)).1⟩
      ⟨lam', ⟨hz_lim, hlam'_ne⟩, rfl⟩
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hadapt' : IsAdaptedCochar iΓ w χ z lam' :=
    ⟨⟨hz_lim, hlam'_ne⟩, heq.symm.trans (hlam_eq ▸ diagSlope_diagWorstCochar hΓ h_inner w χ hz_us)⟩
  exact hlam_eq.symm.trans (eq_diagWorstCochar_of_isAdaptedCochar hΓ h_inner w χ hz_us
    hlam'_indiv hadapt').symm

/-- **Hesselink's Stratification Theorem (Theorem 3.8)** on affine space $\mathbb{C}^\iota$ for a
diagonalizable group action:
- $X = X^{\mathrm{ss}}(\chi) \sqcup \bigsqcup_{\lambda \in \Lambda^\chi} S^\chi_\lambda$,
- each stratum is $G$-invariant and Zariski locally closed, and
- $S^\chi_\lambda \cap \partial S^\chi_{\lambda'} \neq \emptyset \implies \lambda > \lambda'$. -/
theorem hesselink_affine_diag [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) :
    (diagSemistableLocus w χ ∪ ⋃ lam ∈ diagStrataFinset hΓ h_inner w χ,
        diagStratum hΓ h_inner w χ lam = Set.univ) ∧
    (∀ lam ∈ diagStrataFinset hΓ h_inner w χ,
        Disjoint (diagSemistableLocus w χ) (diagStratum hΓ h_inner w χ lam)) ∧
    (Pairwise (Disjoint on diagStratum hΓ h_inner w χ)) ∧
    (∀ lam ∈ diagStrataFinset hΓ h_inner w χ, ∀ g : DiagGroupPoints A, ∀ x : ι → ℂ,
        diagSmul w g x ∈ diagStratum hΓ h_inner w χ lam ↔ x ∈ diagStratum hΓ h_inner w χ lam) ∧
    (∀ lam ∈ diagStrataFinset hΓ h_inner w χ,
        @IsLocallyClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
          (diagStratum hΓ h_inner w χ lam)) ∧
    (∀ (lam lam' : DiagCochar A),
        (((@closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
          (diagStratum hΓ h_inner w χ lam') \ diagStratum hΓ h_inner w χ lam') ∩
          diagStratum hΓ h_inner w χ lam).Nonempty →
        diagSlope iΓ χ lam < diagSlope iΓ χ lam')) := by
  let _ : TopologicalSpace (ι → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ ι
  have hdisj_pair : Pairwise (Disjoint on diagStratum hΓ h_inner w χ) := fun l₁ l₂ hne ↦ by
    change Disjoint (diagStratum hΓ h_inner w χ l₁) (diagStratum hΓ h_inner w χ l₂)
    rw [Set.disjoint_left]
    rintro x ⟨hx₁, rfl⟩ ⟨hx₂, heq₂⟩
    exact hne heq₂
  have hbound : ∀ (lam lam' : DiagCochar A),
      (((@closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
        (diagStratum hΓ h_inner w χ lam') \ diagStratum hΓ h_inner w χ lam') ∩
        diagStratum hΓ h_inner w χ lam).Nonempty →
      diagSlope iΓ χ lam < diagSlope iΓ χ lam') := by
    rintro lam lam' ⟨x, ⟨hx_cl, hx_nmem⟩, hx_lam⟩
    have hne : lam ≠ lam' := fun h ↦ hx_nmem (h ▸ hx_lam)
    exact diagStratum_closure_inter_imp_slope_lt hΓ h_inner hne hx_lam hx_cl
  refine ⟨?_, fun lam _ ↦ ?_, hdisj_pair,
      fun lam _ g x ↦ diagStratum_smul_invariant hΓ h_inner w χ lam g, fun lam _ ↦ ?_, hbound⟩
  · ext x
    simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_iUnion]
    by_cases hss : x ∈ diagSemistableLocus w χ
    · exact Or.inl hss
    · right
      have hx_us : x ∈ diagUnstableLocus w χ := hss
      refine ⟨diagWorstCochar hΓ h_inner w χ hx_us, ?_, hx_us, rfl⟩
      exact (mem_diagStrataFinset_iff hΓ h_inner).mpr ⟨x, hx_us, rfl⟩
  · rw [Set.disjoint_left]
    rintro x hx_ss ⟨hx_us, -⟩
    exact hx_us hx_ss
  · let cl := @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
      (diagStratum hΓ h_inner w χ lam)
    let F := (diagStrataFinset hΓ h_inner w χ).filter
      (fun l ↦ diagSlope iΓ χ l < diagSlope iΓ χ lam)
    let U := (⋃ lam'' ∈ F,
      @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
        (diagStratum hΓ h_inner w χ lam''))ᶜ
    have hcl_eq : diagStratum hΓ h_inner w χ lam = U ∩ cl := by
      ext z
      simp only [U, F, cl, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter,
        not_exists]
      constructor
      · intro hz
        refine ⟨fun lam'' hlam'' hz_cl'' ↦ ?_,
          @subset_closure _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ z hz⟩
        have hlt' : diagSlope iΓ χ lam < diagSlope iΓ χ lam'' :=
          diagStratum_closure_inter_imp_slope_lt hΓ h_inner (by
            rintro rfl; exact lt_irrefl _ hlam''.2) hz hz_cl''
        exact (hlam''.2.trans hlt').false
      · rintro ⟨hnot, hz_cl⟩
        have hz_us : z ∈ diagUnstableLocus w χ :=
          (@closure_minimal _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
            (diagStratum_subset_unstable hΓ h_inner w χ lam)
            (isClosed_affineZariski_diagUnstableLocus w χ)) hz_cl
        let lam'' := diagWorstCochar hΓ h_inner w χ hz_us
        have hlam''_mem : lam'' ∈ diagStrataFinset hΓ h_inner w χ :=
          (mem_diagStrataFinset_iff hΓ h_inner).mpr ⟨z, hz_us, rfl⟩
        have hz_str'' : z ∈ diagStratum hΓ h_inner w χ lam'' := ⟨hz_us, rfl⟩
        by_cases heq : lam'' = lam
        · exact heq ▸ hz_str''
        · have hlt : diagSlope iΓ χ lam'' < diagSlope iΓ χ lam :=
            diagStratum_closure_inter_imp_slope_lt hΓ h_inner heq hz_str'' hz_cl
          exfalso
          exact hnot lam'' ⟨hlam''_mem, hlt⟩
            (@subset_closure _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ z hz_str'')
    rw [hcl_eq]
    have hF_closed : @IsClosed (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) Uᶜ := by
      rw [show Uᶜ = ⋃ lam'' ∈ (F : Set (DiagCochar A)),
        @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
          (diagStratum hΓ h_inner w χ lam'') from compl_compl _]
      exact @Set.Finite.isClosed_biUnion _ _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
        F.finite_toSet fun _ _ ↦ @isClosed_closure _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
    have hU_open : @IsOpen (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) U :=
      @isClosed_compl_iff _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) U |>.mp hF_closed
    exact ⟨U, cl, hU_open, @isClosed_closure _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _, rfl⟩

/-- The Hesselink stratification bundled as a `ZariskiStratification` indexed by
`Option (diagStrataFinset ...)`. -/
noncomputable def diagHesselinkStratification [Finite ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) :
    ZariskiStratification ι (Option (diagStrataFinset hΓ h_inner w χ)) :=
  @Stratification.mk (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
    (Option (diagStrataFinset hΓ h_inner w χ))
    inferInstance
    (fun o ↦ o.elim (diagSemistableLocus w χ) fun l ↦ diagStratum hΓ h_inner w χ l.1)
    (partialOrderOfStrictOrder (diagStrataLt hΓ h_inner w χ)
      (isStrictOrder_diagStrataLt hΓ h_inner w χ))
    (fun a ↦ by
      rcases a with _ | l
      · exact @IsOpen.isLocallyClosed _ _ (AlgebraicGeometry.affineZariskiTopology ℂ ι)
          (isOpen_affineZariski_diagSemistableLocus w χ)
      · exact (hesselink_affine_diag hΓ h_inner w χ).2.2.2.2.1 l.1 l.2)
    (fun a b hab ↦ by
      have hH := hesselink_affine_diag hΓ h_inner w χ
      rcases a with _ | l₁ <;> rcases b with _ | l₂
      · exact absurd rfl hab
      · exact hH.2.1 l₂.1 l₂.2
      · exact (hH.2.1 l₁.1 l₁.2).symm
      · exact hH.2.2.1 fun heq ↦ hab (congrArg some (Subtype.ext heq)))
    (by
      have hcov := (hesselink_affine_diag hΓ h_inner w χ).1
      rw [← hcov]
      ext x
      simp only [Set.mem_iUnion, Option.exists, Option.elim_none, Option.elim_some,
        Set.mem_union, Subtype.exists])
    (fun a a' hne ↦ by
      have hH := hesselink_affine_diag hΓ h_inner w χ
      rcases a with _ | l <;> rcases a' with _ | l'
      · obtain ⟨x, ⟨-, hx_not⟩, hx_ss⟩ := hne
        exact False.elim (hx_not hx_ss)
      · obtain ⟨x, ⟨hx_cl', -⟩, hx_ss⟩ := hne
        have hsub_cl : @closure (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
            (diagStratum hΓ h_inner w χ l'.1) ⊆ diagUnstableLocus w χ :=
          @closure_minimal _ (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
            (diagStratum_subset_unstable hΓ h_inner w χ l'.1)
            (isClosed_affineZariski_diagUnstableLocus w χ)
        exact False.elim (hsub_cl hx_cl' hx_ss)
      · trivial
      · exact hH.2.2.2.2.2 l.1 l'.1 hne)

@[simp]
theorem diagHesselinkStratification_stratum_none [Finite ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) :
    @Stratification.stratum (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
      (diagHesselinkStratification hΓ h_inner w χ) none = diagSemistableLocus w χ := by rfl

@[simp]
theorem diagHesselinkStratification_stratum_some [Finite ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (l : diagStrataFinset hΓ h_inner w χ) :
    @Stratification.stratum (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
      (diagHesselinkStratification hΓ h_inner w χ) (some l) =
      diagStratum hΓ h_inner w χ l.1 := by rfl

@[simp]
theorem diagHesselinkStratification_lt_apply [Finite ι] [Module.Finite ℤ A]
    {iΓ : DiagCochar A →+ V} (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) (a b : Option (diagStrataFinset hΓ h_inner w χ)) :
    @Stratification.lt (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
      (diagHesselinkStratification hΓ h_inner w χ) a b ↔ diagStrataLt hΓ h_inner w χ a b := by
  rfl

/-- Definition 3.12 (`IIT_equi_class`): two characters $\chi_1, \chi_2 \in A$ are
SIT-equivalent with respect to the action $w$ of $G$ on $\mathbb{C}^\iota$ if they induce
equivalent Zariski Hesselink stratifications. -/
def AreSITEquivalent [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ₁ χ₂ : A) : Prop :=
  @Stratification.Equivalent (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
    (diagHesselinkStratification hΓ h_inner w χ₁)
    (diagHesselinkStratification hΓ h_inner w χ₂)

theorem areSITEquivalent_def [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ₁ χ₂ : A) :
    AreSITEquivalent hΓ h_inner w χ₁ χ₂ =
      @Stratification.Equivalent (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _
        (diagHesselinkStratification hΓ h_inner w χ₁)
        (diagHesselinkStratification hΓ h_inner w χ₂) := by rfl

theorem areSITEquivalent_refl [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    (w : ι → A) (χ : A) :
    AreSITEquivalent hΓ h_inner w χ χ :=
  @Stratification.Equivalent.refl (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) _
    (diagHesselinkStratification hΓ h_inner w χ)

theorem areSITEquivalent_symm [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ₁ χ₂ : A} (h : AreSITEquivalent hΓ h_inner w χ₁ χ₂) :
    AreSITEquivalent hΓ h_inner w χ₂ χ₁ :=
  @Stratification.Equivalent.symm (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι) _ _ _ _ h

theorem areSITEquivalent_trans [Finite ι] [Module.Finite ℤ A] {iΓ : DiagCochar A →+ V}
    (hΓ : TauCeti.Toric.IsIntegralLattice iΓ)
    (h_inner : ∀ lam₁ lam₂ : DiagCochar A, ∃ k : ℤ, ⟪iΓ lam₁, iΓ lam₂⟫ = k)
    {w : ι → A} {χ₁ χ₂ χ₃ : A} (h₁ : AreSITEquivalent hΓ h_inner w χ₁ χ₂)
    (h₂ : AreSITEquivalent hΓ h_inner w χ₂ χ₃) :
    AreSITEquivalent hΓ h_inner w χ₁ χ₃ :=
  @Stratification.Equivalent.trans (ι → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ ι)
    _ _ _ _ _ _ h₁ h₂

end HesselinkStratification

end Papers.arxiv_2102_02686
