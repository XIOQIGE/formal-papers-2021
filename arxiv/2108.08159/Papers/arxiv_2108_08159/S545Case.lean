module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2108_08159.AffineModels
public import Papers.arxiv_2108_08159.KirillovRankStructure

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Classification of 1-Step Solvable SMD-Algebras and Case 3 ($\mathfrak{s}_{5,45}$)

This module formalizes the classification of $1$-step solvable non-abelian real
$\mathrm{SMD}$-algebras (used in both Case 3 of Theorem 3.6 and Remark 3.7(2)) and Case 3 in the
proof of Theorem 3.6 (`\label{main-theorem}`) of Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
*Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory*
(`arXiv:2108.08159`, staged source `HieuVuHoa_Ver10.tex`), proved under standard Lean axioms:

1. **1-step solvable non-abelian real $\mathrm{SMD}$-algebras
   (`nonempty_lieEquiv_affReal_or_affComplex_of_isStepSolvable_one_isSMDAlgebra`)**:
   Every $1$-step solvable non-abelian real $\mathrm{SMD}$-algebra $H$ has dimension $2$ or $4$ and
   is isomorphic either to $\mathfrak{aff}(\mathbb{R})$ (`TauCeti.LieAlgebra.AffineLine ℝ`) or to
   $\mathfrak{aff}(\mathbb{C})$ (`RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)`).
2. **Case 3 of Theorem 3.6 (`nonempty_lieEquiv_s545_of_not_isLieAbelian_derivedSeries_one`)**:
   Every indecomposable real $\mathrm{MD}_{n-1}(n)$-algebra $L$ with $n \ge 4$ whose first derived
   ideal $L^1$ is non-abelian has $n = 5$ and is isomorphic to $\mathfrak{s}_{5,45}$ (`S545 ℝ`).
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open Polynomial
open LieAlgebra Module.Dual TauCeti

/-! ### 1. Classification of 1-Step Solvable Non-Abelian Real SMD-Algebras -/

section OneStepSMDClassification

@[instance_reducible]
private def complexModuleOfInvSqrtNegOne {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : Module.End ℝ V) (hJ : J * J = -1) : Module ℂ V where
  smul z v := z.re • v + z.im • J v
  one_smul v := by
    change (1 : ℂ).re • v + (1 : ℂ).im • J v = v
    simp
  mul_smul z w v := by
    have hJJ : ∀ u : V, J (J u) = -u := fun u ↦ by
      have h1 := LinearMap.congr_fun hJ u
      simpa [mul_apply_eq_comp] using h1
    change (z * w).re • v + (z * w).im • J v =
      z.re • (w.re • v + w.im • J v) + z.im • J (w.re • v + w.im • J v)
    simp only [Complex.mul_re, Complex.mul_im, add_smul, sub_smul, smul_add, map_add, map_smul,
      smul_smul, hJJ, smul_neg]
    abel
  smul_zero z := by
    change z.re • (0 : V) + z.im • J 0 = 0
    simp
  smul_add z u v := by
    change z.re • (u + v) + z.im • J (u + v) =
      (z.re • u + z.im • J u) + (z.re • v + z.im • J v)
    simp only [smul_add, map_add]
    abel
  add_smul z w v := by
    change (z + w).re • v + (z + w).im • J v =
      (z.re • v + z.im • J v) + (w.re • v + w.im • J v)
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  zero_smul v := by
    change (0 : ℂ).re • v + (0 : ℂ).im • J v = 0
    simp

private lemma j_sq_neg_one_linear_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : ℝ) (u v : V) (h1 : a • u + b • v = 0) (h2 : a • v - b • u = 0) :
    (a ^ 2 + b ^ 2) • u = 0 := by
  have h1' := congrArg (a • ·) h1
  have h2' := congrArg (b • ·) h2
  simp only [smul_add, smul_sub, smul_smul, smul_zero] at h1' h2'
  calc (a ^ 2 + b ^ 2) • u
        = (a * a) • u + (a * b) • v - ((b * a) • v - (b * b) • u) := by module
    _ = 0 := by rw [h1', h2', sub_zero]

private lemma exists_sq_eq_neg_one_of_commute_bijective_subspace
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W' : Submodule ℝ (Module.End ℝ V))
    (h1 : (1 : Module.End ℝ V) ∈ W')
    (hmul : ∀ f ∈ W', ∀ g ∈ W', f * g ∈ W')
    (hbij : ∀ f ∈ W', f ≠ 0 → Function.Bijective f)
    (hW' : 2 ≤ Module.finrank ℝ W') :
    ∃ J ∈ W', J * J = -(1 : Module.End ℝ V) := by
  have hspan1_lt : Submodule.span ℝ ({(1 : Module.End ℝ V)} : Set (Module.End ℝ V)) < W' := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem 1 W').mpr h1) fun heq ↦ ?_
    have hle : Module.finrank ℝ W' ≤ 1 := by
      classical
      rw [← heq]
      exact (finrank_span_le_card ({(1 : Module.End ℝ V)} : Set (Module.End ℝ V))).trans (by simp)
    omega
  obtain ⟨g, hgW', hg_not_span⟩ := IsConcreteLE.exists_of_lt hspan1_lt
  have hmem_aeval : ∀ Q : ℝ[X], Polynomial.aeval g Q ∈ W' := by
    intro Q
    refine Polynomial.induction_on' Q (fun P₁ P₂ hP₁ hP₂ ↦ ?_) (fun n c ↦ ?_)
    · rw [map_add]
      exact W'.add_mem hP₁ hP₂
    · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      have hpow : g ^ n ∈ W' := by
        induction n with
        | zero => simpa using h1
        | succ k ih =>
          rw [pow_succ]
          exact hmul _ ih _ hgW'
      exact W'.smul_mem c hpow
  have hntW' : Nontrivial W' := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W')
  have : Nontrivial (Module.End ℝ V) := ⟨⟨w₀.1, 0, fun h0 ↦ hw₀ (Subtype.ext h0)⟩⟩
  let P := minpoly ℝ g
  have hint : IsIntegral ℝ g := Algebra.IsIntegral.isIntegral g
  have hP_monic : P.Monic := minpoly.monic hint
  have hP_deg_pos : 0 < P.natDegree := minpoly.natDegree_pos hint
  have hP_not_unit : ¬ IsUnit P := fun hu ↦ by
    have h0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hP_irr : Irreducible P := by
    refine ⟨hP_not_unit, fun Q₁ Q₂ hQ ↦ ?_⟩
    have hprod0 : Polynomial.aeval g Q₁ * Polynomial.aeval g Q₂ = 0 := by
      rw [← map_mul, ← hQ]
      exact minpoly.aeval ℝ g
    by_cases hQ₁0 : Polynomial.aeval g Q₁ = 0
    · right
      obtain ⟨R, hR⟩ := minpoly.dvd ℝ g hQ₁0
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦
        Polynomial.Monic.ne_zero hP_monic (by rw [hQ, h0, zero_mul])
      have hR_ne : R ≠ 0 := fun h0 ↦ hQ₁_ne (by rw [hR, h0, mul_zero])
      have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦
        Polynomial.Monic.ne_zero hP_monic (by rw [hQ, h0, mul_zero])
      have hdeg : P.natDegree = (P.natDegree + R.natDegree) + Q₂.natDegree := by
        calc P.natDegree = (Q₁ * Q₂).natDegree := congrArg Polynomial.natDegree hQ
          _ = Q₁.natDegree + Q₂.natDegree := Polynomial.natDegree_mul hQ₁_ne hQ₂_ne
          _ = (P * R).natDegree + Q₂.natDegree := by rw [hR]
          _ = (P.natDegree + R.natDegree) + Q₂.natDegree := by
              rw [Polynomial.natDegree_mul (Polynomial.Monic.ne_zero hP_monic) hR_ne]
      have hQ₂_deg0 : Q₂.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQ₂_deg0]
      have hC_ne : Q₂.coeff 0 ≠ 0 := fun hc0 ↦
        hQ₂_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hQ₂_deg0, hc0, map_zero])
      exact ⟨⟨Polynomial.C (Q₂.coeff 0), Polynomial.C (Q₂.coeff 0)⁻¹,
        by rw [← map_mul, mul_inv_cancel₀ hC_ne, map_one],
        by rw [← map_mul, inv_mul_cancel₀ hC_ne, map_one]⟩, rfl⟩
    · left
      have hQ₂0 : Polynomial.aeval g Q₂ = 0 := by
        have hinj := (hbij (Polynomial.aeval g Q₁) (hmem_aeval Q₁) hQ₁0).1
        ext v
        have hv := LinearMap.congr_fun hprod0 v
        rw [mul_apply_eq_comp, LinearMap.zero_apply, ← map_zero (Polynomial.aeval g Q₁)] at hv
        exact hinj hv
      obtain ⟨R, hR⟩ := minpoly.dvd ℝ g hQ₂0
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦
        Polynomial.Monic.ne_zero hP_monic (by rw [hQ, h0, zero_mul])
      have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦
        Polynomial.Monic.ne_zero hP_monic (by rw [hQ, h0, mul_zero])
      have hR_ne : R ≠ 0 := fun h0 ↦ hQ₂_ne (by rw [hR, h0, mul_zero])
      have hdeg : P.natDegree = Q₁.natDegree + (P.natDegree + R.natDegree) := by
        calc P.natDegree = (Q₁ * Q₂).natDegree := congrArg Polynomial.natDegree hQ
          _ = Q₁.natDegree + Q₂.natDegree := Polynomial.natDegree_mul hQ₁_ne hQ₂_ne
          _ = Q₁.natDegree + (P * R).natDegree := by rw [hR]
          _ = Q₁.natDegree + (P.natDegree + R.natDegree) := by
              rw [Polynomial.natDegree_mul (Polynomial.Monic.ne_zero hP_monic) hR_ne]
      have hQ₁_deg0 : Q₁.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQ₁_deg0]
      have hC_ne : Q₁.coeff 0 ≠ 0 := fun hc0 ↦
        hQ₁_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hQ₁_deg0, hc0, map_zero])
      exact ⟨⟨Polynomial.C (Q₁.coeff 0), Polynomial.C (Q₁.coeff 0)⁻¹,
        by rw [← map_mul, mul_inv_cancel₀ hC_ne, map_one],
        by rw [← map_mul, inv_mul_cancel₀ hC_ne, map_one]⟩, rfl⟩
  have hP_deg_le : P.natDegree ≤ 2 := hP_irr.natDegree_le_two
  have hP_deg_ne1 : P.natDegree ≠ 1 := by
    intro hdeg1
    have hP1 : P = X + C (P.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · have hc1 : P.coeff 1 = 1 := hdeg1 ▸ Polynomial.Monic.leadingCoeff hP_monic
        simp [hc1]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2),
          Polynomial.coeff_X]
    have haev : Polynomial.aeval g P = 0 := minpoly.aeval ℝ g
    rw [hP1, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at haev
    have hg_eq : g = (-P.coeff 0) • (1 : Module.End ℝ V) := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left haev
    exact hg_not_span (Submodule.mem_span_singleton.mpr ⟨-P.coeff 0, hg_eq.symm⟩)
  have hP_deg2 : P.natDegree = 2 := by omega
  let p := P.coeff 1
  let q := P.coeff 0
  have hP_eq : P = X ^ 2 + C p * X + C q := by
    ext k
    rcases k with _ | _ | _ | k
    · simp [q]
    · simp [p]
    · have hc2 : P.coeff 2 = 1 := hP_deg2 ▸ Polynomial.Monic.leadingCoeff hP_monic
      simp [hc2]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 3)]
  have hdisc_pos : 0 < q - p ^ 2 / 4 := by
    by_contra hle
    push Not at hle
    let t := -p / 2 + Real.sqrt (p ^ 2 / 4 - q)
    have hroot : P.IsRoot t := by
      rw [Polynomial.IsRoot.def, hP_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      have hsq : Real.sqrt (p ^ 2 / 4 - q) ^ 2 = p ^ 2 / 4 - q :=
        Real.sq_sqrt (by linarith)
      dsimp [t]
      linear_combination hsq
    exact hP_irr.not_isRoot_of_natDegree_ne_one hP_deg_ne1 hroot
  let Δ := Real.sqrt (q - p ^ 2 / 4)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
  have hΔ_sq : Δ ^ 2 = q - p ^ 2 / 4 := Real.sq_sqrt hdisc_pos.le
  let J : Module.End ℝ V := Δ⁻¹ • (g + (p / 2) • (1 : Module.End ℝ V))
  have hJW' : J ∈ W' :=
    W'.smul_mem Δ⁻¹ (W'.add_mem hgW' (W'.smul_mem (p / 2) h1))
  have haev2 : g * g + p • g + q • (1 : Module.End ℝ V) = 0 := by
    have haev : Polynomial.aeval g P = 0 := minpoly.aeval ℝ g
    rw [hP_eq, map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      sq] at haev
    simpa [Algebra.smul_mul_assoc] using haev
  refine ⟨J, hJW', ?_⟩
  ext v
  have hv0 : g (g v) + p • g v + q • v = 0 := by
    have h := LinearMap.congr_fun haev2 v
    exact h
  change Δ⁻¹ • (g (Δ⁻¹ • (g v + (p / 2) • v)) + (p / 2) • (Δ⁻¹ • (g v + (p / 2) • v))) = -v
  simp only [map_add, map_smul, smul_add, smul_smul]
  have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
  have hcomb : (Δ⁻¹ * Δ⁻¹) • (g (g v) + p • g v + q • v) = 0 := by rw [hv0, smul_zero]
  have hsc : (Δ⁻¹ * Δ⁻¹) * (q - p ^ 2 / 4) = 1 := by
    rw [← hΔ_sq]
    field_simp [hΔ_ne]
  calc (Δ⁻¹ * Δ⁻¹) • g (g v) + (Δ⁻¹ * (Δ⁻¹ * (p / 2))) • g v +
        ((Δ⁻¹ * (p / 2 * Δ⁻¹)) • g v + (Δ⁻¹ * (p / 2 * (Δ⁻¹ * (p / 2)))) • v)
      = (Δ⁻¹ * Δ⁻¹) • (g (g v) + p • g v + (p ^ 2 / 4) • v) := by
          module
    _ = (Δ⁻¹ * Δ⁻¹) • (g (g v) + p • g v + q • v) -
          ((Δ⁻¹ * Δ⁻¹) * (q - p ^ 2 / 4)) • v := by
          module
    _ = -v := by rw [hcomb, hsc, one_smul, zero_sub]

/-- **Classification of 1-step solvable non-abelian real $\mathrm{SMD}$-algebras**
(cf. \cite[Theorem 1]{Son-Viet}): every $1$-step solvable non-abelian real $\mathrm{SMD}$-algebra
$H$ has dimension $2$ or $4$ and is isomorphic either to $\mathfrak{aff}(\mathbb{R})$ or to
$\mathfrak{aff}(\mathbb{C})$. -/
theorem nonempty_lieEquiv_affReal_or_affComplex_of_isStepSolvable_one_isSMDAlgebra
    {H : Type*} [LieRing H] [LieAlgebra ℝ H]
    (hSMD : IsSMDAlgebra ℝ H) (hstep : IsStepSolvable ℝ H 1) :
    (Module.finrank ℝ H = 2 ∧ Nonempty (H ≃ₗ⁅ℝ⁆ TauCeti.LieAlgebra.AffineLine ℝ)) ∨
      (Module.finrank ℝ H = 4 ∧
        Nonempty (H ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ))) := by
  have : FiniteDimensional ℝ H := ((isSMDAlgebra_iff ℝ H).mp hSMD).1
  have hI1_ne : derivedSeries ℝ H 1 ≠ ⊥ := ((isStepSolvable_iff ℝ H).mp hstep).2.1
  have : IsLieAbelian (derivedSeries ℝ H 1) := ((isStepSolvable_iff ℝ H).mp hstep).2.2
  have hnab : ¬ IsLieAbelian H := by
    intro hab
    have : IsLieAbelian H := hab
    apply hI1_ne
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero, eq_bot_iff]
    intro x hx
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction (p := fun u _ ↦ u ∈ (⊥ : LieIdeal ℝ H)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, -, b, -, rfl⟩
      exact (Submodule.mem_bot ℝ).mpr (hab.trivial a b)
    · exact (⊥ : LieIdeal ℝ H).zero_mem
    · intro u v _ _ hu hv
      exact (⊥ : LieIdeal ℝ H).add_mem hu hv
    · intro r u _ hu
      exact (⊥ : LieIdeal ℝ H).smul_mem r hu
  have hMDd : IsMDkAlgebra ℝ H (Module.finrank ℝ H) :=
    (isSMDAlgebra_iff_isLieAbelian_or_isMDkAlgebra_finrank.mp hSMD).resolve_left hnab
  have hMDn : IsMDkNAlgebra ℝ H (Module.finrank ℝ H) (Module.finrank ℝ H) :=
    (isMDkNAlgebra_iff ℝ H).mpr ⟨hMDd, rfl⟩
  have hind : IsIndecomposable ℝ H := hMDd.isIndecomposable_of_finrank
  let I₁ := derivedSeries ℝ H 1
  have hI1_pos : 0 < Module.finrank ℝ I₁ :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      fun hbot ↦ hI1_ne (LieSubmodule.toSubmodule_injective hbot))
  have hI1_le : Module.finrank ℝ I₁ ≤ Module.finrank ℝ H := Submodule.finrank_le I₁.toSubmodule
  have hdim : Module.finrank ℝ H - Module.finrank ℝ H < Module.finrank ℝ I₁ := by omega
  obtain ⟨⟨hle_l, _⟩, hind_iff, hbij_iff⟩ :=
    hMDn.finrank_range_adDerivedOne_bounds_and_iffs hstep hdim
  obtain ⟨A, habA, hCompl, -⟩ :=
    exists_isCompl_abelian_lieSubalgebra_of_isStepSolvable_one hstep hMDn hdim
  let W := LinearMap.range (adDerivedOneHom ℝ H)
  have hr_eq1 : Module.finrank ℝ W = Module.finrank ℝ H - Module.finrank ℝ I₁ :=
    hind_iff.mpr hind
  have hd_le_2I1 : Module.finrank ℝ H ≤ 2 * Module.finrank ℝ I₁ := by
    obtain ⟨F, hFk⟩ := ((isMDkAlgebra_iff ℝ H).mp hMDd).2.2.2.1
    have hd_pos : 0 < Module.finrank ℝ H := by omega
    have hF_ne : restrictDerivedOne F ≠ 0 := (coadjointOrbitDim_pos_iff F).mp (hFk ▸ hd_pos)
    let φ := restrictDerivedOne F
    let L_φ : ↥W →ₗ[ℝ] Module.Dual ℝ I₁ := (LinearMap.llcomp ℝ I₁ I₁ ℝ φ).comp W.subtype
    have hmap_eq : (LinearMap.range (adDerivedOneHom ℝ H)).map (LinearMap.llcomp ℝ I₁ I₁ ℝ φ) =
        LinearMap.range L_φ := by
      change W.map (LinearMap.llcomp ℝ I₁ I₁ ℝ φ) = LinearMap.range L_φ
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have horb := coadjointOrbitDim_eq_two_mul_finrank_map_of_isStepSolvable_one hstep hMDn hdim F
    rw [hFk, hmap_eq] at horb
    have hle_dual : Module.finrank ℝ (LinearMap.range L_φ) ≤ Module.finrank ℝ (Module.Dual ℝ I₁) :=
      Submodule.finrank_le (LinearMap.range L_φ)
    have hdual_dim :
        Module.finrank ℝ (Module.Dual ℝ I₁) = Module.finrank ℝ I₁ := by
      rw [Module.finrank_eq_card_basis (Module.finBasis ℝ I₁).dualBasis, Fintype.card_fin]
    change Module.finrank ℝ H ≤ 2 * Module.finrank ℝ I₁
    linarith
  have hr_eq2 : 2 * Module.finrank ℝ W = Module.finrank ℝ H := by
    have h1 : Module.finrank ℝ W = Module.finrank ℝ H - Module.finrank ℝ I₁ := hr_eq1
    have h2 : Module.finrank ℝ H ≤ 2 * Module.finrank ℝ W := hle_l
    omega
  let r := Module.finrank ℝ W
  have hd_eq : Module.finrank ℝ H = 2 * r := hr_eq2.symm
  have hI1_dim : Module.finrank ℝ I₁ = r := by
    have h1 : Module.finrank ℝ W = Module.finrank ℝ H - Module.finrank ℝ I₁ := hr_eq1
    have h2 : 2 * Module.finrank ℝ W = Module.finrank ℝ H := hr_eq2
    have h3 : r = Module.finrank ℝ W := rfl
    omega
  have hA_dim : Module.finrank ℝ ↥A = r := by
    have hsum := (Submodule.prodEquivOfIsCompl I₁.toSubmodule A.toSubmodule hCompl).finrank_eq
    rw [Module.finrank_prod] at hsum
    change Module.finrank ℝ I₁ + Module.finrank ℝ ↥A = Module.finrank ℝ H at hsum
    omega
  have hr_pos : 1 ≤ r := by omega
  have hall_bij : ∀ f ∈ W, f ≠ 0 → Function.Bijective f :=
    (two_mul_finrank_range_adDerivedOne_eq_iff_bijective hstep hMDn hdim).mp hr_eq2
  have hW_comm : ∀ f ∈ W, ∀ g ∈ W, f ∘ₗ g = g ∘ₗ f :=
    fun f hf g hg ↦ commute_of_mem_range_adDerivedOneHom hstep hf hg
  have : Nontrivial ↥W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨f₁, hf₁_ne⟩ := exists_ne (0 : ↥W)
  have hf₁_val_ne : (f₁ : Module.End ℝ I₁) ≠ 0 := fun h0 ↦ hf₁_ne (Subtype.ext h0)
  let e₁ : ↥I₁ ≃ₗ[ℝ] ↥I₁ := LinearEquiv.ofBijective (f₁ : Module.End ℝ I₁)
    (hall_bij f₁.1 f₁.2 hf₁_val_ne)
  let shift : Module.End ℝ I₁ →ₗ[ℝ] Module.End ℝ I₁ :=
    LinearMap.llcomp ℝ I₁ I₁ I₁ e₁.symm.toLinearMap
  have hshift_inj : Function.Injective shift := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine LinearMap.ext fun v ↦ ?_
    have hv := LinearMap.congr_fun hf v
    simpa [shift] using hv
  let W' : Submodule ℝ (Module.End ℝ I₁) := W.map shift
  have hW'_eq : W' = LinearMap.range (shift.comp W.subtype) := by
    change W.map shift = LinearMap.range (shift.comp W.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hW'_dim : Module.finrank ℝ W' = r := by
    rw [hW'_eq, LinearMap.finrank_range_of_inj (f := shift.comp W.subtype)
      (hshift_inj.comp Subtype.coe_injective)]
  have h1_memW' : (1 : Module.End ℝ I₁) ∈ W' := by
    refine ⟨f₁.1, f₁.2, LinearMap.ext fun v ↦ ?_⟩
    exact e₁.symm_apply_apply v
  have hshift_comm : ∀ f ∈ W, e₁.symm.toLinearMap ∘ₗ f = f ∘ₗ e₁.symm.toLinearMap := by
    intro f hf
    refine LinearMap.ext fun v ↦ e₁.injective ?_
    have hc := LinearMap.congr_fun (hW_comm f hf f₁.1 f₁.2) (e₁.symm v)
    simpa [e₁] using hc
  have hW'_comm : ∀ g₁ ∈ W', ∀ g₂ ∈ W', g₁ * g₂ = g₂ * g₁ := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine LinearMap.ext fun v ↦ ?_
    have h1 := LinearMap.congr_fun (hshift_comm b hb) (a v)
    have h2 := LinearMap.congr_fun (hshift_comm a ha) (b v)
    have h3 := LinearMap.congr_fun (hW_comm a ha b hb) v
    change e₁.symm (a (e₁.symm (b v))) = e₁.symm (b (e₁.symm (a v)))
    calc e₁.symm (a (e₁.symm (b v)))
          = e₁.symm (e₁.symm (a (b v))) := congrArg e₁.symm h2.symm
      _ = e₁.symm (e₁.symm (b (a v))) := congrArg (fun u ↦ e₁.symm (e₁.symm u)) h3
      _ = e₁.symm (b (e₁.symm (a v))) := congrArg e₁.symm h1
  have hW'_bij : ∀ g ∈ W', g ≠ 0 → Function.Bijective g := by
    rintro _ ⟨a, ha, rfl⟩ hne
    have ha_ne : a ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
    exact e₁.symm.bijective.comp (hall_bij a ha ha_ne)
  have : Nontrivial ↥I₁ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨y₁, hy₁_ne⟩ := exists_ne (0 : ↥I₁)
  let ev : ↥W' →ₗ[ℝ] ↥I₁ :=
    { toFun := fun g ↦ g.1 y₁
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, hg⟩ hgy
    by_contra hne
    have hg_ne : g ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    exact hy₁_ne ((hW'_bij g hg hg_ne).1 (hgy.trans (map_zero g).symm))
  have hev_surj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hW'_dim, hI1_dim])).mp hev_inj
  have hW'_mul : ∀ g₁ ∈ W', ∀ g₂ ∈ W', g₁ * g₂ ∈ W' := by
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨⟨g₃, hg₃⟩, hg₃_eq⟩ := hev_surj ((g₁ * g₂) y₁)
    have heq : g₃ = g₁ * g₂ := by
      ext v
      obtain ⟨h, rfl⟩ := hev_surj v
      have hc1 := LinearMap.congr_fun (hW'_comm g₃ hg₃ h.1 h.2) y₁
      have hc2 := LinearMap.congr_fun (hW'_comm g₁ hg₁ h.1 h.2) (g₂ y₁)
      have hc3 := LinearMap.congr_fun (hW'_comm g₂ hg₂ h.1 h.2) y₁
      refine congrArg Subtype.val ?_
      calc g₃ (ev h) = h.1 (g₃ y₁) := hc1
        _ = h.1 ((g₁ * g₂) y₁) := congrArg h.1 hg₃_eq
        _ = g₁ (h.1 (g₂ y₁)) := hc2.symm
        _ = g₁ (g₂ (h.1 y₁)) := congrArg g₁ hc3.symm
        _ = (g₁ * g₂) (ev h) := rfl
    rwa [← heq]
  by_cases hr1 : r = 1
  · left
    refine ⟨by omega, ?_⟩
    obtain ⟨x₀, hx₀⟩ := f₁.2
    rw [adDerivedOneHom_apply] at hx₀
    have hI1_span : (⊤ : Submodule ℝ ↥I₁) = ℝ ∙ y₁ :=
      (Submodule.eq_of_le_of_finrank_eq le_top (by
        rw [finrank_top, finrank_span_singleton hy₁_ne]
        omega)).symm
    have hf₁_mem : f₁.1 y₁ ∈ ℝ ∙ y₁ := by
      rw [← hI1_span]
      trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf₁_mem
    have hc_ne : c ≠ 0 := fun hc0 ↦ hy₁_ne (e₁.injective (by
      change f₁.1 y₁ = f₁.1 0
      rw [← hc, hc0, zero_smul, map_zero]))
    let x₁ : H := c⁻¹ • x₀
    let y₁H : H := (y₁ : H)
    have hx₁y₁ : ⁅x₁, y₁H⁆ = y₁H := by
      have hbr : adDerivedOne ℝ H x₀ y₁ = c • y₁ := by
        rw [hx₀]
        exact hc.symm
      calc ⁅c⁻¹ • x₀, (y₁ : H)⁆ = c⁻¹ • (adDerivedOne ℝ H x₀ y₁ : H) := by
            rw [smul_lie, coe_adDerivedOne_apply]
        _ = c⁻¹ • (c • (y₁ : H)) := by rw [hbr, SetLike.val_smul]
        _ = (y₁ : H) := inv_smul_smul₀ hc_ne (y₁ : H)
    have hli : LinearIndependent ℝ ![x₁, y₁H] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_two] at ha
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      have hbr : ⁅a 0 • x₁ + a 1 • y₁H, y₁H⁆ = 0 := by rw [ha, zero_lie]
      simp only [add_lie, smul_lie, hx₁y₁, lie_self, smul_zero, add_zero] at hbr
      have ha0 : a 0 = 0 := (smul_eq_zero.mp hbr).resolve_right
        (fun h0 ↦ hy₁_ne (Subtype.ext h0))
      rw [ha0, zero_smul, zero_add] at ha
      have ha1 : a 1 = 0 := (smul_eq_zero.mp ha).resolve_right
        (fun h0 ↦ hy₁_ne (Subtype.ext h0))
      intro i
      fin_cases i <;> assumption
    let b : Module.Basis (Fin 2) ℝ H :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp; omega)
    have hb0 : b 0 = x₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0
    have hb1 : b 1 = y₁H := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1
    exact ⟨(affRealLieEquivOfBasis b (by rw [hb0, hb1]; exact hx₁y₁)).symm⟩
  · right
    obtain ⟨J, hJW', hJ_sq⟩ :=
      exists_sq_eq_neg_one_of_commute_bijective_subspace W' h1_memW' hW'_mul hW'_bij (by omega)
    have hr2 : r = 2 := by
      by_contra hr_ne2
      have hr3 : 3 ≤ r := by omega
      have hspan2_lt :
          Submodule.span ℝ ({(1 : Module.End ℝ I₁), J} : Set (Module.End ℝ I₁)) < W' := by
        refine lt_of_le_of_ne (Submodule.span_le.mpr ?_) fun heq ↦ ?_
        · rintro _ (rfl | rfl)
          · exact h1_memW'
          · exact hJW'
        · have hle : Module.finrank ℝ W' ≤ 2 := by
            classical
            rw [← heq]
            have hcard :
                ({(1 : Module.End ℝ I₁), J} : Set (Module.End ℝ I₁)).toFinset.card ≤ 2 := by
              rw [Set.toFinset_insert, Set.toFinset_singleton]
              exact (Finset.card_insert_le _ _).trans (by simp)
            exact (finrank_span_le_card ({(1 : Module.End ℝ I₁), J} : Set (Module.End ℝ I₁))).trans
              hcard
          omega
      obtain ⟨h, hhW', hh_not_span⟩ := IsConcreteLE.exists_of_lt hspan2_lt
      let instModℂ : Module ℂ ↥I₁ := complexModuleOfInvSqrtNegOne J hJ_sq
      have hJ_comm_h : J * h = h * J := hW'_comm J hJW' h hhW'
      let hℂ : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) ↥I₁ ↥I₁ _ _ instModℂ instModℂ :=
        { toFun := h
          map_add' := map_add h
          map_smul' := fun z v ↦ by
            change h (z.re • v + z.im • J v) = z.re • h v + z.im • J (h v)
            rw [map_add, map_smul, map_smul]
            have hJh := LinearMap.congr_fun hJ_comm_h v
            simp only [mul_apply_eq_comp] at hJh
            rw [hJh] }
      have hfinℂ : @Module.Finite ℂ ↥I₁ _ _ instModℂ := by
        classical
        let bℝ := Module.finBasis ℝ ↥I₁
        have hfg : @Submodule.FG ℂ ↥I₁ _ _ instModℂ ⊤ := by
          refine ⟨Finset.univ.image bℝ, ?_⟩
          rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
          intro v _
          rw [← bℝ.sum_repr v]
          refine Finset.sum_induction (fun i ↦ bℝ.repr v i • bℝ i)
            (fun u ↦ u ∈ @Submodule.span ℂ ↥I₁ _ _ instModℂ (Set.range bℝ))
            (fun _ _ ha hb ↦ @Submodule.add_mem ℂ ↥I₁ _ _ instModℂ _ _ _ ha hb)
            (@Submodule.zero_mem ℂ ↥I₁ _ _ instModℂ _) fun i _ ↦ ?_
          have hsmul : instModℂ.toSMul.smul (bℝ.repr v i : ℂ) (bℝ i) = bℝ.repr v i • bℝ i := by
            change (bℝ.repr v i : ℂ).re • bℝ i + (bℝ.repr v i : ℂ).im • J (bℝ i) = _
            simp
          rw [← hsmul]
          exact @Submodule.smul_mem ℂ ↥I₁ _ _ instModℂ
            (@Submodule.span ℂ ↥I₁ _ _ instModℂ (Set.range bℝ)) (bℝ i)
            (bℝ.repr v i : ℂ) (@Submodule.subset_span ℂ ↥I₁ _ _ instModℂ _ _ ⟨i, rfl⟩)
        have hfinTop := (@Module.Finite.iff_fg ℂ ↥I₁ _ _ instModℂ).mpr hfg
        exact @Module.Finite.equiv ℂ _ ↥I₁ _ _ _ _ instModℂ hfinTop
          (@Submodule.topEquiv ℂ ↥I₁ _ _ instModℂ)
      have hnt1 : Nontrivial ↥I₁ := ⟨⟨y₁, 0, hy₁_ne⟩⟩
      obtain ⟨μ, hμ⟩ := @Module.End.exists_eigenvalue ℂ ↥I₁ _ _ instModℂ inferInstance hfinℂ hnt1 hℂ
      obtain ⟨v, hv_eig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
      have hv_ne : v ≠ 0 := hv_eig.2
      have hv_app : hℂ v = instModℂ.toSMul.smul μ v := by
        have h1 := hv_eig.1
        rw [Module.End.genEigenspace_one] at h1
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp h1)
      let diff := h - (μ.re • (1 : Module.End ℝ I₁) + μ.im • J)
      have hdiffW' : diff ∈ W' :=
        W'.sub_mem hhW' (W'.add_mem (W'.smul_mem μ.re h1_memW') (W'.smul_mem μ.im hJW'))
      have hdiff_v : diff v = 0 := by
        have hv' : h v = μ.re • v + μ.im • J v := hv_app
        change h v - (μ.re • v + μ.im • J v) = 0
        rw [hv', sub_self]
      have hdiff0 : diff = 0 := by
        by_contra hne0
        exact hv_ne ((hW'_bij diff hdiffW' hne0).1 (hdiff_v.trans (map_zero diff).symm))
      have hh_eq : h = μ.re • (1 : Module.End ℝ I₁) + μ.im • J := sub_eq_zero.mp hdiff0
      have h1_span : (1 : Module.End ℝ I₁) ∈
          Submodule.span ℝ ({(1 : Module.End ℝ I₁), J} : Set (Module.End ℝ I₁)) :=
        Submodule.subset_span (by simp)
      have hJ_span : J ∈
          Submodule.span ℝ ({(1 : Module.End ℝ I₁), J} : Set (Module.End ℝ I₁)) :=
        Submodule.subset_span (by simp)
      exact hh_not_span (hh_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ μ.re h1_span)
        (Submodule.smul_mem _ μ.im hJ_span))
    refine ⟨by omega, ?_⟩
    obtain ⟨b, hb, hb_eq⟩ := hJW'
    have hb_apply : ∀ u : ↥I₁, b u = f₁.1 (J u) := fun u ↦ by
      have h1 : e₁.symm (b u) = J u := LinearMap.congr_fun hb_eq u
      calc b u = e₁ (e₁.symm (b u)) := (e₁.apply_symm_apply (b u)).symm
        _ = f₁.1 (J u) := congrArg e₁ h1
    have hJJy : J (J y₁) = -y₁ := by
      have h1 := LinearMap.congr_fun hJ_sq y₁
      simpa [mul_apply_eq_comp] using h1
    have hf₁_J : f₁.1 (J y₁) = J (f₁.1 y₁) := by
      have hc := LinearMap.congr_fun (hW_comm f₁.1 f₁.2 b hb) y₁
      change f₁.1 (b y₁) = b (f₁.1 y₁) at hc
      rw [hb_apply y₁, hb_apply (f₁.1 y₁)] at hc
      exact (hall_bij f₁.1 f₁.2 hf₁_val_ne).1 hc
    have hlin_y : LinearIndependent ℝ ![y₁, J y₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hJhc : c 0 • J y₁ - c 1 • y₁ = 0 := by
        have h0 : J (c 0 • y₁ + c 1 • J y₁) = 0 := by rw [hc, map_zero]
        simpa only [map_add, map_smul, hJJy, smul_neg, ← sub_eq_add_neg] using h0
      have hsum : (c 0 ^ 2 + c 1 ^ 2) • y₁ = 0 :=
        j_sq_neg_one_linear_comb (c 0) (c 1) y₁ (J y₁) hc hJhc
      have hsq0 : c 0 ^ 2 + c 1 ^ 2 = 0 := (smul_eq_zero.mp hsum).resolve_right hy₁_ne
      have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      intro i
      fin_cases i <;> assumption
    let hbI : Module.Basis (Fin 2) ℝ ↥I₁ :=
      basisOfLinearIndependentOfCardEqFinrank hlin_y (by simp; omega)
    have hbI0 : hbI 0 = y₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin_y _) 0
    have hbI1 : hbI 1 = J y₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin_y _) 1
    let p := hbI.repr (f₁.1 y₁) 0
    let q := hbI.repr (f₁.1 y₁) 1
    have hf₁_y₁ : f₁.1 y₁ = p • y₁ + q • J y₁ := by
      have hsum := hbI.sum_repr (f₁.1 y₁)
      rw [Fin.sum_univ_two, hbI0, hbI1] at hsum
      exact hsum.symm
    have hf₁_y₂ : f₁.1 (J y₁) = -q • y₁ + p • J y₁ := by
      rw [hf₁_J, hf₁_y₁, map_add, map_smul, map_smul, hJJy, smul_neg, neg_smul, add_comm]
    have hb_y₁ : b y₁ = -q • y₁ + p • J y₁ := (hb_apply y₁).trans hf₁_y₂
    have hb_y₂ : b (J y₁) = -p • y₁ - q • J y₁ := by
      rw [hb_apply (J y₁), hJJy, map_neg, hf₁_y₁, neg_add, ← neg_smul, sub_eq_add_neg]
    have hpq_ne : p ^ 2 + q ^ 2 ≠ 0 := by
      intro hpq0
      have hp0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      have hq0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
      have h0 : f₁.1 y₁ = 0 := by rw [hf₁_y₁, hp0, hq0, zero_smul, zero_smul, add_zero]
      exact hy₁_ne ((hall_bij f₁.1 f₁.2 hf₁_val_ne).1 (h0.trans (map_zero f₁.1).symm))
    have hex_in_A : ∀ g ∈ W, ∃ a ∈ A, adDerivedOne ℝ H a = g := by
      rintro g ⟨u, rfl⟩
      have hu_sup : u ∈ I₁.toSubmodule ⊔ A.toSubmodule := by
        rw [hCompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨y, hy, a, ha, rfl⟩ := Submodule.mem_sup.mp hu_sup
      refine ⟨a, ha, ?_⟩
      ext v
      simp only [adDerivedOneHom_apply, adDerivedOne_apply, add_lie, LieSubmodule.coe_add]
      change (⁅a, v⁆ : H) = ⁅y, (v : H)⁆ + (⁅a, v⁆ : H)
      have hy0 : ⁅y, (v : H)⁆ = 0 := LieIdeal.lie_eq_zero_of_mem hy v.2
      rw [hy0, zero_add]
    obtain ⟨x₁₀, hx₁₀A, hx₁₀⟩ := hex_in_A f₁.1 f₁.2
    obtain ⟨x₂₀, hx₂₀A, hx₂₀⟩ := hex_in_A b hb
    let d := p ^ 2 + q ^ 2
    let x₁ : H := d⁻¹ • (p • x₁₀ - q • x₂₀)
    let x₂ : H := d⁻¹ • (q • x₁₀ + p • x₂₀)
    let y₁H : H := (y₁ : H)
    let y₂H : H := (J y₁ : H)
    have hx₁₀_y₁ : ⁅x₁₀, y₁H⁆ = p • y₁H + q • y₂H := by
      rw [← coe_adDerivedOne_apply, hx₁₀, hf₁_y₁]
      rfl
    have hx₁₀_y₂ : ⁅x₁₀, y₂H⁆ = -q • y₁H + p • y₂H := by
      rw [← coe_adDerivedOne_apply, hx₁₀, hf₁_y₂]
      rfl
    have hx₂₀_y₁ : ⁅x₂₀, y₁H⁆ = -q • y₁H + p • y₂H := by
      rw [← coe_adDerivedOne_apply, hx₂₀, hb_y₁]
      rfl
    have hx₂₀_y₂ : ⁅x₂₀, y₂H⁆ = -p • y₁H - q • y₂H := by
      rw [← coe_adDerivedOne_apply, hx₂₀, hb_y₂]
      rfl
    have hx₁y₁ : ⁅x₁, y₁H⁆ = y₁H := by
      dsimp only [x₁]
      rw [smul_lie, sub_lie, smul_lie, smul_lie, hx₁₀_y₁, hx₂₀_y₁]
      have hlin : p • (p • y₁H + q • y₂H) - q • (-q • y₁H + p • y₂H) = d • y₁H := by
        dsimp [d]
        module
      rw [hlin, smul_smul, inv_mul_cancel₀ hpq_ne, one_smul]
    have hx₁y₂ : ⁅x₁, y₂H⁆ = y₂H := by
      dsimp only [x₁]
      rw [smul_lie, sub_lie, smul_lie, smul_lie, hx₁₀_y₂, hx₂₀_y₂]
      have hlin : p • (-q • y₁H + p • y₂H) - q • (-p • y₁H - q • y₂H) = d • y₂H := by
        dsimp [d]
        module
      rw [hlin, smul_smul, inv_mul_cancel₀ hpq_ne, one_smul]
    have hx₂y₁ : ⁅x₂, y₁H⁆ = y₂H := by
      dsimp only [x₂]
      rw [smul_lie, add_lie, smul_lie, smul_lie, hx₁₀_y₁, hx₂₀_y₁]
      have hlin : q • (p • y₁H + q • y₂H) + p • (-q • y₁H + p • y₂H) = d • y₂H := by
        dsimp [d]
        module
      rw [hlin, smul_smul, inv_mul_cancel₀ hpq_ne, one_smul]
    have hx₂y₂ : ⁅x₂, y₂H⁆ = -y₁H := by
      dsimp only [x₂]
      rw [smul_lie, add_lie, smul_lie, smul_lie, hx₁₀_y₂, hx₂₀_y₂]
      have hlin : q • (-q • y₁H + p • y₂H) + p • (-p • y₁H - q • y₂H) = (-d) • y₁H := by
        dsimp [d]
        module
      rw [hlin, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hpq_ne, one_smul]
    have hy₁y₂ : ⁅y₁H, y₂H⁆ = 0 := LieIdeal.lie_eq_zero_of_mem y₁.2 (J y₁).2
    have hy₂y₁ : ⁅y₂H, y₁H⁆ = 0 := by rw [← lie_skew, hy₁y₂, neg_zero]
    have hx₁x₂ : ⁅x₁, x₂⁆ = 0 := by
      have hx₁A : x₁ ∈ A := A.smul_mem d⁻¹ (A.sub_mem (A.smul_mem p hx₁₀A) (A.smul_mem q hx₂₀A))
      have hx₂A : x₂ ∈ A := A.smul_mem d⁻¹ (A.add_mem (A.smul_mem q hx₁₀A) (A.smul_mem p hx₂₀A))
      exact Subtype.ext_iff.mp (habA.trivial ⟨x₁, hx₁A⟩ ⟨x₂, hx₂A⟩)
    have hli4 : LinearIndependent ℝ ![x₁, x₂, y₁H, y₂H] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_four] at hc
      have hc' : c 0 • x₁ + c 1 • x₂ + c 2 • y₁H + c 3 • y₂H = 0 := by
        simpa [add_assoc] using hc
      have hc0 : c 0 = 0 := by
        have hbr : c 0 • y₁H + c 1 • y₂H = 0 := by
          have h0 : ⁅c 0 • x₁ + c 1 • x₂ + c 2 • y₁H + c 3 • y₂H, y₁H⁆ = 0 := by rw [hc', zero_lie]
          simpa only [add_lie, smul_lie, hx₁y₁, hx₂y₁, lie_self, smul_zero, add_zero,
            hy₂y₁] using h0
        have hbr2 : c 0 • y₂H - c 1 • y₁H = 0 := by
          have h0 : ⁅c 0 • x₁ + c 1 • x₂ + c 2 • y₁H + c 3 • y₂H, y₂H⁆ = 0 := by rw [hc', zero_lie]
          simpa only [add_lie, smul_lie, hx₁y₂, hx₂y₂, hy₁y₂, smul_zero, add_zero, lie_self,
            smul_neg, ← sub_eq_add_neg] using h0
        have hsq : (c 0 ^ 2 + c 1 ^ 2) • y₁H = 0 :=
          j_sq_neg_one_linear_comb (c 0) (c 1) y₁H y₂H hbr hbr2
        have hsq0 : c 0 ^ 2 + c 1 ^ 2 = 0 :=
          (smul_eq_zero.mp hsq).resolve_right (fun h0 ↦ hy₁_ne (Subtype.ext h0))
        exact sq_eq_zero_iff.mp
          ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq0).1
      have hc1 : c 1 = 0 := by
        have hbr : c 0 • y₁H + c 1 • y₂H = 0 := by
          have h0 : ⁅c 0 • x₁ + c 1 • x₂ + c 2 • y₁H + c 3 • y₂H, y₁H⁆ = 0 := by rw [hc', zero_lie]
          simpa only [add_lie, smul_lie, hx₁y₁, hx₂y₁, lie_self, smul_zero, add_zero,
            hy₂y₁] using h0
        rw [hc0, zero_smul, zero_add] at hbr
        exact (smul_eq_zero.mp hbr).resolve_right (fun h0 ↦ by
          have h0' : J y₁ = 0 := Subtype.ext h0
          have h1 := congrArg J h0'
          rw [hJJy, map_zero, neg_eq_zero] at h1
          exact hy₁_ne h1)
      rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc'
      have hcy : c 2 • y₁ + c 3 • J y₁ = 0 := Subtype.ext hc'
      have hJcy : c 2 • J y₁ - c 3 • y₁ = 0 := by
        have h0 : J (c 2 • y₁ + c 3 • J y₁) = 0 := by rw [hcy, map_zero]
        simpa only [map_add, map_smul, hJJy, smul_neg, ← sub_eq_add_neg] using h0
      have hsq : (c 2 ^ 2 + c 3 ^ 2) • y₁ = 0 :=
        j_sq_neg_one_linear_comb (c 2) (c 3) y₁ (J y₁) hcy hJcy
      have hsq0 : c 2 ^ 2 + c 3 ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right hy₁_ne
      have hsq_parts := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq0
      have hc2 : c 2 = 0 := sq_eq_zero_iff.mp hsq_parts.1
      have hc3 : c 3 = 0 := sq_eq_zero_iff.mp hsq_parts.2
      intro i
      fin_cases i <;> assumption
    let b4 : Module.Basis (Fin 4) ℝ H :=
      basisOfLinearIndependentOfCardEqFinrank hli4 (by simp; omega)
    have hb4_0 : b4 0 = x₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli4 _) 0
    have hb4_1 : b4 1 = x₂ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli4 _) 1
    have hb4_2 : b4 2 = y₁H := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli4 _) 2
    have hb4_3 : b4 3 = y₂H := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli4 _) 3
    exact ⟨(affComplexLieEquivOfBasis b4
      (by rw [hb4_0, hb4_1]; exact hx₁x₂)
      (by rw [hb4_0, hb4_2]; exact hx₁y₁)
      (by rw [hb4_0, hb4_3]; exact hx₁y₂)
      (by rw [hb4_1, hb4_2, hb4_3]; exact hx₂y₁)
      (by rw [hb4_1, hb4_3, hb4_2]; exact hx₂y₂)
      (by rw [hb4_2, hb4_3]; exact hy₁y₂)).symm⟩

end OneStepSMDClassification

/-! ### 2. Case 3 of Theorem 3.6: Non-Abelian $L^1$ Yields $\mathfrak{s}_{5,45}$ -/

section CaseThreeS545

private lemma lie_mem_derivedSeries_one_s545 {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

private lemma lieEquiv_map_zero {R A B : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing B] [LieAlgebra R B] (e : A ≃ₗ⁅R⁆ B) :
    e 0 = 0 :=
  map_zero e.toLinearEquiv

private lemma lieEquiv_map_add {R A B : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing B] [LieAlgebra R B] (e : A ≃ₗ⁅R⁆ B) (x y : A) :
    e (x + y) = e x + e y :=
  map_add e.toLinearEquiv x y

private lemma lieEquiv_map_smul {R A B : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing B] [LieAlgebra R B] (e : A ≃ₗ⁅R⁆ B) (r : R) (x : A) :
    e (r • x) = r • e x :=
  map_smul e.toLinearEquiv r x

private lemma lieEquiv_symm_neg {R A B : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing B] [LieAlgebra R B] (e : A ≃ₗ⁅R⁆ B) (y : B) :
    e.symm (-y) = -e.symm y :=
  map_neg e.symm.toLinearEquiv y

private lemma lieEquiv_symm_zero {R A B : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing B] [LieAlgebra R B] (e : A ≃ₗ⁅R⁆ B) :
    e.symm 0 = 0 :=
  map_zero e.symm.toLinearEquiv

private lemma lieEquiv_symm_add {R A B : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing B] [LieAlgebra R B] (e : A ≃ₗ⁅R⁆ B) (x y : B) :
    e.symm (x + y) = e.symm x + e.symm y :=
  map_add e.symm.toLinearEquiv x y

private lemma lieEquiv_symm_smul {R A B : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [LieRing B] [LieAlgebra R B] (e : A ≃ₗ⁅R⁆ B) (r : R) (x : B) :
    e.symm (r • x) = r • e.symm x :=
  map_smul e.symm.toLinearEquiv r x

/-- **Theorem 3.6, Case 3**: Any indecomposable real $\mathrm{MD}_{n-1}(n)$-algebra $L$ with
$n \ge 4$ whose first derived ideal $L^1$ is non-abelian has $n = 5$ and is isomorphic to
$\mathfrak{s}_{5,45}$ (`S545 ℝ`). -/
theorem nonempty_lieEquiv_s545_of_not_isLieAbelian_derivedSeries_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
    (hind : IsIndecomposable ℝ L) (hMDn : IsMDkNAlgebra ℝ L (n - 1) n)
    (hn4 : 4 ≤ n) (hnab1 : ¬ IsLieAbelian (derivedSeries ℝ L 1)) :
    n = 5 ∧ Nonempty (L ≃ₗ⁅ℝ⁆ S545 ℝ) := by
  have : Nontrivial L := hind.1
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff ℝ L).mp hMDn
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  let I₂ : LieIdeal ℝ L := derivedSeries ℝ L 2
  have hI₂_ne : I₂ ≠ ⊥ := by
    have h2 : I₂ = ⁅derivedSeries ℝ L 1, derivedSeries ℝ L 1⁆ := by
      change derivedSeries ℝ L 2 = _
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def]
    rw [h2]
    exact mt (isLieAbelian_lieIdeal_iff_lie_self_eq_bot (derivedSeries ℝ L 1)).mpr hnab1
  have hI₂_pos : 1 ≤ Module.finrank ℝ I₂ :=
    Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
      fun hbot ↦ hI₂_ne (LieSubmodule.toSubmodule_injective hbot)))
  have hI₂_le : Module.finrank ℝ I₂ ≤ 1 := by
    have h := hMDn.finrank_derivedSeries_two_le
    change Module.finrank ℝ I₂ ≤ n - (n - 1) at h
    omega
  have hI₂_dim : Module.finrank ℝ I₂ = 1 := by omega
  let H := L ⧸ I₂
  have hH_dim : Module.finrank ℝ H = n - 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank I₂.toSubmodule
    change Module.finrank ℝ H + Module.finrank ℝ I₂ = Module.finrank ℝ L at hsum
    omega
  have hMD_H : IsMDkAlgebra ℝ H (n - 1) := hMDk.quotient_derivedSeries_two
  have hSMD_H : IsSMDAlgebra ℝ H := by
    have h := (isMDkAlgebra_iff ℝ H).mp hMD_H
    rw [isSMDAlgebra_iff, hH_dim]
    exact ⟨h.1, h.2.1, h.2.2.2.2⟩
  have hstep_H : IsStepSolvable ℝ H 1 := hMDk.isStepSolvable_one_quotient_derivedSeries_two
  rcases nonempty_lieEquiv_affReal_or_affComplex_of_isStepSolvable_one_isSMDAlgebra
      hSMD_H hstep_H with ⟨h2, -⟩ | ⟨h4, ⟨eH⟩⟩
  · omega
  have hn5 : n = 5 := by omega
  refine ⟨hn5, ?_⟩
  have : Nontrivial I₂ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨z_sub, hz_sub_ne⟩ := exists_ne (0 : I₂)
  let z₀ : L := (z_sub : L)
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hz_sub_ne (Subtype.ext h0)
  have hz₀_mem : z₀ ∈ I₂ := z_sub.2
  have hI₂_span₀ : I₂.toSubmodule = ℝ ∙ z₀ :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem z₀ I₂.toSubmodule).mpr hz₀_mem)
      (by rw [finrank_span_singleton hz₀_ne]; exact hI₂_dim.symm)).symm
  have hex_lam : ∀ u : L, ∃ c : ℝ, c • z₀ = ⁅u, z₀⁆ := fun u ↦
    Submodule.mem_span_singleton.mp (hI₂_span₀ ▸ (I₂.lie_mem hz₀_mem : ⁅u, z₀⁆ ∈ I₂))
  let lam : L → ℝ := fun u ↦ Classical.choose (hex_lam u)
  have hlam : ∀ u : L, ⁅u, z₀⁆ = lam u • z₀ := fun u ↦ (Classical.choose_spec (hex_lam u)).symm
  have hbr_z₀ : ∀ x y : L, ⁅⁅x, y⁆, z₀⁆ = 0 := by
    intro x y
    have hjac : ⁅⁅x, y⁆, z₀⁆ = ⁅x, ⁅y, z₀⁆⁆ - ⁅y, ⁅x, z₀⁆⁆ := by
      rw [leibniz_lie x y z₀]
      abel
    rw [hjac, hlam y, hlam x, lie_smul, lie_smul, hlam x, hlam y, smul_smul, smul_smul,
      mul_comm (lam y) (lam x), sub_self]
  have hI₁_z₀ : ∀ w ∈ derivedSeries ℝ L 1, ⁅w, z₀⁆ = 0 := by
    intro w hw
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
    refine Submodule.span_induction (p := fun u _ ↦ ⁅u, z₀⁆ = 0) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨x, -, y, -, rfl⟩
      exact hbr_z₀ x y
    · exact zero_lie z₀
    · intro u v _ _ hu hv
      rw [add_lie, hu, hv, add_zero]
    · intro r u _ hu
      rw [smul_lie, hu, smul_zero]
  have hI₁_I₂ : ∀ w ∈ derivedSeries ℝ L 1, ∀ u ∈ I₂, ⁅w, u⁆ = 0 := by
    intro w hw u hu
    have hu' : u ∈ ℝ ∙ z₀ := hI₂_span₀ ▸ hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu'
    rw [lie_smul, hI₁_z₀ w hw, smul_zero]
  let π : L →ₗ⁅ℝ⁆ H := I₂.mkQ
  obtain ⟨x₁₀, hx₁₀⟩ := I₂.surjective_mkQ (eH.symm affComplexX1)
  obtain ⟨x₂₀, hx₂₀⟩ := I₂.surjective_mkQ (eH.symm affComplexX2)
  obtain ⟨y₁₀, hy₁₀⟩ := I₂.surjective_mkQ (eH.symm affComplexY1)
  obtain ⟨y₂₀, hy₂₀⟩ := I₂.surjective_mkQ (eH.symm affComplexY2)
  have hker_span₀ : ∀ {u v : L}, π u = π v → ∃ c : ℝ, u = v + c • z₀ := by
    intro u v huv
    have hmem : u - v ∈ I₂.toSubmodule := by
      change u - v ∈ I₂
      rw [← I₂.mkQ_ker, LieHom.mem_ker, map_sub, huv, sub_self]
    rw [hI₂_span₀] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, eq_add_of_sub_eq' hc.symm⟩
  have hx₁₀y₁₀_π : π ⁅x₁₀, y₁₀⁆ = π y₁₀ := by
    rw [LieHom.map_lie, hx₁₀, hy₁₀, ← eH.symm.map_lie, lie_affComplexX1_affComplexY1]
  have hx₁₀y₂₀_π : π ⁅x₁₀, y₂₀⁆ = π y₂₀ := by
    rw [LieHom.map_lie, hx₁₀, hy₂₀, ← eH.symm.map_lie, lie_affComplexX1_affComplexY2]
  have hy₁₀_mem : y₁₀ ∈ derivedSeries ℝ L 1 := by
    obtain ⟨c, hc⟩ := hker_span₀ hx₁₀y₁₀_π
    have hsub : y₁₀ = ⁅x₁₀, y₁₀⁆ - c • z₀ := eq_sub_of_add_eq hc.symm
    rw [hsub]
    refine Submodule.sub_mem _ (lie_mem_derivedSeries_one_s545 x₁₀ y₁₀) ?_
    have hzI₁ : z₀ ∈ derivedSeries ℝ L 1 := by
      rw [derivedSeries_def]
      exact derivedSeriesOfIdeal_succ_le (⊤ : LieIdeal ℝ L) 1 hz₀_mem
    exact Submodule.smul_mem _ c hzI₁
  have hy₂₀_mem : y₂₀ ∈ derivedSeries ℝ L 1 := by
    obtain ⟨c, hc⟩ := hker_span₀ hx₁₀y₂₀_π
    have hsub : y₂₀ = ⁅x₁₀, y₂₀⁆ - c • z₀ := eq_sub_of_add_eq hc.symm
    rw [hsub]
    refine Submodule.sub_mem _ (lie_mem_derivedSeries_one_s545 x₁₀ y₂₀) ?_
    have hzI₁ : z₀ ∈ derivedSeries ℝ L 1 := by
      rw [derivedSeries_def]
      exact derivedSeriesOfIdeal_succ_le (⊤ : LieIdeal ℝ L) 1 hz₀_mem
    exact Submodule.smul_mem _ c hzI₁
  have hz_ne : ⁅y₁₀, y₂₀⁆ ≠ 0 := by
    intro hy12_0
    have hy10_z₀ : ⁅y₁₀, z₀⁆ = 0 := hI₁_z₀ y₁₀ hy₁₀_mem
    have hy20_z₀ : ⁅y₂₀, z₀⁆ = 0 := hI₁_z₀ y₂₀ hy₂₀_mem
    have hlin5 : LinearIndependent ℝ ![x₁₀, x₂₀, y₁₀, y₂₀, z₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_five] at hc
      have hc' : c 0 • x₁₀ + c 1 • x₂₀ + c 2 • y₁₀ + c 3 • y₂₀ + c 4 • z₀ = 0 := by
        simpa [add_assoc] using hc
      have hπ0 : π (c 0 • x₁₀ + c 1 • x₂₀ + c 2 • y₁₀ + c 3 • y₂₀ + c 4 • z₀) = 0 := by
        rw [hc', map_zero]
      have hzπ : π z₀ = 0 := by
        change I₂.mkQ z₀ = 0
        rw [← LieHom.mem_ker, I₂.mkQ_ker]
        exact hz₀_mem
      simp only [π, map_add, map_smul, hx₁₀, hx₂₀, hy₁₀, hy₂₀, hzπ, smul_zero, add_zero] at hπ0
      have hπ0' : ∑ i : Fin 4, c i.castSucc • affComplexBasis i = 0 := by
        have h := congrArg eH hπ0
        simp only [lieEquiv_map_add, lieEquiv_map_smul, lieEquiv_map_zero, eH.apply_symm_apply] at h
        rw [Fin.sum_univ_four, affComplexBasis_zero, affComplexBasis_one, affComplexBasis_two,
          affComplexBasis_three]
        exact h
      have hc03 : ∀ i : Fin 4, c i.castSucc = 0 :=
        Fintype.linearIndependent_iff.mp affComplexBasis.linearIndependent _ hπ0'
      have hc0 : c 0 = 0 := hc03 0
      have hc1 : c 1 = 0 := hc03 1
      have hc2 : c 2 = 0 := hc03 2
      have hc3 : c 3 = 0 := hc03 3
      rw [hc0, hc1, hc2, hc3, zero_smul, zero_smul, zero_smul, zero_smul,
        zero_add, zero_add, zero_add, zero_add] at hc'
      have hc4 : c 4 = 0 := (smul_eq_zero.mp hc').resolve_right hz₀_ne
      intro i
      fin_cases i <;> assumption
    let b5 : Module.Basis (Fin 5) ℝ L :=
      basisOfLinearIndependentOfCardEqFinrank hlin5 (by simp; omega)
    have hb5_0 : b5 0 = x₁₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin5 _) 0
    have hb5_1 : b5 1 = x₂₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin5 _) 1
    have hb5_2 : b5 2 = y₁₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin5 _) 2
    have hb5_3 : b5 3 = y₂₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin5 _) 3
    have hb5_4 : b5 4 = z₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin5 _) 4
    have hI1_sub : ∀ w ∈ derivedSeries ℝ L 1, b5.repr w 0 = 0 ∧ b5.repr w 1 = 0 := by
      intro w hw
      have hw_sum := b5.sum_repr w
      rw [Fin.sum_univ_five, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4] at hw_sum
      have hπw : eH (π w) = b5.repr w 0 • affComplexX1 + b5.repr w 1 • affComplexX2 +
          b5.repr w 2 • affComplexY1 + b5.repr w 3 • affComplexY2 := by
        apply eH.symm.injective
        change eH.symm (eH (π w)) = _
        rw [eH.symm_apply_apply]
        conv_lhs => rw [← hw_sum]
        have hzπ : π z₀ = 0 := by
          change I₂.mkQ z₀ = 0
          rw [← LieHom.mem_ker, I₂.mkQ_ker]
          exact hz₀_mem
        simp only [π, map_add, map_smul, hx₁₀, hx₂₀, hy₁₀, hy₂₀, hzπ, smul_zero, add_zero]
        rfl
      have hfst0 : (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)
          (eH (π w))).1 = 0 := by
        have hmem_aff : eH (π w) ∈ derivedSeries ℝ
            (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) 1 := by
          rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
            derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
          refine Submodule.span_induction (p := fun u _ ↦
            eH (π u) ∈ derivedSeries ℝ
              (RestrictScalars ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ)) 1) ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨a, -, b, -, rfl⟩
            rw [LieHom.map_lie, eH.map_lie]
            exact lie_mem_derivedSeries_one_s545 _ _
          · rw [map_zero, lieEquiv_map_zero]
            exact Submodule.zero_mem _
          · intro a b _ _ ha hb
            rw [map_add, lieEquiv_map_add]
            exact Submodule.add_mem _ ha hb
          · intro r a _ ha
            rw [map_smul, lieEquiv_map_smul]
            exact Submodule.smul_mem _ r ha
        rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
          derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hmem_aff
        refine Submodule.span_induction (p := fun u _ ↦
          (RestrictScalars.addEquiv ℝ ℂ (TauCeti.LieAlgebra.AffineLine ℂ) u).1 = 0)
          ?_ ?_ ?_ ?_ hmem_aff
        · rintro _ ⟨a, -, b, -, rfl⟩
          rfl
        · simp
        · intro a b _ _ ha hb
          simp [ha, hb]
        · intro r a _ ha
          simp [RestrictScalars.addEquiv_map_smul, ha]
      rw [hπw] at hfst0
      simp only [map_add, RestrictScalars.addEquiv_map_smul, addEquiv_affComplexX1,
        addEquiv_affComplexX2, addEquiv_affComplexY1, addEquiv_affComplexY2, Prod.fst_add,
        Prod.smul_fst, Complex.ext_iff, Complex.add_re, Complex.add_im,
        Complex.zero_re, Complex.zero_im] at hfst0
      simpa using hfst0
    apply hnab1
    refine ⟨fun u v ↦ Subtype.ext ?_⟩
    have hu := b5.sum_repr u.1
    have hv := b5.sum_repr v.1
    rw [Fin.sum_univ_five, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4,
      (hI1_sub u.1 u.2).1, (hI1_sub u.1 u.2).2, zero_smul, zero_smul, zero_add, zero_add] at hu
    rw [Fin.sum_univ_five, hb5_0, hb5_1, hb5_2, hb5_3, hb5_4,
      (hI1_sub v.1 v.2).1, (hI1_sub v.1 v.2).2, zero_smul, zero_smul, zero_add, zero_add] at hv
    have hy21 : ⁅y₂₀, y₁₀⁆ = 0 := by rw [← lie_skew, hy12_0, neg_zero]
    have hz_y10 : ⁅z₀, y₁₀⁆ = 0 := by rw [← lie_skew, hy10_z₀, neg_zero]
    have hz_y20 : ⁅z₀, y₂₀⁆ = 0 := by rw [← lie_skew, hy20_z₀, neg_zero]
    change ⁅u.1, v.1⁆ = 0
    rw [← hu, ← hv]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hy12_0, hy21, hy10_z₀, hy20_z₀,
      hz_y10, hz_y20, smul_zero, add_zero]
  let z : L := ⁅y₁₀, y₂₀⁆
  have hz_mem : z ∈ I₂ := by
    change ⁅y₁₀, y₂₀⁆ ∈ derivedSeries ℝ L 2
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def]
    exact LieSubmodule.lie_mem_lie hy₁₀_mem hy₂₀_mem
  have hI₂_span : I₂.toSubmodule = ℝ ∙ z :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem z I₂.toSubmodule).mpr hz_mem)
      (by rw [finrank_span_singleton hz_ne]; exact hI₂_dim.symm)).symm
  have hker_span : ∀ {u v : L}, π u = π v → ∃ c : ℝ, u = v + c • z := by
    intro u v huv
    have hmem : u - v ∈ I₂.toSubmodule := by
      change u - v ∈ I₂
      rw [← I₂.mkQ_ker, LieHom.mem_ker, map_sub, huv, sub_self]
    rw [hI₂_span] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, eq_add_of_sub_eq' hc.symm⟩
  obtain ⟨a₁, ha₁⟩ := hker_span hx₁₀y₁₀_π
  obtain ⟨a₂, ha₂⟩ := hker_span hx₁₀y₂₀_π
  obtain ⟨b₁, hb₁⟩ := hker_span (show π ⁅x₂₀, y₁₀⁆ = π y₂₀ by
    rw [LieHom.map_lie, hx₂₀, hy₁₀, ← eH.symm.map_lie, lie_affComplexX2_affComplexY1, hy₂₀])
  obtain ⟨b₂, hb₂⟩ := hker_span (show π ⁅x₂₀, y₂₀⁆ = π (-y₁₀) by
    rw [LieHom.map_lie, hx₂₀, hy₂₀, ← eH.symm.map_lie, lie_affComplexX2_affComplexY2,
      lieEquiv_symm_neg, ← hy₁₀, map_neg])
  obtain ⟨e, he⟩ := hker_span (show π ⁅x₁₀, x₂₀⁆ = π 0 by
    rw [LieHom.map_lie, hx₁₀, hx₂₀, ← eH.symm.map_lie, lie_affComplexX1_affComplexX2,
      lieEquiv_symm_zero, map_zero])
  rw [zero_add] at he
  have hy₁₀_z : ⁅y₁₀, z⁆ = 0 := hI₁_I₂ y₁₀ hy₁₀_mem z hz_mem
  have hy₂₀_z : ⁅y₂₀, z⁆ = 0 := hI₁_I₂ y₂₀ hy₂₀_mem z hz_mem
  have hz_y₁₀ : ⁅z, y₁₀⁆ = 0 := by rw [← lie_skew, hy₁₀_z, neg_zero]
  have hz_y₂₀ : ⁅z, y₂₀⁆ = 0 := by rw [← lie_skew, hy₂₀_z, neg_zero]
  have hx₁₀_z : ⁅x₁₀, z⁆ = (2 : ℝ) • z := by
    have hjac : ⁅x₁₀, ⁅y₁₀, y₂₀⁆⁆ = ⁅⁅x₁₀, y₁₀⁆, y₂₀⁆ + ⁅y₁₀, ⁅x₁₀, y₂₀⁆⁆ := by
      rw [leibniz_lie x₁₀ y₁₀ y₂₀]
    change ⁅x₁₀, ⁅y₁₀, y₂₀⁆⁆ = (2 : ℝ) • z
    rw [hjac, ha₁, ha₂, add_lie, lie_add, smul_lie, lie_smul, hz_y₂₀, hy₁₀_z, smul_zero,
      smul_zero, add_zero]
    change z + z = (2 : ℝ) • z
    rw [← two_smul ℝ z]
  have hx₂₀_z : ⁅x₂₀, z⁆ = 0 := by
    have hjac : ⁅x₂₀, ⁅y₁₀, y₂₀⁆⁆ = ⁅⁅x₂₀, y₁₀⁆, y₂₀⁆ + ⁅y₁₀, ⁅x₂₀, y₂₀⁆⁆ := by
      rw [leibniz_lie x₂₀ y₁₀ y₂₀]
    change ⁅x₂₀, ⁅y₁₀, y₂₀⁆⁆ = 0
    rw [hjac, hb₁, hb₂, add_lie, lie_add, smul_lie, lie_smul, lie_self, hz_y₂₀, zero_add,
      smul_zero, lie_neg, lie_self, neg_zero, hy₁₀_z, smul_zero, add_zero, add_zero]
  let y₁ : L := y₁₀ - a₁ • z
  let y₂ : L := y₂₀ - a₂ • z
  let x₁ : L := x₁₀
  let x₂ : L := x₂₀ - (e / 2) • z
  have hy₁_z : ⁅y₁, z⁆ = 0 := by
    simp only [y₁, sub_lie, smul_lie, hy₁₀_z, lie_self, smul_zero, sub_self]
  have hy₂_z : ⁅y₂, z⁆ = 0 := by
    simp only [y₂, sub_lie, smul_lie, hy₂₀_z, lie_self, smul_zero, sub_self]
  have hz_y₁ : ⁅z, y₁⁆ = 0 := by rw [← lie_skew, hy₁_z, neg_zero]
  have hz_y₂ : ⁅z, y₂⁆ = 0 := by rw [← lie_skew, hy₂_z, neg_zero]
  have hx₁_z : ⁅x₁, z⁆ = (2 : ℝ) • z := hx₁₀_z
  have hx₂_z : ⁅x₂, z⁆ = 0 := by
    simp only [x₂, sub_lie, smul_lie, hx₂₀_z, lie_self, smul_zero, sub_self]
  have hx₁_y₁ : ⁅x₁, y₁⁆ = y₁ := by
    simp only [x₁, y₁, lie_sub, lie_smul, ha₁, hx₁₀_z]
    rw [two_smul, smul_add]
    abel
  have hx₁_y₂ : ⁅x₁, y₂⁆ = y₂ := by
    simp only [x₁, y₂, lie_sub, lie_smul, ha₂, hx₁₀_z]
    rw [two_smul, smul_add]
    abel
  have hy₁_y₂ : ⁅y₁, y₂⁆ = z := by
    simp only [y₁, y₂, sub_lie, lie_sub, smul_lie, lie_smul, hy₁₀_z, hz_y₂₀, lie_self,
      smul_zero, sub_zero]
    rfl
  have hx₁_x₂ : ⁅x₁, x₂⁆ = 0 := by
    simp only [x₁, x₂, lie_sub, lie_smul, he, hx₁₀_z]
    rw [← mul_smul, div_mul_cancel₀ _ two_ne_zero, sub_self]
  have hzπ : π z = 0 := by
    change I₂.mkQ z = 0
    rw [← LieHom.mem_ker, I₂.mkQ_ker]
    exact hz_mem
  have hx₁π : π x₁ = eH.symm affComplexX1 := hx₁₀
  have hx₂π : π x₂ = eH.symm affComplexX2 := by
    simp only [x₂, map_sub, map_smul, hzπ, smul_zero, sub_zero, π, hx₂₀]
  have hy₁π : π y₁ = eH.symm affComplexY1 := by
    simp only [y₁, map_sub, map_smul, hzπ, smul_zero, sub_zero, π, hy₁₀]
  have hy₂π : π y₂ = eH.symm affComplexY2 := by
    simp only [y₂, map_sub, map_smul, hzπ, smul_zero, sub_zero, π, hy₂₀]
  obtain ⟨d₁, hd₁⟩ := hker_span (show π ⁅x₂, y₁⁆ = π y₂ by
    rw [LieHom.map_lie, hx₂π, hy₁π, hy₂π, ← eH.symm.map_lie, lie_affComplexX2_affComplexY1])
  obtain ⟨d₂, hd₂⟩ := hker_span (show π ⁅x₂, y₂⁆ = π (-y₁) by
    rw [LieHom.map_lie, hx₂π, hy₂π, map_neg, hy₁π, ← eH.symm.map_lie,
      lie_affComplexX2_affComplexY2, lieEquiv_symm_neg])
  have hx₂_y₁ : ⁅x₂, y₁⁆ = y₂ := by
    have hjac : ⁅x₁, ⁅x₂, y₁⁆⁆ - ⁅x₂, ⁅x₁, y₁⁆⁆ = ⁅⁅x₁, x₂⁆, y₁⁆ := by
      rw [leibniz_lie x₁ x₂ y₁]
      abel
    rw [hx₁_x₂, zero_lie, hx₁_y₁] at hjac
    conv_lhs at hjac => rw [hd₁]
    simp only [lie_add, lie_smul, hx₁_y₂, hx₁_z] at hjac
    have hd1z : d₁ • z = 0 := by
      have h2z : d₁ • ((2 : ℝ) • z) = d₁ • z + d₁ • z := by
        rw [two_smul, smul_add]
      have h1 : d₁ • z = (y₂ + d₁ • ((2 : ℝ) • z)) - (y₂ + d₁ • z) := by
        rw [h2z]
        abel
      rw [h1, hjac]
    have hd1_0 : d₁ = 0 := (smul_eq_zero.mp hd1z).resolve_right hz_ne
    rw [hd₁, hd1_0, zero_smul, add_zero]
  have hx₂_y₂ : ⁅x₂, y₂⁆ = -y₁ := by
    have hjac : ⁅x₁, ⁅x₂, y₂⁆⁆ - ⁅x₂, ⁅x₁, y₂⁆⁆ = ⁅⁅x₁, x₂⁆, y₂⁆ := by
      rw [leibniz_lie x₁ x₂ y₂]
      abel
    rw [hx₁_x₂, zero_lie, hx₁_y₂] at hjac
    conv_lhs at hjac => rw [hd₂]
    simp only [lie_add, lie_neg, lie_smul, hx₁_y₁, hx₁_z] at hjac
    have hd2z : d₂ • z = 0 := by
      have h2z : d₂ • ((2 : ℝ) • z) = d₂ • z + d₂ • z := by
        rw [two_smul, smul_add]
      have h1 : d₂ • z = (-y₁ + d₂ • ((2 : ℝ) • z)) - (-y₁ + d₂ • z) := by
        rw [h2z]
        abel
      rw [h1, hjac]
    have hd2_0 : d₂ = 0 := (smul_eq_zero.mp hd2z).resolve_right hz_ne
    rw [hd₂, hd2_0, zero_smul, add_zero]
  have hlin : LinearIndependent ℝ ![x₁, x₂, y₁, y₂, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_five] at hc
    have hc' : c 0 • x₁ + c 1 • x₂ + c 2 • y₁ + c 3 • y₂ + c 4 • z = 0 := by
      simpa [add_assoc] using hc
    have hπ0 : π (c 0 • x₁ + c 1 • x₂ + c 2 • y₁ + c 3 • y₂ + c 4 • z) = 0 := by
      rw [hc', map_zero]
    simp only [map_add, map_smul, hx₁π, hx₂π, hy₁π, hy₂π, hzπ, smul_zero, add_zero] at hπ0
    have hπ0' : ∑ i : Fin 4, c i.castSucc • affComplexBasis i = 0 := by
      have h := congrArg eH hπ0
      simp only [lieEquiv_map_add, lieEquiv_map_smul, lieEquiv_map_zero, eH.apply_symm_apply] at h
      rw [Fin.sum_univ_four, affComplexBasis_zero, affComplexBasis_one, affComplexBasis_two,
        affComplexBasis_three]
      exact h
    have hc03 : ∀ i : Fin 4, c i.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp affComplexBasis.linearIndependent _ hπ0'
    have hc0 : c 0 = 0 := hc03 0
    have hc1 : c 1 = 0 := hc03 1
    have hc2 : c 2 = 0 := hc03 2
    have hc3 : c 3 = 0 := hc03 3
    rw [hc0, hc1, hc2, hc3, zero_smul, zero_smul, zero_smul, zero_smul,
      zero_add, zero_add, zero_add, zero_add] at hc'
    have hc4 : c 4 = 0 := (smul_eq_zero.mp hc').resolve_right hz_ne
    intro i
    fin_cases i <;> assumption
  let b : Module.Basis (Fin 5) ℝ L :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp; omega)
  have hb0 : b 0 = x₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 0
  have hb1 : b 1 = x₂ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 1
  have hb2 : b 2 = y₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 2
  have hb3 : b 3 = y₂ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 3
  have hb4 : b 4 = z := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 4
  exact ⟨(S545.lieEquivOfBasis b
    (by rw [hb0, hb1]; exact hx₁_x₂)
    (by rw [hb0, hb2]; exact hx₁_y₁)
    (by rw [hb0, hb3]; exact hx₁_y₂)
    (by rw [hb0, hb4]; exact hx₁_z)
    (by rw [hb1, hb2, hb3]; exact hx₂_y₁)
    (by rw [hb1, hb3, hb2]; exact hx₂_y₂)
    (by rw [hb1, hb4]; exact hx₂_z)
    (by rw [hb2, hb3, hb4]; exact hy₁_y₂)
    (by rw [hb2, hb4]; exact hy₁_z)
    (by rw [hb3, hb4]; exact hy₂_z)).symm⟩

end CaseThreeS545

end Papers.arxiv_2108_08159
