module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06576.SolutionSpace

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# `(x, t)`-Separability, Sharp `COR:solutions`, `PROP:criterion`, and `LM:composition`

This module formalizes the core structural theorems on `(x, t)`-separable differential operators
from Section 4.2 of `main.tex` (`arXiv:2101.06576`):
- **Linear disjointness** (`linearIndependent_constT_over_constX`) and the unconditional
  lex-leading annihilation theorem (`exists_ann_diffOpT_of_isSemisplit`): any semisplit solution of
  a nonzero operator `P ∈ K⟨∂_t⟩` is annihilated by a nonzero operator in `k(t)⟨∂_t⟩`.
- **Sharp Repaired Corollary `COR:solutions`** (`cor_solutions`, `main.tex:524-542`): a nonzero
  operator `P ∈ K⟨∂_t⟩` is `(x, t)`-separable iff every solution of `P(y) = 0` in `U` is semisplit.
- **Proposition `PROP:criterion`** (`criterion_proposition`, `main.tex:666-685`): for monic
  completely reducible `P ∈ k(t)[x, 1/r]⟨∂_t⟩` with `r(c) ≠ 0`, `P` is `(x, t)`-separable iff
  `P` is similar to `P_{x=c}` by an operator `Q` with semisplit coefficients.
- **Lemma `LM:composition`** (`composition_lemma_one`, `composition_lemma_two`,
  `main.tex:740-762`): closure of `(x, t)`-separability under composition with a semisplit right
  factor and under transformation by a monic operator in `k(t)⟨∂_t⟩`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open TauCeti

section SemisplitAnnihilation

variable (k : Type*) [Field k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

private lemma oreC_ne_zero {F : Type*} [Field F] [Algebra k F] {δ : Derivation k F F}
    {c : F} (hc : c ≠ 0) :
    (OreExtension.C c : UniDiffOp k F δ) ≠ 0 := by
  intro h
  have hc0 := congrArg (fun q : UniDiffOp k F δ ↦ q.coeff 0) h
  simp only [OreExtension.coeff_C, ↓reduceIte, OreExtension.coeff_zero] at hc0
  exact hc hc0

/-- Symmetric linear disjointness of `C_t` and `C_x` over `C = C_t ∩ C_x`: any family of elements
of `C_t` that is linearly independent over `C` remains linearly independent over `C_x`. -/
theorem linearIndependent_constT_over_constX {ι : Type*} {g : ι → U}
    (hg : ∀ i, g i ∈ constT k n U)
    (hind : LinearIndependent (constTX k n U) g) :
    LinearIndependent (constX k n U) g := by
  classical
  rw [linearIndependent_iff'] at hind ⊢
  intro s
  induction hcard : s.card using Nat.strongRecOn generalizing s with
  | ind m ih =>
    intro c hsum i his
    by_contra hci
    let s' := s.filter (fun j ↦ c j ≠ 0)
    have his' : i ∈ s' := Finset.mem_filter.mpr ⟨his, hci⟩
    have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
    by_cases hlt : s'.card < s.card
    · have hsum' : ∑ j ∈ s', c j • g j = 0 := by
        have hsub : ∑ j ∈ s', c j • g j = ∑ j ∈ s, c j • g j := by
          refine Finset.sum_subset hs'_sub fun j hj hjn ↦ ?_
          have hj0 : c j = 0 := by
            by_contra hne
            exact hjn (Finset.mem_filter.mpr ⟨hj, hne⟩)
          simp [hj0]
        rw [hsub, hsum]
      exact hci (ih s'.card (by omega) s' rfl c hsum' i his')
    · let a : ι → constX k n U := fun j ↦ c j / c i
      have hai : a i = 1 := div_self hci
      have hsum_a : ∑ j ∈ s, (a j : U) * g j = 0 := by
        have hmul := congrArg (fun x : U ↦ ((c i : U)⁻¹) * x) hsum
        simp only [mul_zero, Finset.mul_sum] at hmul
        rw [← hmul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ((c j : U) / (c i : U)) * g j = (c i : U)⁻¹ * ((c j : U) * g j)
        ring
      have hderiv_zero : ∀ j ∈ s, extDerivT k n U (a j : U) = 0 := by
        have hdt := congrArg (extDerivT k n U) hsum_a
        rw [map_zero, map_sum] at hdt
        have hdt' : ∑ j ∈ s.erase i,
            (⟨extDerivT k n U (a j : U), extDerivT_mem_constX k n U (a j).prop⟩ :
              constX k n U) • g j = 0 := by
          rw [← hdt, ← Finset.add_sum_erase _ _ his]
          have hi0 : extDerivT k n U ((a i : U) * g i) = 0 := by
            rw [hai, Subfield.coe_one, one_mul, (mem_constT_iff k n U _).mp (hg i)]
          rw [hi0, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Derivation.leibniz, (mem_constT_iff k n U _).mp (hg j), smul_zero, zero_add,
            smul_eq_mul, mul_comm]
          rfl
        have herase_card : (s.erase i).card < m := by
          have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, his⟩
          rw [Finset.card_erase_of_mem his]; omega
        intro j hj
        by_cases hji : j = i
        · subst hji; rw [hai, Subfield.coe_one, Derivation.map_one_eq_zero]
        · have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
          have h0 := ih (s.erase i).card herase_card (s.erase i) rfl
            (fun j ↦ ⟨extDerivT k n U (a j : U), extDerivT_mem_constX k n U (a j).prop⟩)
            hdt' j hj'
          exact congrArg Subtype.val h0
      let aC : ι → constTX k n U := fun j ↦
        if hj : j ∈ s then
          ⟨(a j : U), (mem_constTX_iff k n U _).mpr
            ⟨(mem_constT_iff k n U _).mpr (hderiv_zero j hj), (a j).prop⟩⟩
        else 0
      have hsum_C : ∑ j ∈ s, aC j • g j = 0 := by
        rw [← hsum_a]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [aC, hj, Subfield.smul_def]
      have haCi : aC i = 0 := hind s aC hsum_C i his
      have : (a i : U) = 0 := by
        have := congrArg Subtype.val haCi
        simpa [aC, his] using this
      rw [hai, Subfield.coe_one] at this
      exact one_ne_zero this

/-- Monomials in `x₁, …, xₙ` viewed in `U`. -/
private def xMonU (α : Fin n →₀ ℕ) : U :=
  ∏ i : Fin n, (algebraMap (ParamRatFunc k n) U (varX k n i)) ^ (α i)

private lemma xMonU_mem_constT (α : Fin n →₀ ℕ) : xMonU k n U α ∈ constT k n U := by
  refine (constT k n U).prod_mem fun i _ ↦ (constT k n U).pow_mem ?_ _
  rw [mem_constT_iff, extDerivT_algebraMap, derivT_varX, map_zero]

omit [Algebra k U] [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] in
private lemma xMonU_add (α β : Fin n →₀ ℕ) :
    xMonU k n U (α + β) = xMonU k n U α * xMonU k n U β := by
  dsimp only [xMonU]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ by rw [Finsupp.add_apply, pow_add]

/-- Polynomial evaluation `C[x₁, …, xₙ] ↪ U`. -/
private def evalXPolyU : MvPolynomial (Fin n) (constTX k n U) →+* U :=
  MvPolynomial.eval₂Hom (constTX k n U).subtype
    (fun i ↦ algebraMap (ParamRatFunc k n) U (varX k n i))

private lemma evalXPolyU_eq_sum (p : MvPolynomial (Fin n) (constTX k n U)) :
    evalXPolyU k n U p = ∑ α ∈ p.support, (p.coeff α : U) * xMonU k n U α := by
  rw [evalXPolyU, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rfl

private lemma evalXPolyU_mem_constT (p : MvPolynomial (Fin n) (constTX k n U)) :
    evalXPolyU k n U p ∈ constT k n U := by
  rw [evalXPolyU_eq_sum]
  exact (constT k n U).sum_mem fun α _ ↦
    (constT k n U).mul_mem ((mem_constTX_iff k n U _).mp (p.coeff α).prop).1
      (xMonU_mem_constT k n U α)

/-- Extract the `x`-exponent `Fin n →₀ ℕ` of a monomial in `k[t, x₁, …, xₙ]`. -/
private def xExpOf (e : Option (Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ e (some i))

private lemma xExpOf_apply (e : Option (Fin n) →₀ ℕ) (i : Fin n) :
    xExpOf n e i = e (some i) := rfl

/-- The `k[t]`-polynomial coefficient of `x^β` in `p ∈ k[t, x₁, …, xₙ]`. -/
private def xPartPoly (p : ParamPoly k n) (β : Fin n →₀ ℕ) : Polynomial k :=
  ∑ e ∈ p.support.filter (fun e ↦ xExpOf n e = β), Polynomial.monomial (e none) (p.coeff e)

private lemma xPartPoly_coeff (p : ParamPoly k n) (β : Fin n →₀ ℕ) (m : ℕ) :
    (xPartPoly k n p β).coeff m =
      p.coeff (Finsupp.single none m + β.mapDomain some) := by
  classical
  let e₀ : Option (Fin n) →₀ ℕ := Finsupp.single none m + β.mapDomain some
  have he₀_none : e₀ none = m := by
    simp [e₀, Finsupp.mapDomain_of_notMem_range]
  have he₀_x : xExpOf n e₀ = β := by
    ext i
    rw [xExpOf_apply]
    simp [e₀, Finsupp.mapDomain_apply_of_injective (Option.some_injective (Fin n))]
  change Polynomial.lcoeff k m (xPartPoly k n p β) = _
  rw [xPartPoly, map_sum]
  have hterm : ∀ e ∈ p.support.filter (fun e ↦ xExpOf n e = β),
      Polynomial.lcoeff k m (Polynomial.monomial (e none) (p.coeff e)) =
        if e = e₀ then p.coeff e₀ else 0 := by
    intro e he
    have hex : xExpOf n e = β := (Finset.mem_filter.mp he).2
    change (Polynomial.monomial (e none) (p.coeff e)).coeff m = _
    rw [Polynomial.coeff_monomial]
    by_cases hme : e none = m
    · have hee₀ : e = e₀ := by
        ext v
        cases v with
        | none => rw [hme, he₀_none]
        | some i =>
          have h1 := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hex
          have h2 := congrArg (fun f : Fin n →₀ ℕ ↦ f i) he₀_x
          rw [xExpOf_apply] at h1 h2
          rw [h1, h2]
      subst hee₀; simp [hme]
    · have hne : e ≠ e₀ := fun h ↦ hme (by rw [h, he₀_none])
      simp [hme, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_filter] at hmem
    have hnot : e₀ ∉ p.support := fun h ↦ hmem ⟨h, he₀_x⟩
    exact (MvPolynomial.notMem_support_iff.mp hnot).symm

omit [Algebra k U] [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U] in
private lemma paramPoly_eq_sum_xPartPoly (p : ParamPoly k n) :
    algebraMap (ParamRatFunc k n) U (algebraMap (ParamPoly k n) (ParamRatFunc k n) p) =
      ∑ β ∈ p.support.image (xExpOf n),
        algebraMap (ParamRatFunc k n) U
          (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) (xPartPoly k n p β))) *
          xMonU k n U β := by
  classical
  have hmon : ∀ (e : Option (Fin n) →₀ ℕ) (c : k),
      algebraMap (ParamRatFunc k n) U
        (algebraMap (ParamPoly k n) (ParamRatFunc k n) (MvPolynomial.monomial e c)) =
      algebraMap (ParamRatFunc k n) U
        (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
          (Polynomial.monomial (e none) c))) * xMonU k n U (xExpOf n e) := by
    intro e c
    have h1 : MvPolynomial.monomial e c =
        MvPolynomial.C c * polyT k n ^ (e none) * ∏ i : Fin n, polyX k n i ^ (e (some i)) := by
      rw [MvPolynomial.monomial_eq, mul_assoc]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_option]
      simp [polyT_eq, polyX_eq]
    have h2 : ratFuncToParam k n
        (algebraMap (Polynomial k) (RatFunc k) (Polynomial.monomial (e none) c)) =
        algebraMap (ParamPoly k n) (ParamRatFunc k n)
          (MvPolynomial.C c * polyT k n ^ (e none)) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        ratFuncToParam_algebraMap_X, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k), AlgHom.commutes,
        IsScalarTower.algebraMap_apply k (ParamPoly k n) (ParamRatFunc k n),
        MvPolynomial.algebraMap_eq, map_mul, map_pow, varT_eq]
    rw [h1, map_mul, map_mul, h2, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, map_pow, ← varX_eq, xExpOf_apply]
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (fun e he ↦ Finset.mem_image_of_mem (xExpOf n) he)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [xPartPoly, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [hmon e (p.coeff e), (Finset.mem_filter.mp he).2]

/-- Clear polynomial denominators of an operator `P ∈ K⟨∂_t⟩`. -/
private lemma exists_clear_denom_diffOpK (P : DiffOpK k n) :
    ∃ (r : ParamPoly k n) (p : ℕ → ParamPoly k n),
      r ≠ 0 ∧
      (∀ i, (OreExtension.C (algebraMap (ParamPoly k n) (ParamRatFunc k n) r) * P).coeff i =
        algebraMap (ParamPoly k n) (ParamRatFunc k n) (p i)) := by
  classical
  have hfrac : ∀ i : ℕ, ∃ a b : ParamPoly k n, b ≠ 0 ∧
      P.coeff i = algebraMap (ParamPoly k n) (ParamRatFunc k n) a /
        algebraMap (ParamPoly k n) (ParamRatFunc k n) b := by
    intro i
    obtain ⟨a, b, hb, heq⟩ := IsFractionRing.div_surjective (A := ParamPoly k n) (P.coeff i)
    exact ⟨a, b, nonZeroDivisors.ne_zero hb, heq.symm⟩
  choose a b hb_ne hfrac_eq using hfrac
  let r : ParamPoly k n := ∏ i ∈ P.toFinsupp.support, b i
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb_ne i
  refine ⟨r, fun i ↦ if hi : i ∈ P.toFinsupp.support then
      a i * ∏ j ∈ P.toFinsupp.support.erase i, b j else 0, hr, fun i ↦ ?_⟩
  rw [OreExtension.coeff_C_mul]
  dsimp only
  split_ifs with hi
  · rw [hfrac_eq i]
    have hprod : r = b i * ∏ j ∈ P.toFinsupp.support.erase i, b j :=
      (Finset.mul_prod_erase P.toFinsupp.support b hi).symm
    have hbi_ne : algebraMap (ParamPoly k n) (ParamRatFunc k n) (b i) ≠ 0 := fun h ↦
      hb_ne i (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
        (h.trans (map_zero _).symm))
    rw [hprod, map_mul, map_mul]
    field_simp [hbi_ne]
  · have h0 : P.coeff i = 0 := by
      rw [OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hi
    rw [h0, mul_zero, map_zero]

/-- Expanding the action of a polynomial-coefficient operator `P'` on a finite `C_x`-linear
combination of `x`-monomials into a `C_x`-linear combination of `x`-monomials. -/
private lemma diffOpKApply_polyOp_xPoly_sum {P' : DiffOpK k n} {p : ℕ → ParamPoly k n}
    (hp : ∀ i, P'.coeff i = algebraMap (ParamPoly k n) (ParamRatFunc k n) (p i))
    (S : Finset (Fin n →₀ ℕ)) (w : (Fin n →₀ ℕ) → U) (hw : ∀ α ∈ S, w α ∈ constX k n U) :
    let d := opDeg k (ParamRatFunc k n) P'
    let allBeta : Finset (Fin n →₀ ℕ) :=
      (Finset.range (d + 1)).biUnion fun j ↦ (p j).support.image (xExpOf n)
    let allEta : Finset (Fin n →₀ ℕ) := S.biUnion fun α ↦ allBeta.image fun δ ↦ δ + α
    let coeffX (η : Fin n →₀ ℕ) : U :=
      ∑ α ∈ S, ∑ δ ∈ allBeta, if δ + α = η then
        ∑ j ∈ Finset.range (d + 1),
          algebraMap (ParamRatFunc k n) U
            (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
              (xPartPoly k n (p j) δ))) *
          (extDerivT k n U : U → U)^[j] (w α)
      else 0
    (∀ η, coeffX η ∈ constX k n U) ∧
    diffOpKApply k n U P' (∑ α ∈ S, xMonU k n U α * w α) =
      ∑ η ∈ allEta, coeffX η * xMonU k n U η := by
  classical
  intro d allBeta allEta coeffX
  refine ⟨fun η ↦ ?_, ?_⟩
  · refine (constX k n U).sum_mem fun α hα ↦ (constX k n U).sum_mem fun δ _ ↦ ?_
    split_ifs
    · refine (constX k n U).sum_mem fun j _ ↦ (constX k n U).mul_mem
        (ratFuncToParam_mem_constX k n U _) ?_
      have hαw := hw α hα
      clear * - hαw
      induction j with
      | zero => exact hαw
      | succ j ihj => rw [Function.iterate_succ_apply']; exact extDerivT_mem_constX k n U ihj
    · exact (constX k n U).zero_mem
  · rw [diffOpKApply_sum_right]
    have hstep1 : ∑ α ∈ S, diffOpKApply k n U P' (xMonU k n U α * w α) =
        ∑ α ∈ S, ∑ δ ∈ allBeta,
          (∑ j ∈ Finset.range (d + 1),
            algebraMap (ParamRatFunc k n) U
              (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                (xPartPoly k n (p j) δ))) *
            (extDerivT k n U : U → U)^[j] (w α)) * xMonU k n U (δ + α) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [diffOpKApply_apply_eq_sum]
      have hj_eq : ∀ j ∈ Finset.range (d + 1),
          algebraMap (ParamRatFunc k n) U (P'.coeff j) *
            (extDerivT k n U : U → U)^[j] (xMonU k n U α * w α) =
          ∑ δ ∈ allBeta,
            algebraMap (ParamRatFunc k n) U
              (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                (xPartPoly k n (p j) δ))) *
              (extDerivT k n U : U → U)^[j] (w α) * xMonU k n U (δ + α) := by
        intro j hj
        rw [hp j, paramPoly_eq_sum_xPartPoly k n U (p j),
          extDerivT_iterate_constT_mul k n U (xMonU_mem_constT k n U α), Finset.sum_mul]
        have hsub : (p j).support.image (xExpOf n) ⊆ allBeta := fun δ hδ ↦
          Finset.mem_biUnion.mpr ⟨j, hj, hδ⟩
        rw [← Finset.sum_subset hsub (fun δ _ hnot ↦ by
          have h0 : xPartPoly k n (p j) δ = 0 := by
            ext m; rw [Polynomial.coeff_zero, xPartPoly_coeff]
            by_contra hne
            apply hnot
            refine Finset.mem_image.mpr ⟨_, MvPolynomial.mem_support_iff.mpr hne, ?_⟩
            ext i; rw [xExpOf_apply]
            simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective (Fin n))]
          simp [h0])]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [xMonU_add]; ring
      rw [Finset.sum_congr rfl hj_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ ↦ by rw [Finset.sum_mul]
    rw [hstep1]
    have hstep2 : ∑ η ∈ allEta, coeffX η * xMonU k n U η =
        ∑ α ∈ S, ∑ δ ∈ allBeta, ∑ η ∈ allEta,
          (if δ + α = η then
            (∑ j ∈ Finset.range (d + 1),
              algebraMap (ParamRatFunc k n) U
                (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                  (xPartPoly k n (p j) δ))) *
              (extDerivT k n U : U → U)^[j] (w α)) * xMonU k n U η
          else 0) := by
      simp_rw [coeffX, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      split_ifs
      · rw [Finset.sum_mul]
      · simp
    rw [hstep2]
    refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun δ hδ ↦ ?_
    have hmem : δ + α ∈ allEta :=
      Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_image_of_mem _ hδ⟩
    rw [Finset.sum_ite_eq allEta (δ + α)]
    simp only [hmem, ↓reduceIte]

section CharZeroAnnihilation

variable [CharZero k]

private lemma evalXPolyU_injective : Function.Injective (evalXPolyU k n U) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [evalXPolyU_eq_sum] at hp
  have hind := linearIndependent_xMonomials_over_constTX k n U
  rw [linearIndependent_iff'] at hind
  apply MvPolynomial.ext
  intro α
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases hα : α ∈ p.support
  · exact hind p.support (fun β ↦ p.coeff β) (by simpa [Subfield.smul_def, xMonU] using hp) α hα
  · exact MvPolynomial.notMem_support_iff.mp hα

/-- The subfield `C(x₁, …, xₙ) ⊆ C_t ⊆ U`. -/
private def xFracSubfield : Subfield U where
  carrier := { u : U | ∃ p q : MvPolynomial (Fin n) (constTX k n U),
    q ≠ 0 ∧ u = evalXPolyU k n U p / evalXPolyU k n U q }
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    have h1 : evalXPolyU k n U q₁ ≠ 0 := fun h ↦
      hq₁ (evalXPolyU_injective k n U (h.trans (map_zero _).symm))
    have h2 : evalXPolyU k n U q₂ ≠ 0 := fun h ↦
      hq₂ (evalXPolyU_injective k n U (h.trans (map_zero _).symm))
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp [h1, h2]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  inv_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    by_cases hp : p = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hp]⟩
    · exact ⟨q, p, hp, by rw [inv_div]⟩

/-- Core lex-leading annihilation lemma for polynomial `x`-combinations of `C_x`-elements. -/
private lemma exists_ann_diffOpT_of_xPoly_sum (S : Finset (Fin n →₀ ℕ)) (w : (Fin n →₀ ℕ) → U)
    (hw : ∀ α ∈ S, w α ∈ constX k n U) {P : DiffOpK k n} (hP : P ≠ 0)
    (hPz : diffOpKApply k n U P (∑ α ∈ S, xMonU k n U α * w α) = 0) :
    ∃ L : DiffOpT k, L ≠ 0 ∧
      diffOpKApply k n U (embedOpT k n L) (∑ α ∈ S, xMonU k n U α * w α) = 0 := by
  classical
  induction hcard : S.card using Nat.strongRecOn generalizing S P with
  | ind m ih =>
    let S' := S.filter (fun α ↦ w α ≠ 0)
    have hsum_eq : ∑ α ∈ S, xMonU k n U α * w α = ∑ α ∈ S', xMonU k n U α * w α := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ ?_
      have h0 : w α = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hα, hne⟩)
      rw [h0, mul_zero]
    rw [hsum_eq] at hPz ⊢
    by_cases hS'empty : S' = ∅
    · rw [hS'empty, Finset.sum_empty]
      exact ⟨1, one_ne_zero, by rw [map_one, diffOpKApply_one]⟩
    · have hS'ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'empty
      obtain ⟨γ, hγS', hγmax⟩ := Finset.exists_max_image S' toLex hS'ne
      obtain ⟨r, p, hr, hp⟩ := exists_clear_denom_diffOpK k n P
      let P' := OreExtension.C (algebraMap (ParamPoly k n) (ParamRatFunc k n) r) * P
      have hr_rat_ne : algebraMap (ParamPoly k n) (ParamRatFunc k n) r ≠ 0 := fun h ↦
        hr (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
          (h.trans (map_zero _).symm))
      have hP'ne : P' ≠ 0 := uniDiffOp_mul_ne_zero k _ (oreC_ne_zero k hr_rat_ne) hP
      have hP'z : diffOpKApply k n U P' (∑ α ∈ S', xMonU k n U α * w α) = 0 := by
        dsimp only [P']
        rw [diffOpKApply_mul, hPz, diffOpKApply_zero_right]
      let d := opDeg k (ParamRatFunc k n) P'
      let allBeta : Finset (Fin n →₀ ℕ) :=
        (Finset.range (d + 1)).biUnion fun j ↦ (p j).support.image (xExpOf n)
      have hallBeta_ne : allBeta.Nonempty := by
        have hlc : P'.coeff d ≠ 0 := by
          rw [← opLC_eq]; exact (opLC_eq_zero_iff k _).not.mpr hP'ne
        have hpd_ne : p d ≠ 0 := by
          intro h0; apply hlc; rw [hp d, h0, map_zero]
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr
          (MvPolynomial.support_nonempty.mpr hpd_ne).ne_empty
        exact ⟨xExpOf n e, Finset.mem_biUnion.mpr
          ⟨d, Finset.mem_range.mpr (Nat.lt_succ_self d), Finset.mem_image_of_mem _ he⟩⟩
      obtain ⟨β, hβ_mem, hβmax⟩ := Finset.exists_max_image allBeta toLex hallBeta_ne
      let Ltop : DiffOpT k :=
        ∑ j ∈ Finset.range (d + 1),
          OreExtension.C (algebraMap (Polynomial k) (RatFunc k) (xPartPoly k n (p j) β)) *
            OreExtension.X ^ j
      have hLtop_coeff : ∀ j : ℕ, Ltop.coeff j =
          if j < d + 1 then algebraMap (Polynomial k) (RatFunc k) (xPartPoly k n (p j) β)
          else 0 := by
        intro j
        dsimp only [Ltop]
        rw [OreExtension.finsetSum_coeff]
        have ht : ∀ i ∈ Finset.range (d + 1),
            (OreExtension.C (algebraMap (Polynomial k) (RatFunc k) (xPartPoly k n (p i) β)) *
              (OreExtension.X : DiffOpT k) ^ i).coeff j =
              if i = j then algebraMap (Polynomial k) (RatFunc k) (xPartPoly k n (p j) β)
              else 0 := by
          intro i _
          rw [OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
          split_ifs with h
          · subst h; rfl
          · rfl
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
        simp only [Finset.mem_range]
      have hLtop_ne : Ltop ≠ 0 := by
        obtain ⟨j₀, hj₀r, hβj₀⟩ := Finset.mem_biUnion.mp hβ_mem
        obtain ⟨e₀, he₀, he₀x⟩ := Finset.mem_image.mp hβj₀
        intro h0
        have hc := congrArg (fun T : DiffOpT k ↦ T.coeff j₀) h0
        rw [OreExtension.coeff_zero, hLtop_coeff j₀] at hc
        simp only [Finset.mem_range.mp hj₀r, ↓reduceIte] at hc
        have hpoly0 : xPartPoly k n (p j₀) β = 0 :=
          FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k)
            (hc.trans (map_zero _).symm)
        have hpc := congrArg (fun q : Polynomial k ↦ q.coeff (e₀ none)) hpoly0
        rw [Polynomial.coeff_zero, xPartPoly_coeff] at hpc
        have heq : Finsupp.single none (e₀ none) + β.mapDomain some = e₀ := by
          ext v
          cases v with
          | none => simp [Finsupp.mapDomain_of_notMem_range]
          | some i =>
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add,
              Finsupp.mapDomain_apply_of_injective (Option.some_injective (Fin n)), ← he₀x,
              xExpOf_apply]
        rw [heq] at hpc
        exact MvPolynomial.mem_support_iff.mp he₀ hpc
      have hexp := diffOpKApply_polyOp_xPoly_sum k n U hp S' w
        (fun α hα ↦ hw α (Finset.mem_filter.mp hα).1)
      let allEta : Finset (Fin n →₀ ℕ) := S'.biUnion fun α ↦ allBeta.image fun δ ↦ δ + α
      let coeffX (η : Fin n →₀ ℕ) : U :=
        ∑ α ∈ S', ∑ δ ∈ allBeta, if δ + α = η then
          ∑ j ∈ Finset.range (d + 1),
            algebraMap (ParamRatFunc k n) U
              (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                (xPartPoly k n (p j) δ))) *
            (extDerivT k n U : U → U)^[j] (w α)
        else 0
      have hcoeffX_mem : ∀ η, coeffX η ∈ constX k n U := hexp.1
      have hP'exp : diffOpKApply k n U P' (∑ α ∈ S', xMonU k n U α * w α) =
          ∑ η ∈ allEta, coeffX η * xMonU k n U η := hexp.2
      rw [hP'exp] at hP'z
      have hindX : LinearIndependent (constX k n U) (xMonU k n U) :=
        linearIndependent_constT_over_constX k n U (xMonU_mem_constT k n U)
          (linearIndependent_xMonomials_over_constTX k n U)
      have hβγ_mem : β + γ ∈ allEta :=
        Finset.mem_biUnion.mpr ⟨γ, hγS', Finset.mem_image_of_mem _ hβ_mem⟩
      have htop0 : coeffX (β + γ) = 0 := by
        have h0 := (linearIndependent_iff'.mp hindX) allEta
          (fun η ↦ ⟨coeffX η, hcoeffX_mem η⟩)
          (by simpa [Subfield.smul_def] using hP'z) (β + γ) hβγ_mem
        exact congrArg Subtype.val h0
      have hlex_eq : ∀ α ∈ S', ∀ δ ∈ allBeta, δ + α = β + γ → δ = β ∧ α = γ := by
        intro α hα δ hδ heq
        have hαle : toLex α ≤ toLex γ := hγmax α hα
        have hδle : toLex δ ≤ toLex β := hβmax δ hδ
        have hsum_lex : toLex δ + toLex α = toLex β + toLex γ := by
          change toLex (δ + α) = toLex (β + γ); rw [heq]
        have h1 : toLex δ = toLex β := by
          by_contra hne
          have hlt : toLex δ < toLex β := lt_of_le_of_ne hδle hne
          exact ne_of_lt (add_lt_add_of_lt_of_le hlt hαle) hsum_lex
        have h2 : toLex α = toLex γ := by
          rw [h1] at hsum_lex
          exact add_left_cancel hsum_lex
        exact ⟨toLex.injective h1, toLex.injective h2⟩
      have hLtop_wγ : diffOpKApply k n U (embedOpT k n Ltop) (w γ) = 0 := by
        have hLtop_deg : opDeg k (RatFunc k) Ltop ≤ d := by
          rw [opDeg_le_iff]
          intro j hj
          rw [hLtop_coeff j]
          simp only [show ¬(j < d + 1) by omega, ↓reduceIte]
        rw [diffOpKApply_apply_eq_sum, embedOpT_opDeg]
        have hsum_d : ∑ j ∈ Finset.range (opDeg k (RatFunc k) Ltop + 1),
            algebraMap (ParamRatFunc k n) U ((embedOpT k n Ltop).coeff j) *
              (extDerivT k n U : U → U)^[j] (w γ) =
            ∑ j ∈ Finset.range (d + 1),
              algebraMap (ParamRatFunc k n) U
                (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                  (xPartPoly k n (p j) β))) *
                (extDerivT k n U : U → U)^[j] (w γ) := by
          have hsub : Finset.range (opDeg k (RatFunc k) Ltop + 1) ⊆ Finset.range (d + 1) :=
            Finset.range_mono (Nat.succ_le_succ hLtop_deg)
          calc
            ∑ j ∈ Finset.range (opDeg k (RatFunc k) Ltop + 1),
                algebraMap (ParamRatFunc k n) U ((embedOpT k n Ltop).coeff j) *
                  (extDerivT k n U : U → U)^[j] (w γ)
              = ∑ j ∈ Finset.range (d + 1),
                  algebraMap (ParamRatFunc k n) U ((embedOpT k n Ltop).coeff j) *
                    (extDerivT k n U : U → U)^[j] (w γ) :=
                Finset.sum_subset hsub fun j _ hnot ↦ by
                  rw [embedOpT_coeff, coeff_eq_zero_of_opDeg_lt k (RatFunc k) (by
                    rw [Finset.mem_range] at hnot; omega), map_zero, map_zero, zero_mul]
            _ = _ :=
                Finset.sum_congr rfl fun j hj ↦ by
                  rw [embedOpT_coeff, hLtop_coeff j]
                  simp only [Finset.mem_range.mp hj, ↓reduceIte]
        rw [hsum_d, ← htop0]
        dsimp only [coeffX]
        have hterm1 : ∀ α ∈ S',
            (∑ δ ∈ allBeta, if δ + α = β + γ then
              ∑ j ∈ Finset.range (d + 1),
                algebraMap (ParamRatFunc k n) U
                  (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                    (xPartPoly k n (p j) δ))) *
                  (extDerivT k n U : U → U)^[j] (w α)
            else 0) =
            if α = γ then
              ∑ j ∈ Finset.range (d + 1),
                algebraMap (ParamRatFunc k n) U
                  (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                    (xPartPoly k n (p j) β))) *
                  (extDerivT k n U : U → U)^[j] (w γ)
            else 0 := by
          intro α hα
          by_cases hαγ : α = γ
          · subst hαγ
            simp only [↓reduceIte]
            have hterm2 : ∀ δ ∈ allBeta,
                (if δ + α = β + α then
                  ∑ j ∈ Finset.range (d + 1),
                    algebraMap (ParamRatFunc k n) U
                      (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                        (xPartPoly k n (p j) δ))) *
                      (extDerivT k n U : U → U)^[j] (w α)
                else 0) =
                if δ = β then
                  ∑ j ∈ Finset.range (d + 1),
                    algebraMap (ParamRatFunc k n) U
                      (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k)
                        (xPartPoly k n (p j) β))) *
                      (extDerivT k n U : U → U)^[j] (w α)
                else 0 := by
              intro δ hδ
              by_cases hδβ : δ = β
              · subst hδβ; simp
              · have hne : δ + α ≠ β + α := fun h ↦ hδβ (add_right_cancel h)
                simp [hδβ, hne]
            rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq' allBeta β]
            simp only [hβ_mem, ↓reduceIte]
          · simp only [hαγ, ↓reduceIte]
            refine Finset.sum_eq_zero fun δ hδ ↦ ?_
            have hne : δ + α ≠ β + γ := fun h ↦ hαγ (hlex_eq α hα δ hδ h).2
            simp [hne]
        rw [Finset.sum_congr rfl hterm1, Finset.sum_ite_eq' S' γ]
        simp only [hγS', ↓reduceIte]
      have hLtop_term : diffOpKApply k n U (embedOpT k n Ltop) (xMonU k n U γ * w γ) = 0 := by
        rw [diffOpKApply_constT_mul k n U _ (xMonU_mem_constT k n U γ), hLtop_wγ, mul_zero]
      let P₂ := lclm k (ParamRatFunc k n) P (embedOpT k n Ltop)
      have hLtop_emb_ne : embedOpT k n Ltop ≠ 0 := (embedOpT_eq_zero_iff k n Ltop).not.mpr hLtop_ne
      have hP₂spec := (isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hP hLtop_emb_ne)
      have hP₂ne : P₂ ≠ 0 := isMonicOp_ne_zero k _ hP₂spec.1
      have hP₂_all : diffOpKApply k n U P₂ (∑ α ∈ S', xMonU k n U α * w α) = 0 :=
        (mem_solSpace_iff k n U P₂ _).mp
          (solSpace_mono_of_rightDivides k n U hP₂spec.2.1 ((mem_solSpace_iff k n U P _).mpr hPz))
      have hP₂_top : diffOpKApply k n U P₂ (xMonU k n U γ * w γ) = 0 :=
        (mem_solSpace_iff k n U P₂ _).mp
          (solSpace_mono_of_rightDivides k n U hP₂spec.2.2.1
            ((mem_solSpace_iff k n U _ _).mpr hLtop_term))
      have hP₂_rem : diffOpKApply k n U P₂ (∑ α ∈ S'.erase γ, xMonU k n U α * w α) = 0 := by
        have hsplit : ∑ α ∈ S', xMonU k n U α * w α =
            xMonU k n U γ * w γ + ∑ α ∈ S'.erase γ, xMonU k n U α * w α :=
          (Finset.add_sum_erase S' (fun α ↦ xMonU k n U α * w α) hγS').symm
        rw [hsplit, diffOpKApply_add_right, hP₂_top, zero_add] at hP₂_all
        exact hP₂_all
      have hcard_lt : (S'.erase γ).card < m := by
        have hle : S'.card ≤ S.card := Finset.card_filter_le _ _
        have hpos : 0 < S'.card := Finset.card_pos.mpr hS'ne
        rw [Finset.card_erase_of_mem hγS']
        omega
      obtain ⟨L', hL'ne, hL'z⟩ := ih (S'.erase γ).card hcard_lt (S'.erase γ)
        (fun α hα ↦ hw α (Finset.mem_filter.mp (Finset.mem_of_mem_erase hα)).1) hP₂ne hP₂_rem rfl
      let L := lclm k (RatFunc k) Ltop L'
      have hLspec := (isLclm_iff k _).mp (lclm_spec k (RatFunc k) hLtop_ne hL'ne)
      have hLne : L ≠ 0 := isMonicOp_ne_zero k _ hLspec.1
      refine ⟨L, hLne, ?_⟩
      rw [← Finset.add_sum_erase S' (fun α ↦ xMonU k n U α * w α) hγS', diffOpKApply_add_right]
      have hL_top : diffOpKApply k n U (embedOpT k n L) (xMonU k n U γ * w γ) = 0 := by
        rcases (rightDivides_iff k _).mp hLspec.2.1 with ⟨A, hA⟩
        dsimp only [L]
        rw [hA, map_mul, diffOpKApply_mul, hLtop_term, diffOpKApply_zero_right]
      have hL_rem : diffOpKApply k n U (embedOpT k n L)
          (∑ α ∈ S'.erase γ, xMonU k n U α * w α) = 0 := by
        rcases (rightDivides_iff k _).mp hLspec.2.2.1 with ⟨B, hB⟩
        dsimp only [L]
        rw [hB, map_mul, diffOpKApply_mul, hL'z, diffOpKApply_zero_right]
      rw [hL_top, hL_rem, add_zero]

/-- Any semisplit solution of a nonzero operator `P ∈ K⟨∂_t⟩` is annihilated by a nonzero
operator in `k(t)⟨∂_t⟩`. -/
theorem exists_ann_diffOpT_of_isSemisplit {P : DiffOpK k n} (hP : P ≠ 0) {y : U}
    (hPy : diffOpKApply k n U P y = 0) (hy : IsSemisplit k n U y) :
    ∃ L : DiffOpT k, L ≠ 0 ∧ diffOpKApply k n U (embedOpT k n L) y = 0 := by
  classical
  rcases (isSemisplit_iff k n U y).mp hy with ⟨s, g, h, hg, hh, rfl⟩
  let F := xFracSubfield k n U
  let gSub : Fin s → U := g
  have hex := exists_linearIndependent F (Set.range gSub)
  obtain ⟨B, hBsub, hBspan, hBind⟩ := hex
  have hBfin : B.Finite := (Set.finite_range gSub).subset hBsub
  let bFin := hBfin.toFinset
  have hb_mem_constT : ∀ b ∈ bFin, b ∈ constT k n U := by
    intro b hb
    obtain ⟨i, rfl⟩ := hBsub (hBfin.mem_toFinset.mp hb)
    exact hg i
  have hg_in_span : ∀ i : Fin s, g i ∈ Submodule.span F (bFin : Set U) := by
    intro i
    have h1 : g i ∈ Submodule.span F (Set.range gSub) := Submodule.subset_span ⟨i, rfl⟩
    rw [← hBspan, show B = (bFin : Set U) by ext x; simp [bFin]] at h1
    exact h1
  have hcomb : ∀ i : Fin s, ∃ f : bFin → F, g i = ∑ b : bFin, (f b : U) * (b : U) := by
    intro i
    have h1 := hg_in_span i
    rw [show (bFin : Set U) = Set.range (fun b : bFin ↦ (b : U)) by ext x; simp,
      Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨f, hf⟩ := h1
    exact ⟨f, by simpa [Subfield.smul_def] using hf.symm⟩
  choose f hf_eq using hcomb
  have hfrac : ∀ (i : Fin s) (b : bFin),
      ∃ p q : MvPolynomial (Fin n) (constTX k n U),
        q ≠ 0 ∧ (f i b : U) = evalXPolyU k n U p / evalXPolyU k n U q :=
    fun i b ↦ (f i b).prop
  choose p q hq_ne hfrac_eq using hfrac
  let Dpoly : MvPolynomial (Fin n) (constTX k n U) :=
    ∏ i : Fin s, ∏ b : bFin, q i b
  have hDpoly_ne : Dpoly ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun b _ ↦ hq_ne i b
  let D : U := evalXPolyU k n U Dpoly
  have hD_ne : D ≠ 0 := fun h0 ↦ hDpoly_ne (evalXPolyU_injective k n U (h0.trans (map_zero _).symm))
  have hD_constT : D ∈ constT k n U := evalXPolyU_mem_constT k n U Dpoly
  have hDf_poly : ∀ (i : Fin s) (b : bFin),
      ∃ Fpoly : MvPolynomial (Fin n) (constTX k n U),
        D * (f i b : U) = evalXPolyU k n U Fpoly := by
    intro i b
    have hdvd : q i b ∣ Dpoly := dvd_trans
      (Finset.dvd_prod_of_mem (q i) (Finset.mem_univ b))
      (Finset.dvd_prod_of_mem (fun j ↦ ∏ c : bFin, q j c) (Finset.mem_univ i))
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨p i b * m, ?_⟩
    have hqU : evalXPolyU k n U (q i b) ≠ 0 := fun h0 ↦
      hq_ne i b (evalXPolyU_injective k n U (h0.trans (map_zero _).symm))
    rw [hfrac_eq i b, show D = evalXPolyU k n U (q i b * m) by rw [← hm], map_mul, map_mul]
    field_simp [hqU]
  choose Fpoly hFpoly using hDf_poly
  let z : bFin → U := fun b ↦ ∑ i : Fin s, evalXPolyU k n U (Fpoly i b) * h i
  have hDy : D * ∑ i : Fin s, g i * h i = ∑ b : bFin, (b : U) * z b := by
    rw [Finset.mul_sum]
    have h1 : ∑ i : Fin s, D * (g i * h i) =
        ∑ i : Fin s, ∑ b : bFin, (b : U) * (evalXPolyU k n U (Fpoly i b) * h i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hf_eq i, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hFpoly i b]; ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum]
  let S_b (b : bFin) : Finset (Fin n →₀ ℕ) :=
    Finset.univ.biUnion fun i : Fin s ↦ (Fpoly i b).support
  let w_b (b : bFin) (α : Fin n →₀ ℕ) : U :=
    ∑ i : Fin s, ((Fpoly i b).coeff α : U) * h i
  have hw_b_mem : ∀ (b : bFin) (α : Fin n →₀ ℕ), w_b b α ∈ constX k n U := fun b α ↦
    (constX k n U).sum_mem fun i _ ↦
      (constX k n U).mul_mem ((mem_constTX_iff k n U _).mp ((Fpoly i b).coeff α).prop).2 (hh i)
  have hz_eq : ∀ b : bFin, z b = ∑ α ∈ S_b b, xMonU k n U α * w_b b α := by
    intro b
    dsimp only [z, w_b]
    have h1 : ∀ i : Fin s, evalXPolyU k n U (Fpoly i b) * h i =
        ∑ α ∈ S_b b, xMonU k n U α * (((Fpoly i b).coeff α : U) * h i) := by
      intro i
      rw [evalXPolyU_eq_sum, Finset.sum_mul]
      have hsub : (Fpoly i b).support ⊆ S_b b := fun α hα ↦
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hα⟩
      rw [← Finset.sum_subset hsub (fun α _ hnot ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hnot, Subfield.coe_zero, zero_mul, mul_zero])]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ by rw [Finset.mul_sum]
  obtain ⟨rP, pP, hrP, hpP⟩ := exists_clear_denom_diffOpK k n P
  let P' := OreExtension.C (algebraMap (ParamPoly k n) (ParamRatFunc k n) rP) * P
  have hrP_rat : algebraMap (ParamPoly k n) (ParamRatFunc k n) rP ≠ 0 := fun h0 ↦
    hrP (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n)
      (h0.trans (map_zero _).symm))
  have hP'Dy : diffOpKApply k n U P' (D * ∑ i : Fin s, g i * h i) = 0 := by
    rw [diffOpKApply_constT_mul k n U P' hD_constT, diffOpKApply_mul, hPy,
      diffOpKApply_zero_right, mul_zero]
  rw [hDy, diffOpKApply_sum_right] at hP'Dy
  have hPz_zero : ∀ b : bFin, diffOpKApply k n U P (z b) = 0 := by
    have hP'zb_poly : ∀ b : bFin,
        ∃ (E : Finset (Fin n →₀ ℕ)) (cX : (Fin n →₀ ℕ) → U),
          (∀ η ∈ E, cX η ∈ constX k n U) ∧
          diffOpKApply k n U P' (z b) = ∑ η ∈ E, cX η * xMonU k n U η := by
      intro b
      have hexp := diffOpKApply_polyOp_xPoly_sum k n U hpP (S_b b) (w_b b)
        (fun α _ ↦ hw_b_mem b α)
      dsimp only at hexp
      exact ⟨_, _, fun η _ ↦ hexp.1 η, by rw [hz_eq b]; exact hexp.2⟩
    choose E cX hcX hP'zb_eq using hP'zb_poly
    have hind_bx_TX : LinearIndependent (constTX k n U)
        (fun p : bFin × (Fin n →₀ ℕ) ↦ (p.1 : U) * xMonU k n U p.2) := by
      rw [linearIndependent_iff']
      intro T a hsum p hp
      let sB : Finset bFin := T.image Prod.fst
      let sE (b : bFin) : Finset (Fin n →₀ ℕ) := (T.filter (fun q ↦ q.1 = b)).image Prod.snd
      let coeffF (b : bFin) : F :=
        ⟨∑ η ∈ sE b, (if (b, η) ∈ T then (a (b, η) : U) else 0) * xMonU k n U η, by
          refine ⟨∑ η ∈ sE b, if (b, η) ∈ T then MvPolynomial.monomial η (a (b, η)) else 0,
            1, one_ne_zero, ?_⟩
          rw [map_one, div_one, map_sum]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          split_ifs
          · rw [evalXPolyU, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
            rfl
          · simp⟩
      have hsumB : ∑ b ∈ sB, coeffF b • (b : U) = 0 := by
        rw [← hsum]
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
          (fun q hq ↦ Finset.mem_image_of_mem Prod.fst hq)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        change (∑ η ∈ sE b, (if (b, η) ∈ T then (a (b, η) : U) else 0) * xMonU k n U η) *
          (b : U) = _
        rw [Finset.sum_mul]
        refine Finset.sum_nbij' (fun η ↦ (b, η)) Prod.snd ?_ ?_ ?_ ?_ ?_
        · intro η hη
          obtain ⟨⟨b', η'⟩, hmem, rfl⟩ := Finset.mem_image.mp hη
          have hb' : b' = b := (Finset.mem_filter.mp hmem).2
          subst hb'; exact hmem
        · intro q hq; exact Finset.mem_image_of_mem Prod.snd hq
        · intro _ _; rfl
        · intro q hq; exact Prod.ext (Finset.mem_filter.mp hq).2.symm rfl
        · intro η hη
          obtain ⟨⟨b', η'⟩, hmem, rfl⟩ := Finset.mem_image.mp hη
          have hb' : b' = b := (Finset.mem_filter.mp hmem).2
          subst hb'
          simp only [(Finset.mem_filter.mp hmem).1, ↓reduceIte, Subfield.smul_def, smul_eq_mul]
          ring
      have hBind' : LinearIndependent F (fun b : bFin ↦ (b : U)) :=
        hBind.comp (fun b : bFin ↦ ⟨b.val, hBfin.mem_toFinset.mp b.prop⟩)
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → U) h))
      have hcb0 : coeffF p.1 = 0 :=
        (linearIndependent_iff'.mp hBind') sB coeffF hsumB p.1
          (Finset.mem_image_of_mem Prod.fst hp)
      have hcb_val : ∑ η ∈ sE p.1,
          (if (p.1, η) ∈ T then a (p.1, η) else 0) • xMonU k n U η = 0 := by
        have := congrArg Subtype.val hcb0
        simpa [coeffF, Subfield.smul_def] using this
      have ha0 := (linearIndependent_iff'.mp (linearIndependent_xMonomials_over_constTX k n U))
        (sE p.1) (fun η ↦ if (p.1, η) ∈ T then a (p.1, η) else 0) hcb_val p.2
        (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hp, rfl⟩))
      simpa [hp] using ha0
    have hind_bx_X : LinearIndependent (constX k n U)
        (fun p : bFin × (Fin n →₀ ℕ) ↦ (p.1 : U) * xMonU k n U p.2) :=
      linearIndependent_constT_over_constX k n U
        (fun p ↦ (constT k n U).mul_mem (hb_mem_constT p.1.val p.1.prop)
          (xMonU_mem_constT k n U p.2)) hind_bx_TX
    let T : Finset (bFin × (Fin n →₀ ℕ)) :=
      Finset.univ.biUnion fun b : bFin ↦ (E b).image fun η ↦ (b, η)
    have hsumT : ∑ q ∈ T,
        (⟨if hq : q.2 ∈ E q.1 then cX q.1 q.2 else 0, by
          split_ifs with hq
          · exact hcX q.1 q.2 hq
          · exact (constX k n U).zero_mem⟩ : constX k n U) •
          ((q.1 : U) * xMonU k n U q.2) = 0 := by
      trans (∑ b : bFin, diffOpKApply k n U P' ((b : U) * z b))
      · have hdisj : ((Finset.univ : Finset bFin) : Set bFin).PairwiseDisjoint
            (fun b ↦ (E b).image fun η ↦ (b, η)) := by
          intro b₁ _ b₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro q h₁ h₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h₂
          exact hne (Prod.mk.inj h2).1.symm
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [diffOpKApply_constT_mul k n U P' (hb_mem_constT b.val b.prop), hP'zb_eq b,
          Finset.mul_sum, Finset.sum_image (fun η₁ _ η₂ _ h ↦ (Prod.mk.inj h).2)]
        refine Finset.sum_congr rfl fun η hη ↦ ?_
        simp only [hη, ↓reduceDIte, Subfield.smul_def, smul_eq_mul]
        ring
      · exact hP'Dy
    intro b
    have hP'zb0 : diffOpKApply k n U P' (z b) = 0 := by
      rw [hP'zb_eq b]
      refine Finset.sum_eq_zero fun η hη ↦ ?_
      have hmem : (b, η) ∈ T :=
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_image_of_mem _ hη⟩
      have h0 := congrArg Subtype.val
        ((linearIndependent_iff'.mp hind_bx_X) T _ hsumT (b, η) hmem)
      simp only [hη, ↓reduceDIte, ZeroMemClass.coe_zero] at h0
      rw [h0, zero_mul]
    dsimp only [P'] at hP'zb0
    rw [diffOpKApply_mul, diffOpKApply_C] at hP'zb0
    have hrPU : algebraMap (ParamRatFunc k n) U
        (algebraMap (ParamPoly k n) (ParamRatFunc k n) rP) ≠ 0 := fun h0 ↦
      hrP_rat ((algebraMap (ParamRatFunc k n) U).injective (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hP'zb0).resolve_left hrPU
  have hann_b : ∀ b : bFin, ∃ L : DiffOpT k, L ≠ 0 ∧
      diffOpKApply k n U (embedOpT k n L) (z b) = 0 := fun b ↦ by
    have h1 := exists_ann_diffOpT_of_xPoly_sum k n U (S_b b) (w_b b)
      (fun α _ ↦ hw_b_mem b α) hP (by rw [← hz_eq b]; exact hPz_zero b)
    simpa only [← hz_eq b] using h1
  choose Lb hLb_ne hLb_z using hann_b
  let S_L : Finset (DiffOpT k) := Finset.univ.image Lb
  have hSL_ne : ∀ M ∈ S_L, M ≠ 0 := by
    intro M hM
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hM
    exact hLb_ne b
  let L := lclmFinset k (RatFunc k) S_L
  have hLne : L ≠ 0 := isMonicOp_ne_zero k _ (lclmFinset_isMonicOp k (RatFunc k) hSL_ne)
  refine ⟨L, hLne, ?_⟩
  have hDL : D * diffOpKApply k n U (embedOpT k n L) (∑ i : Fin s, g i * h i) = 0 := by
    rw [← diffOpKApply_constT_mul k n U _ hD_constT, hDy, diffOpKApply_sum_right]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [diffOpKApply_constT_mul k n U _ (hb_mem_constT b.val b.prop)]
    have hdvd : RightDivides k (RatFunc k) (Lb b) L :=
      rightDivides_lclmFinset k (RatFunc k) hSL_ne (Finset.mem_image_of_mem Lb (Finset.mem_univ b))
    rcases (rightDivides_iff k _).mp hdvd with ⟨A, hA⟩
    rw [hA, map_mul, diffOpKApply_mul, hLb_z b, diffOpKApply_zero_right, mul_zero]
  exact (mul_eq_zero.mp hDL).resolve_left hD_ne

/-- **Sharp Repaired Corollary `COR:solutions`** (`main.tex:524-542`):
A nonzero operator `P ∈ K⟨∂_t⟩` is `(x, t)`-separable if and only if every solution of `P(y) = 0`
in a linearly differentially closed extension `U` is semisplit. -/
theorem cor_solutions [LinearlyDiffClosed k n U] {P : DiffOpK k n} (hP : P ≠ 0) :
    IsSeparableOp k n P ↔ ∀ y ∈ solSpace k n U P, IsSemisplit k n U y := by
  constructor
  · intro hsep y hy
    rcases (isSeparableOp_iff k n).mp hsep with ⟨_, L, hLne, hPL⟩
    obtain ⟨v, hvx, _, _, hspan⟩ := solutions_lemma k n U hLne
    obtain ⟨c, hc⟩ := hspan y (solSpace_mono_of_rightDivides k n U hPL hy)
    exact (isSemisplit_iff k n U y).mpr
      ⟨opDeg k (RatFunc k) L, fun i ↦ (c i : U), v, fun i ↦ (c i).prop, hvx, hc⟩
  · intro hall
    classical
    obtain ⟨v, hv, _, hspan⟩ := exists_solSpace_basis k n U hP
    have hann : ∀ i : Fin (opDeg k (ParamRatFunc k n) P),
        ∃ L : DiffOpT k, L ≠ 0 ∧ diffOpKApply k n U (embedOpT k n L) (v i) = 0 :=
      fun i ↦ exists_ann_diffOpT_of_isSemisplit k n U hP
        ((mem_solSpace_iff k n U P (v i)).mp (hv i)) (hall (v i) (hv i))
    choose Li hLi_ne hLi_z using hann
    let S : Finset (DiffOpT k) := Finset.univ.image Li
    have hSne : ∀ M ∈ S, M ≠ 0 := by
      intro M hM; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hM; exact hLi_ne i
    let L := lclmFinset k (RatFunc k) S
    have hLne : L ≠ 0 := isMonicOp_ne_zero k _ (lclmFinset_isMonicOp k (RatFunc k) hSne)
    have hle : solSpace k n U P ≤ solSpace k n U (embedOpT k n L) := by
      intro y hy
      obtain ⟨c, rfl⟩ := hspan y hy
      rw [mem_solSpace_iff, diffOpKApply_sum_right]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [diffOpKApply_constT_mul k n U _ (c i).prop]
      have hdvd : RightDivides k (RatFunc k) (Li i) L :=
        rightDivides_lclmFinset k (RatFunc k) hSne (Finset.mem_image_of_mem Li (Finset.mem_univ i))
      rcases (rightDivides_iff k _).mp hdvd with ⟨A, hA⟩
      rw [hA, map_mul, diffOpKApply_mul, hLi_z i, diffOpKApply_zero_right, mul_zero]
    exact (isSeparableOp_iff k n).mpr
      ⟨hP, L, hLne, (solSpace_le_iff_rightDivides k n U hP).mp hle⟩

end CharZeroAnnihilation

end SemisplitAnnihilation

section CriterionAndComposition

variable (k : Type*) [Field k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

/-- If `Ptilde` is the transformation of `P` by `Q`, then `Q` maps `solSpace P` into
`solSpace Ptilde`. -/
theorem diffOpKApply_maps_solSpace_of_isTransformation {P Q Ptilde : DiffOpK k n}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (ht : IsTransformation k (ParamRatFunc k n) P Q Ptilde)
    {y : U} (hy : y ∈ solSpace k n U P) :
    diffOpKApply k n U Q y ∈ solSpace k n U Ptilde := by
  rcases (isTransformation_iff k _).mp ht with ⟨_, c, _, heq⟩
  rw [mem_solSpace_iff]
  have h1 : diffOpKApply k n U (Ptilde * Q) y =
      algebraMap (ParamRatFunc k n) U c *
        diffOpKApply k n U (lclm k (ParamRatFunc k n) P Q) y := by
    rw [heq, diffOpKApply_mul, diffOpKApply_C]
  have hM := (isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hP hQ)
  have hMy : diffOpKApply k n U (lclm k (ParamRatFunc k n) P Q) y = 0 :=
    (mem_solSpace_iff k n U _ y).mp (solSpace_mono_of_rightDivides k n U hM.2.1 hy)
  rw [diffOpKApply_mul] at h1
  rw [h1, hMy, mul_zero]

/-- If `Ptilde` is similar to `P` by `Q`, then `Q` maps any `C_t`-basis of `solSpace P` to a
`C_t`-basis of `solSpace Ptilde` (`main.tex:673-680`). -/
theorem isSimilarBy_maps_solSpace_basis
    {Ptilde P Q : DiffOpK k n}
    (hP : IsMonicOp k (ParamRatFunc k n) P)
    (hsim : IsSimilarBy k (ParamRatFunc k n) Ptilde P Q)
    {v : Fin (opDeg k (ParamRatFunc k n) P) → U}
    (hv : ∀ i, v i ∈ solSpace k n U P) (hind : LinearIndependent (constT k n U) v) :
    (∀ i, diffOpKApply k n U Q (v i) ∈ solSpace k n U Ptilde) ∧
      LinearIndependent (constT k n U) (fun i ↦ diffOpKApply k n U Q (v i)) ∧
      (∀ y ∈ solSpace k n U Ptilde,
        ∃ c : Fin (opDeg k (ParamRatFunc k n) P) → constT k n U,
          y = ∑ i, (c i : U) * diffOpKApply k n U Q (v i)) := by
  rcases (isSimilarBy_iff k _).mp hsim with ⟨hQne, hg1, ht⟩
  have hPne : P ≠ 0 := isMonicOp_ne_zero k _ hP
  have ht' := (isTransformation_iff k _).mp ht
  have hPt_ne : Ptilde ≠ 0 := isMonicOp_ne_zero k _ ht'.1
  have hmaps : ∀ i, diffOpKApply k n U Q (v i) ∈ solSpace k n U Ptilde :=
    fun i ↦ diffOpKApply_maps_solSpace_of_isTransformation k n U hPne hQne ht (hv i)
  have hQind : LinearIndependent (constT k n U) (fun i ↦ diffOpKApply k n U Q (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let y : U := ∑ i, (g i : U) * v i
    have hyP : diffOpKApply k n U P y = 0 := by
      dsimp only [y]
      rw [diffOpKApply_sum_right]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [diffOpKApply_constT_mul k n U P (g i).prop,
          (mem_solSpace_iff k n U P (v i)).mp (hv i), mul_zero]
    have hyQ : diffOpKApply k n U Q y = 0 := by
      dsimp only [y]
      rw [diffOpKApply_sum_right]
      have h1 : ∑ i, diffOpKApply k n U Q ((g i : U) * v i) =
          ∑ i, g i • diffOpKApply k n U Q (v i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [diffOpKApply_constT_mul k n U Q (g i).prop]; rfl
      rw [h1, hg]
    obtain ⟨A, B, hAB⟩ := (gcrd_eq_one_iff k _ (Or.inl hPne)).mp hg1
    have hy0 : y = 0 := by
      have := congrArg (fun T ↦ diffOpKApply k n U T y) hAB
      rw [diffOpKApply_add_left, diffOpKApply_mul, diffOpKApply_mul, hyP, hyQ,
        diffOpKApply_zero_right, diffOpKApply_zero_right, add_zero, diffOpKApply_one] at this
      exact this.symm
    exact Fintype.linearIndependent_iff.mp hind g (by simpa [y, Subfield.smul_def] using hy0)
  have hdeg_eq : opDeg k (ParamRatFunc k n) Ptilde = opDeg k (ParamRatFunc k n) P :=
    opDeg_eq_of_isSimilar k _ hPne ((isSimilar_iff k _).mpr ⟨Q, hsim⟩)
  refine ⟨hmaps, hQind, fun y hy ↦ ?_⟩
  obtain ⟨c₀, hc₀⟩ := solSpace_span_of_linearIndependent k n U hPt_ne
    (v := fun i ↦ diffOpKApply k n U Q (v (i.cast hdeg_eq)))
    (fun i ↦ hmaps _) (hQind.comp (Fin.cast hdeg_eq) (Fin.cast_injective hdeg_eq)) hy
  refine ⟨fun i ↦ c₀ (i.cast hdeg_eq.symm), ?_⟩
  rw [hc₀]
  exact (Equiv.sum_comp (finCongr hdeg_eq.symm)
    (fun j ↦ (c₀ j : U) * diffOpKApply k n U Q (v (j.cast hdeg_eq)))).symm

/-- **Proposition `PROP:criterion`** (`main.tex:666-685`):
Assume `P ∈ K⟨∂_t⟩` is monic and completely reducible, `P ∈ k(t)[x, 1/r]⟨∂_t⟩` (`r ∈ k[x, t]`),
and `c ∈ kⁿ` satisfies `r(c) ≠ 0`. Then `P` is `(x, t)`-separable if and only if `P` is similar
to `P_{x=c}` by an operator `Q ∈ K⟨∂_t⟩` with semisplit coefficients. -/
theorem criterion_proposition [CharZero k] [LinearlyDiffClosed k n U]
    {P : DiffOpK k n} {r : ParamPoly k n} {c : Fin n → k}
    (hPmon : IsMonicOp k (ParamRatFunc k n) P)
    (hPcr : IsCompletelyReducible k (ParamRatFunc k n) P)
    (hPloc : IsLocOp k n r P) (hrc : evalPolyAtX k n c r ≠ 0) :
    IsSeparableOp k n P ↔
      ∃ Q : DiffOpK k n,
        IsSimilarBy k (ParamRatFunc k n) P (embedOpT k n (evalOpAtX k n c P)) Q ∧
        HasSemisplitCoeffs k n U Q := by
  have hPreg : IsRegularAtX k n c P := isRegularAtX_of_isLocOp k n hrc hPloc
  have hPcmon : IsMonicOp k (RatFunc k) (evalOpAtX k n c P) :=
    evalOpAtX_isMonicOp k n c hPreg hPmon
  have hPcne : evalOpAtX k n c P ≠ 0 := isMonicOp_ne_zero k _ hPcmon
  have hPne : P ≠ 0 := isMonicOp_ne_zero k _ hPmon
  have hPc_emb_mon : IsMonicOp k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P)) :=
    (embedOpT_isMonicOp_iff k n _).mpr hPcmon
  have hdeg_eq : opDeg k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P)) =
      opDeg k (ParamRatFunc k n) P := by
    rw [embedOpT_opDeg, evalOpAtX_opDeg_of_isMonicOp k n c hPreg hPmon]
  constructor
  · intro hsep
    by_cases hd0 : opDeg k (ParamRatFunc k n) P = 0
    · have hP1 : P = 1 := by
        rw [uniDiffOp_eq_C_of_opDeg_eq_zero k _ hd0]
        have hlc := (isMonicOp_iff k _).mp hPmon
        rw [opLC_eq, hd0] at hlc
        rw [hlc, OreExtension.C_one]
      have hPc1 : embedOpT k n (evalOpAtX k n c P) = 1 := by
        rw [hP1, show (1 : DiffOpK k n) = embedOpT k n 1 from (map_one _).symm, evalOpAtX_embedOpT,
          map_one]
      refine ⟨1, ?_, ?_⟩
      · rw [hPc1, hP1]
        exact (isSimilarBy_iff k _).mpr ⟨one_ne_zero, gcrd_one_left k _ 1,
          (isTransformation_iff k _).mpr ⟨isMonicOp_one k _, 1, one_ne_zero, by
            rw [lclm_one_left k _ one_ne_zero, monicNormalize_one, OreExtension.C_one, mul_one]⟩⟩
      · rw [hasSemisplitCoeffs_iff]
        intro i
        by_cases hi : i = 0
        · subst hi
          rw [show (1 : DiffOpK k n).coeff 0 = 1 by
            rw [← OreExtension.C_one, OreExtension.coeff_C]; simp, map_one]
          exact (mem_semisplitSubring_iff k n U 1).mp (semisplitSubring k n U).one_mem
        · rw [coeff_eq_zero_of_opDeg_lt k _ (by rw [opDeg_one]; omega), map_zero]
          exact (mem_semisplitSubring_iff k n U 0).mp (semisplitSubring k n U).zero_mem
    · have hP1 : 1 ≤ opDeg k (ParamRatFunc k n) P := by omega
      have hsim := isSimilar_symm k _ hPc_emb_mon hPmon
        (similarity_lemma k n hPmon hsep hPcr hPloc hrc)
      obtain ⟨Q₀, hQ₀⟩ := (isSimilar_iff k _).mp hsim
      obtain ⟨Q, hQsim, hQlt⟩ := exists_isSimilarBy_lt_opDeg k _ hPc_emb_mon (by omega) hQ₀
      refine ⟨Q, hQsim, ?_⟩
      obtain ⟨α₀, hα₀x, hα₀sol, hα₀ind, _⟩ := solutions_lemma k n U hPcne
      let d := opDeg k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P))
      have hdegT : opDeg k (RatFunc k) (evalOpAtX k n c P) = d := (embedOpT_opDeg k n _).symm
      let α : Fin d → U := fun j ↦ α₀ (j.cast hdegT.symm)
      have hαx : ∀ j, α j ∈ constX k n U := fun j ↦ hα₀x _
      have hαsol : ∀ j, α j ∈ solSpace k n U (embedOpT k n (evalOpAtX k n c P)) := fun j ↦ hα₀sol _
      have hαind : LinearIndependent (constT k n U) α :=
        hα₀ind.comp (Fin.cast hdegT.symm) (Fin.cast_injective hdegT.symm)
      have hQmaps := (isSimilarBy_maps_solSpace_basis k n U hPc_emb_mon hQsim hαsol hαind).1
      let W : Matrix (Fin d) (Fin d) U :=
        Matrix.of fun i j ↦ (extDerivT k n U : U → U)^[i.val] (α j)
      have hWdet : W.det ≠ 0 := by
        have hw := (extDerivTConst k n U).wronskian_ne_zero_of_linearIndependent
          (extDerivTConst_const k n U) hαind
        simpa only [Derivation.wronskian_def, extDerivTConst_iterate] using hw
      have hW_constX : ∀ i j, W i j ∈ constX k n U := by
        intro i j
        dsimp only [W]; rw [Matrix.of_apply]
        have hmem := hαx j
        clear * - hmem
        induction i.val with
        | zero => exact hmem
        | succ m ih => rw [Function.iterate_succ_apply']; exact extDerivT_mem_constX k n U ih
      let Winv : Matrix (Fin d) (Fin d) U := W.det⁻¹ • W.adjugate
      have hW_mul_inv : W * Winv = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hWdet, one_smul]
      have hWinv_constX : ∀ i j, Winv i j ∈ constX k n U := by
        have hW_sub : ∃ M : Matrix (Fin d) (Fin d) (constX k n U),
            M.map (constX k n U).subtype = W :=
          ⟨Matrix.of fun i j ↦ ⟨W i j, hW_constX i j⟩, by ext i j; rfl⟩
        obtain ⟨M, hM⟩ := hW_sub
        have hdet_eq : ((constX k n U).subtype : constX k n U →+* U) M.det = W.det := by
          rw [← hM]; exact RingHom.map_det (constX k n U).subtype M
        have hadj_eq : (M.adjugate).map (constX k n U).subtype = W.adjugate := by
          rw [← hM]; exact RingHom.map_adjugate (constX k n U).subtype M
        intro i j
        dsimp only [Winv]
        rw [Matrix.smul_apply, smul_eq_mul, ← hdet_eq, ← hadj_eq, Matrix.map_apply]
        exact (constX k n U).mul_mem ((constX k n U).inv_mem M.det.prop) (M.adjugate i j).prop
      have hQα_eq : ∀ j : Fin d,
          diffOpKApply k n U Q (α j) =
            ∑ i : Fin d, algebraMap (ParamRatFunc k n) U (Q.coeff i.val) * W i j := by
        intro j
        rw [diffOpKApply_apply_eq_sum]
        have hsub : Finset.range (opDeg k (ParamRatFunc k n) Q + 1) ⊆ Finset.range d :=
          Finset.range_mono hQlt
        rw [Finset.sum_subset hsub (fun i _ hnot ↦ by
          rw [coeff_eq_zero_of_opDeg_lt k _ (by rw [Finset.mem_range] at hnot; omega), map_zero,
            zero_mul]), ← Fin.sum_univ_eq_sum_range]
        rfl
      rw [hasSemisplitCoeffs_iff]
      intro m
      by_cases hm : m < d
      · let mFin : Fin d := ⟨m, hm⟩
        have hcoeff_eq : algebraMap (ParamRatFunc k n) U (Q.coeff m) =
            ∑ j : Fin d, diffOpKApply k n U Q (α j) * Winv j mFin := by
          have h1 : ∑ j : Fin d, diffOpKApply k n U Q (α j) * Winv j mFin =
              ∑ i : Fin d, algebraMap (ParamRatFunc k n) U (Q.coeff i.val) * (W * Winv) i mFin := by
            simp_rw [hQα_eq, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1, hW_mul_inv]
          have h2 : ∑ i : Fin d, algebraMap (ParamRatFunc k n) U (Q.coeff i.val) *
              (1 : Matrix (Fin d) (Fin d) U) i mFin =
              algebraMap (ParamRatFunc k n) U (Q.coeff mFin.val) := by
            have ht : ∀ i : Fin d, algebraMap (ParamRatFunc k n) U (Q.coeff i.val) *
                (1 : Matrix (Fin d) (Fin d) U) i mFin =
                if i = mFin then algebraMap (ParamRatFunc k n) U (Q.coeff mFin.val) else 0 := by
              intro i
              by_cases him : i = mFin
              · subst him; simp
              · simp [him, Matrix.one_apply_ne him]
            simp [ht]
          exact h2.symm
        rw [hcoeff_eq, ← mem_semisplitSubring_iff]
        refine (semisplitSubring k n U).sum_mem fun j _ ↦ (semisplitSubring k n U).mul_mem ?_ ?_
        · rw [mem_semisplitSubring_iff]
          exact (cor_solutions k n U hPne).mp hsep _ (hQmaps j)
        · rw [mem_semisplitSubring_iff]
          exact isSemisplit_of_mem_constX k n U (hWinv_constX j mFin)
      · rw [coeff_eq_zero_of_opDeg_lt k _ (by omega), map_zero]
        exact (mem_semisplitSubring_iff k n U 0).mp (semisplitSubring k n U).zero_mem
  · rintro ⟨Q, hQsim, hQsemi⟩
    obtain ⟨α₀, hα₀x, hα₀sol, hα₀ind, _⟩ := solutions_lemma k n U hPcne
    let d := opDeg k (ParamRatFunc k n) (embedOpT k n (evalOpAtX k n c P))
    have hdegT : opDeg k (RatFunc k) (evalOpAtX k n c P) = d := (embedOpT_opDeg k n _).symm
    let α : Fin d → U := fun j ↦ α₀ (j.cast hdegT.symm)
    have hαx : ∀ j, α j ∈ constX k n U := fun j ↦ hα₀x _
    have hαsol : ∀ j, α j ∈ solSpace k n U (embedOpT k n (evalOpAtX k n c P)) := fun j ↦ hα₀sol _
    have hαind : LinearIndependent (constT k n U) α :=
      hα₀ind.comp (Fin.cast hdegT.symm) (Fin.cast_injective hdegT.symm)
    have hbasis := isSimilarBy_maps_solSpace_basis k n U hPc_emb_mon hQsim hαsol hαind
    rw [cor_solutions k n U hPne]
    intro y hy
    obtain ⟨g, rfl⟩ := hbasis.2.2 y hy
    rw [← mem_semisplitSubring_iff]
    refine (semisplitSubring k n U).sum_mem fun j _ ↦ (semisplitSubring k n U).mul_mem ?_ ?_
    · rw [mem_semisplitSubring_iff]
      exact isSemisplit_of_mem_constT k n U (g j).prop
    · rw [diffOpKApply_apply_eq_sum]
      refine (semisplitSubring k n U).sum_mem fun i _ ↦ (semisplitSubring k n U).mul_mem ?_ ?_
      · rw [mem_semisplitSubring_iff]
        exact (hasSemisplitCoeffs_iff k n U).mp hQsemi i
      · rw [mem_semisplitSubring_iff]
        have hiter : (extDerivT k n U : U → U)^[i] (α j) ∈ constX k n U := by
          have hmem := hαx j
          clear * - hmem
          induction i with
          | zero => exact hmem
          | succ m ih => rw [Function.iterate_succ_apply']; exact extDerivT_mem_constX k n U ih
        exact isSemisplit_of_mem_constX k n U hiter

/-- **Lemma `LM:composition` (Part 1)** (`main.tex:740-760`):
Assume `Q₁, Q₂ ∈ K⟨∂_t⟩ \ {0}` and `Q₂` is semisplit. Then `Q₁ * Q₂` is `(x, t)`-separable if and
only if both `Q₁` and `Q₂` are `(x, t)`-separable. -/
theorem composition_lemma_one [CharZero k] [LinearlyDiffClosed k n U] {Q₁ Q₂ : DiffOpK k n}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hQ₂semi : IsSemisplitOp k n U Q₂) :
    IsSeparableOp k n (Q₁ * Q₂) ↔ IsSeparableOp k n Q₁ ∧ IsSeparableOp k n Q₂ := by
  have hQ₁₂ : Q₁ * Q₂ ≠ 0 := uniDiffOp_mul_ne_zero k _ hQ₁ hQ₂
  have honly_if : IsSeparableOp k n (Q₁ * Q₂) → IsSeparableOp k n Q₁ ∧ IsSeparableOp k n Q₂ := by
    intro hsep
    have hQ₂sep : IsSeparableOp k n Q₂ := by
      rcases (isSeparableOp_iff k n).mp hsep with ⟨_, L, hLne, hdiv⟩
      exact (isSeparableOp_iff k n).mpr
        ⟨hQ₂, L, hLne, rightDivides_trans k _ (rightDivides_mul_left k _ Q₂ Q₁) hdiv⟩
    exact ⟨composition_lemma_one_left hQ₁ hQ₂ hQ₂semi hsep, hQ₂sep⟩
  refine ⟨honly_if, ?_⟩
  rintro ⟨hQ₁sep, hQ₂sep⟩
  rcases (isSeparableOp_iff k n).mp hQ₂sep with ⟨_, L₀, hL₀ne, hQ₂L₀⟩
  let L := monicNormalize k (RatFunc k) L₀
  have hLmon : IsMonicOp k (RatFunc k) L := monicNormalize_isMonicOp k _ hL₀ne
  have hLne : L ≠ 0 := isMonicOp_ne_zero k _ hLmon
  have hQ₂L : RightDivides k (ParamRatFunc k n) Q₂ (embedOpT k n L) := by
    have hemb : embedOpT k n L = monicNormalize k (ParamRatFunc k n) (embedOpT k n L₀) := by
      dsimp only [L]
      rw [monicNormalize_eq, monicNormalize_eq, map_mul, embedOpT_C, embedOpT_opLC, map_inv₀]
    rw [hemb]
    exact rightDivides_trans k _ hQ₂L₀ (rightDivides_monicNormalize k _ _)
  rcases (rightDivides_iff k _).mp hQ₂L with ⟨Qtilde, hQtQ₂⟩
  have hL_emb_mon : IsMonicOp k (ParamRatFunc k n) (embedOpT k n L) :=
    (embedOpT_isMonicOp_iff k n L).mpr hLmon
  have hL_emb_ne : embedOpT k n L ≠ 0 := isMonicOp_ne_zero k _ hL_emb_mon
  have hQt_ne : Qtilde ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hQtQ₂; exact hL_emb_ne hQtQ₂
  have hQt_mon : IsMonicOp k (ParamRatFunc k n) Qtilde := by
    have hlc := congrArg (opLC k (ParamRatFunc k n)) hQtQ₂
    rw [opLC_mul k _ Qtilde Q₂, (isMonicOp_iff k _).mp hL_emb_mon,
      (isMonicOp_iff k _).mp ((isSemisplitOp_iff k n U).mp hQ₂semi).1, mul_one] at hlc
    exact (isMonicOp_iff k _).mpr hlc.symm
  have hL_semi : IsSemisplitOp k n U (embedOpT k n L) :=
    (isSemisplitOp_iff k n U).mpr ⟨hL_emb_mon, (hasSemisplitCoeffs_iff k n U).mpr fun i ↦ by
      rw [embedOpT_coeff]
      exact isSemisplit_of_mem_constX k n U (ratFuncToParam_mem_constX k n U (L.coeff i))⟩
  have hQt_semi : IsSemisplitOp k n U Qtilde :=
    (semisplit_operators_corollary k n U hQtQ₂ hL_emb_mon hQt_mon hQ₂semi).mp hL_semi
  have hL_sep : IsSeparableOp k n (embedOpT k n L) :=
    (isSeparableOp_iff k n).mpr ⟨hL_emb_ne, L, hLne, rightDivides_refl k _ _⟩
  have hQt_sep : IsSeparableOp k n Qtilde := by
    have h1 : IsSeparableOp k n (Qtilde * Q₂) := by rwa [← hQtQ₂]
    exact composition_lemma_one_left hQt_ne hQ₂ hQ₂semi h1
  have hM_sep : IsSeparableOp k n (lclm k (ParamRatFunc k n) Q₁ Qtilde) :=
    (isSeparableOp_lclm_iff k n hQ₁ hQt_ne).mpr ⟨hQ₁sep, hQt_sep⟩
  have hMspec := (isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hQ₁ hQt_ne)
  rcases (rightDivides_iff k _).mp hMspec.2.2.1 with ⟨N, hN⟩
  have hMne : lclm k (ParamRatFunc k n) Q₁ Qtilde ≠ 0 := isMonicOp_ne_zero k _ hMspec.1
  have hNne : N ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hN; exact hMne hN
  have hNsep : IsSeparableOp k n N :=
    composition_lemma_one_left hNne hQt_ne hQt_semi (hN ▸ hM_sep)
  rcases (isSeparableOp_iff k n).mp hNsep with ⟨_, LN, hLNne, hNLN⟩
  rcases (rightDivides_iff k _).mp hNLN with ⟨M, hM⟩
  rcases (rightDivides_iff k _).mp hMspec.2.1 with ⟨Mtilde, hMtilde⟩
  refine (isSeparableOp_iff k n).mpr ⟨hQ₁₂, LN * L, uniDiffOp_mul_ne_zero k _ hLNne hLne,
    (rightDivides_iff k _).mpr ⟨M * Mtilde, ?_⟩⟩
  rw [map_mul, hM, hQtQ₂, mul_assoc M N (Qtilde * Q₂), ← mul_assoc N Qtilde Q₂, ← hN, hMtilde]
  simp only [mul_assoc]
where
  composition_lemma_one_left {A B : DiffOpK k n} (hA : A ≠ 0) (hB : B ≠ 0)
      (hBsemi : IsSemisplitOp k n U B) (hABsep : IsSeparableOp k n (A * B)) :
      IsSeparableOp k n A := by
    have hABne : A * B ≠ 0 := uniDiffOp_mul_ne_zero k _ hA hB
    rw [cor_solutions k n U hA]
    intro g hg
    obtain ⟨f, hf⟩ := LinearlyDiffClosed.surjective_diffOpKApply (k := k) (n := n) (U := U) B hB g
    have hf_sol : f ∈ solSpace k n U (A * B) := by
      rw [mem_solSpace_iff, diffOpKApply_mul, hf]
      exact (mem_solSpace_iff k n U A g).mp hg
    have hf_semi : IsSemisplit k n U f := (cor_solutions k n U hABne).mp hABsep f hf_sol
    rw [← hf, diffOpKApply_apply_eq_sum, ← mem_semisplitSubring_iff]
    refine (semisplitSubring k n U).sum_mem fun i _ ↦ (semisplitSubring k n U).mul_mem ?_ ?_
    · rw [mem_semisplitSubring_iff]
      exact (hasSemisplitCoeffs_iff k n U).mp ((isSemisplitOp_iff k n U).mp hBsemi).2 i
    · rw [mem_semisplitSubring_iff]
      clear * - hf_semi
      induction i with
      | zero => exact hf_semi
      | succ m ih => rw [Function.iterate_succ_apply']; exact extDerivT_isSemisplit k n U ih

/-- **Lemma `LM:composition` (Part 2)** (`main.tex:745-747, 761`):
Assume `P ∈ K⟨∂_t⟩ \ {0}` and `L ∈ k(t)⟨∂_t⟩` is monic. Then `P` is `(x, t)`-separable if and
only if the transformation `Ptilde` of `P` by `L` is `(x, t)`-separable. -/
theorem composition_lemma_two [CharZero k] [LinearlyDiffClosed k n U]
    {P Ptilde : DiffOpK k n} {L : DiffOpT k}
    (hP : P ≠ 0) (hLmon : IsMonicOp k (RatFunc k) L)
    (ht : IsTransformation k (ParamRatFunc k n) P (embedOpT k n L) Ptilde) :
    IsSeparableOp k n P ↔ IsSeparableOp k n Ptilde := by
  have hLne : L ≠ 0 := isMonicOp_ne_zero k _ hLmon
  have hLemb_mon : IsMonicOp k (ParamRatFunc k n) (embedOpT k n L) :=
    (embedOpT_isMonicOp_iff k n L).mpr hLmon
  have hLemb_ne : embedOpT k n L ≠ 0 := isMonicOp_ne_zero k _ hLemb_mon
  have hLsep : IsSeparableOp k n (embedOpT k n L) :=
    (isSeparableOp_iff k n).mpr ⟨hLemb_ne, L, hLne, rightDivides_refl k _ _⟩
  have hLsemi : IsSemisplitOp k n U (embedOpT k n L) :=
    (isSemisplitOp_iff k n U).mpr ⟨hLemb_mon, (hasSemisplitCoeffs_iff k n U).mpr fun i ↦ by
      rw [embedOpT_coeff]
      exact isSemisplit_of_mem_constX k n U (ratFuncToParam_mem_constX k n U (L.coeff i))⟩
  rcases (isTransformation_iff k _).mp ht with ⟨hPtmon, c, hc, heq⟩
  have hPtne : Ptilde ≠ 0 := isMonicOp_ne_zero k _ hPtmon
  have hsep_scale : IsSeparableOp k n (Ptilde * embedOpT k n L) ↔
      IsSeparableOp k n (lclm k (ParamRatFunc k n) P (embedOpT k n L)) := by
    have hM := (isLclm_iff k _).mp (lclm_spec k (ParamRatFunc k n) hP hLemb_ne)
    have hMne := isMonicOp_ne_zero k _ hM.1
    rw [heq, isSeparableOp_iff, isSeparableOp_iff]
    constructor
    · rintro ⟨_, M, hMne', hdvd⟩
      exact ⟨hMne, M, hMne', (rightDivides_C_mul_iff k _ hc _ _).mp hdvd⟩
    · rintro ⟨_, M, hMne', hdvd⟩
      exact ⟨uniDiffOp_mul_ne_zero k _ (oreC_ne_zero k hc) hMne, M, hMne',
        (rightDivides_C_mul_iff k _ hc _ _).mpr hdvd⟩
  rw [← (and_iff_left hLsep :
        (IsSeparableOp k n P ∧ IsSeparableOp k n (embedOpT k n L)) ↔ IsSeparableOp k n P),
    ← isSeparableOp_lclm_iff k n hP hLemb_ne, ← hsep_scale,
    composition_lemma_one k n U hPtne hLemb_ne hLsemi, and_iff_left hLsep]

end CriterionAndComposition

end Papers.arxiv_2101_06576
