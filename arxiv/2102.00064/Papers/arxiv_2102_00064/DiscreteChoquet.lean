module

/- Source paper attribution (adapted work):
   Adapted from: Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   "Choquet-Sugeno-like operator based on relation and conditional aggregation operators",
   arXiv:2102.00064 (v1), https://arxiv.org/abs/2102.00064.
   Copyright (c) 2021 Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2102_00064.Chains

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Choquet Representations, Lovász and Owen Extensions, and Generalized $p$-Variation

This module formalizes the four classical discrete Choquet integral representations from the
Introduction and the discrete and analytic examples in Section 3 (Examples 3.7, 3.8, and 3.9) of
Boczek, Hutník, and Kaluszka, *Choquet-Sugeno-like operator based on relation and conditional
aggregation operators* (`arXiv:2102.00064v1`), together with bridges to the canonical
`lovaszExtension` and Wiener $p$-variation (`ePVariationOn` and `pVariationSeminorm`). All results
are proved under standard Lean axioms.

## Main declarations

- `choquetForm1Perm`, `choquetForm1`, `choquetForm2Perm`, `choquetForm2`, `choquetForm3Perm`,
  `choquetForm3`, `choquetForm4`: the four discrete Choquet integral expressions on finite spaces,
  their sorting-bijection invariance, their four-way equivalence, and their identification with
  `lovaszExtension` (`choquetForm1_eq_lovaszExtension`, `choquetForm4_eq_lovaszExtension`).
- `genLovaszOp`, `choquetSugenoOp_decompOne_mobius_eq_genLovaszOp`,
  `genLovaszOp_mul_infFamily_eq_choquetForm4`, `genLovaszOp_mul_infFamily_eq_lovaszExtension`,
  `prodCondAggOp`, `prodCondAggFamily`, `genOwenExtension`, `owenExtension`,
  `owenExtension_indicator`: the Möbius-based generalized Lovász extension, the product
  conditional aggregation family, and the generalized and classical Owen extensions.
- `complRel`, `choquetSugenoOp_complRel_eq_sum`, `choquetSugenoOp_complRel_mul_eq_choquetForm2`,
  `choquetSugenoOp_complRel_mul_eq_lovaszExtension`: the complement relation on $\Sigma_0$ and the
  Jin et al. subset-complement representation of the discrete Choquet integral.
- `genPVariation`, `genPVariation_congr_measures`, `choquetSugenoTerm_pVariation_of_subset`,
  `meshDecomp`, `meshConsecRel`, `genPVariation_meshDecomp_eq_sSup`,
  `genPVariation_meshDecomp_eq_ePVariationOn`,
  `genPVariation_meshDecomp_eq_pVariationSeminorm_rpow`: generalized $p$-variation, classical
  interval-mesh $p$-variation on $[a, b]$, and equivalence with `ePVariationOn` and
  `pVariationSeminorm`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- Introduction (`lines 209--218`, `\label{1}`--`\label{4}`): `choquetForm1Perm`, `choquetForm1`,
  `choquetForm2Perm`, `choquetForm2`, `choquetForm3Perm`, `choquetForm3`, `choquetForm4`,
  `choquetForm1Perm_eq_of_isSortingEquiv`, `choquetForm2Perm_eq_of_isSortingEquiv`,
  `choquetForm3Perm_eq_of_isSortingEquiv`, `choquetForm1_eq_choquetForm2`,
  `choquetForm2_eq_choquetForm3`, `choquetForm2_eq_choquetForm4`,
  `choquetForm1_eq_lovaszExtension`, `choquetForm4_eq_lovaszExtension`.
- `\label{ex:3.6}` (Example 3.7, `lines 406--419`, `\label{n:chm1}`): `genLovaszOp`,
  `choquetSugenoOp_decompOne_mobius_eq_genLovaszOp`,
  `genLovaszOp_mul_infFamily_eq_choquetForm4`, `genLovaszOp_mul_infFamily_eq_lovaszExtension`,
  `prodCondAggOp`, `prodCondAggFamily`, `genOwenExtension`, `owenExtension`,
  `owenExtension_indicator`.
- `\label{ex:3.7}` (Example 3.8, `lines 422--429`, `\label{n:r1}`): `complRel`,
  `choquetSugenoOp_complRel_eq_sum`, `choquetSugenoOp_complRel_mul_eq_choquetForm2`,
  `choquetSugenoOp_complRel_mul_eq_choquetForm1`,
  `choquetSugenoOp_complRel_mul_eq_lovaszExtension`.
- `\label{ex:3.8}` (Example 3.9, `lines 431--439`): `genPVariation`, `genPVariation_congr_measures`,
  `genPVariation_eq_sSup`, `choquetSugenoTerm_pVariation_of_subset`, `infFamily_eval_singleton`,
  `meshDecomp`, `meshConsecRel`, `genPVariation_meshDecomp_eq_sSup`,
  `genPVariation_meshDecomp_eq_ePVariationOn`,
  `genPVariation_meshDecomp_eq_pVariationSeminorm_rpow`, `genPVariation_meshDecomp_linear_one`.

## Formalization notes

None.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2102_00064

/-! ### Discrete Choquet integral forms and canonical Lovász extension bridge -/

section DiscreteChoquetForms

variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Standard discrete Choquet sum along an explicit bijection
$\sigma : \mathrm{Fin}\,|X| \simeq X$:
$\sum_{i} f(\sigma(i)) \cdot (\mu(B_{(i)}) - \mu(B_{(i+1)}))$. -/
noncomputable def choquetForm1Perm (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) : ℝ :=
  ∑ i : Fin (Fintype.card X),
    f (σ i) * (μ (suffixSet σ i.1) - μ (suffixSet σ (i.1 + 1)))

/-- Definitional unfolding of `choquetForm1Perm`. -/
theorem choquetForm1Perm_def (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    choquetForm1Perm μ f σ =
      ∑ i : Fin (Fintype.card X),
        f (σ i) * (μ (suffixSet σ i.1) - μ (suffixSet σ (i.1 + 1))) := by rfl

/-- Standard discrete Choquet integral expression evaluated along `sortingEquiv f`. -/
noncomputable def choquetForm1 (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  choquetForm1Perm μ f (sortingEquiv f)

/-- Definitional unfolding of `choquetForm1`. -/
theorem choquetForm1_def (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm1 μ f = choquetForm1Perm μ f (sortingEquiv f) := by rfl

/-- Function-increment discrete Choquet sum along an explicit bijection
$\sigma : \mathrm{Fin}\,|X| \simeq X$:
$\sum_{i} (f(\sigma(i)) - f(\sigma(i-1))) \cdot \mu(B_{(i)})$ with $f(\sigma(-1)) = 0$. -/
noncomputable def choquetForm2Perm (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) : ℝ :=
  ∑ i : Fin (Fintype.card X),
    (f (σ i) - (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)) * μ (suffixSet σ i.1)

/-- Definitional unfolding of `choquetForm2Perm`. -/
theorem choquetForm2Perm_def (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    choquetForm2Perm μ f σ =
      ∑ i : Fin (Fintype.card X),
        (f (σ i) - (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)) *
          μ (suffixSet σ i.1) := by rfl

/-- Function-increment discrete Choquet integral expression evaluated along `sortingEquiv f`. -/
noncomputable def choquetForm2 (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  choquetForm2Perm μ f (sortingEquiv f)

/-- Definitional unfolding of `choquetForm2`. -/
theorem choquetForm2_def (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm2 μ f = choquetForm2Perm μ f (sortingEquiv f) := by rfl

/-- Expanded difference discrete Choquet sum along an explicit bijection
$\sigma : \mathrm{Fin}\,|X| \simeq X$:
$\sum_{i} (f(\sigma(i)) \cdot \mu(B_{(i)}) - f(\sigma(i-1)) \cdot \mu(B_{(i)}))$. -/
noncomputable def choquetForm3Perm (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) : ℝ :=
  ∑ i : Fin (Fintype.card X),
    (f (σ i) * μ (suffixSet σ i.1) -
      (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0) * μ (suffixSet σ i.1))

/-- Definitional unfolding of `choquetForm3Perm`. -/
theorem choquetForm3Perm_def (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    choquetForm3Perm μ f σ =
      ∑ i : Fin (Fintype.card X),
        (f (σ i) * μ (suffixSet σ i.1) -
          (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0) * μ (suffixSet σ i.1)) := by rfl

/-- Expanded difference discrete Choquet integral expression evaluated along `sortingEquiv f`. -/
noncomputable def choquetForm3 (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  choquetForm3Perm μ f (sortingEquiv f)

/-- Definitional unfolding of `choquetForm3`. -/
theorem choquetForm3_def (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm3 μ f = choquetForm3Perm μ f (sortingEquiv f) := by rfl

/-- Möbius-transform discrete Choquet expression
$\sum_{\emptyset \neq D \subseteq X} \mathsf{Mob}_\mu(D) \cdot \mathsf{A}^{\inf}(f \mid D)$. -/
noncomputable def choquetForm4 (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  ∑ D ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
    mobiusTransform μ (D : Set X) * (infFamily X).eval (D : Set X) f

/-- Definitional unfolding of `choquetForm4`. -/
theorem choquetForm4_def (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm4 μ f =
      ∑ D ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
        mobiusTransform μ (D : Set X) * (infFamily X).eval (D : Set X) f := by rfl

private lemma sum_fin_abel (m : ℕ) (a b : Fin m → ℝ) (b_next : ℕ → ℝ)
    (hb : ∀ i : Fin m, b i = b_next i.1) (hlast : b_next m = 0) :
    (∑ i : Fin m, a i * (b i - b_next (i.1 + 1))) =
      ∑ i : Fin m, (a i - (if h : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ else 0)) * b i := by
  cases m with
  | zero => simp
  | succ d =>
    have h1 : (∑ i : Fin (d + 1), a i * (b i - b_next (i.1 + 1))) =
        (∑ i : Fin (d + 1), a i * b i) - ∑ i : Fin (d + 1), a i * b_next (i.1 + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ mul_sub (a i) (b i) (b_next (i.1 + 1))
    have h2 : (∑ i : Fin (d + 1),
          (a i - (if h : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ else 0)) * b i) =
        (∑ i : Fin (d + 1), a i * b i) -
          ∑ i : Fin (d + 1), (if h : 0 < i.1 then a ⟨i.1 - 1, by omega⟩ else 0) * b i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ (b i)
    rw [h1, h2]
    congr 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hterm_last : a (Fin.last d) * b_next ((Fin.last d).1 + 1) = 0 := by
      rw [Fin.val_last, hlast, mul_zero]
    have hterm_zero :
        (if h : 0 < (0 : Fin (d + 1)).1 then a ⟨(0 : Fin (d + 1)).1 - 1, by omega⟩ else 0) *
          b 0 = 0 := by
      simp
    rw [hterm_last, add_zero, hterm_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_pos : 0 < j.succ.1 := Fin.succ_pos j
    rw [dite_eq_left_of_eq_true (eq_true hj_pos), hb j.succ]
    congr 2

/-- Summation-by-parts identity equating `choquetForm1Perm` and `choquetForm2Perm` for every
bijection `σ`. -/
theorem choquetForm1Perm_eq_choquetForm2Perm (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    choquetForm1Perm μ f σ = choquetForm2Perm μ f σ := by
  rw [choquetForm1Perm_def, choquetForm2Perm_def]
  refine sum_fin_abel (Fintype.card X) (fun i ↦ f (σ i)) (fun i ↦ μ (suffixSet σ i.1))
    (fun k ↦ μ (suffixSet σ k)) (fun _ ↦ rfl) ?_
  rw [suffixSet_of_card_le σ le_rfl, MonotoneMeasure.map_empty]

/-- Distributivity identity equating `choquetForm2Perm` and `choquetForm3Perm` for every
bijection `σ`. -/
theorem choquetForm2Perm_eq_choquetForm3Perm (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X)
    (σ : Fin (Fintype.card X) ≃ X) :
    choquetForm2Perm μ f σ = choquetForm3Perm μ f σ := by
  rw [choquetForm2Perm_def, choquetForm3Perm_def]
  exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _

/-- Sorting-bijection invariance of `choquetForm2Perm`: any sorting bijection `σ` of `f` yields
`choquetForm2 μ f`. -/
theorem choquetForm2Perm_eq_of_isSortingEquiv (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    choquetForm2Perm μ f σ = choquetForm2 μ f := by
  let σ₀ := sortingEquiv f
  have hσ₀ : IsSortingEquiv f σ₀ := isSortingEquiv_sortingEquiv f
  rw [choquetForm2_def, choquetForm2Perm_def, choquetForm2Perm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : ∀ j : Fin (Fintype.card X), f (σ j) = f (σ₀ j) :=
    apply_eq_of_isSortingEquiv hσ hσ₀
  by_cases hi : 0 < i.1
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
    let i' : Fin (Fintype.card X) := ⟨i.1 - 1, by omega⟩
    change (f (σ i) - f (σ i')) * μ (suffixSet σ i.1) =
      (f (σ₀ i) - f (σ₀ i')) * μ (suffixSet σ₀ i.1)
    by_cases heq : f (σ i') = f (σ i)
    · have heq₀ : f (σ₀ i') = f (σ₀ i) := by rw [← hval i', ← hval i, heq]
      simp [heq, heq₀]
    · have hle : i' ≤ i := by change i.1 - 1 ≤ i.1; omega
      have hlt : f (σ i') < f (σ i) := lt_of_le_of_ne (isSortingEquiv_iff.mp hσ hle) heq
      have hlt₀ : f (σ₀ i') < f (σ₀ i) := by rwa [← hval i', ← hval i]
      have hsuf : suffixSet σ i.1 = suffixSet σ₀ i.1 := by
        rw [← levelSet_eq_suffixSet_of_lt hσ i hi hlt,
          ← levelSet_eq_suffixSet_of_lt hσ₀ i hi hlt₀, hval i]
      rw [hval i, hval i', hsuf]
  · have hi0 : i.1 = 0 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi),
      hi0, suffixSet_zero, suffixSet_zero, hval i]

/-- Sorting-bijection invariance of `choquetForm1Perm`. -/
theorem choquetForm1Perm_eq_of_isSortingEquiv (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    choquetForm1Perm μ f σ = choquetForm1 μ f := by
  rw [choquetForm1_def, choquetForm1Perm_eq_choquetForm2Perm,
    choquetForm1Perm_eq_choquetForm2Perm, ← choquetForm2_def,
    choquetForm2Perm_eq_of_isSortingEquiv μ hσ]

/-- Sorting-bijection invariance of `choquetForm3Perm`. -/
theorem choquetForm3Perm_eq_of_isSortingEquiv (μ : MonotoneMeasure X) {f : NonnegBddMeasFun X}
    {σ : Fin (Fintype.card X) ≃ X} (hσ : IsSortingEquiv f σ) :
    choquetForm3Perm μ f σ = choquetForm3 μ f := by
  rw [choquetForm3_def, ← choquetForm2Perm_eq_choquetForm3Perm,
    ← choquetForm2Perm_eq_choquetForm3Perm, ← choquetForm2_def,
    choquetForm2Perm_eq_of_isSortingEquiv μ hσ]

/-- Equivalence of the first and second discrete Choquet integral expressions. -/
theorem choquetForm1_eq_choquetForm2 (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm1 μ f = choquetForm2 μ f := by
  rw [choquetForm1_def, choquetForm2_def, choquetForm1Perm_eq_choquetForm2Perm]

/-- Equivalence of the second and third discrete Choquet integral expressions. -/
theorem choquetForm2_eq_choquetForm3 (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm2 μ f = choquetForm3 μ f := by
  rw [choquetForm2_def, choquetForm3_def, choquetForm2Perm_eq_choquetForm3Perm]

private lemma sum_fin_telescope_le {n : ℕ} (g : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n),
      (∑ i : Fin n,
        if i.1 ≤ k then g i - (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) else 0) =
      g ⟨k, hk⟩
  | 0, hk => by
    have hcongr : (∑ i : Fin n,
          if i.1 ≤ 0 then g i - (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) else 0) =
        ∑ i : Fin n, if i = ⟨0, hk⟩ then g ⟨0, hk⟩ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 = 0
      · have hieq : i = ⟨0, hk⟩ := Fin.ext hi
        subst hieq
        simp
      · have hnot : ¬ (i.1 ≤ 0) := by omega
        have hne : i ≠ ⟨0, hk⟩ := fun hc ↦ hi (congrArg Fin.val hc)
        simp [hnot, hne]
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun hc ↦ (hc (Finset.mem_univ _)).elim)]
  | k + 1, hk => by
    let idx : Fin n := ⟨k + 1, hk⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    have hhead : (if idx.1 ≤ k + 1 then
        g idx - (if h : 0 < idx.1 then g ⟨idx.1 - 1, by omega⟩ else 0) else 0) =
        g ⟨k + 1, hk⟩ - g ⟨k, by omega⟩ := by
      simp [idx]
    have hrest : (∑ i ∈ Finset.univ.erase idx,
          if i.1 ≤ k + 1 then g i - (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) else 0) =
        ∑ i : Fin n,
          if i.1 ≤ k then g i - (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) else 0 := by
      rw [← Finset.add_sum_erase (a := idx) (s := Finset.univ)
        (f := fun i : Fin n ↦
          if i.1 ≤ k then g i - (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) else 0)
        (Finset.mem_univ idx)]
      have hidx0 : (if idx.1 ≤ k then
          g idx - (if h : 0 < idx.1 then g ⟨idx.1 - 1, by omega⟩ else 0) else 0) = 0 := by
        simp [idx]
      rw [hidx0, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.1 ≠ k + 1 := fun hc ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hc)
      have hiff : (i.1 ≤ k + 1) ↔ (i.1 ≤ k) := by omega
      simp [hiff]
    rw [hhead, hrest, sum_fin_telescope_le g k (by omega)]
    ring

/-- Equivalence of the second discrete Choquet integral expression and the Möbius-transform
expression `choquetForm4` on a finite discrete measurable space. -/
theorem choquetForm2_eq_choquetForm4 [DiscreteMeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm2 μ f = choquetForm4 μ f := by
  classical
  let n := Fintype.card X
  let σ := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  let Ppos := (Finset.univ : Finset X).powerset.filter Finset.Nonempty
  let δ : Fin n → ℝ := fun i ↦
    f (σ i) - (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)
  have hmob_suf : ∀ i : Fin n,
      μ (suffixSet σ i.1) =
        ∑ D ∈ Ppos,
          if (D : Set X) ⊆ suffixSet σ i.1 then mobiusTransform μ (D : Set X) else 0 := by
    intro i
    let S : Finset X := (suffixSet σ i.1).toFinite.toFinset
    have hS : (S : Set X) = suffixSet σ i.1 := Set.Finite.coe_toFinset _
    rw [← hS, ← sum_mobiusTransform_powerset μ S, ← Finset.sum_filter]
    have h0 : ∑ D ∈ S.powerset, mobiusTransform μ (D : Set X) =
        ∑ D ∈ S.powerset.filter Finset.Nonempty, mobiusTransform μ (D : Set X) := by
      rw [← Finset.sum_filter_add_sum_filter_not S.powerset Finset.Nonempty]
      have hempty : ∑ D ∈ S.powerset.filter (fun D ↦ ¬ D.Nonempty),
          mobiusTransform μ (D : Set X) = 0 := by
        refine Finset.sum_eq_zero fun D hD ↦ ?_
        have hDeq : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hD).2
        rw [hDeq, Finset.coe_empty, SignedSetFun.map_empty]
      rw [hempty, add_zero]
    rw [h0]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext D
    simp only [Ppos, Finset.mem_filter, Finset.mem_powerset, ← Finset.coe_subset, hS]
    exact ⟨fun h ↦ ⟨⟨Finset.coe_subset.mpr (Finset.subset_univ _), h.2⟩, h.1⟩,
      fun h ↦ ⟨h.2, h.1.2⟩⟩
  rw [choquetForm2_def, choquetForm2Perm_def, choquetForm4_def]
  change (∑ i : Fin n, δ i * μ (suffixSet σ i.1)) =
    ∑ D ∈ Ppos, mobiusTransform μ (D : Set X) * (infFamily X).eval (D : Set X) f
  calc
    (∑ i : Fin n, δ i * μ (suffixSet σ i.1))
        = ∑ i : Fin n, ∑ D ∈ Ppos,
            if (D : Set X) ⊆ suffixSet σ i.1 then δ i * mobiusTransform μ (D : Set X) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmob_suf i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      split_ifs <;> ring
    _ = ∑ D ∈ Ppos, ∑ i : Fin n,
            if (D : Set X) ⊆ suffixSet σ i.1 then δ i * mobiusTransform μ (D : Set X) else 0 :=
      Finset.sum_comm
    _ = ∑ D ∈ Ppos, mobiusTransform μ (D : Set X) *
            ∑ i : Fin n, if (D : Set X) ⊆ suffixSet σ i.1 then δ i else 0 := by
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    _ = ∑ D ∈ Ppos, mobiusTransform μ (D : Set X) * (infFamily X).eval (D : Set X) f := by
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      have hDne : D.Nonempty := (Finset.mem_filter.mp hD).2
      let ID : Finset (Fin n) := D.image σ.symm
      have hIDne : ID.Nonempty := hDne.image σ.symm
      let m : Fin n := ID.min' hIDne
      have hm_mem : σ m ∈ D := by
        obtain ⟨x, hxD, hxm⟩ := Finset.mem_image.mp (Finset.min'_mem ID hIDne)
        have hxeq : σ m = x := (σ.eq_symm_apply).mp hxm.symm
        exact hxeq ▸ hxD
      have hsub_iff : ∀ i : Fin n, ((D : Set X) ⊆ suffixSet σ i.1) ↔ i.1 ≤ m.1 := by
        intro i
        constructor
        · intro hsub
          have hm_suf : σ m ∈ suffixSet σ i.1 := hsub hm_mem
          simpa using hm_suf
        · intro hle x hx
          rw [mem_suffixSet_iff]
          have hmin : m ≤ σ.symm x :=
            Finset.min'_le ID (σ.symm x) (Finset.mem_image_of_mem σ.symm hx)
          exact le_trans hle hmin
      have hsum : (∑ i : Fin n, if (D : Set X) ⊆ suffixSet σ i.1 then δ i else 0) = f (σ m) := by
        have hcongr : (∑ i : Fin n, if (D : Set X) ⊆ suffixSet σ i.1 then δ i else 0) =
            ∑ i : Fin n, if i.1 ≤ m.1 then δ i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [hsub_iff i]
        rw [hcongr]
        exact sum_fin_telescope_le (fun i ↦ f (σ i)) m.1 m.2
      have hinf : (infFamily X).eval (D : Set X) f = f (σ m) := by
        rw [infFamily_eval_finset D hDne f]
        apply le_antisymm
        · exact Finset.inf'_le f hm_mem
        · refine Finset.le_inf' hDne _ fun x hx ↦ ?_
          have hmin : m ≤ σ.symm x :=
            Finset.min'_le ID (σ.symm x) (Finset.mem_image_of_mem σ.symm hx)
          simpa using isSortingEquiv_iff.mp hσ hmin
      rw [hsum, hinf]

/-- Equivalence of `choquetForm1` and `choquetForm4` on a finite discrete measurable space. -/
theorem choquetForm1_eq_choquetForm4 [DiscreteMeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm1 μ f = choquetForm4 μ f := by
  rw [choquetForm1_eq_choquetForm2, choquetForm2_eq_choquetForm4]

/-- Equivalence of `choquetForm3` and `choquetForm4` on a finite discrete measurable space. -/
theorem choquetForm3_eq_choquetForm4 [DiscreteMeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm3 μ f = choquetForm4 μ f := by
  rw [← choquetForm2_eq_choquetForm3, choquetForm2_eq_choquetForm4]

/-- Canonical Lovász extension bridge: the discrete Choquet integral `choquetForm1 μ f` equals the
canonical `lovaszExtension` of `S ↦ μ S` evaluated at `f`. -/
theorem choquetForm1_eq_lovaszExtension (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm1 μ f = lovaszExtension (fun S : Finset X ↦ μ (S : Set X)) f := by
  classical
  let n := Fintype.card X
  let σ : Fin n ≃ X := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  let τ : Fin n ≃ X := Fin.revPerm.trans σ
  let g : Finset X → ℝ := fun S ↦ μ (S : Set X)
  have hτ_anti : Antitone ((f : X → ℝ) ∘ τ) := by
    intro i j hij
    change f (σ (Fin.rev j)) ≤ f (σ (Fin.rev i))
    exact isSortingEquiv_iff.mp hσ (Fin.rev_le_rev.mpr hij)
  have hpref_succ : ∀ i : Fin n,
      ((chainPrefix τ (Fin.rev i).succ : Finset X) : Set X) = suffixSet σ i.1 := by
    intro i
    ext x
    simp only [Finset.mem_coe, mem_chainPrefix_iff, mem_suffixSet_iff]
    have hsymm : τ.symm x = Fin.rev (σ.symm x) := rfl
    rw [hsymm, Fin.val_succ, Fin.val_rev]
    have hi : i.1 < n := i.2
    have hx : (σ.symm x).1 < n := (σ.symm x).2
    rw [Fin.val_rev]
    omega
  have hpref_cast : ∀ i : Fin n,
      ((chainPrefix τ (Fin.rev i).castSucc : Finset X) : Set X) = suffixSet σ (i.1 + 1) := by
    intro i
    ext x
    simp only [Finset.mem_coe, mem_chainPrefix_iff, mem_suffixSet_iff]
    have hsymm : τ.symm x = Fin.rev (σ.symm x) := rfl
    rw [hsymm, Fin.val_castSucc, Fin.val_rev]
    have hi : i.1 < n := i.2
    have hx : (σ.symm x).1 < n := (σ.symm x).2
    rw [Fin.val_rev]
    omega
  rw [lovaszExtension_eq_sum_greedyVec g hτ_anti, ← Equiv.sum_comp τ]
  have hrev_sum : (∑ j : Fin n, f (τ j) * greedyVec g τ (τ j)) =
      ∑ i : Fin n, f (τ (Fin.revPerm i)) * greedyVec g τ (τ (Fin.revPerm i)) :=
    (Equiv.sum_comp Fin.revPerm (fun j ↦ f (τ j) * greedyVec g τ (τ j))).symm
  rw [hrev_sum, choquetForm1_def, choquetForm1Perm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hτ_rev : τ (Fin.revPerm i) = σ i := by
    change σ (Fin.rev (Fin.rev i)) = σ i
    rw [Fin.rev_rev]
  rw [greedyVec_sigma g τ (Fin.revPerm i), hτ_rev]
  change f (σ i) * (μ (suffixSet σ i.1) - μ (suffixSet σ (i.1 + 1))) =
    f (σ i) * (μ (chainPrefix τ (Fin.rev i).succ : Set X) -
      μ (chainPrefix τ (Fin.rev i).castSucc : Set X))
  rw [hpref_succ i, hpref_cast i]

/-- On a finite discrete measurable space, the Möbius-transform Choquet expression `choquetForm4`
equals the canonical `lovaszExtension`. -/
theorem choquetForm4_eq_lovaszExtension [DiscreteMeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    choquetForm4 μ f = lovaszExtension (fun S : Finset X ↦ μ (S : Set X)) f := by
  rw [← choquetForm1_eq_choquetForm4, choquetForm1_eq_lovaszExtension]

end DiscreteChoquetForms

/-! ### Generalized Lovász extension and Owen extension -/

section GeneralizedLovaszAndOwen

/-- Möbius-based generalization of the Lovász extension on a finite space:
$\sum_{\emptyset \neq D \subseteq X} \mathsf{A}(f \mid D) \circ \mathsf{Mob}_\mu(D)$. -/
noncomputable def genLovaszOp {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (𝒜 : CondAggFamily X)
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  ∑ D ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
    op (𝒜.eval (D : Set X) f) (mobiusTransform μ (D : Set X))

/-- Definitional unfolding of `genLovaszOp`. -/
theorem genLovaszOp_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (𝒜 : CondAggFamily X)
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    genLovaszOp op 𝒜 μ f =
      ∑ D ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
        op (𝒜.eval (D : Set X) f) (mobiusTransform μ (D : Set X)) := by rfl

/-- On a finite discrete measurable space, `choquetSugenoOp` on `decompOne X` with the diagonal
relation, kernel `L(x, y, z, w) = op y w`, and `μhat = mobiusTransform μ` equals `genLovaszOp`. -/
theorem choquetSugenoOp_decompOne_mobius_eq_genLovaszOp {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (𝒜₀ 𝒜 : CondAggFamily X) (μ : MonotoneMeasure X)
    (f : NonnegBddMeasFun X)
    (hfin : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ decompOne X → 𝒟.Finite := fun _ _ ↦ Set.toFinite _) :
    choquetSugenoOp (decompOne X) (RelationFamily.diagonal (decompOne X) hfin)
        (fun _ y _ w ↦ op y w) 𝒜₀ 𝒜 μ (mobiusTransform μ) f =
      genLovaszOp op 𝒜 μ f := by
  classical
  have hmem : nonemptyMeasurableSets X ∈ decompOne X := mem_decompOne_iff.mpr rfl
  have himg : ((choquetSugenoTerm (RelationFamily.diagonal (decompOne X) hfin)
      (fun _ y _ w ↦ op y w) 𝒜₀ 𝒜 μ (mobiusTransform μ) f) ''
      ((decompOne X : DecompSystem X) : Set (Set (Set X)))) =
      {choquetSugenoTerm (RelationFamily.diagonal (decompOne X) hfin)
        (fun _ y _ w ↦ op y w) 𝒜₀ 𝒜 μ (mobiusTransform μ) f (nonemptyMeasurableSets X)} := by
    ext v
    simp only [Set.mem_image, SetLike.mem_coe, mem_decompOne_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h, hv⟩ ↦ hv ▸ congrArg _ h, fun hv ↦ ⟨_, rfl, hv.symm⟩⟩
  rw [choquetSugenoOp_def, himg, csSup_singleton, choquetSugenoTerm_def,
    RelationFamily.diagonal_rel_eq (decompOne X) hfin hmem, Finset.sum_image, genLovaszOp_def]
  · refine Finset.sum_nbij' (fun D ↦ D.toFinite.toFinset) (fun S ↦ (S : Set X)) ?_ ?_ ?_ ?_ ?_
    · intro D hD
      have hD' : D ∈ nonemptyMeasurableSets X := (hfin hmem).mem_toFinset.mp hD
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Set.Finite.toFinset_nonempty]
      exact hD'.2
    · intro S hS
      rw [(hfin hmem).mem_toFinset, mem_nonemptyMeasurableSets_iff]
      exact ⟨MeasurableSet.of_discrete, Finset.coe_nonempty.mpr (Finset.mem_filter.mp hS).2⟩
    · intro D _
      exact Set.Finite.coe_toFinset _
    · intro S _
      exact Finset.finite_toSet_toFinset S
    · intro D _
      rw [Set.Finite.coe_toFinset]
  · intro A _ B _ hAB
    exact congrArg Prod.fst hAB

/-- For product operation `(· * ·)` and `infFamily X`, `genLovaszOp` coincides with
`choquetForm4`. -/
theorem genLovaszOp_mul_infFamily_eq_choquetForm4 {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    genLovaszOp (· * ·) (infFamily X) μ f = choquetForm4 μ f := by
  rw [genLovaszOp_def, choquetForm4_def]
  exact Finset.sum_congr rfl fun D _ ↦ mul_comm _ _

/-- On a finite discrete measurable space, `genLovaszOp` with `(· * ·)` and `infFamily X` recovers
the canonical `lovaszExtension`. -/
theorem genLovaszOp_mul_infFamily_eq_lovaszExtension {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    genLovaszOp (· * ·) (infFamily X) μ f =
      lovaszExtension (fun S : Finset X ↦ μ (S : Set X)) f := by
  rw [genLovaszOp_mul_infFamily_eq_choquetForm4, choquetForm4_eq_lovaszExtension]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hpt : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hfga
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
          (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      hpt (hfa.trans hfga)

/-- The product conditional aggregation operator
$\mathsf{A}^{\mathrm{prod}}(f \mid D) = \prod_{x \in D} f(x)$ on a finite space. -/
noncomputable def prodCondAggOp {X : Type*} [Fintype X] [MeasurableSpace X]
    (D : Set X) (hD : D ∈ nonemptyMeasurableSets X) :
    CondAggOp X D hD where
  toFun f := by
    classical
    exact ∏ x ∈ D.toFinite.toFinset, f x
  nonneg' f := by
    classical
    exact Finset.prod_nonneg fun x _ ↦ f.nonneg x
  mono_on' f g hfg := by
    classical
    exact finset_prod_le_prod_nonneg D.toFinite.toFinset (fun x _ ↦ f.nonneg x)
      (fun x hx ↦ hfg x (D.toFinite.mem_toFinset.mp hx))
  map_indicator_compl' := by
    classical
    obtain ⟨x₀, hx₀⟩ := hD.2
    refine Finset.prod_eq_zero (D.toFinite.mem_toFinset.mpr hx₀) ?_
    exact NonnegBddMeasFun.indicator_of_notMem hD.1.compl (Set.notMem_compl_iff.mpr hx₀)

/-- Evaluation of `prodCondAggOp`. -/
@[simp, grind =]
theorem prodCondAggOp_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X) :
    prodCondAggOp D hD f = (by classical exact ∏ x ∈ D.toFinite.toFinset, f x) := by rfl

/-- The product family of conditional aggregation operators $\mathscr{A}^{\mathrm{prod}}$ on a
finite space. -/
noncomputable def prodCondAggFamily (X : Type*) [Fintype X] [MeasurableSpace X] :
    CondAggFamily X where
  op D hD := prodCondAggOp D hD

/-- Projection of `prodCondAggFamily` to `prodCondAggOp`. -/
@[simp, grind =]
theorem prodCondAggFamily_op {X : Type*} [Fintype X] [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) :
    (prodCondAggFamily X).op D hD = prodCondAggOp D hD := by rfl

/-- Evaluation of `prodCondAggFamily` on a nonempty measurable set $D \in \Sigma_0$. -/
theorem prodCondAggFamily_eval_of_mem {X : Type*} [Fintype X] [MeasurableSpace X]
    {D : Set X} (hD : D ∈ nonemptyMeasurableSets X) (f : NonnegBddMeasFun X) :
    (prodCondAggFamily X).eval D f = (by classical exact ∏ x ∈ D.toFinite.toFinset, f x) := by
  rw [CondAggFamily.eval_of_mem _ hD, prodCondAggFamily_op, prodCondAggOp_apply]

/-- Evaluation of `prodCondAggFamily` on a nonempty `Finset X` when singletons are measurable. -/
theorem prodCondAggFamily_eval_finset {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (D : Finset X) (hD : D.Nonempty) (f : NonnegBddMeasFun X) :
    (prodCondAggFamily X).eval (D : Set X) f = ∏ x ∈ D, f x := by
  classical
  have hmem : (D : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨Finset.measurableSet D, Finset.coe_nonempty.mpr hD⟩
  rw [prodCondAggFamily_eval_of_mem hmem]
  simp only [Finset.finite_toSet_toFinset]

/-- Generalized Owen extension of a monotone measure $\mu$: `genLovaszOp` specialized to
`prodCondAggFamily X`. -/
noncomputable def genOwenExtension {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  genLovaszOp op (prodCondAggFamily X) μ f

/-- Definitional unfolding of `genOwenExtension`. -/
theorem genOwenExtension_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    genOwenExtension op μ f = genLovaszOp op (prodCondAggFamily X) μ f := by rfl

/-- Classical Owen multilinear extension of a monotone measure $\mu$:
$\sum_{\emptyset \neq D \subseteq X} \bigl(\prod_{x \in D} f(x)\bigr) \cdot
\mathsf{Mob}_\mu(D)$. -/
noncomputable def owenExtension {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) : ℝ :=
  genOwenExtension (· * ·) μ f

/-- Definitional unfolding of `owenExtension`. -/
theorem owenExtension_def {X : Type*} [Fintype X] [MeasurableSpace X]
    (μ : MonotoneMeasure X) (f : NonnegBddMeasFun X) :
    owenExtension μ f = genOwenExtension (· * ·) μ f := by rfl

/-- The Owen extension extends $\mu$ from coalitions to $[0, \infty)^X$: evaluating
`owenExtension μ` on the indicator function of any `S : Finset X` recovers `μ S`. -/
theorem owenExtension_indicator {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : MonotoneMeasure X) (S : Finset X)
    (hS : MeasurableSet (S : Set X) := Finset.measurableSet S) :
    owenExtension μ (NonnegBddMeasFun.indicator (S : Set X) hS) = μ (S : Set X) := by
  classical
  rw [owenExtension_def, genOwenExtension_def, genLovaszOp_def]
  have hterm : ∀ D ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
      (prodCondAggFamily X).eval (D : Set X) (NonnegBddMeasFun.indicator (S : Set X) hS) *
        mobiusTransform μ (D : Set X) =
      if D ⊆ S then mobiusTransform μ (D : Set X) else 0 := by
    intro D hD
    have hDne : D.Nonempty := (Finset.mem_filter.mp hD).2
    rw [prodCondAggFamily_eval_finset D hDne]
    split_ifs with hsub
    · have hprod : (∏ x ∈ D, NonnegBddMeasFun.indicator (S : Set X) hS x) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        exact NonnegBddMeasFun.indicator_of_mem hS (hsub hx)
      rw [hprod, one_mul]
    · obtain ⟨x₀, hx₀D, hx₀S⟩ := Finset.not_subset.mp hsub
      have hprod : (∏ x ∈ D, NonnegBddMeasFun.indicator (S : Set X) hS x) = 0 := by
        refine Finset.prod_eq_zero hx₀D ?_
        exact NonnegBddMeasFun.indicator_of_notMem hS (by simpa using hx₀S)
      rw [hprod, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset X).powerset.filter Finset.Nonempty).filter (· ⊆ S) =
      S.powerset.filter Finset.Nonempty := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨Finset.subset_univ _, h.2⟩, h.1⟩⟩
  rw [hfilt]
  have hadd0 : ∑ D ∈ S.powerset.filter Finset.Nonempty, mobiusTransform μ (D : Set X) =
      ∑ D ∈ S.powerset, mobiusTransform μ (D : Set X) := by
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset Finset.Nonempty]
    have hempty : ∑ D ∈ S.powerset.filter (fun D ↦ ¬ D.Nonempty),
        mobiusTransform μ (D : Set X) = 0 := by
      refine Finset.sum_eq_zero fun D hD ↦ ?_
      have hDeq : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hD).2
      rw [hDeq, Finset.coe_empty, SignedSetFun.map_empty]
    rw [hempty, add_zero]
  rw [hadd0, sum_mobiusTransform_powerset]

end GeneralizedLovaszAndOwen

/-! ### Complement relation and Jin et al. discrete Choquet representation -/

section ComplementRelationAndJin

/-- The complement relation $\mathcal{R}(\Sigma_0) = \{(D, D^c) : D \in \Sigma_0\}$ on
`decompOne X` for a finite space `X`. -/
noncomputable def complRel (X : Type*) [Finite X] [MeasurableSpace X] :
    RelationFamily (decompOne X) where
  rel 𝒟 := by
    classical
    exact if 𝒟 ∈ decompOne X then
      (nonemptyMeasurableSets X).toFinite.toFinset.image (fun D ↦ (D, Dᶜ))
    else ∅
  mem_domain' 𝒟 h𝒟 p hp := by
    classical
    have h𝒟_eq : 𝒟 = nonemptyMeasurableSets X := mem_decompOne_iff.mp h𝒟
    simp only [h𝒟, ↓reduceIte, Finset.mem_image, Set.Finite.mem_toFinset] at hp
    obtain ⟨D, hD, rfl⟩ := hp
    refine ⟨Or.inl (h𝒟_eq.symm ▸ hD), ?_⟩
    rcases Set.eq_empty_or_nonempty Dᶜ with hDc | hDc
    · exact Or.inr hDc
    · exact Or.inl (h𝒟_eq.symm ▸ ⟨hD.1.compl, hDc⟩)

/-- Evaluation of `(complRel X).rel 𝒟` on `𝒟 ∈ decompOne X`. -/
theorem complRel_rel_eq {X : Type*} [Finite X] [MeasurableSpace X] {𝒟 : Set (Set X)}
    (h𝒟 : 𝒟 ∈ decompOne X) :
    (complRel X).rel 𝒟 = by
      classical
      exact (nonemptyMeasurableSets X).toFinite.toFinset.image (fun D ↦ (D, Dᶜ)) := by
  classical
  dsimp only [complRel]
  exact ite_eq_left_iff.mpr fun hc ↦ (hc h𝒟).elim

/-- Subset-complement representation of `choquetSugenoOp` on `decompOne X` with `complRel X`,
kernel `(x - y)_+ ∘ z`, `infFamily X`, and `supFamily X`. -/
theorem choquetSugenoOp_complRel_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (op : ℝ → ℝ → ℝ) (μ : MonotoneMeasure X)
    (μhat : SignedSetFun X) (f : NonnegBddMeasFun X) :
    choquetSugenoOp (decompOne X) (complRel X)
        (fun x y z _ ↦ op (posPart (x - y)) z) (infFamily X) (supFamily X) μ μhat f =
      ∑ D ∈ (Finset.univ : Finset X).powerset.filter Finset.Nonempty,
        op (posPart ((infFamily X).eval (D : Set X) f -
          (supFamily X).eval (D : Set X)ᶜ f)) (μ (D : Set X)) := by
  classical
  have hmem : nonemptyMeasurableSets X ∈ decompOne X := mem_decompOne_iff.mpr rfl
  have himg : ((choquetSugenoTerm (complRel X)
      (fun x y z _ ↦ op (posPart (x - y)) z) (infFamily X) (supFamily X) μ μhat f) ''
      ((decompOne X : DecompSystem X) : Set (Set (Set X)))) =
      {choquetSugenoTerm (complRel X)
        (fun x y z _ ↦ op (posPart (x - y)) z) (infFamily X) (supFamily X) μ μhat f
        (nonemptyMeasurableSets X)} := by
    ext v
    simp only [Set.mem_image, SetLike.mem_coe, mem_decompOne_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h, hv⟩ ↦ hv ▸ congrArg _ h, fun hv ↦ ⟨_, rfl, hv.symm⟩⟩
  rw [choquetSugenoOp_def, himg, csSup_singleton, choquetSugenoTerm_def,
    complRel_rel_eq hmem, Finset.sum_image]
  · refine Finset.sum_nbij' (fun D ↦ D.toFinite.toFinset) (fun S ↦ (S : Set X)) ?_ ?_ ?_ ?_ ?_
    · intro D hD
      have hD' : D ∈ nonemptyMeasurableSets X :=
        (nonemptyMeasurableSets X).toFinite.mem_toFinset.mp hD
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Set.Finite.toFinset_nonempty]
      exact hD'.2
    · intro S hS
      rw [(nonemptyMeasurableSets X).toFinite.mem_toFinset, mem_nonemptyMeasurableSets_iff]
      exact ⟨MeasurableSet.of_discrete, Finset.coe_nonempty.mpr (Finset.mem_filter.mp hS).2⟩
    · intro D _
      exact Set.Finite.coe_toFinset _
    · intro S _
      exact Finset.finite_toSet_toFinset S
    · intro D _
      rw [Set.Finite.coe_toFinset]
  · intro A _ B _ hAB
    exact congrArg Prod.fst hAB

/-- Jin et al. discrete Choquet representation: with `op = (· * ·)`, the subset-complement
`choquetSugenoOp` on `complRel X` equals `choquetForm2 μ f`. -/
theorem choquetSugenoOp_complRel_mul_eq_choquetForm2 {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    choquetSugenoOp (decompOne X) (complRel X)
        (fun x y z _ ↦ posPart (x - y) * z) (infFamily X) (supFamily X) μ μhat f =
      choquetForm2 μ f := by
  classical
  rw [choquetSugenoOp_complRel_eq_sum (· * ·) μ μhat f, choquetForm2_def, choquetForm2Perm_def]
  let n := Fintype.card X
  let σ := sortingEquiv f
  have hσ : IsSortingEquiv f σ := isSortingEquiv_sortingEquiv f
  let Ppos := (Finset.univ : Finset X).powerset.filter Finset.Nonempty
  let φ : Fin n → Finset X := fun i ↦ (suffixSet σ i.1).toFinite.toFinset
  let term : Finset X → ℝ := fun D ↦
    posPart ((infFamily X).eval (D : Set X) f - (supFamily X).eval (D : Set X)ᶜ f) *
      μ (D : Set X)
  have hφ_coe : ∀ i : Fin n, (φ i : Set X) = suffixSet σ i.1 :=
    fun i ↦ Set.Finite.coe_toFinset _
  have hφ_mem : ∀ i : Fin n, φ i ∈ Ppos := by
    intro i
    simp only [Ppos, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      ← Finset.coe_nonempty, hφ_coe i]
    exact (suffixSet_mem_sigma0 σ i).2
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hset : suffixSet σ i.1 = suffixSet σ j.1 := by
      rw [← hφ_coe i, ← hφ_coe j, hij]
    exact (suffixSet_strictAnti σ).injective hset
  have hsub : Finset.univ.image φ ⊆ Ppos := by
    intro D hD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
    exact hφ_mem i
  have hvanish : ∀ D ∈ Ppos, D ∉ Finset.univ.image φ → term D = 0 := by
    intro D hD hnot
    have hDne : D.Nonempty := (Finset.mem_filter.mp hD).2
    let ID : Finset (Fin n) := D.image σ.symm
    have hIDne : ID.Nonempty := hDne.image σ.symm
    let m : Fin n := ID.min' hIDne
    have hm_mem : σ m ∈ D := by
      obtain ⟨x, hxD, hxm⟩ := Finset.mem_image.mp (Finset.min'_mem ID hIDne)
      have hxeq : σ m = x := (σ.eq_symm_apply).mp hxm.symm
      exact hxeq ▸ hxD
    have hD_sub : (D : Set X) ⊆ suffixSet σ m.1 := by
      intro x hx
      rw [mem_suffixSet_iff]
      exact Finset.min'_le ID (σ.symm x) (Finset.mem_image_of_mem σ.symm hx)
    have hD_ne_suf : (D : Set X) ≠ suffixSet σ m.1 := by
      intro heq
      apply hnot
      refine Finset.mem_image.mpr ⟨m, Finset.mem_univ m, ?_⟩
      rw [← Finset.coe_inj, hφ_coe m, heq]
    have hnot_sub : ¬ (suffixSet σ m.1 ⊆ (D : Set X)) :=
      fun hc ↦ hD_ne_suf (Set.Subset.antisymm hD_sub hc)
    obtain ⟨y, hy_suf, hy_notD⟩ := Set.not_subset.mp hnot_sub
    have hy_compl : y ∈ (D : Set X)ᶜ := hy_notD
    have hDc_mem : (D : Set X)ᶜ ∈ nonemptyMeasurableSets X :=
      ⟨MeasurableSet.of_discrete, ⟨y, hy_compl⟩⟩
    have hinf_le : (infFamily X).eval (D : Set X) f ≤ f (σ m) := by
      rw [infFamily_eval_finset D hDne f]
      exact Finset.inf'_le f hm_mem
    have hm_le_y : f (σ m) ≤ f y := by
      have hidx : m ≤ σ.symm y := by simpa using hy_suf
      simpa using isSortingEquiv_iff.mp hσ hidx
    have hy_le_sup : f y ≤ (supFamily X).eval (D : Set X)ᶜ f := by
      rw [supFamily_eval_of_mem hDc_mem]
      exact le_csSup (f.bddAbove_image _) ⟨y, hy_compl, rfl⟩
    have hdiff_nonpos :
        (infFamily X).eval (D : Set X) f - (supFamily X).eval (D : Set X)ᶜ f ≤ 0 := by
      linarith
    simp only [term, posPart_of_nonpos hdiff_nonpos, zero_mul]
  change (∑ D ∈ Ppos, term D) =
    ∑ i : Fin n,
      (f (σ i) - (if h : 0 < i.1 then f (σ ⟨i.1 - 1, by omega⟩) else 0)) * μ (suffixSet σ i.1)
  rw [← Finset.sum_subset hsub hvanish, Finset.sum_image (fun i _ j _ hij ↦ hφ_inj hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [term]
  rw [hφ_coe i, infFamily_eval_suffixSet hσ i, compl_suffixSet]
  by_cases hi : 0 < i.1
  · let i' : Fin n := ⟨i.1 - 1, by omega⟩
    have hsup : (supFamily X).eval (prefixSet σ i.1) f = f (σ i') := by
      have hi_eq : i.1 = i'.1 + 1 := by simp [i']; omega
      rw [hi_eq]
      exact supFamily_eval_prefixSet hσ i'
    rw [hsup, dite_eq_left_of_eq_true (eq_true hi)]
    have hle : f (σ i') ≤ f (σ i) :=
      isSortingEquiv_iff.mp hσ (show i' ≤ i by change i.1 - 1 ≤ i.1; omega)
    rw [posPart_of_nonneg (sub_nonneg.mpr hle)]
  · have hi0 : i.1 = 0 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hi), hi0, prefixSet_zero, CondAggFamily.eval_empty,
      sub_zero, posPart_of_nonneg (f.nonneg (σ i))]

/-- Jin et al. discrete Choquet representation equated to `choquetForm1 μ f`. -/
theorem choquetSugenoOp_complRel_mul_eq_choquetForm1 {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (f : NonnegBddMeasFun X) :
    choquetSugenoOp (decompOne X) (complRel X)
        (fun x y z _ ↦ posPart (x - y) * z) (infFamily X) (supFamily X) μ μhat f =
      choquetForm1 μ f := by
  rw [choquetSugenoOp_complRel_mul_eq_choquetForm2, choquetForm1_eq_choquetForm2]

/-- Jin et al. discrete Choquet representation equated to the canonical `lovaszExtension`. -/
theorem choquetSugenoOp_complRel_mul_eq_lovaszExtension {X : Type*} [Fintype X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : MonotoneMeasure X)
    (μhat : SignedSetFun X) (f : NonnegBddMeasFun X) :
    choquetSugenoOp (decompOne X) (complRel X)
        (fun x y z _ ↦ posPart (x - y) * z) (infFamily X) (supFamily X) μ μhat f =
      lovaszExtension (fun S : Finset X ↦ μ (S : Set X)) f := by
  rw [choquetSugenoOp_complRel_mul_eq_choquetForm1, choquetForm1_eq_lovaszExtension]

end ComplementRelationAndJin

/-! ### Generalized $p$-variation and canonical Wiener $p$-variation bridge -/

section GeneralizedPVariation

/-- Generalized $p$-variation $\mathrm{V}^p_{\mathscr{A}}(f)$ defined via `choquetSugenoOp` with
kernel $|x - y|^p$ and matching conditional aggregation families
$\mathscr{A} = \widehat{\mathscr{A}}$. -/
noncomputable def genPVariation {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) (p : ℝ) (𝒜 : CondAggFamily X)
    (μ₀ : MonotoneMeasure X) (μhat₀ : SignedSetFun X) (f : NonnegBddMeasFun X) : ℝ :=
  choquetSugenoOp ℋ ℛ (fun x y _ _ ↦ |x - y| ^ p) 𝒜 𝒜 μ₀ μhat₀ f

/-- Definitional unfolding of `genPVariation`. -/
theorem genPVariation_def {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) (p : ℝ) (𝒜 : CondAggFamily X)
    (μ₀ : MonotoneMeasure X) (μhat₀ : SignedSetFun X) (f : NonnegBddMeasFun X) :
    genPVariation ℋ ℛ p 𝒜 μ₀ μhat₀ f =
      choquetSugenoOp ℋ ℛ (fun x y _ _ ↦ |x - y| ^ p) 𝒜 𝒜 μ₀ μhat₀ f := by rfl

/-- `genPVariation` is independent of the auxiliary monotone measure `μ₀` and signed set function
`μhat₀`. -/
theorem genPVariation_congr_measures {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) (p : ℝ) (𝒜 : CondAggFamily X)
    (μ₀ μ₁ : MonotoneMeasure X) (μhat₀ μhat₁ : SignedSetFun X) (f : NonnegBddMeasFun X) :
    genPVariation ℋ ℛ p 𝒜 μ₀ μhat₀ f = genPVariation ℋ ℛ p 𝒜 μ₁ μhat₁ f := by
  rw [genPVariation_def, genPVariation_def, choquetSugenoOp_def, choquetSugenoOp_def]
  rfl

/-- Explicit supremum representation of `genPVariation`. -/
theorem genPVariation_eq_sSup {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) (p : ℝ) (𝒜 : CondAggFamily X)
    (μ₀ : MonotoneMeasure X) (μhat₀ : SignedSetFun X) (f : NonnegBddMeasFun X) :
    genPVariation ℋ ℛ p 𝒜 μ₀ μhat₀ f =
      sSup ((fun 𝒟 ↦ ∑ q ∈ ℛ.rel 𝒟, |𝒜.eval q.1 f - 𝒜.eval q.2 f| ^ p) ''
        (ℋ : Set (Set (Set X)))) := by
  rw [genPVariation_def, choquetSugenoOp_def]
  rfl

/-- When $\mathcal{R}(\mathcal{D}) \subseteq \mathcal{D} \times \mathcal{D}$, every pair in
`ℛ.rel 𝒟` consists of nonempty measurable conditional sets in $\Sigma_0$, so the collection sum
evaluates the genuine conditional aggregation operators `𝒜.op` on both entries with no empty-set
boundary terms. -/
theorem choquetSugenoTerm_pVariation_of_subset {X : Type*} [MeasurableSpace X]
    {ℋ : DecompSystem X} (ℛ : RelationFamily ℋ) (p : ℝ) (𝒜 : CondAggFamily X)
    (μ₀ : MonotoneMeasure X) (μhat₀ : SignedSetFun X) (f : NonnegBddMeasFun X)
    {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ)
    (hsub : ∀ q ∈ ℛ.rel 𝒟, q.1 ∈ 𝒟 ∧ q.2 ∈ 𝒟) :
    choquetSugenoTerm ℛ (fun x y _ _ ↦ |x - y| ^ p) 𝒜 𝒜 μ₀ μhat₀ f 𝒟 =
      ∑ q ∈ (ℛ.rel 𝒟).attach,
        |𝒜.op q.1.1 (ℋ.mem_sigma0 h𝒟 (hsub q.1 q.2).1) f -
          𝒜.op q.1.2 (ℋ.mem_sigma0 h𝒟 (hsub q.1 q.2).2) f| ^ p := by
  rw [choquetSugenoTerm_def, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [CondAggFamily.eval_of_mem _ (ℋ.mem_sigma0 h𝒟 (hsub q.1 q.2).1),
    CondAggFamily.eval_of_mem _ (ℋ.mem_sigma0 h𝒟 (hsub q.1 q.2).2)]

/-- On any measurable space with measurable singletons, `infFamily` evaluates on `{x}` to point
evaluation `f x`. -/
theorem infFamily_eval_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) (f : NonnegBddMeasFun X) :
    (infFamily X).eval ({x} : Set X) f = f x := by
  have hx : ({x} : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨measurableSet_singleton x, Set.singleton_nonempty x⟩
  rw [infFamily_eval_of_mem hx, Set.image_singleton, csInf_singleton]

/-- Decomposition system of finite endpoint-anchored singleton meshes
$\{\{x_0\}, \{x_1\}, \dots, \{x_n\}\}$ of $[a, b]$ ($a < b$, $n \ge 1$,
$a = x_0 < x_1 < \dots < x_n = b$). -/
def meshDecomp (a b : ℝ) (hab : a < b) : DecompSystem (Set.Icc a b) where
  collections := {𝒟 : Set (Set (Set.Icc a b)) |
    ∃ (n : ℕ) (_ : 0 < n) (pts : Fin (n + 1) → Set.Icc a b),
      StrictMono pts ∧ (pts 0).1 = a ∧ (pts (Fin.last n)).1 = b ∧
      𝒟 = Set.range fun k : Fin (n + 1) ↦ ({pts k} : Set (Set.Icc a b))}
  nonempty' := by
    let a_pt : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
    let b_pt : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
    refine ⟨_, 1, Nat.one_pos, ![a_pt, b_pt], ?_, rfl, rfl, rfl⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij.ne rfl)
    · exact hab
    · exact False.elim (Nat.not_lt_zero _ hij)
    · exact False.elim (hij.ne rfl)
  subset_sigma0' := by
    rintro _ ⟨n, _, pts, _, _, _, rfl⟩ _ ⟨k, rfl⟩
    exact ⟨measurableSet_singleton (pts k), Set.singleton_nonempty (pts k)⟩

/-- Membership in `meshDecomp a b hab`. -/
@[simp, grind =]
theorem mem_meshDecomp_iff {a b : ℝ} (hab : a < b) {𝒟 : Set (Set (Set.Icc a b))} :
    𝒟 ∈ meshDecomp a b hab ↔
      ∃ (n : ℕ) (_ : 0 < n) (pts : Fin (n + 1) → Set.Icc a b),
        StrictMono pts ∧ (pts 0).1 = a ∧ (pts (Fin.last n)).1 = b ∧
        𝒟 = Set.range fun k : Fin (n + 1) ↦ ({pts k} : Set (Set.Icc a b)) := by rfl

private lemma strictMono_fin_eq_of_range_eq {α : Type*} [LinearOrder α]
    {m₁ m₂ : ℕ} {f : Fin m₁ → α} {g : Fin m₂ → α}
    (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) :
    ∃ hm : m₁ = m₂, ∀ i : Fin m₁, f i = g (finCongr hm i) := by
  have hcard1 : (Set.range f).ncard = m₁ := by
    rw [Set.ncard_range_of_injective hf.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard2 : (Set.range g).ncard = m₂ := by
    rw [Set.ncard_range_of_injective hg.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hm : m₁ = m₂ := by rw [← hcard1, hr, hcard2]
  subst hm
  refine ⟨rfl, ?_⟩
  have haux : ∀ k : ℕ, ∀ hk : k < m₁, f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      obtain ⟨u, hu⟩ : f ⟨k, hk⟩ ∈ Set.range g := hr ▸ ⟨⟨k, hk⟩, rfl⟩
      have hku : (⟨k, hk⟩ : Fin m₁) ≤ u := by
        change k ≤ u.1
        by_contra! hlt
        have heq := ih u.1 hlt u.2
        have hinj := hf.injective (heq.trans hu)
        exact hlt.ne (congrArg Fin.val hinj)
      obtain ⟨v, hv⟩ : g ⟨k, hk⟩ ∈ Set.range f := hr.symm ▸ ⟨⟨k, hk⟩, rfl⟩
      have hkv : (⟨k, hk⟩ : Fin m₁) ≤ v := by
        change k ≤ v.1
        by_contra! hlt
        have heq := ih v.1 hlt v.2
        have hinj := hg.injective (heq.symm.trans hv)
        exact hlt.ne (congrArg Fin.val hinj)
      exact le_antisymm (hv ▸ hf.monotone hkv) (hu ▸ hg.monotone hku)
  intro i
  exact haux i.1 i.2

private lemma range_eq_of_singleton_range_eq {α : Type*} {ι₁ ι₂ : Type*}
    {f : ι₁ → α} {g : ι₂ → α}
    (h : (Set.range fun i ↦ ({f i} : Set α)) = Set.range fun j ↦ ({g j} : Set α)) :
    Set.range f = Set.range g := by
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : ({f i} : Set α) ∈ Set.range fun j ↦ ({g j} : Set α) := h ▸ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, Set.singleton_eq_singleton_iff.mp hj⟩
  · rintro ⟨j, rfl⟩
    have hmem : ({g j} : Set α) ∈ Set.range fun i ↦ ({f i} : Set α) := h.symm ▸ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, Set.singleton_eq_singleton_iff.mp hi⟩

private noncomputable def meshChosenLen {a b : ℝ} {hab : a < b} {𝒟 : Set (Set (Set.Icc a b))}
    (h𝒟 : 𝒟 ∈ meshDecomp a b hab) : ℕ :=
  (mem_meshDecomp_iff hab |>.mp h𝒟).choose

private noncomputable def meshChosenPts {a b : ℝ} {hab : a < b} {𝒟 : Set (Set (Set.Icc a b))}
    (h𝒟 : 𝒟 ∈ meshDecomp a b hab) : Fin (meshChosenLen h𝒟 + 1) → Set.Icc a b :=
  (mem_meshDecomp_iff hab |>.mp h𝒟).choose_spec.choose_spec.choose

private lemma meshChosenPts_spec {a b : ℝ} {hab : a < b} {𝒟 : Set (Set (Set.Icc a b))}
    (h𝒟 : 𝒟 ∈ meshDecomp a b hab) :
    StrictMono (meshChosenPts h𝒟) ∧
      𝒟 = Set.range fun k : Fin (meshChosenLen h𝒟 + 1) ↦
        ({meshChosenPts h𝒟 k} : Set (Set.Icc a b)) := by
  have hspec := (mem_meshDecomp_iff hab |>.mp h𝒟).choose_spec.choose_spec.choose_spec
  exact ⟨hspec.1, hspec.2.2.2⟩

/-- Consecutive-singleton relation
$\mathcal{R}(\mathcal{D}) = \{(\{x_{i-1}\}, \{x_i\}) : i \in [n]\}$ on `meshDecomp a b hab`. -/
noncomputable def meshConsecRel (a b : ℝ) (hab : a < b) :
    RelationFamily (meshDecomp a b hab) where
  rel 𝒟 := by
    classical
    exact if h𝒟 : 𝒟 ∈ meshDecomp a b hab then
      Finset.univ.image (fun i : Fin (meshChosenLen h𝒟) ↦
        (({meshChosenPts h𝒟 i.castSucc} : Set (Set.Icc a b)),
          ({meshChosenPts h𝒟 i.succ} : Set (Set.Icc a b))))
    else ∅
  mem_domain' 𝒟 h𝒟 p hp := by
    classical
    simp only [h𝒟, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    have h𝒟_eq := (meshChosenPts_spec h𝒟).2
    exact ⟨Or.inl ((Set.ext_iff.mp h𝒟_eq _).mpr ⟨i.castSucc, rfl⟩),
      Or.inl ((Set.ext_iff.mp h𝒟_eq _).mpr ⟨i.succ, rfl⟩)⟩

/-- Canonical recovery of `(meshConsecRel a b hab).rel` on any strictly monotone singleton mesh:
because the strictly monotone point tuple is uniquely determined by the set of singletons, the
relation equals `Finset.univ.image (fun i : Fin n ↦ ({pts i.castSucc}, {pts i.succ}))`. -/
theorem meshConsecRel_rel_range {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    {pts : Fin (n + 1) → Set.Icc a b} (hmono : StrictMono pts)
    (ha : (pts 0).1 = a) (hb : (pts (Fin.last n)).1 = b) :
    (meshConsecRel a b hab).rel
        (Set.range fun k : Fin (n + 1) ↦ ({pts k} : Set (Set.Icc a b))) =
      Finset.univ.image (fun i : Fin n ↦
        (({pts i.castSucc} : Set (Set.Icc a b)), ({pts i.succ} : Set (Set.Icc a b)))) := by
  classical
  let 𝒟 := Set.range fun k : Fin (n + 1) ↦ ({pts k} : Set (Set.Icc a b))
  have h𝒟 : 𝒟 ∈ meshDecomp a b hab :=
    (mem_meshDecomp_iff hab).mpr ⟨n, hn, pts, hmono, ha, hb, rfl⟩
  dsimp only [meshConsecRel]
  rw [dite_eq_left_of_eq_true (eq_true h𝒟)]
  obtain ⟨hmono₀, h𝒟_eq⟩ := meshChosenPts_spec h𝒟
  obtain ⟨hm, hpts_eq⟩ := strictMono_fin_eq_of_range_eq hmono₀ hmono
    (range_eq_of_singleton_range_eq h𝒟_eq.symm)
  have hn_eq : meshChosenLen h𝒟 = n := Nat.succ.inj hm
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨finCongr hn_eq i, ?_⟩
    have h1 : meshChosenPts h𝒟 i.castSucc = pts (finCongr hn_eq i).castSucc := by
      simpa [finCongr] using hpts_eq i.castSucc
    have h2 : meshChosenPts h𝒟 i.succ = pts (finCongr hn_eq i).succ := by
      simpa [finCongr] using hpts_eq i.succ
    rw [h1, h2]
  · rintro ⟨j, rfl⟩
    refine ⟨(finCongr hn_eq).symm j, ?_⟩
    have h1 : meshChosenPts h𝒟 ((finCongr hn_eq).symm j).castSucc = pts j.castSucc := by
      simpa [finCongr] using hpts_eq ((finCongr hn_eq).symm j).castSucc
    have h2 : meshChosenPts h𝒟 ((finCongr hn_eq).symm j).succ = pts j.succ := by
      simpa [finCongr] using hpts_eq ((finCongr hn_eq).symm j).succ
    rw [h1, h2]

/-- On `(meshDecomp a b hab, meshConsecRel a b hab)` with `infFamily`, `genPVariation` coincides
with the classical partition supremum of $\sum_{i=0}^{n-1} |f(x_{i+1}) - f(x_i)|^p$ over strictly
increasing partitions $a = x_0 < x_1 < \dots < x_n = b$. -/
theorem genPVariation_meshDecomp_eq_sSup {a b : ℝ} (hab : a < b) (p : ℝ)
    (μ₀ : MonotoneMeasure (Set.Icc a b)) (μhat₀ : SignedSetFun (Set.Icc a b))
    (f : NonnegBddMeasFun (Set.Icc a b)) :
    genPVariation (meshDecomp a b hab) (meshConsecRel a b hab) p
        (infFamily (Set.Icc a b)) μ₀ μhat₀ f =
      sSup {v : ℝ | ∃ (n : ℕ) (_ : 0 < n) (pts : Fin (n + 1) → Set.Icc a b),
        StrictMono pts ∧ (pts 0).1 = a ∧ (pts (Fin.last n)).1 = b ∧
        v = ∑ i : Fin n, |f (pts i.succ) - f (pts i.castSucc)| ^ p} := by
  classical
  have hmesh_term : ∀ (n : ℕ) (hn : 0 < n) (pts : Fin (n + 1) → Set.Icc a b),
      StrictMono pts → (pts 0).1 = a → (pts (Fin.last n)).1 = b →
      (∑ q ∈ (meshConsecRel a b hab).rel
          (Set.range fun k : Fin (n + 1) ↦ ({pts k} : Set (Set.Icc a b))),
        |(infFamily (Set.Icc a b)).eval q.1 f -
          (infFamily (Set.Icc a b)).eval q.2 f| ^ p) =
      ∑ i : Fin n, |f (pts i.succ) - f (pts i.castSucc)| ^ p := by
    intro n hn pts hmono ha hb
    rw [meshConsecRel_rel_range hab hn hmono ha hb, Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [infFamily_eval_singleton, infFamily_eval_singleton, abs_sub_comm]
    · intro i _ j _ hij
      have hsing : ({pts i.castSucc} : Set (Set.Icc a b)) = {pts j.castSucc} :=
        congrArg Prod.fst hij
      exact Fin.castSucc_inj.mp (hmono.injective (Set.singleton_eq_singleton_iff.mp hsing))
  rw [genPVariation_eq_sSup]
  congr 1
  ext v
  simp only [Set.mem_image, SetLike.mem_coe, mem_meshDecomp_iff hab, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨𝒟, ⟨n, hn, pts, hmono, ha, hb, rfl⟩, rfl⟩
    exact ⟨n, hn, pts, hmono, ha, hb, hmesh_term n hn pts hmono ha hb⟩
  · rintro ⟨n, hn, pts, hmono, ha, hb, rfl⟩
    exact ⟨_, ⟨n, hn, pts, hmono, ha, hb, rfl⟩, hmesh_term n hn pts hmono ha hb⟩

private lemma exists_mesh_prepend_left {a b : ℝ} (hab : a < b) (p : ℝ)
    (g : Set.Icc a b → ℝ) {m : ℕ} (hm : 0 < m)
    {pts : Fin (m + 1) → Set.Icc a b} (hmono : StrictMono pts) :
    ∃ (m₁ : ℕ) (_ : 0 < m₁) (pts₁ : Fin (m₁ + 1) → Set.Icc a b),
      StrictMono pts₁ ∧ (pts₁ 0).1 = a ∧ pts₁ (Fin.last m₁) = pts (Fin.last m) ∧
      (∑ i : Fin m, |g (pts i.succ) - g (pts i.castSucc)| ^ p) ≤
        ∑ i : Fin m₁, |g (pts₁ i.succ) - g (pts₁ i.castSucc)| ^ p := by
  by_cases ha : (pts 0).1 = a
  · exact ⟨m, hm, pts, hmono, ha, rfl, le_rfl⟩
  · let a_pt : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
    have ha_ne : a_pt ≠ pts 0 := fun hc ↦ ha (congrArg Subtype.val hc).symm
    have ha_lt : a_pt < pts 0 := lt_of_le_of_ne (pts 0).2.1 ha_ne
    let pts₁ : Fin (m + 2) → Set.Icc a b :=
      fun k ↦ if hk : k.1 = 0 then a_pt else pts ⟨k.1 - 1, by omega⟩
    have hmono₁ : StrictMono pts₁ := by
      intro i j hij
      dsimp only [pts₁]
      by_cases hi : i.1 = 0
      · have hj : j.1 ≠ 0 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hj)]
        exact ha_lt.trans_le (hmono.monotone (Fin.zero_le _))
      · have hj : j.1 ≠ 0 := by omega
        rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hj)]
        exact hmono (show (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) < ⟨j.1 - 1, by omega⟩ by
          change i.1 - 1 < j.1 - 1; omega)
    have hlast : pts₁ (Fin.last (m + 1)) = pts (Fin.last m) := by
      dsimp only [pts₁]
      have hne : (Fin.last (m + 1)).1 ≠ 0 := by simp
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      congr 1
    refine ⟨m + 1, Nat.succ_pos m, pts₁, hmono₁, rfl, hlast, ?_⟩
    rw [Fin.sum_univ_succ]
    have hrest : (∑ j : Fin m, |g (pts₁ j.succ.succ) - g (pts₁ j.succ.castSucc)| ^ p) =
        ∑ j : Fin m, |g (pts j.succ) - g (pts j.castSucc)| ^ p := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : pts₁ j.succ.succ = pts j.succ := by
        dsimp only [pts₁]
        have hne : j.succ.succ.1 ≠ 0 := by simp
        rw [dite_eq_right_of_eq_false (eq_false hne)]
        congr 1
      have h2 : pts₁ j.succ.castSucc = pts j.castSucc := by
        dsimp only [pts₁]
        have hne : j.succ.castSucc.1 ≠ 0 := by simp
        rw [dite_eq_right_of_eq_false (eq_false hne)]
        congr 1
      rw [h1, h2]
    rw [hrest]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)

private lemma exists_mesh_append_right {a b : ℝ} (hab : a < b) (p : ℝ)
    (g : Set.Icc a b → ℝ) {m₁ : ℕ} (hm₁ : 0 < m₁)
    {pts₁ : Fin (m₁ + 1) → Set.Icc a b} (hmono₁ : StrictMono pts₁) (ha : (pts₁ 0).1 = a) :
    ∃ (m₂ : ℕ) (_ : 0 < m₂) (pts₂ : Fin (m₂ + 1) → Set.Icc a b),
      StrictMono pts₂ ∧ (pts₂ 0).1 = a ∧ (pts₂ (Fin.last m₂)).1 = b ∧
      (∑ i : Fin m₁, |g (pts₁ i.succ) - g (pts₁ i.castSucc)| ^ p) ≤
        ∑ i : Fin m₂, |g (pts₂ i.succ) - g (pts₂ i.castSucc)| ^ p := by
  by_cases hb : (pts₁ (Fin.last m₁)).1 = b
  · exact ⟨m₁, hm₁, pts₁, hmono₁, ha, hb, le_rfl⟩
  · let b_pt : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
    have hb_ne : pts₁ (Fin.last m₁) ≠ b_pt := fun hc ↦ hb (congrArg Subtype.val hc)
    have hb_lt : pts₁ (Fin.last m₁) < b_pt := lt_of_le_of_ne (pts₁ (Fin.last m₁)).2.2 hb_ne
    let pts₂ : Fin (m₁ + 2) → Set.Icc a b :=
      fun k ↦ if hk : k.1 < m₁ + 1 then pts₁ ⟨k.1, hk⟩ else b_pt
    have hmono₂ : StrictMono pts₂ := by
      intro i j hij
      dsimp only [pts₂]
      by_cases hj : j.1 < m₁ + 1
      · have hi : i.1 < m₁ + 1 := lt_trans hij hj
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)]
        exact hmono₁ hij
      · have hi : i.1 < m₁ + 1 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hj)]
        exact (hmono₁.monotone (Fin.le_last _)).trans_lt hb_lt
    have h0 : (pts₂ 0).1 = a := by
      dsimp only [pts₂]
      have hlt0 : (0 : Fin (m₁ + 2)).1 < m₁ + 1 := by simp
      rw [dite_eq_left_of_eq_true (eq_true hlt0)]
      exact ha
    have hlast : (pts₂ (Fin.last (m₁ + 1))).1 = b := by
      dsimp only [pts₂]
      have hnot : ¬ ((Fin.last (m₁ + 1)).1 < m₁ + 1) := by simp
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
    refine ⟨m₁ + 1, Nat.succ_pos m₁, pts₂, hmono₂, h0, hlast, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hinit : (∑ j : Fin m₁, |g (pts₂ j.castSucc.succ) - g (pts₂ j.castSucc.castSucc)| ^ p) =
        ∑ j : Fin m₁, |g (pts₁ j.succ) - g (pts₁ j.castSucc)| ^ p := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : pts₂ j.castSucc.succ = pts₁ j.succ := by
        dsimp only [pts₂]
        have hlt1 : j.castSucc.succ.1 < m₁ + 1 := by simp [j.2]
        rw [dite_eq_left_of_eq_true (eq_true hlt1)]
        congr 1
      have h2 : pts₂ j.castSucc.castSucc = pts₁ j.castSucc := by
        dsimp only [pts₂]
        have hlt2 : j.castSucc.castSucc.1 < m₁ + 1 := Nat.lt_succ_of_lt j.2
        rw [dite_eq_left_of_eq_true (eq_true hlt2)]
        congr 1
      rw [h1, h2]
    rw [hinit]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p)

/-- Canonical Wiener $p$-variation bridge: when $1 \le p$ and $f$ has finite $p$-variation on
$[a, b]$, `genPVariation` on `(meshDecomp a b hab, meshConsecRel a b hab)` with `infFamily`
equals `(ePVariationOn p (f : Set.Icc a b → ℝ) Set.univ).toReal`. -/
theorem genPVariation_meshDecomp_eq_ePVariationOn {a b : ℝ} (hab : a < b) {p : ℝ} (hp : 1 ≤ p)
    (μ₀ : MonotoneMeasure (Set.Icc a b)) (μhat₀ : SignedSetFun (Set.Icc a b))
    (f : NonnegBddMeasFun (Set.Icc a b))
    (hf : HasFinitePVariationOn p (f : Set.Icc a b → ℝ) Set.univ) :
    genPVariation (meshDecomp a b hab) (meshConsecRel a b hab) p
        (infFamily (Set.Icc a b)) μ₀ μhat₀ f =
      (ePVariationOn p (f : Set.Icc a b → ℝ) Set.univ).toReal := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let g : Set.Icc a b → ℝ := f
  let S : Set ℝ := {v : ℝ | ∃ (n : ℕ) (_ : 0 < n) (pts : Fin (n + 1) → Set.Icc a b),
    StrictMono pts ∧ (pts 0).1 = a ∧ (pts (Fin.last n)).1 = b ∧
    v = ∑ i : Fin n, |g (pts i.succ) - g (pts i.castSucc)| ^ p}
  rw [genPVariation_meshDecomp_eq_sSup hab p μ₀ μhat₀ f]
  change sSup S = (ePVariationOn p g Set.univ).toReal
  let a_pt : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  let b_pt : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
  have h2mono : StrictMono ![a_pt, b_pt] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij.ne rfl)
    · exact hab
    · exact False.elim (Nat.not_lt_zero _ hij)
    · exact False.elim (hij.ne rfl)
  have hS_ne : S.Nonempty := ⟨_, 1, Nat.one_pos, ![a_pt, b_pt], h2mono, rfl, rfl, rfl⟩
  have h2_mem :
      (∑ i : Fin 1, |g (![a_pt, b_pt] i.succ) - g (![a_pt, b_pt] i.castSucc)| ^ p) ∈ S :=
    ⟨1, Nat.one_pos, ![a_pt, b_pt], h2mono, rfl, rfl, rfl⟩
  have h2_nonneg :
      0 ≤ ∑ i : Fin 1, |g (![a_pt, b_pt] i.succ) - g (![a_pt, b_pt] i.castSucc)| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hupper : ∀ v ∈ S, v ≤ (ePVariationOn p g Set.univ).toReal := by
    rintro v ⟨n, _, pts, hmono, _, _, rfl⟩
    let u : ℕ → Set.Icc a b := fun k ↦ if hk : k < n + 1 then pts ⟨k, hk⟩ else pts (Fin.last n)
    have hu_mono : MonotoneOn u (Set.Iic n) := by
      intro i hi j hj hij
      have hi' : i < n + 1 := Nat.lt_succ_of_le hi
      have hj' : j < n + 1 := Nat.lt_succ_of_le hj
      simp only [u, hi', hj', ↓reduceDIte]
      exact hmono.monotone hij
    have hsum_eq : (∑ i : Fin n, |g (pts i.succ) - g (pts i.castSucc)| ^ p) =
        ∑ k ∈ Finset.range n, dist (g (u (k + 1))) (g (u k)) ^ p := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hk1 : i.1 + 1 < n + 1 := Nat.succ_lt_succ i.2
      have hk0 : i.1 < n + 1 := Nat.lt_succ_of_lt i.2
      have hu1 : u (i.1 + 1) = pts i.succ := by
        dsimp only [u]
        rw [dite_eq_left_of_eq_true (eq_true hk1)]
        rfl
      have hu0 : u i.1 = pts i.castSucc := by
        dsimp only [u]
        rw [dite_eq_left_of_eq_true (eq_true hk0)]
        rfl
      rw [hu1, hu0, Real.dist_eq]
    rw [hsum_eq, ← pVariationSeminorm_rpow hp_pos g Set.univ]
    exact hf.sum_dist_rpow_le hp_pos hu_mono (fun _ _ ↦ Set.mem_univ _)
  have hbdd : BddAbove S := ⟨(ePVariationOn p g Set.univ).toReal, hupper⟩
  apply le_antisymm
  · exact csSup_le hS_ne hupper
  · have hsSup_nonneg : 0 ≤ sSup S := h2_nonneg.trans (le_csSup hbdd h2_mem)
    rw [← ENNReal.ofReal_le_ofReal_iff hsSup_nonneg,
      ENNReal.ofReal_toReal (hasFinitePVariationOn_iff.mp hf),
      ePVariationOn_eq_strictMonoOn hp_pos g Set.univ]
    refine iSup_le fun ⟨m, u, hu⟩ ↦ ?_
    have hed : (∑ k ∈ Finset.range m, edist (g (u (k + 1))) (g (u k)) ^ p) =
        ENNReal.ofReal (∑ k ∈ Finset.range m, |g (u (k + 1)) - g (u k)| ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [hed]
    refine ENNReal.ofReal_le_ofReal ?_
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact hsSup_nonneg
    | succ d =>
      let pts0 : Fin (d + 2) → Set.Icc a b := fun k ↦ u k.1
      have hmono0 : StrictMono pts0 := fun i j hij ↦
        hu.1 (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) hij
      have hsum0 : (∑ k ∈ Finset.range (d + 1), |g (u (k + 1)) - g (u k)| ^ p) =
          ∑ i : Fin (d + 1), |g (pts0 i.succ) - g (pts0 i.castSucc)| ^ p := by
        rw [← Fin.sum_univ_eq_sum_range]
        rfl
      rw [hsum0]
      obtain ⟨m₁, hm₁, pts₁, hmono₁, ha₁, _, hle₁⟩ :=
        exists_mesh_prepend_left hab p g (Nat.succ_pos d) hmono0
      obtain ⟨m₂, hm₂, pts₂, hmono₂, ha₂, hb₂, hle₂⟩ :=
        exists_mesh_append_right hab p g hm₁ hmono₁ ha₁
      exact (hle₁.trans hle₂).trans
        (le_csSup hbdd ⟨m₂, hm₂, pts₂, hmono₂, ha₂, hb₂, rfl⟩)

/-- Canonical $p$-variation seminorm bridge: when $1 \le p$ and $f$ has finite $p$-variation on
$[a, b]$, `genPVariation` on `(meshDecomp a b hab, meshConsecRel a b hab)` with `infFamily`
equals `pVariationSeminorm p (f : Set.Icc a b → ℝ) Set.univ ^ p`. -/
theorem genPVariation_meshDecomp_eq_pVariationSeminorm_rpow {a b : ℝ} (hab : a < b) {p : ℝ}
    (hp : 1 ≤ p) (μ₀ : MonotoneMeasure (Set.Icc a b)) (μhat₀ : SignedSetFun (Set.Icc a b))
    (f : NonnegBddMeasFun (Set.Icc a b))
    (hf : HasFinitePVariationOn p (f : Set.Icc a b → ℝ) Set.univ) :
    genPVariation (meshDecomp a b hab) (meshConsecRel a b hab) p
        (infFamily (Set.Icc a b)) μ₀ μhat₀ f =
      pVariationSeminorm p (f : Set.Icc a b → ℝ) Set.univ ^ p := by
  rw [genPVariation_meshDecomp_eq_ePVariationOn hab hp μ₀ μhat₀ f hf,
    pVariationSeminorm_rpow (lt_of_lt_of_le zero_lt_one hp)]

/-- Non-vacuity and concrete evaluation on $[a, b]$ ($a < b$): the affine function
$f(x) = x - a$ belongs to `NonnegBddMeasFun (Set.Icc a b)`, has finite $1$-variation on $[a, b]$,
and satisfies `genPVariation ... 1 ... f = b - a > 0`. -/
theorem genPVariation_meshDecomp_linear_one {a b : ℝ} (hab : a < b)
    (μ₀ : MonotoneMeasure (Set.Icc a b)) (μhat₀ : SignedSetFun (Set.Icc a b)) :
    let f : NonnegBddMeasFun (Set.Icc a b) :=
      { toFun := fun x ↦ x.1 - a
        measurable' := measurable_subtype_coe.sub measurable_const
        nonneg' := fun x ↦ sub_nonneg.mpr x.2.1
        bddAbove' := ⟨b - a, by rintro _ ⟨x, rfl⟩; linarith [x.2.2]⟩ }
    HasFinitePVariationOn 1 (f : Set.Icc a b → ℝ) Set.univ ∧
      genPVariation (meshDecomp a b hab) (meshConsecRel a b hab) 1
        (infFamily (Set.Icc a b)) μ₀ μhat₀ f = b - a := by
  intro f
  have htel : ∀ (n : ℕ), ∀ (v : ℕ → Set.Icc a b), MonotoneOn v (Set.Iic n) →
      ∑ k ∈ Finset.range n, dist (f (v (k + 1))) (f (v k)) ^ (1 : ℝ) ≤ b - a := by
    intro n v hv
    have hstep : ∀ k ∈ Finset.range n,
        dist (f (v (k + 1))) (f (v k)) ^ (1 : ℝ) = (v (k + 1)).1 - (v k).1 := by
      intro k hk
      have hk_le : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hle : (v k).1 ≤ (v (k + 1)).1 := hv (Nat.le_of_succ_le hk_le) hk_le (Nat.le_succ k)
      rw [Real.rpow_one, Real.dist_eq]
      change |((v (k + 1)).1 - a) - ((v k).1 - a)| = (v (k + 1)).1 - (v k).1
      have hsub : ((v (k + 1)).1 - a) - ((v k).1 - a) = (v (k + 1)).1 - (v k).1 := by ring
      rw [hsub, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k ↦ (v k).1) n]
    linarith [(v n).2.2, (v 0).2.1]
  have hf_fin : HasFinitePVariationOn 1 (f : Set.Icc a b → ℝ) Set.univ :=
    hasFinitePVariationOn_of_sum_dist_rpow_le zero_lt_one (fun n v hv _ ↦ htel n v hv)
  refine ⟨hf_fin, ?_⟩
  rw [genPVariation_meshDecomp_eq_sSup hab 1 μ₀ μhat₀ f]
  have hset : {v : ℝ | ∃ (n : ℕ) (_ : 0 < n) (pts : Fin (n + 1) → Set.Icc a b),
      StrictMono pts ∧ (pts 0).1 = a ∧ (pts (Fin.last n)).1 = b ∧
      v = ∑ i : Fin n, |f (pts i.succ) - f (pts i.castSucc)| ^ (1 : ℝ)} = {b - a} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, _, pts, hmono, ha, hb, rfl⟩
      have hterm : ∀ i : Fin n,
          |f (pts i.succ) - f (pts i.castSucc)| ^ (1 : ℝ) =
            (pts i.succ).1 - (pts i.castSucc).1 := by
        intro i
        have hle : (pts i.castSucc).1 ≤ (pts i.succ).1 :=
          hmono.monotone (Fin.castSucc_le_succ i)
        rw [Real.rpow_one]
        change |((pts i.succ).1 - a) - ((pts i.castSucc).1 - a)| =
          (pts i.succ).1 - (pts i.castSucc).1
        have hsub : ((pts i.succ).1 - a) - ((pts i.castSucc).1 - a) =
            (pts i.succ).1 - (pts i.castSucc).1 := by ring
        rw [hsub, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      have htel_fin : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
          (∑ i : Fin m, (g i.succ - g i.castSucc)) = g (Fin.last m) - g 0 := by
        intro m g
        induction m with
        | zero => simp
        | succ d ih =>
          rw [Fin.sum_univ_castSucc]
          have hinit : (∑ i : Fin d, (g i.castSucc.succ - g i.castSucc.castSucc)) =
              ∑ i : Fin d, (g i.succ.castSucc - g i.castSucc.castSucc) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
          rw [hinit, ih (fun k ↦ g k.castSucc)]
          simp [Fin.succ_last, Fin.castSucc_zero]
      rw [htel_fin n (fun k ↦ (pts k).1), hb, ha]
    · rintro rfl
      let a_pt : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
      let b_pt : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab.le⟩
      refine ⟨1, Nat.one_pos, ![a_pt, b_pt], ?_, rfl, rfl, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij.ne rfl)
        · exact hab
        · exact False.elim (Nat.not_lt_zero _ hij)
        · exact False.elim (hij.ne rfl)
      · rw [Fin.sum_univ_one, Real.rpow_one]
        change b - a = |(b - a) - (a - a)|
        rw [sub_self, sub_zero, abs_of_nonneg (sub_nonneg.mpr hab.le)]
  rw [hset, csSup_singleton]

end GeneralizedPVariation

end Papers.arxiv_2102_00064
