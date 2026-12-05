module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Boros, Péter Tóth, "Interval chains
   and completeness in ultrapowers of ordered sets", arXiv:2109.09457 (v1),
   https://arxiv.org/abs/2109.09457. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2109_09457.CantorProperty

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Denumerable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Completeness Characterization for Ultrapowers of Ordered Sets

This module formalizes Section 3.4 of Zoltán Boros and Péter Tóth, *"Interval chains and
completeness in ultrapowers of ordered sets"* (`arXiv:2109.09457v1`), establishing that for any
nonempty linear order `T` and any free ultrafilter `U` on `ℕ`, the ultrapower
`Filter.Germ (U : Filter ℕ) T` is order complete if and only if `T` is finite.

## Main declarations

* `Papers.arxiv_2109_09457.ultrafilter_mem_of_iUnion_eq_univ` and
  `Papers.arxiv_2109_09457.ultrafilter_mem_of_biUnion_Icc_eq_univ`: finite-cover ultrafilter
  partition lemmas (Lemma 1).
* `Papers.arxiv_2109_09457.exists_strictMono_or_strictAnti_subseq_of_injective`: existence of a
  strictly monotone or strictly antitone subsequence for any injective sequence in a linear order
  (the Newman–Parsons subsequence argument).
* `Papers.arxiv_2109_09457.not_isOrderComplete_germ_of_strictMono` and
  `Papers.arxiv_2109_09457.not_isOrderComplete_germ_of_strictAnti`: failure of order completeness
  for `T*` when `T` admits a strictly monotone or strictly antitone sequence.
* `Papers.arxiv_2109_09457.surjective_germ_const_of_finite`: every element of `T*` is a constant
  germ when `T` is finite.
* `Papers.arxiv_2109_09457.isOrderComplete_germ_iff_finite` and
  `Papers.arxiv_2109_09457.nonempty_conditionallyCompleteLinearOrder_germ_iff_finite`: Theorem 4
  characterizing completeness of `T*` by finiteness of `T`.
* `Papers.arxiv_2109_09457.exists_cantor_not_complete_ultrapower`: concrete instantiation on
  `Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℚ` exhibiting Cantor's property and open
  completeness without order completeness.

## Source correspondence

* `main.tex` (`arXiv:2109.09457v1`):
  - Section 3.4, Lemma 1 (``, `main.tex:759-785`):
    `ultrafilter_mem_of_iUnion_eq_univ`, `ultrafilter_mem_of_biUnion_Icc_eq_univ`.
  - Section 3.4, monotone subsequence step (`main.tex:796-810`, citing `\cite{NP88}`):
    `exists_strictMono_or_strictAnti_subseq_of_injective`.
  - Section 3.4, Theorem 4 (`main.tex:787-945`): `not_isOrderComplete_germ_of_strictMono`,
    `not_isOrderComplete_germ_of_strictAnti`, `surjective_germ_const_of_finite`,
    `isOrderComplete_germ_iff_finite`, `nonempty_conditionallyCompleteLinearOrder_germ_iff_finite`.
  - Section 1 (`main.tex:144-188`): `exists_cantor_not_complete_ultrapower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09457

section FinitePartitionAndSubsequences

/-- Lemma 1 (``): if a finite family `A : Fin n → Set ℕ` covers `ℕ`, then at least
one `A k` belongs to the free ultrafilter `U`. -/
theorem ultrafilter_mem_of_iUnion_eq_univ {U : Ultrafilter ℕ} (hU : IsFreeUltrafilter U)
    {n : ℕ} (A : Fin n → Set ℕ) (hunion : (⋃ j : Fin n, A j) = Set.univ) :
    ∃ k : Fin n, A k ∈ U := by
  by_contra hnone
  push Not at hnone
  have hcompl : ∀ j : Fin n, (A j)ᶜ ∈ U := fun j ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hnone j)
  have hinter_mem : (⋂ j : Fin n, (A j)ᶜ) ∈ U :=
    (Filter.iInter_mem).mpr hcompl
  have hinter_empty : (⋂ j : Fin n, (A j)ᶜ) = ∅ := by
    rw [← Set.compl_iUnion, hunion, Set.compl_univ]
  rw [hinter_empty] at hinter_mem
  exact ((isFreeUltrafilter_def U).mp hU) ∅ hinter_mem Set.finite_empty

/-- `1 .. n` indexed version of Lemma 1 (``). -/
theorem ultrafilter_mem_of_biUnion_Icc_eq_univ {U : Ultrafilter ℕ} (hU : IsFreeUltrafilter U)
    {n : ℕ} (A : ℕ → Set ℕ) (hunion : (⋃ j ∈ Finset.Icc 1 n, A j) = Set.univ) :
    ∃ k ∈ Finset.Icc 1 n, A k ∈ U := by
  by_contra hnone
  push Not at hnone
  have hcompl : ∀ j ∈ Finset.Icc 1 n, (A j)ᶜ ∈ U :=
    fun j hj ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hnone j hj)
  have hinter_mem : (⋂ j ∈ Finset.Icc 1 n, (A j)ᶜ) ∈ U :=
    (Filter.biInter_finset_mem (Finset.Icc 1 n)).mpr hcompl
  have hinter_empty : (⋂ j ∈ Finset.Icc 1 n, (A j)ᶜ) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall,
      not_not]
    have hx : x ∈ ⋃ j ∈ Finset.Icc 1 n, A j := hunion ▸ Set.mem_univ x
    simpa using hx
  rw [hinter_empty] at hinter_mem
  exact ((isFreeUltrafilter_def U).mp hU) ∅ hinter_mem Set.finite_empty

/-- Newman–Parsons monotone subsequence lemma (`\cite{NP88}`): every injective sequence `x : ℕ → T`
in a linear order `T` admits a strictly monotone or strictly antitone subsequence. -/
theorem exists_strictMono_or_strictAnti_subseq_of_injective {T : Type*} [LinearOrder T]
    {x : ℕ → T} (hx : Function.Injective x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (StrictMono (x ∘ φ) ∨ StrictAnti (x ∘ φ)) := by
  let P : Set ℕ := {n : ℕ | ∀ m : ℕ, n < m → x m ≤ x n}
  by_cases hP_inf : P.Infinite
  · have hstep : ∀ k : ℕ, ∃ m ∈ P, k < m := by
      intro k
      have hne : (P \ Set.Iic k).Nonempty := (hP_inf.sdiff (Set.finite_le_nat k)).nonempty
      rcases hne with ⟨m, hmP, hmk⟩
      exact ⟨m, hmP, not_le.mp hmk⟩
    let φ : ℕ → ℕ := Nat.rec (Classical.choose hP_inf.nonempty) fun _ prev ↦
      Classical.choose (hstep prev)
    have hφ_mem : ∀ k : ℕ, φ k ∈ P := by
      intro k
      induction k with
      | zero => exact Classical.choose_spec hP_inf.nonempty
      | succ k _ => exact (Classical.choose_spec (hstep (φ k))).1
    have hφ_strict : StrictMono φ :=
      strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep (φ k))).2
    refine ⟨φ, hφ_strict, Or.inr (strictAnti_nat_of_succ_lt fun k ↦ ?_)⟩
    have hle : x (φ (k + 1)) ≤ x (φ k) := hφ_mem k (φ (k + 1)) (hφ_strict (Nat.lt_succ_self k))
    exact lt_of_le_of_ne hle (hx.ne (hφ_strict (Nat.lt_succ_self k)).ne')
  · have hP_fin : P.Finite := Set.not_infinite.mp hP_inf
    rcases hP_fin.bddAbove with ⟨N, hN⟩
    have hstep : ∀ n : ℕ, N + 1 ≤ n → ∃ m : ℕ, n < m ∧ x n < x m := by
      intro n hn
      have hnotP : n ∉ P := fun hnP ↦ by linarith [hN hnP]
      simp only [P, Set.mem_ofPred_eq, not_forall, not_le] at hnotP
      rcases hnotP with ⟨m, hm1, hm2⟩
      exact ⟨m, hm1, hm2⟩
    let φ : ℕ → ℕ := Nat.rec (N + 1) fun _ prev ↦
      if h : N + 1 ≤ prev then Classical.choose (hstep prev h) else prev + 1
    have hφ_ge : ∀ k : ℕ, N + 1 ≤ φ k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [φ, ih, ↓reduceDIte]
        exact le_of_lt (lt_of_le_of_lt ih (Classical.choose_spec (hstep (φ k) ih)).1)
    have hφ_strict : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have hk := hφ_ge k
      simp only [φ, hk, ↓reduceDIte]
      exact (Classical.choose_spec (hstep (φ k) hk)).1
    refine ⟨φ, hφ_strict, Or.inl (strictMono_nat_of_lt_succ fun k ↦ ?_)⟩
    have hk := hφ_ge k
    simp only [Function.comp_apply, φ, hk, ↓reduceDIte]
    exact (Classical.choose_spec (hstep (φ k) hk)).2

end FinitePartitionAndSubsequences

section CompletenessCharacterization

/-- If `T` contains a strictly increasing sequence `t : ℕ → T`, then `Filter.Germ (U : Filter ℕ) T`
is not order complete: the set of constant germs `{\overline{t_k} | k ∈ ℕ}` is nonempty and
bounded above by `\overline{t}`, yet has no least upper bound. -/
theorem not_isOrderComplete_germ_of_strictMono {U : Ultrafilter ℕ} (hU : IsFreeUltrafilter U)
    {T : Type*} [LinearOrder T] {t : ℕ → T} (ht : StrictMono t) :
    ¬ IsOrderComplete (Filter.Germ (U : Filter ℕ) T) := by
  intro hcomp
  let s : ℕ → Filter.Germ (U : Filter ℕ) T := fun k ↦ (t k : Filter.Germ (U : Filter ℕ) T)
  let S : Set (Filter.Germ (U : Filter ℕ) T) := Set.range s
  have hS_ne : S.Nonempty := ⟨s 0, ⟨0, rfl⟩⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(t : Filter.Germ (U : Filter ℕ) T), ?_⟩
    rintro _ ⟨k, rfl⟩
    change ((fun _ : ℕ ↦ t k : Filter.Germ (U : Filter ℕ) T) ≤ (t : Filter.Germ (U : Filter ℕ) T))
    rw [germ_coe_le_iff]
    refine Filter.mem_of_superset (diff_lt_mem_of_isFreeUltrafilter hU U.univ_mem k) ?_
    rintro n ⟨_, hn_ge⟩
    exact ht.monotone (not_lt.mp hn_ge)
  rcases ((isOrderComplete_def _).mp hcomp) S hS_ne hS_bdd with ⟨b, hb⟩
  let bSeq : ℕ → T := b.out
  have hb_eq : (bSeq : Filter.Germ (U : Filter ℕ) T) = b := Quotient.out_eq b
  let D : ℕ → Set ℕ := fun k ↦ {n : ℕ | t k ≤ bSeq n}
  have hD_mem : ∀ k : ℕ, D k ∈ U := by
    intro k
    have hle : (t k : Filter.Germ (U : Filter ℕ) T) ≤ (bSeq : Filter.Germ (U : Filter ℕ) T) :=
      hb_eq.symm ▸ hb.1 ⟨k, rfl⟩
    exact (germ_coe_le_iff U (fun _ ↦ t k) bSeq).mp hle
  have hD_anti : ∀ {l k : ℕ}, l ≤ k → D k ⊆ D l := by
    intro l k hlk n hnk
    exact (ht.monotone hlk).trans hnk
  let α : ℕ → ℕ := alphaIndex D
  let cSeq : ℕ → T := fun n ↦ if α n < 2 then bSeq n else t (α n / 2)
  have hc_ub : (cSeq : Filter.Germ (U : Filter ℕ) T) ∈ upperBounds S := by
    rintro _ ⟨k, rfl⟩
    change ((fun _ : ℕ ↦ t k : Filter.Germ (U : Filter ℕ) T) ≤
      (cSeq : Filter.Germ (U : Filter ℕ) T))
    rw [germ_coe_le_iff]
    refine Filter.mem_of_superset (diff_lt_mem_of_isFreeUltrafilter hU (hD_mem (2 * k)) (2 * k)) ?_
    rintro n ⟨hn2k, hn_ge⟩
    have h2kn : 2 * k ≤ n := not_lt.mp hn_ge
    have hn0 : n ∈ D 0 := hD_anti (Nat.zero_le (2 * k)) hn2k
    have hnα : n ∈ D (α n) := alphaIndex_mem hD_anti hn0
    have h2kα : 2 * k ≤ α n := le_alphaIndex hn2k h2kn
    change t k ≤ cSeq n
    dsimp only [cSeq]
    split_ifs with hlt2
    · have hk0 : k = 0 := by omega
      subst hk0
      exact hn0
    · exact ht.monotone (by omega)
  have hc_lt_b : (cSeq : Filter.Germ (U : Filter ℕ) T) < b := by
    rw [← hb_eq, germ_coe_lt_iff]
    refine Filter.mem_of_superset (diff_lt_mem_of_isFreeUltrafilter hU (hD_mem 2) 2) ?_
    rintro n ⟨hn2, hn_ge⟩
    have h2n : 2 ≤ n := not_lt.mp hn_ge
    have hn0 : n ∈ D 0 := hD_anti (Nat.zero_le 2) hn2
    have hnα : n ∈ D (α n) := alphaIndex_mem hD_anti hn0
    have h2α : 2 ≤ α n := le_alphaIndex hn2 h2n
    change cSeq n < bSeq n
    simp only [cSeq, not_lt.mpr h2α, ↓reduceIte]
    exact lt_of_lt_of_le (ht (by omega)) hnα
  exact not_lt_of_ge (hb.2 hc_ub) hc_lt_b

/-- If `T` contains a strictly decreasing sequence `u : ℕ → T`, then `Filter.Germ (U : Filter ℕ) T`
is not order complete. -/
theorem not_isOrderComplete_germ_of_strictAnti {U : Ultrafilter ℕ} (hU : IsFreeUltrafilter U)
    {T : Type*} [LinearOrder T] {u : ℕ → T} (hu : StrictAnti u) :
    ¬ IsOrderComplete (Filter.Germ (U : Filter ℕ) T) := by
  intro hcomp
  have hcomp_dual : IsOrderComplete (Filter.Germ (U : Filter ℕ) Tᵒᵈ) := by
    rw [OrderIso.isOrderComplete_iff (germOrderDualOrderIso U), isOrderComplete_orderDual_iff]
    exact hcomp
  have hu_mono : StrictMono (fun k ↦ OrderDual.toDual (u k)) := fun i j hij ↦ hu hij
  exact not_isOrderComplete_germ_of_strictMono hU hu_mono hcomp_dual

/-- When `T` is finite, every element of `Filter.Germ (U : Filter ℕ) T` is the germ of a constant
sequence (`Filter.Germ.const` is surjective). -/
theorem surjective_germ_const_of_finite {U : Ultrafilter ℕ} (hU : IsFreeUltrafilter U)
    (T : Type*) [Finite T] :
    Function.Surjective (Filter.Germ.const : T → Filter.Germ (U : Filter ℕ) T) := by
  rcases Finite.exists_equiv_fin T with ⟨k, ⟨e⟩⟩
  intro x
  refine Filter.Germ.inductionOn x fun a ↦ ?_
  let A : Fin k → Set ℕ := fun j ↦ {n : ℕ | a n = e.symm j}
  have hunion : (⋃ j : Fin k, A j) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A]
    exact ⟨e (a n), (e.symm_apply_apply (a n)).symm⟩
  rcases ultrafilter_mem_of_iUnion_eq_univ hU A hunion with ⟨m, hm⟩
  refine ⟨e.symm m, Filter.Germ.coe_eq.mpr ?_⟩
  exact Filter.mem_of_superset hm fun _ h ↦ h.symm

/-- Theorem 4: for any linear order `T` and any free ultrafilter `U` on `ℕ`, the ultrapower
`Filter.Germ (U : Filter ℕ) T` is order complete if and only if `T` is finite. -/
theorem isOrderComplete_germ_iff_finite (U : Ultrafilter ℕ) (hU : IsFreeUltrafilter U)
    (T : Type*) [LinearOrder T] :
    IsOrderComplete (Filter.Germ (U : Filter ℕ) T) ↔ Finite T := by
  constructor
  · intro hcomp
    by_contra hnotfin
    have hinf : Infinite T := not_finite_iff_infinite.mp hnotfin
    rcases exists_strictMono_or_strictAnti_subseq_of_injective
        (Infinite.natEmbedding T).injective with
      ⟨φ, _, hmono | hanti⟩
    · exact not_isOrderComplete_germ_of_strictMono hU hmono hcomp
    · exact not_isOrderComplete_germ_of_strictAnti hU hanti hcomp
  · intro hfin
    have hgerm_fin : Finite (Filter.Germ (U : Filter ℕ) T) :=
      Finite.of_surjective _ (surjective_germ_const_of_finite hU T)
    exact isOrderComplete_of_finite (Filter.Germ (U : Filter ℕ) T)

/-- Equivalently, `Filter.Germ (U : Filter ℕ) T` admits a compatible
`ConditionallyCompleteLinearOrder` structure if and only if `T` is finite. -/
theorem nonempty_conditionallyCompleteLinearOrder_germ_iff_finite (U : Ultrafilter ℕ)
    (hU : IsFreeUltrafilter U) (T : Type*) [LinearOrder T] [Nonempty T] :
    (∃ c : ConditionallyCompleteLinearOrder (Filter.Germ (U : Filter ℕ) T),
      c.toLinearOrder = instLinearOrderGerm U) ↔ Finite T :=
  (@nonempty_conditionallyCompleteLinearOrder_iff (Filter.Germ (U : Filter ℕ) T)
    (instLinearOrderGerm U) (instNonemptyGerm U)).trans
    (isOrderComplete_germ_iff_finite U hU T)

/-- Non-vacuity and Section 1 independence corollary: for `T = ℚ` and `U = Filter.hyperfilter ℕ`,
the ultrapower `Filter.Germ (U : Filter ℕ) ℚ` is a nonempty linear order that satisfies Cantor's
property and open completeness while failing order completeness. -/
theorem exists_cantor_not_complete_ultrapower :
    ∃ (X : Type) (_ : LinearOrder X) (_ : Nonempty X),
      HasCantorProperty X ∧ IsOpenComplete X ∧ ¬ IsOrderComplete X := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : IsFreeUltrafilter U := isFreeUltrafilter_hyperfilter ℕ
  refine ⟨Filter.Germ (U : Filter ℕ) ℚ, inferInstance, inferInstance,
    hasCantorProperty_germ U hU ℚ,
    (denselyOrdered_iff_isOpenComplete_germ U hU ℚ).mp inferInstance, ?_⟩
  rw [isOrderComplete_germ_iff_finite U hU ℚ]
  exact @not_finite ℚ _

end CompletenessCharacterization

end Papers.arxiv_2109_09457
