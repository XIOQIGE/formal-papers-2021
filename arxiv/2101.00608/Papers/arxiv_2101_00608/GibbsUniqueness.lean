module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.GibbsFibre

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Boundary Uniformity Condition (`\eqref{BBC}`) and Uniqueness of Gibbs Markov Fibre Measures

This module formalizes the second half of Section 4.4 (`\label{sec:gibbsformalism}`, `main.tex`,
lines 827–849) of S. Berghout and E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`), establishing the boundary uniformity condition
(`\eqref{BBC}`) on transitive non-homogeneous fibre subshifts and Lemma 4.12 (`\label{lemmaUniq}`):
uniqueness of Gibbs Markov measures on each fibre `\Omega_y` and identification with the
Fan–Pollicott equilibrium state `fiberEquilibriumMeasure`.

## Main declarations

1. `Dynamics.satisfiesBoundaryUniformity_of_isTransitiveNonhomogSFT`: every transitive
   non-homogeneous fibre SFT satisfies the boundary uniformity condition `\eqref{BBC}` with uniform
   constant `c = minBackwardRatio P p ^ (2 * (m₀ + 1))`.
2. `Dynamics.mul_measure_le_of_satisfiesBoundaryUniformity`: under boundary uniformity, any two
   Gibbs Markov measures `ρ₁, ρ₂` on `\Omega_y` satisfy `ENNReal.ofReal c • ρ₂ ≤ ρ₁`.
3. `Dynamics.subsingleton_gibbsMarkovMeasures_of_bbc`: Lemma 4.12 (`\label{lemmaUniq}`), showing
   that `gibbsMarkovMeasures P p π hπ y` is a subsingleton under boundary uniformity.
4. `Dynamics.existsUnique_gibbsMarkovMeasure_of_bbc`: existence and uniqueness of the Gibbs Markov
   measure on any nonempty fibre satisfying boundary uniformity.
5. `Dynamics.existsUnique_gibbsMarkovMeasure_of_isTransitiveNonhomogSFT`: existence and uniqueness
   of the Gibbs Markov measure on any nonempty transitive fibre.
6. `Dynamics.eq_fiberEquilibriumMeasure_of_isGibbsMarkovMeasure`: identification of any Gibbs
   Markov measure on `\Omega_y` with the Fan–Pollicott fibre equilibrium measure `μ^y`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix CompactlySupported

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open Papers.arxiv_2101_00608.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

/-! ### 1. Boundary Uniformity on Transitive Non-Homogeneous Fibre SFTs (`\eqref{BBC}`) -/

section BoundaryUniformityProof

private def bbcConcatWord {A : Type*} {L s : ℕ} (a : Fin (L + 1) → A) (v : Fin (s + 1) → A) :
    Fin (L + s + 2) → A :=
  fun i ↦ if h : i.1 < L + 1 then a ⟨i.1, h⟩ else v ⟨i.1 - (L + 1), by omega⟩

private lemma bbcConcatWord_left {A : Type*} {L s : ℕ} (a : Fin (L + 1) → A)
    (v : Fin (s + 1) → A) (i : Fin (L + 1)) :
    bbcConcatWord a v ⟨i.1, by omega⟩ = a i := by
  dsimp only [bbcConcatWord]; exact dite_eq_left i.2

private lemma bbcConcatWord_right {A : Type*} {L s : ℕ} (a : Fin (L + 1) → A)
    (v : Fin (s + 1) → A) (j : Fin (s + 1)) :
    bbcConcatWord a v ⟨L + 1 + j.1, by omega⟩ = v j := by
  dsimp only [bbcConcatWord]
  rw [dite_eq_right (by omega)]
  exact congrArg v (Fin.ext (by dsimp; omega))

private def bbcConcatWordEquiv (A : Type*) (L s : ℕ) :
    (Fin (L + 1) → A) × (Fin (s + 1) → A) ≃ (Fin (L + s + 2) → A) where
  toFun q := bbcConcatWord q.1 q.2
  invFun u := (fun i ↦ u ⟨i.1, by omega⟩, fun j ↦ u ⟨L + 1 + j.1, by omega⟩)
  left_inv q := Prod.ext (funext fun i ↦ bbcConcatWord_left q.1 q.2 i)
    (funext fun j ↦ bbcConcatWord_right q.1 q.2 j)
  right_inv u := funext fun k ↦ by
    dsimp only [bbcConcatWord]
    by_cases hk : k.1 < L + 1
    · rw [dite_eq_left hk]
    · rw [dite_eq_right hk]; exact congrArg u (Fin.ext (by dsimp; omega))

private lemma bbcConcatWord_snoc {A : Type*} {L s : ℕ} (a : Fin (L + 1) → A)
    (v : Fin (s + 2) → A) :
    bbcConcatWord a v = Fin.snoc (bbcConcatWord a (Fin.init v)) (v (Fin.last (s + 1))) := by
  ext k
  by_cases hk : k.1 < L + s + 2
  · let k₀ : Fin (L + s + 2) := ⟨k.1, hk⟩
    have hcast : k = k₀.castSucc := Fin.ext rfl
    conv_rhs => rw [hcast, Fin.snoc_castSucc]
    dsimp only [bbcConcatWord, k₀]
    by_cases h1 : k.1 < L + 1
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1, dite_eq_right h1]; rfl
  · conv_rhs =>
      dsimp only [Fin.snoc]
      rw [dite_eq_right (by omega : ¬ k.1 < L + (s + 1) + 1), cast_eq]
    dsimp only [bbcConcatWord]
    rw [dite_eq_right (by omega)]
    exact congrArg v (Fin.ext (by simp [Fin.last]; omega))

private lemma fiberPrefixWeight_bbcConcatWord {A : Type*} [Fintype A] [DecidableEq A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) {L s : ℕ}
    (a : Fin (L + 1) → A) (v : Fin (s + 1) → A) (d : A) :
    fiberPrefixWeight P p (bbcConcatWord a v) d =
      fiberPrefixWeight P p a (v 0) * fiberPrefixWeight P p v d := by
  induction s generalizing d with
  | zero =>
    have hconcat : bbcConcatWord a v = Fin.snoc a (v 0) := by
      ext k
      by_cases hk : k.1 < L + 1
      · let k₀ : Fin (L + 1) := ⟨k.1, hk⟩
        have hcast : k = k₀.castSucc := Fin.ext rfl
        conv_rhs => rw [hcast, Fin.snoc_castSucc]
        dsimp only [bbcConcatWord, k₀]
        exact dite_eq_left hk
      · have hkeq : k = Fin.last (L + 1) := Fin.ext (by simp [Fin.last]; omega)
        conv_rhs => rw [hkeq, Fin.snoc_last]
        dsimp only [bbcConcatWord]
        rw [dite_eq_right (by omega)]
        exact congrArg v (Fin.ext (by omega))
    rw [hconcat, fiberPrefixWeight_snoc, fiberPrefixWeight_apply P p v d]
    simp [Fin.last]
  | succ s ih =>
    rw [bbcConcatWord_snoc, fiberPrefixWeight_snoc, ih (Fin.init v) (v (Fin.last (s + 1))),
      mul_assoc, ← fiberPrefixWeight_snoc, Fin.snoc_init_self]
    rfl

private noncomputable def bbcBlockWeight {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (t s : ℕ) (b d : A) : ℝ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v : Fin (s + 1) → A ↦
      v 0 = b ∧ ∀ j : Fin (s + 1), v j ∈ activeFiberAlphabet π hπ y (t + j.1)),
    fiberPrefixWeight P p v d

private lemma bbcBlockWeight_nonneg {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (t s : ℕ) (b d : A) : 0 ≤ bbcBlockWeight P p π hπ y t s b d := by
  classical
  rw [bbcBlockWeight]
  exact Finset.sum_nonneg fun v _ ↦ fiberPrefixWeight_nonneg P p v d

private lemma bbcBlockWeight_le_one {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (t s : ℕ) (b d : A) : bbcBlockWeight P p π hπ y t s b d ≤ 1 := by
  classical
  rw [bbcBlockWeight, ← sum_fiberPrefixWeight_eq_one hp_inv hp_pos s d]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
    fiberPrefixWeight_nonneg P p _ d

private lemma bbcBlockWeight_ge_of_pos {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (t s : ℕ) {b d : A} (hb : b ∈ activeFiberAlphabet π hπ y t)
    (hd : d ∈ activeFiberAlphabet π hπ y (t + s + 1))
    (hpos : 0 < nonhomogMatrixProd (activeFiberMatrixSeq π hπ y) t s ⟨b, hb⟩ ⟨d, hd⟩) :
    minBackwardRatio P p ^ (s + 1) ≤ bbcBlockWeight P p π hπ y t s b d := by
  classical
  rw [nonhomogMatrixProd_pos_iff_exists_one_path (fun n u v ↦ by
    rw [activeFiberMatrixSeq_apply]; split_ifs <;> simp)] at hpos
  obtain ⟨path, hp0, hplast, hpstep⟩ := hpos
  let v : Fin (s + 1) → A := fun j ↦ (path j.castSucc).1
  have hv_mem : v ∈ Finset.univ.filter (fun v : Fin (s + 1) → A ↦
      v 0 = b ∧ ∀ j : Fin (s + 1), v j ∈ activeFiberAlphabet π hπ y (t + j.1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      congrArg Subtype.val hp0, fun j ↦ (path j.castSucc).2⟩
  have hv_mw : IsMarkovWord P.val.supportRel v := fun j ↦
    activeFiberMatrixSeq_eq_one_iff.mp (hpstep j.castSucc)
  have hvd : P.val.supportRel (v (Fin.last s)) d := by
    have hl := activeFiberMatrixSeq_eq_one_iff.mp (hpstep (Fin.last s))
    change P.val.supportRel (path (Fin.last s).castSucc).1 (path (Fin.last (s + 1))).1 at hl
    rwa [hplast] at hl
  rw [bbcBlockWeight]
  exact (prod_ge_pow_of_isMarkovWord hv_mw hvd).trans
    (Finset.single_le_sum (fun u _ ↦ fiberPrefixWeight_nonneg P p u d) hv_mem)

private lemma fiberAveragingOp_cylinder_eq_div {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    {m k : ℕ} (hmk : m ≤ k) (a : Fin (m + 1) → A)
    {z : OneSidedMarkovSpace P.val.supportRel} :
    fiberAveragingOp P p π hπ y k ((oneSidedCylinder P.val.supportRel a).indicator 1) z =
      (∑ u ∈ @Finset.filter (Fin (k + 1) → A) (fun u ↦
          (∀ i, u i ∈ activeFiberAlphabet π hπ y i.1) ∧
            ∀ i : Fin (m + 1), u ⟨i.1, by omega⟩ = a i) (Classical.decPred _) Finset.univ,
        fiberPrefixWeight P p u (z.1 (k + 1))) /
        fiberPartitionFn P p π hπ y k (z.1 (k + 1)) := by
  classical
  let P_act := Finset.univ.filter fun u : Fin (k + 1) → A ↦
    ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1
  let P_sub := Finset.univ.filter fun u : Fin (k + 1) → A ↦
    (∀ i, u i ∈ activeFiberAlphabet π hπ y i.1) ∧
      ∀ i : Fin (m + 1), u ⟨i.1, by omega⟩ = a i
  have hmain :
      (∑ u ∈ P_act, (fiberPrefixWeight P p u (z.1 (k + 1)) /
          fiberPartitionFn P p π hπ y k (z.1 (k + 1))) *
          (oneSidedCylinder P.val.supportRel a).indicator
            (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) (fiberSplice k u z)) =
        ∑ u ∈ P_sub, fiberPrefixWeight P p u (z.1 (k + 1)) /
          fiberPartitionFn P p π hπ y k (z.1 (k + 1)) := by
    refine (Finset.sum_subset_zero_on_sdiff (s₁ := P_sub) (s₂ := P_act) (fun u hu ↦ by
      dsimp only [P_sub, P_act] at hu ⊢
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2.1⟩) ?_ ?_).symm
    · intro u hu
      dsimp only [P_sub, P_act] at hu
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hu
      by_cases hmw : IsMarkovWord P.val.supportRel u ∧
          P.val.supportRel (u (Fin.last k)) (z.1 (k + 1))
      · have hnmem : fiberSplice k u z ∉ oneSidedCylinder P.val.supportRel a := by
          intro hmem
          apply hu.2
          refine ⟨Finset.mem_univ _, hu.1.2, fun i ↦ ?_⟩
          rw [← fiberSplice_val_le hmw.1 hmw.2 (by omega : i.1 ≤ k)]
          exact mem_oneSidedCylinder_iff.mp hmem i
        rw [Set.indicator_of_notMem hnmem, mul_zero]
      · rcases not_and_or.mp hmw with hm | hs
        · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_div, zero_mul]
        · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_div, zero_mul]
    · intro u hu
      dsimp only [P_sub] at hu
      rw [Finset.mem_filter] at hu
      by_cases hmw : IsMarkovWord P.val.supportRel u ∧
          P.val.supportRel (u (Fin.last k)) (z.1 (k + 1))
      · have hmem : fiberSplice k u z ∈ oneSidedCylinder P.val.supportRel a :=
          mem_oneSidedCylinder_iff.mpr fun i ↦
            (fiberSplice_val_le hmw.1 hmw.2 (by omega : i.1 ≤ k)).trans (hu.2.2 i)
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      · rcases not_and_or.mp hmw with hm | hs
        · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_div, zero_mul]
        · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_div, zero_mul]
  rw [fiberAveragingOp_eq_sum_div, Finset.sum_div]
  convert hmain

private lemma bbc_sum_factor {A B : Type*} [Fintype A] [DecidableEq A] {T' : B → B → Prop}
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (m s : ℕ) (F : (Fin (m + 1) → A) → A → ℝ) (d : A) :
    (∑ u ∈ @Finset.filter (Fin (m + s + 2) → A)
        (fun u ↦ ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1) (Classical.decPred _) Finset.univ,
      fiberPrefixWeight P p u d *
        F (fun i : Fin (m + 1) ↦ u ⟨i.1, by omega⟩) (u ⟨m + 1, by omega⟩)) =
    ∑ b ∈ @Finset.filter A (fun b ↦ b ∈ activeFiberAlphabet π hπ y (m + 1))
        (Classical.decPred _) Finset.univ,
      (∑ a ∈ @Finset.filter (Fin (m + 1) → A)
          (fun a ↦ ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) (Classical.decPred _) Finset.univ,
        fiberPrefixWeight P p a b * F a b) *
        bbcBlockWeight P p π hπ y (m + 1) s b d := by
  classical
  let P₁ := Finset.univ.filter fun a : Fin (m + 1) → A ↦
    ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1
  let P₂ := Finset.univ.filter fun v : Fin (s + 1) → A ↦
    ∀ j, v j ∈ activeFiberAlphabet π hπ y (m + 1 + j.1)
  let P₁₂ := Finset.univ.filter fun u : Fin (m + s + 2) → A ↦
    ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1
  let act := Finset.univ.filter fun b : A ↦ b ∈ activeFiberAlphabet π hπ y (m + 1)
  let e := bbcConcatWordEquiv A m s
  have hsplit : ∑ u ∈ P₁₂, fiberPrefixWeight P p u d *
        F (fun i : Fin (m + 1) ↦ u ⟨i.1, by omega⟩) (u ⟨m + 1, by omega⟩) =
      ∑ a ∈ P₁, ∑ v ∈ P₂, fiberPrefixWeight P p (bbcConcatWord a v) d *
        F (fun i : Fin (m + 1) ↦ bbcConcatWord a v ⟨i.1, by omega⟩)
          (bbcConcatWord a v ⟨m + 1, by omega⟩) := by
    rw [← Finset.sum_product' (s := P₁) (t := P₂)]
    refine (Finset.sum_bij (fun q _ ↦ e q) ?_ (fun q₁ _ q₂ _ h ↦ e.injective h) ?_
      fun _ _ ↦ rfl).symm
    · rintro ⟨a, v⟩ hq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      change bbcConcatWord a v i ∈ activeFiberAlphabet π hπ y i.1
      dsimp only [bbcConcatWord]
      split_ifs with hi
      · exact hq.1.2 ⟨i.1, hi⟩
      · have hj := hq.2.2 ⟨i.1 - (m + 1), by omega⟩
        simpa only [show m + 1 + (i.1 - (m + 1)) = i.1 by omega] using hj
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨e.symm u, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ hu.2 ⟨i.1, by omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j ↦ hu.2 ⟨m + 1 + j.1, by omega⟩⟩⟩, e.apply_symm_apply u⟩
  have hterm : ∀ a ∈ P₁, ∀ v ∈ P₂,
      fiberPrefixWeight P p (bbcConcatWord a v) d *
          F (fun i : Fin (m + 1) ↦ bbcConcatWord a v ⟨i.1, by omega⟩)
            (bbcConcatWord a v ⟨m + 1, by omega⟩) =
        fiberPrefixWeight P p a (v 0) * F a (v 0) * fiberPrefixWeight P p v d :=
    fun a _ v _ ↦ by
      rw [fiberPrefixWeight_bbcConcatWord,
        show (fun i : Fin (m + 1) ↦ bbcConcatWord a v ⟨i.1, by omega⟩) = a from
          funext fun i ↦ bbcConcatWord_left a v i,
        show bbcConcatWord a v ⟨m + 1, by omega⟩ = v 0 from bbcConcatWord_right a v 0]
      ring
  have hmain :
      (∑ u ∈ P₁₂, fiberPrefixWeight P p u d *
          F (fun i : Fin (m + 1) ↦ u ⟨i.1, by omega⟩) (u ⟨m + 1, by omega⟩)) =
        ∑ b ∈ act, (∑ a ∈ P₁, fiberPrefixWeight P p a b * F a b) *
          bbcBlockWeight P p π hπ y (m + 1) s b d := by
    rw [hsplit, Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun v hv ↦ hterm a ha v hv,
      Finset.sum_comm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := P₂) (t := act) (g := fun v ↦ v 0)
      (fun v hv ↦ show v 0 ∈ act from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2 0⟩)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinner : ∑ v ∈ P₂.filter (fun v ↦ v 0 = b),
          ∑ a ∈ P₁, fiberPrefixWeight P p a (v 0) * F a (v 0) * fiberPrefixWeight P p v d =
        ∑ v ∈ P₂.filter (fun v ↦ v 0 = b),
          ∑ a ∈ P₁, fiberPrefixWeight P p a b * F a b * fiberPrefixWeight P p v d :=
      Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    have hfilt : P₂.filter (fun v ↦ v 0 = b) = Finset.univ.filter (fun v : Fin (s + 1) → A ↦
        v 0 = b ∧ ∀ j : Fin (s + 1), v j ∈ activeFiberAlphabet π hπ y (m + 1 + j.1)) := by
      ext v; simp [P₂, and_comm]
    rw [hinner, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hfilt, bbcBlockWeight]
  convert hmain

/-- **Boundary Uniformity Condition (`main.tex`, `\eqref{BBC}`, lines 829–833)**: every
transitive non-homogeneous fibre SFT satisfies `SatisfiesBoundaryUniformity` with uniform
constant `minBackwardRatio P p ^ (2 * (m₀ + 1))`. -/
theorem satisfiesBoundaryUniformity_of_isTransitiveNonhomogSFT
    {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {y : OneSidedMarkovSpace T'}
    (htrans : IsTransitiveNonhomogSFT (activeFiberMatrixSeq π hπ y)) :
    SatisfiesBoundaryUniformity P p π hπ y := by
  classical
  obtain ⟨m₀, hm₀⟩ := htrans
  let qMin := minBackwardRatio P p
  have hq_pos : 0 < qMin := minBackwardRatio_pos hp_pos
  let δ : ℝ := qMin ^ (m₀ + 1)
  have hδ_pos : 0 < δ := pow_pos hq_pos (m₀ + 1)
  let c : ℝ := qMin ^ (2 * (m₀ + 1))
  have hc_pos : 0 < c := pow_pos hq_pos (2 * (m₀ + 1))
  have hc_sq : c = δ * δ := by
    dsimp only [c, δ]
    rw [← pow_add, two_mul]
  refine ⟨c, hc_pos, fun m a _ x hx x' hx' ↦ eventually_atTop.mpr ?_⟩
  refine ⟨m + m₀ + 1, fun n hn ↦ ?_⟩
  let f : OneSidedMarkovSpace P.val.supportRel → ℝ :=
    (oneSidedCylinder P.val.supportRel a).indicator 1
  let P_act := fun k : ℕ ↦ Finset.univ.filter fun u : Fin (k + 1) → A ↦
    ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1
  let P_sub_N := Finset.univ.filter fun u : Fin (m + m₀ + 2) → A ↦
    (∀ i, u i ∈ activeFiberAlphabet π hπ y i.1) ∧ ∀ i : Fin (m + 1), u ⟨i.1, by omega⟩ = a i
  let val : A → ℝ := fun d ↦
    (∑ u ∈ P_sub_N, fiberPrefixWeight P p u d) /
      fiberPartitionFn P p π hπ y (m + m₀ + 1) d
  have hval_bbc : ∀ d ∈ activeFiberAlphabet π hπ y (m + m₀ + 2),
      ∀ d' ∈ activeFiberAlphabet π hπ y (m + m₀ + 2), c * val d' ≤ val d := by
    intro d hd d' hd'
    let act := Finset.univ.filter fun b : A ↦ b ∈ activeFiberAlphabet π hπ y (m + 1)
    let w_a : A → ℝ := fun b ↦
      if ∀ i : Fin (m + 1), a i ∈ activeFiberAlphabet π hπ y i.1 then
        fiberPrefixWeight P p a b
      else 0
    have hwa_nn : ∀ b, 0 ≤ w_a b := fun b ↦ by
      dsimp only [w_a]; split_ifs
      · exact fiberPrefixWeight_nonneg P p a b
      · exact le_rfl
    have hnum_eq : ∀ b₀ : A,
        (∑ u ∈ P_sub_N, fiberPrefixWeight P p u b₀) =
          ∑ b ∈ act, w_a b * bbcBlockWeight P p π hπ y (m + 1) m₀ b b₀ := by
      intro b₀
      let F : (Fin (m + 1) → A) → A → ℝ := fun u₁ _ ↦ if u₁ = a then 1 else 0
      have hsub_eq : (∑ u ∈ P_sub_N, fiberPrefixWeight P p u b₀) =
          ∑ u ∈ P_act (m + m₀ + 1), fiberPrefixWeight P p u b₀ *
            F (fun i : Fin (m + 1) ↦ u ⟨i.1, by omega⟩) (u ⟨m + 1, by omega⟩) := by
        refine Finset.sum_subset_zero_on_sdiff (s₁ := P_sub_N) (s₂ := P_act (m + m₀ + 1))
          (fun u hu ↦ by
            dsimp only [P_sub_N, P_act] at hu ⊢
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_univ _, hu.2.1⟩) ?_ ?_
        · intro u hu
          dsimp only [P_sub_N, P_act] at hu
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hu
          have hne : (fun i : Fin (m + 1) ↦ u ⟨i.1, by omega⟩) ≠ a := fun heq ↦
            hu.2 ⟨Finset.mem_univ _, hu.1.2, fun i ↦ congrFun heq i⟩
          dsimp only [F]; rw [ite_eq_right hne, mul_zero]
        · intro u hu
          dsimp only [P_sub_N] at hu
          rw [Finset.mem_filter] at hu
          have heq : (fun i : Fin (m + 1) ↦ u ⟨i.1, by omega⟩) = a := funext hu.2.2
          dsimp only [F]; rw [ite_eq_left heq, mul_one]
      have hfac := bbc_sum_factor P p π hπ y m m₀ F b₀
      have hLHS_eq :
          (∑ u ∈ P_act (m + m₀ + 1), fiberPrefixWeight P p u b₀ *
              F (fun i : Fin (m + 1) ↦ u ⟨i.1, by omega⟩) (u ⟨m + 1, by omega⟩)) =
            ∑ b ∈ act,
              (∑ a₁ ∈ Finset.univ.filter (fun a₁ : Fin (m + 1) → A ↦
                  ∀ i, a₁ i ∈ activeFiberAlphabet π hπ y i.1),
                fiberPrefixWeight P p a₁ b * F a₁ b) *
                bbcBlockWeight P p π hπ y (m + 1) m₀ b b₀ := by
        convert hfac
      rw [hsub_eq, hLHS_eq]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1
      by_cases ha_act : ∀ i : Fin (m + 1), a i ∈ activeFiberAlphabet π hπ y i.1
      · have hwa_eq : w_a b = fiberPrefixWeight P p a b := ite_eq_left ha_act
        rw [hwa_eq]
        dsimp only [F]
        rw [Finset.sum_eq_single a]
        · rw [ite_eq_left rfl, mul_one]
        · intro u₁ _ hu₁; rw [ite_eq_right hu₁, mul_zero]
        · intro ha_not
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_act⟩) ha_not
      · have hwa_eq : w_a b = 0 := ite_eq_right ha_act
        rw [hwa_eq]
        refine Finset.sum_eq_zero fun u₁ hu₁ ↦ ?_
        have hu₁_act := (Finset.mem_filter.mp hu₁).2
        have hne : u₁ ≠ a := fun heq ↦ ha_act (heq ▸ hu₁_act)
        dsimp only [F]; rw [ite_eq_right hne, mul_zero]
    have hden_eq : ∀ b₀ : A,
        fiberPartitionFn P p π hπ y (m + m₀ + 1) b₀ =
          ∑ b ∈ act, fiberPartitionFn P p π hπ y m b *
            bbcBlockWeight P p π hπ y (m + 1) m₀ b b₀ := by
      intro b₀
      have hfac := bbc_sum_factor P p π hπ y m m₀ (fun _ _ ↦ (1 : ℝ)) b₀
      simp only [mul_one] at hfac
      rw [fiberPartitionFn_def]
      convert hfac using 2 <;> simp [fiberPartitionFn_def]
    have hbw_bounds : ∀ b₀ ∈ activeFiberAlphabet π hπ y (m + m₀ + 2), ∀ b ∈ act,
        δ ≤ bbcBlockWeight P p π hπ y (m + 1) m₀ b b₀ ∧
          bbcBlockWeight P p π hπ y (m + 1) m₀ b b₀ ≤ 1 := by
      intro b₀ hb₀ b hb
      refine ⟨?_, bbcBlockWeight_le_one hp_inv hp_pos π hπ y (m + 1) m₀ b b₀⟩
      have hb' : b ∈ activeFiberAlphabet π hπ y (m + 1) := (Finset.mem_filter.mp hb).2
      have hb₀' : b₀ ∈ activeFiberAlphabet π hπ y ((m + 1) + m₀ + 1) := by
        rwa [show (m + 1) + m₀ + 1 = m + m₀ + 2 by omega]
      exact bbcBlockWeight_ge_of_pos P p π hπ y (m + 1) m₀ hb' hb₀'
        (hm₀ (m + 1) ⟨b, hb'⟩ ⟨b₀, hb₀'⟩)
    let S_a : ℝ := ∑ b ∈ act, w_a b
    let S_m : ℝ := ∑ b ∈ act, fiberPartitionFn P p π hπ y m b
    have hSa_nn : 0 ≤ S_a := Finset.sum_nonneg fun b _ ↦ hwa_nn b
    have hnum_nn : 0 ≤ ∑ u ∈ P_sub_N, fiberPrefixWeight P p u d :=
      Finset.sum_nonneg fun u _ ↦ fiberPrefixWeight_nonneg P p u d
    have hnum_lo : δ * S_a ≤ ∑ u ∈ P_sub_N, fiberPrefixWeight P p u d := by
      rw [hnum_eq d, Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hbw_bounds d hd b hb).1 (hwa_nn b)
    have hnum_hi : (∑ u ∈ P_sub_N, fiberPrefixWeight P p u d') ≤ S_a := by
      rw [hnum_eq d']
      exact Finset.sum_le_sum fun b hb ↦
        mul_le_of_le_one_right (hwa_nn b) (hbw_bounds d' hd' b hb).2
    have hden_lo : δ * S_m ≤ fiberPartitionFn P p π hπ y (m + m₀ + 1) d' := by
      rw [hden_eq d', Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hbw_bounds d' hd' b hb).1
        (fiberPartitionFn_nonneg P p π hπ y m b)
    have hden_hi : fiberPartitionFn P p π hπ y (m + m₀ + 1) d ≤ S_m := by
      rw [hden_eq d]
      exact Finset.sum_le_sum fun b hb ↦
        mul_le_of_le_one_right (fiberPartitionFn_nonneg P p π hπ y m b)
          (hbw_bounds d hd b hb).2
    obtain ⟨xd, hxd, hxd_eq⟩ := hd
    have hZd_pos : 0 < fiberPartitionFn P p π hπ y (m + m₀ + 1) d :=
      hxd_eq ▸ fiberPartitionFn_pos_of_mem hp_pos π hπ hxd
    have hSm_pos : 0 < S_m := hZd_pos.trans_le hden_hi
    have hδSm_pos : 0 < δ * S_m := mul_pos hδ_pos hSm_pos
    have hstep1 : val d' ≤ S_a / (δ * S_m) :=
      div_le_div₀ hSa_nn hnum_hi hδSm_pos hden_lo
    have hstep2 : δ * S_a / S_m ≤ val d :=
      div_le_div₀ hnum_nn hnum_lo hZd_pos hden_hi
    calc c * val d'
        = (δ * δ) * val d' := by rw [hc_sq]
      _ ≤ (δ * δ) * (S_a / (δ * S_m)) :=
          mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hδ_pos.le hδ_pos.le)
      _ = δ * S_a / S_m := by field_simp [hδ_pos.ne', hSm_pos.ne']
      _ ≤ val d := hstep2
  let actN := Finset.univ.filter fun d : A ↦ d ∈ activeFiberAlphabet π hπ y (m + m₀ + 2)
  have hneN : actN.Nonempty := ⟨x.1 (m + m₀ + 2), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, x, hx, rfl⟩⟩
  let m_lo := actN.inf' hneN val
  let M_hi := actN.sup' hneN val
  have h_inv_interval : ∀ (k : ℕ) (z : OneSidedMarkovSpace P.val.supportRel),
      z ∈ oneSidedFactorFiber π hπ y →
        m_lo ≤ fiberAveragingOp P p π hπ y (m + m₀ + 1 + k) f z ∧
          fiberAveragingOp P p π hπ y (m + m₀ + 1 + k) f z ≤ M_hi := by
    intro k
    induction k with
    | zero =>
      intro z hz
      rw [Nat.add_zero]
      have hval_z : fiberAveragingOp P p π hπ y (m + m₀ + 1) f z = val (z.1 (m + m₀ + 2)) := by
        convert fiberAveragingOp_cylinder_eq_div P p π hπ y (by omega : m ≤ m + m₀ + 1) a (z := z)
      have hz_mem : z.1 (m + m₀ + 2) ∈ actN :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, rfl⟩
      rw [hval_z]
      exact ⟨Finset.inf'_le val hz_mem, Finset.le_sup' val hz_mem⟩
    | succ k ih =>
      intro z hz
      rw [← add_assoc]
      obtain ⟨S, w, zb, hS, hw_sum, hcomb⟩ :=
        fiberAveragingOp_succ_eq_sum hp_pos π hπ (m + m₀ + 1 + k) hz
      rw [hcomb f]
      constructor
      · calc m_lo
            = (∑ b ∈ S, w b) * m_lo := by rw [hw_sum, one_mul]
          _ = ∑ b ∈ S, w b * m_lo := Finset.sum_mul _ _ _
          _ ≤ ∑ b ∈ S, w b * fiberAveragingOp P p π hπ y (m + m₀ + 1 + k) f (zb b) :=
              Finset.sum_le_sum fun b hb ↦
                mul_le_mul_of_nonneg_left (ih (zb b) (hS b hb).2).1 (hS b hb).1
      · calc ∑ b ∈ S, w b * fiberAveragingOp P p π hπ y (m + m₀ + 1 + k) f (zb b)
            ≤ ∑ b ∈ S, w b * M_hi :=
              Finset.sum_le_sum fun b hb ↦
                mul_le_mul_of_nonneg_left (ih (zb b) (hS b hb).2).2 (hS b hb).1
          _ = (∑ b ∈ S, w b) * M_hi := (Finset.sum_mul _ _ _).symm
          _ = M_hi := by rw [hw_sum, one_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨d_max, hd_max, hM_eq⟩ := actN.exists_mem_eq_sup' hneN val
  obtain ⟨d_min, hd_min, hm_eq⟩ := actN.exists_mem_eq_inf' hneN val
  have h_bbc_ext : c * M_hi ≤ m_lo := by
    dsimp only [M_hi, m_lo]
    rw [hM_eq, hm_eq]
    exact hval_bbc d_min (Finset.mem_filter.mp hd_min).2
      d_max (Finset.mem_filter.mp hd_max).2
  have hx'_hi := (h_inv_interval k x' hx').2
  have hx_lo := (h_inv_interval k x hx).1
  calc c * fiberAveragingOp P p π hπ y (m + m₀ + 1 + k) f x'
      ≤ c * M_hi := mul_le_mul_of_nonneg_left hx'_hi hc_pos.le
    _ ≤ m_lo := h_bbc_ext
    _ ≤ fiberAveragingOp P p π hπ y (m + m₀ + 1 + k) f x := hx_lo

end BoundaryUniformityProof

/-! ### 2. Measure Domination (`ENNReal.ofReal c • ρ₂ ≤ ρ₁`) Under Boundary Uniformity -/

section MeasureDomination

private lemma mul_cylinder_le_of_bbc {A B : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {y : OneSidedMarkovSpace T'} {c : ℝ} (hc_pos : 0 < c)
    (hc_spec : ∀ (m : ℕ) (a : Fin (m + 1) → A), (∀ i, π (a i) = y.1 i.1) →
      ∀ x ∈ oneSidedFactorFiber π hπ y, ∀ x' ∈ oneSidedFactorFiber π hπ y,
      ∀ᶠ n in atTop,
        c * gibbsSpecOp P p π hπ y n
          ((oneSidedCylinder P.val.supportRel a).indicator 1) x' ≤
        gibbsSpecOp P p π hπ y n
          ((oneSidedCylinder P.val.supportRel a).indicator 1) x)
    {ρ₁ ρ₂ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hρ₁ : IsGibbsMarkovMeasure P p π hπ y ρ₁)
    (hρ₂ : IsGibbsMarkovMeasure P p π hπ y ρ₂)
    (m : ℕ) (a : Fin (m + 1) → A) :
    ENNReal.ofReal c * ρ₂ (oneSidedCylinder P.val.supportRel a) ≤
      ρ₁ (oneSidedCylinder P.val.supportRel a) := by
  classical
  let T := P.val.supportRel
  have _ := hρ₁.isProbabilityMeasure
  have _ := hρ₂.isProbabilityMeasure
  have hreal_le : c * ρ₂.real (oneSidedCylinder T a) ≤ ρ₁.real (oneSidedCylinder T a) := by
    by_cases ha_pi : ∀ i : Fin (m + 1), π (a i) = y.1 i.1
    · let f : C(OneSidedMarkovSpace T, ℝ) :=
        ⟨(oneSidedCylinder T a).indicator 1,
          continuous_indicator_of_isClopen (isClopen_oneSidedCylinder T a)⟩
      let F : ℕ → OneSidedMarkovSpace T → ℝ := fun n x ↦ gibbsSpecOp P p π hπ y n f x
      let μProd := ρ₁.prod ρ₂
      have _ : IsProbabilityMeasure μProd := inferInstance
      let E : ℕ → Set (OneSidedMarkovSpace T × OneSidedMarkovSpace T) :=
        fun N ↦ {q | ∀ n ≥ N, c * F n q.2 ≤ F n q.1}
      have hE_meas : ∀ N : ℕ, MeasurableSet (E N) := fun N ↦ by
        rw [show E N = ⋂ n : ℕ, ⋂ (_ : N ≤ n),
            {q : OneSidedMarkovSpace T × OneSidedMarkovSpace T | c * F n q.2 ≤ F n q.1} by
          ext q; simp [E]]
        refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
        have hF_cont : Continuous (F n) := continuous_gibbsSpecOp P p π hπ y n f.continuous
        exact measurableSet_le
          (continuous_const.mul (hF_cont.comp continuous_snd)).measurable
          (hF_cont.comp continuous_fst).measurable
      have hE_mono : Monotone E := fun _ _ hN _ hq n hn ↦ hq n (hN.trans hn)
      have hE_union : μProd (⋃ N, E N) = 1 := by
        let Fib := oneSidedFactorFiber π hπ y
        have hsub : (⋃ N, E N)ᶜ ⊆ (Fibᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Fibᶜ) := by
          intro q hq
          by_contra hnot
          rw [Set.mem_union, Set.mem_prod, Set.mem_prod, not_or, not_and_or, not_and_or] at hnot
          have hq1 : q.1 ∈ Fib := by
            rcases hnot.1 with h | h
            · exact not_not.mp h
            · exact absurd (Set.mem_univ q.2) h
          have hq2 : q.2 ∈ Fib := by
            rcases hnot.2 with h | h
            · exact absurd (Set.mem_univ q.1) h
            · exact not_not.mp h
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hc_spec m a ha_pi q.1 hq1 q.2 hq2)
          exact hq (Set.mem_iUnion.mpr ⟨N, hN⟩)
        have hcompl0 : μProd (⋃ N, E N)ᶜ = 0 := by
          refine le_antisymm ?_ zero_le
          calc μProd (⋃ N, E N)ᶜ
              ≤ μProd ((Fibᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Fibᶜ)) := measure_mono hsub
            _ ≤ μProd (Fibᶜ ×ˢ Set.univ) + μProd (Set.univ ×ˢ Fibᶜ) :=
                measure_union_le _ _
            _ = ρ₁ Fibᶜ * ρ₂ Set.univ + ρ₁ Set.univ * ρ₂ Fibᶜ := by
                rw [Measure.prod_prod, Measure.prod_prod]
            _ = 0 := by
                rw [hρ₁.fiber_compl_eq_zero, hρ₂.fiber_compl_eq_zero]
                simp
        exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)).mp hcompl0
      have hE_tendsto : Tendsto (fun N ↦ μProd.real (E N)) atTop (𝓝 1) := by
        have ht := tendsto_measure_iUnion_atTop (μ := μProd) hE_mono
        rw [hE_union] at ht
        exact (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
      have hF_bdd : ∀ n x, |F n x| ≤ 1 := fun n x ↦ by
        dsimp only [F]
        rw [gibbsSpecOp_eq_fiberAveragingOp P hp_pos π hπ y n f x]
        refine abs_fiberAveragingOp_le P p π hπ y n zero_le_one (fun z ↦ ?_) x
        dsimp only [f]
        by_cases hz : z ∈ oneSidedCylinder T a <;> simp [hz]
      have hF_int1 : ∀ n, ∫ q, F n q.1 ∂μProd = ρ₁.real (oneSidedCylinder T a) := fun n ↦ by
        have hcont : Continuous fun q : OneSidedMarkovSpace T × OneSidedMarkovSpace T ↦ F n q.1 :=
          (continuous_gibbsSpecOp P p π hπ y n f.continuous).comp continuous_fst
        have hint : Integrable (fun q : OneSidedMarkovSpace T × OneSidedMarkovSpace T ↦ F n q.1)
            μProd :=
          hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_prod _ hint]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        change ∫ x, gibbsSpecOp P p π hπ y n f x ∂ρ₁ = _
        rw [hρ₁.integral_gibbsSpecOp n f]
        change ∫ x, (oneSidedCylinder T a).indicator
          (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x ∂ρ₁ = _
        exact integral_indicator_one (measurableSet_oneSidedCylinder T a)
      have hF_int2 : ∀ n, ∫ q, F n q.2 ∂μProd = ρ₂.real (oneSidedCylinder T a) := fun n ↦ by
        have hcont : Continuous fun q : OneSidedMarkovSpace T × OneSidedMarkovSpace T ↦ F n q.2 :=
          (continuous_gibbsSpecOp P p π hπ y n f.continuous).comp continuous_snd
        have hint : Integrable (fun q : OneSidedMarkovSpace T × OneSidedMarkovSpace T ↦ F n q.2)
            μProd :=
          hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_prod_symm _ hint]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        change ∫ x', gibbsSpecOp P p π hπ y n f x' ∂ρ₂ = _
        rw [hρ₂.integral_gibbsSpecOp n f]
        change ∫ x', (oneSidedCylinder T a).indicator
          (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x' ∂ρ₂ = _
        exact integral_indicator_one (measurableSet_oneSidedCylinder T a)
      have hN_le : ∀ N : ℕ,
          c * ρ₂.real (oneSidedCylinder T a) - ρ₁.real (oneSidedCylinder T a) ≤
            (c + 1) * (1 - μProd.real (E N)) := fun N ↦ by
        have hcont1 : Continuous fun q : OneSidedMarkovSpace T × OneSidedMarkovSpace T ↦ F N q.1 :=
          (continuous_gibbsSpecOp P p π hπ y N f.continuous).comp continuous_fst
        have hcont2 : Continuous fun q : OneSidedMarkovSpace T × OneSidedMarkovSpace T ↦ F N q.2 :=
          (continuous_gibbsSpecOp P p π hπ y N f.continuous).comp continuous_snd
        have hint1 : Integrable (fun q : OneSidedMarkovSpace T × OneSidedMarkovSpace T ↦ F N q.1)
            μProd :=
          hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun q : OneSidedMarkovSpace T × OneSidedMarkovSpace T ↦ F N q.2)
            μProd :=
          hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint_lhs : Integrable (fun q ↦ c * F N q.2 - F N q.1) μProd :=
          (hint2.const_mul c).sub hint1
        have hint_rhs : Integrable ((E N)ᶜ.indicator (fun _ ↦ c + 1)) μProd :=
          (integrable_const (c + 1)).indicator (hE_meas N).compl
        have hpt : ∀ q, c * F N q.2 - F N q.1 ≤ (E N)ᶜ.indicator (fun _ ↦ c + 1) q := by
          intro q
          by_cases hq : q ∈ E N
          · have hqN : c * F N q.2 ≤ F N q.1 := hq N le_rfl
            have hnot : q ∉ (E N)ᶜ := not_not.mpr hq
            rw [Set.indicator_of_notMem hnot]
            linarith
          · have hmem : q ∈ (E N)ᶜ := hq
            rw [Set.indicator_of_mem hmem]
            have h1 := (abs_le.mp (hF_bdd N q.1)).1
            have h2 := (abs_le.mp (hF_bdd N q.2)).2
            nlinarith
        have him := integral_mono hint_lhs hint_rhs hpt
        rw [integral_sub (hint2.const_mul c) hint1, integral_const_mul,
          hF_int1 N, hF_int2 N,
          integral_indicator (hE_meas N).compl, setIntegral_const, smul_eq_mul,
          measureReal_compl (hE_meas N), probReal_univ, mul_comm _ (c + 1)] at him
        exact him
      have hlim_rhs : Tendsto (fun N ↦ (c + 1) * (1 - μProd.real (E N))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N ↦ (c + 1) * (1 - μProd.real (E N))) atTop
            (𝓝 ((c + 1) * (1 - 1))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub hE_tendsto)
        simpa using h1
      have hsub_le : c * ρ₂.real (oneSidedCylinder T a) - ρ₁.real (oneSidedCylinder T a) ≤ 0 :=
        ge_of_tendsto hlim_rhs (Eventually.of_forall hN_le)
      linarith
    · push Not at ha_pi
      obtain ⟨i₀, hi₀⟩ := ha_pi
      have hsub : oneSidedCylinder T a ⊆ (oneSidedFactorFiber π hπ y)ᶜ := by
        intro x hx hxfib
        exact hi₀ ((congrArg π (hx i₀)).symm.trans
          (mem_oneSidedFactorFiber_iff.mp hxfib i₀.1))
      have h1 : ρ₁ (oneSidedCylinder T a) = 0 :=
        le_antisymm ((measure_mono hsub).trans hρ₁.fiber_compl_eq_zero.le) zero_le
      have h2 : ρ₂ (oneSidedCylinder T a) = 0 :=
        le_antisymm ((measure_mono hsub).trans hρ₂.fiber_compl_eq_zero.le) zero_le
      simp [Measure.real, h1, h2]
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ₂ _),
    ← ENNReal.ofReal_toReal (measure_ne_top ρ₁ _), ← ENNReal.ofReal_mul hc_pos.le]
  exact ENNReal.ofReal_le_ofReal hreal_le

private lemma mul_finiteUnion_cylinders_le {A : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {T : A → A → Prop}
    {ρ₁ ρ₂ : Measure (OneSidedMarkovSpace T)} {c : ℝ}
    (hcyl : ∀ (m : ℕ) (a : Fin (m + 1) → A),
      ENNReal.ofReal c * ρ₂ (oneSidedCylinder T a) ≤ ρ₁ (oneSidedCylinder T a))
    (s : Finset ℕ) (len : ℕ → ℕ) (w : ∀ i, Fin (len i) → A) :
    ENNReal.ofReal c * ρ₂ (⋃ i ∈ s, oneSidedCylinder T (w i)) ≤
      ρ₁ (⋃ i ∈ s, oneSidedCylinder T (w i)) := by
  classical
  let _ := Fintype.ofFinite A
  let good : Finset (Fin (s.sup len + 1) → A) := Finset.univ.filter fun u ↦
    ∃ i : ℕ, ∃ hi : i ∈ s, ∀ j : Fin (len i),
      u ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.2 (Finset.le_sup hi))⟩ = w i j
  have hunion : (⋃ i ∈ s, oneSidedCylinder T (w i)) = ⋃ u ∈ good, oneSidedCylinder T u := by
    ext x
    simp only [Set.mem_iUnion, mem_oneSidedCylinder_iff]
    constructor
    · rintro ⟨i, his, hxi⟩
      refine ⟨fun k ↦ x.1 k.1, ?_, fun _ ↦ rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, his, fun j ↦ hxi j⟩)
    · rintro ⟨u, hu, hxu⟩
      obtain ⟨_, i, his, hui⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      exact ⟨i, his, fun j ↦
        (hxu ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le j.2 (Finset.le_sup his))⟩).trans
          (hui j)⟩
  have hdisj : Set.PairwiseDisjoint (good : Set (Fin (s.sup len + 1) → A)) (oneSidedCylinder T) :=
    by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne; ext k
    exact (mem_oneSidedCylinder_iff.mp hx₁ k).symm.trans (mem_oneSidedCylinder_iff.mp hx₂ k)
  have hmeas : ∀ u ∈ good, MeasurableSet (oneSidedCylinder T u) := fun u _ ↦
    measurableSet_oneSidedCylinder T u
  rw [hunion, measure_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ ↦ hcyl (s.sup len) u

private lemma exists_oneSidedCylinder_subset_open {A : Type*} [TopologicalSpace A]
    {T : A → A → Prop} {x : OneSidedMarkovSpace T} {U : Set (OneSidedMarkovSpace T)}
    (hU : U ∈ 𝓝 x) : ∃ N : ℕ, oneSidedCylinder T (fun j : Fin N ↦ x.1 j.1) ⊆ U := by
  obtain ⟨W, hWU, hWopen, hyW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V₀, hV₀open, rfl⟩ := isOpen_induced_iff.mp hWopen
  obtain ⟨I, u, hIu, hu_sub⟩ := (isOpen_pi_iff.mp hV₀open) x.1 hyW
  refine ⟨I.sup id + 1, fun z hz ↦ hWU (hu_sub fun i hi ↦ ?_)⟩
  exact (mem_oneSidedCylinder_iff.mp hz ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩) ▸
    (hIu i hi).2

/-- **Boundary Uniformity Measure Domination**: under `SatisfiesBoundaryUniformity`, there exists
`c > 0` such that `ENNReal.ofReal c • ρ₂ ≤ ρ₁` for all Gibbs Markov measures `ρ₁, ρ₂` on `\Omega_y`.
-/
theorem mul_measure_le_of_satisfiesBoundaryUniformity
    {A B : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    {π : A → B} {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {y : OneSidedMarkovSpace T'} (hbbc : SatisfiesBoundaryUniformity P p π hπ y) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (ρ₁ ρ₂ : Measure (OneSidedMarkovSpace P.val.supportRel)),
        IsGibbsMarkovMeasure P p π hπ y ρ₁ → IsGibbsMarkovMeasure P p π hπ y ρ₂ →
        ENNReal.ofReal c • ρ₂ ≤ ρ₁ := by
  classical
  obtain ⟨c, hc_pos, hc_spec⟩ :=
    (satisfiesBoundaryUniformity_iff_gibbsSpecOp P hp_pos π hπ y).mp hbbc
  refine ⟨c, hc_pos, fun ρ₁ ρ₂ hρ₁ hρ₂ ↦ ?_⟩
  let T := P.val.supportRel
  have : Countable A := Finite.to_countable
  have : SecondCountableTopology A := DiscreteTopology.secondCountableTopology_of_countable
  have : PolishSpace (OneSidedMarkovSpace T) := inferInstance
  have : BorelSpace (OneSidedMarkovSpace T) := inferInstance
  have _ := hρ₁.isProbabilityMeasure
  have hcyl : ∀ (m : ℕ) (a : Fin (m + 1) → A),
      ENNReal.ofReal c * ρ₂ (oneSidedCylinder T a) ≤ ρ₁ (oneSidedCylinder T a) :=
    mul_cylinder_le_of_bbc hp_pos hc_pos hc_spec hρ₁ hρ₂
  have hopen : ∀ U : Set (OneSidedMarkovSpace T), IsOpen U →
      ENNReal.ofReal c * ρ₂ U ≤ ρ₁ U := by
    intro U hU
    let 𝒞 : Set (Set (OneSidedMarkovSpace T)) := {C ∈ oneSidedCylinders T | C ⊆ U}
    by_cases h𝒞 : 𝒞.Nonempty
    · have hcyl_range : oneSidedCylinders T =
          Set.range (fun q : (Σ n : ℕ, Fin n → A) ↦ oneSidedCylinder T q.2) := by
        ext s
        simp only [mem_oneSidedCylinders_iff, Set.mem_range, Sigma.exists]
        exact ⟨fun ⟨n, w, h⟩ ↦ ⟨n, w, h.symm⟩, fun ⟨n, w, h⟩ ↦ ⟨n, w, h.symm⟩⟩
      have h𝒞_count : 𝒞.Countable := by
        rw [show 𝒞 = {C ∈ oneSidedCylinders T | C ⊆ U} from rfl, hcyl_range]
        exact (Set.countable_range _).mono (Set.sep_subset _ _)
      obtain ⟨f, hf_range⟩ := h𝒞_count.exists_eq_range h𝒞
      have hf_mem : ∀ k : ℕ, f k ∈ oneSidedCylinders T ∧ f k ⊆ U := fun k ↦ by
        have hk : f k ∈ 𝒞 := hf_range ▸ Set.mem_range_self k
        exact hk
      let len : ℕ → ℕ := fun k ↦ (mem_oneSidedCylinders_iff.mp (hf_mem k).1).choose
      let w : ∀ k : ℕ, Fin (len k) → A :=
        fun k ↦ (mem_oneSidedCylinders_iff.mp (hf_mem k).1).choose_spec.choose
      have hfw : ∀ k : ℕ, f k = oneSidedCylinder T (w k) :=
        fun k ↦ (mem_oneSidedCylinders_iff.mp (hf_mem k).1).choose_spec.choose_spec
      let V : ℕ → Set (OneSidedMarkovSpace T) :=
        fun N ↦ ⋃ k ∈ Finset.range N, oneSidedCylinder T (w k)
      have hV_mono : Monotone V := fun N₁ N₂ hN ↦
        Set.biUnion_mono (Finset.coe_subset.mpr (Finset.range_mono hN))
          fun _ _ ↦ Set.Subset.rfl
      have hV_union : (⋃ N : ℕ, V N) = U := by
        ext x
        simp only [V, Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨N, k, _, hxk⟩
          rw [← hfw k] at hxk
          exact (hf_mem k).2 hxk
        · intro hxU
          obtain ⟨M, hM⟩ := exists_oneSidedCylinder_subset_open (hU.mem_nhds hxU)
          have hC_mem : oneSidedCylinder T (fun j : Fin M ↦ x.1 j.1) ∈ 𝒞 :=
            ⟨⟨M, fun j : Fin M ↦ x.1 j.1, rfl⟩, hM⟩
          rw [hf_range] at hC_mem
          obtain ⟨k, hk⟩ := hC_mem
          refine ⟨k + 1, k, Nat.lt_succ_self k, ?_⟩
          rw [← hfw k, hk]
          exact fun _ ↦ rfl
      have hV_le : ∀ N : ℕ, ENNReal.ofReal c * ρ₂ (V N) ≤ ρ₁ (V N) := fun N ↦
        mul_finiteUnion_cylinders_le hcyl (Finset.range N) len w
      have ht1 : Tendsto (fun N ↦ ρ₁ (V N)) atTop (𝓝 (ρ₁ U)) := by
        have ht := tendsto_measure_iUnion_atTop (μ := ρ₁) hV_mono
        rwa [hV_union] at ht
      have ht2 : Tendsto (fun N ↦ ENNReal.ofReal c * ρ₂ (V N)) atTop
          (𝓝 (ENNReal.ofReal c * ρ₂ U)) := by
        have ht := tendsto_measure_iUnion_atTop (μ := ρ₂) hV_mono
        rw [hV_union] at ht
        exact ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
      exact le_of_tendsto_of_tendsto ht2 ht1 (Eventually.of_forall hV_le)
    · have hU_empty : U = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hxU
        obtain ⟨M, hM⟩ := exists_oneSidedCylinder_subset_open (hU.mem_nhds hxU)
        exact h𝒞 ⟨oneSidedCylinder T (fun j : Fin M ↦ x.1 j.1), ⟨M, _, rfl⟩, hM⟩
      simp [hU_empty]
  intro S
  rw [smul_apply, smul_eq_mul, Set.measure_eq_iInf_isOpen S ρ₁]
  refine le_iInf fun U ↦ le_iInf fun hSU ↦ le_iInf fun hU ↦ ?_
  exact (mul_le_mul_of_nonneg_left (measure_mono hSU) zero_le).trans (hopen U hU)

end MeasureDomination

/-! ### 3. Uniqueness of Gibbs Markov Measures on Fibres (`\label{lemmaUniq}`) -/

section UniquenessTheorems

private lemma eq_of_le_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hle : μ ≤ ν) :
    μ = ν := by
  ext s hs
  refine le_antisymm (hle s) ?_
  by_contra! hlt
  have hsum : μ s + μ sᶜ < ν s + ν sᶜ :=
    ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ sᶜ) hlt (hle sᶜ)
  rw [measure_add_measure_compl hs, measure_add_measure_compl hs, measure_univ,
    measure_univ] at hsum
  exact lt_irrefl 1 hsum

/-- **Lemma 4.12 (`main.tex`, `\label{lemmaUniq}`, lines 835–849)**: if the specification kernels
satisfy the boundary uniformity condition `\eqref{BBC}`, then there is at most one Gibbs Markov
measure on `\Omega_y`. -/
theorem subsingleton_gibbsMarkovMeasures_of_bbc
    {A B : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {T' : B → B → Prop}
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (hbbc : SatisfiesBoundaryUniformity P p π hπ y) :
    (gibbsMarkovMeasures P p π hπ y).Subsingleton := by
  classical
  let T := P.val.supportRel
  have : Countable A := Finite.to_countable
  have : SecondCountableTopology A := DiscreteTopology.secondCountableTopology_of_countable
  have : PolishSpace (OneSidedMarkovSpace T) := inferInstance
  have : CompactSpace (ProbabilityMeasure (OneSidedMarkovSpace T)) := inferInstance
  intro ρ₁ hρ₁ ρ₂ hρ₂
  by_contra hne
  have hex_f : ∃ f : C(OneSidedMarkovSpace T, ℝ),
      ∫ x, f x ∂(ρ₁ : Measure _) ≠ ∫ x, f x ∂(ρ₂ : Measure _) := by
    by_contra! hall
    apply hne
    apply ProbabilityMeasure.toMeasure_injective
    refine ext_of_generate_finite (oneSidedCylinders T) generateFrom_oneSidedCylinders
      (isPiSystem_oneSidedCylinders T) (fun s hs ↦ ?_) (by simp)
    obtain ⟨n, w, rfl⟩ := mem_oneSidedCylinders_iff.mp hs
    let fw : C(OneSidedMarkovSpace T, ℝ) :=
      ⟨(oneSidedCylinder T w).indicator 1,
        continuous_indicator_of_isClopen (isClopen_oneSidedCylinder T w)⟩
    have heq := hall fw
    change ∫ x, (oneSidedCylinder T w).indicator
        (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x ∂(ρ₁ : Measure _) =
      ∫ x, (oneSidedCylinder T w).indicator
        (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x ∂(ρ₂ : Measure _) at heq
    rw [integral_indicator_one (measurableSet_oneSidedCylinder T w),
      integral_indicator_one (measurableSet_oneSidedCylinder T w)] at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq
  obtain ⟨f, hf_ne⟩ := hex_f
  let φ : ProbabilityMeasure (OneSidedMarkovSpace T) → ℝ := fun ρ ↦ ∫ x, f x ∂(ρ : Measure _)
  have hφ_cont : Continuous φ := f.continuous.continuous_integral_probabilityMeasure
  have hK_compact : IsCompact (gibbsMarkovMeasures P p π hπ y) :=
    (isClosed_gibbsMarkovMeasures P p π hπ y).isCompact
  obtain ⟨μ_min, hμ_min_mem, hμ_min⟩ :=
    hK_compact.exists_isMinOn ⟨ρ₁, hρ₁⟩ hφ_cont.continuousOn
  obtain ⟨μ_max, hμ_max_mem, hμ_max⟩ :=
    hK_compact.exists_isMaxOn ⟨ρ₁, hρ₁⟩ hφ_cont.continuousOn
  have hlt : φ μ_min < φ μ_max := by
    have hle1 : φ μ_min ≤ φ ρ₁ := hμ_min hρ₁
    have hge1 : φ ρ₁ ≤ φ μ_max := hμ_max hρ₁
    rcases lt_or_eq_of_le (hle1.trans hge1) with h | heq
    · exact h
    · have hle2 : φ μ_min ≤ φ ρ₂ := hμ_min hρ₂
      have hge2 : φ ρ₂ ≤ φ μ_max := hμ_max hρ₂
      exact absurd (by linarith : φ ρ₁ = φ ρ₂) hf_ne
  obtain ⟨c, hc_pos, hmul⟩ := mul_measure_le_of_satisfiesBoundaryUniformity hp_pos hbbc
  have hle : ENNReal.ofReal c • (μ_max : Measure _) ≤ (μ_min : Measure _) :=
    hmul _ _ (mem_gibbsMarkovMeasures_iff.mp hμ_min_mem)
      (mem_gibbsMarkovMeasures_iff.mp hμ_max_mem)
  have hc_le : c ≤ 1 := by
    have huniv := hle Set.univ
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one, measure_univ] at huniv
    exact ENNReal.ofReal_le_one.mp huniv
  have hc_ne : c ≠ 1 := by
    rintro rfl
    rw [ENNReal.ofReal_one, one_smul] at hle
    have hmeas_eq := eq_of_le_of_isProbabilityMeasure hle
    exact hlt.ne (congrArg (fun m : Measure (OneSidedMarkovSpace T) ↦ ∫ x, f x ∂m) hmeas_eq).symm
  have hc_lt : c < 1 := lt_of_le_of_ne hc_le hc_ne
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
  let ν₂ : Measure (OneSidedMarkovSpace T) := ENNReal.ofReal c • (μ_max : Measure _)
  have _ : IsFiniteMeasure ν₂ := ⟨by simp [ν₂]⟩
  let σ₀ : Measure (OneSidedMarkovSpace T) := (μ_min : Measure _) - ν₂
  have h_sub_add : σ₀ + ν₂ = (μ_min : Measure _) := Measure.sub_add_cancel_of_le hle
  let σ_meas : Measure (OneSidedMarkovSpace T) := ENNReal.ofReal (1 - c)⁻¹ • σ₀
  have h_smul_cancel : ENNReal.ofReal (1 - c) • σ_meas = σ₀ := by
    rw [smul_smul, ← ENNReal.ofReal_mul h1c_pos.le, mul_inv_cancel₀ h1c_pos.ne',
      ENNReal.ofReal_one, one_smul]
  have h_decomp : (μ_min : Measure _) =
      ENNReal.ofReal c • (μ_max : Measure _) + ENNReal.ofReal (1 - c) • σ_meas := by
    rw [← h_sub_add, add_comm, h_smul_cancel]
  have hσ_univ : σ_meas Set.univ = 1 := by
    have huniv := congrArg (fun m : Measure (OneSidedMarkovSpace T) ↦ m Set.univ) h_decomp
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] at huniv
    have hsum1 : ENNReal.ofReal c + ENNReal.ofReal (1 - c) * 1 = 1 := by
      rw [mul_one, ← ENNReal.ofReal_add hc_pos.le h1c_pos.le, add_sub_cancel, ENNReal.ofReal_one]
    have hinj := (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (huniv.symm.trans hsum1.symm)
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr h1c_pos).ne'
      ENNReal.ofReal_ne_top).mp hinj
  have hσ_prob : IsProbabilityMeasure σ_meas := ⟨hσ_univ⟩
  let σ : ProbabilityMeasure (OneSidedMarkovSpace T) := ⟨σ_meas, hσ_prob⟩
  have hσ_fib : σ_meas (oneSidedFactorFiber π hπ y)ᶜ = 0 := by
    have hfib := congrArg (fun m : Measure (OneSidedMarkovSpace T) ↦
      m (oneSidedFactorFiber π hπ y)ᶜ) h_decomp
    have hmin_fib : (μ_min : Measure _) (oneSidedFactorFiber π hπ y)ᶜ = 0 :=
      (mem_gibbsMarkovMeasures_iff.mp hμ_min_mem).fiber_compl_eq_zero
    have hmax_fib : (μ_max : Measure _) (oneSidedFactorFiber π hπ y)ᶜ = 0 :=
      (mem_gibbsMarkovMeasures_iff.mp hμ_max_mem).fiber_compl_eq_zero
    simp only [add_apply, smul_apply, smul_eq_mul, hmin_fib, hmax_fib,
      mul_zero, zero_add] at hfib
    rcases mul_eq_zero.mp hfib.symm with hc0 | hσ0
    · exact absurd hc0 (ENNReal.ofReal_pos.mpr h1c_pos).ne'
    · exact hσ0
  have h_int_decomp : ∀ g : C(OneSidedMarkovSpace T, ℝ),
      ∫ x, g x ∂(μ_min : Measure _) =
        c * ∫ x, g x ∂(μ_max : Measure _) + (1 - c) * ∫ x, g x ∂σ_meas := fun g ↦ by
    have hfin1 : IsFiniteMeasure (ENNReal.ofReal c • (μ_max : Measure (OneSidedMarkovSpace T))) :=
      ⟨by simp⟩
    have hfin2 : IsFiniteMeasure (ENNReal.ofReal (1 - c) • σ_meas) :=
      ⟨by simp⟩
    have hint1 : Integrable g (ENNReal.ofReal c • (μ_max : Measure (OneSidedMarkovSpace T))) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable g (ENNReal.ofReal (1 - c) • σ_meas) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    conv_lhs => rw [h_decomp]
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hc_pos.le, ENNReal.toReal_ofReal h1c_pos.le,
      smul_eq_mul, smul_eq_mul]
  have hσ_mem : σ ∈ gibbsMarkovMeasures P p π hπ y := by
    rw [mem_gibbsMarkovMeasures_iff]
    refine ⟨hσ_prob, hσ_fib, fun n g ↦ ?_⟩
    let Tg : C(OneSidedMarkovSpace T, ℝ) :=
      ⟨gibbsSpecOp P p π hπ y n g, continuous_gibbsSpecOp P p π hπ y n g.continuous⟩
    have h1 := h_int_decomp Tg
    have h2 := h_int_decomp g
    change ∫ x, gibbsSpecOp P p π hπ y n g x ∂(μ_min : Measure _) =
      c * ∫ x, gibbsSpecOp P p π hπ y n g x ∂(μ_max : Measure _) +
        (1 - c) * ∫ x, gibbsSpecOp P p π hπ y n g x ∂σ_meas at h1
    rw [(mem_gibbsMarkovMeasures_iff.mp hμ_min_mem).integral_gibbsSpecOp n g,
      (mem_gibbsMarkovMeasures_iff.mp hμ_max_mem).integral_gibbsSpecOp n g] at h1
    have hmul_eq : (1 - c) * ∫ x, gibbsSpecOp P p π hπ y n g x ∂σ_meas =
        (1 - c) * ∫ x, g x ∂σ_meas := by linarith
    exact mul_left_cancel₀ h1c_pos.ne' hmul_eq
  have hf_decomp := h_int_decomp f
  change φ μ_min = c * φ μ_max + (1 - c) * φ σ at hf_decomp
  have hlt_mul : (1 - c) * φ σ < (1 - c) * φ μ_min := by nlinarith
  have hlt_σ : φ σ < φ μ_min := lt_of_mul_lt_mul_left hlt_mul h1c_pos.le
  exact hlt_σ.not_ge (hμ_min hσ_mem)

/-- Existence and uniqueness of the Gibbs Markov measure on any nonempty fibre satisfying the
boundary uniformity condition `\eqref{BBC}` (`main.tex`, lines 810–811 & `\label{lemmaUniq}`). -/
theorem existsUnique_gibbsMarkovMeasure_of_bbc
    {A B : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {T' : B → B → Prop}
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (hy : (oneSidedFactorFiber π hπ y).Nonempty)
    (hbbc : SatisfiesBoundaryUniformity P p π hπ y) :
    ∃! ρ, ρ ∈ gibbsMarkovMeasures P p π hπ y := by
  obtain ⟨ρ, hρ⟩ := nonempty_gibbsMarkovMeasures_of_nonempty_fiber P hp_pos π hπ hy
  have hsub := subsingleton_gibbsMarkovMeasures_of_bbc P hp_pos π hπ y hbbc
  exact ⟨ρ, hρ, fun ρ' hρ' ↦ hsub hρ' hρ⟩

/-- Existence and uniqueness of the Gibbs Markov measure on every nonempty fibre whose active
non-homogeneous SFT is transitive (`main.tex`, Lemma 4.12 `\label{lemmaUniq}`). -/
theorem existsUnique_gibbsMarkovMeasure_of_isTransitiveNonhomogSFT
    {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {T' : B → B → Prop}
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (hy : (oneSidedFactorFiber π hπ y).Nonempty)
    (htrans : IsTransitiveNonhomogSFT (activeFiberMatrixSeq π hπ y)) :
    ∃! ρ, ρ ∈ gibbsMarkovMeasures P p π hπ y :=
  existsUnique_gibbsMarkovMeasure_of_bbc P hp_pos π hπ hy
    (satisfiesBoundaryUniformity_of_isTransitiveNonhomogSFT hp_inv hp_pos htrans)

/-- Under global surjectivity and fibre mixing, every Gibbs Markov measure on `\Omega_y` coincides
with the Fan–Pollicott equilibrium state `fiberEquilibriumMeasure`. -/
theorem eq_fiberEquilibriumMeasure_of_isGibbsMarkovMeasure
    {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    {y : OneSidedMarkovSpace T'} {ρ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hρ : IsGibbsMarkovMeasure P p π hπ y ρ) :
    ρ = fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y := by
  have htrans : IsTransitiveNonhomogSFT (activeFiberMatrixSeq π hπ y) :=
    isFibreMixing_iff_forall_isTransitiveNonhomogSFT.mp hmix y
  have hbbc : SatisfiesBoundaryUniformity P p π hπ y :=
    satisfiesBoundaryUniformity_of_isTransitiveNonhomogSFT hp_inv hp_pos htrans
  have hsub := subsingleton_gibbsMarkovMeasures_of_bbc P hp_pos π hπ y hbbc
  let ρProb : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel) :=
    ⟨ρ, hρ.isProbabilityMeasure⟩
  let μyProb : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel) :=
    ⟨fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y,
      isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y⟩
  have hρ_mem : ρProb ∈ gibbsMarkovMeasures P p π hπ y := mem_gibbsMarkovMeasures_iff.mpr hρ
  have hμy_mem : μyProb ∈ gibbsMarkovMeasures P p π hπ y :=
    fiberEquilibriumMeasure_mem_gibbsMarkovMeasures P p hp_inv hp_pos π hπ hsurj hmix y
  exact congrArg ProbabilityMeasure.toMeasure (hsub hρ_mem hμy_mem)

end UniquenessTheorems

end Dynamics

end Papers.arxiv_2101_00608
