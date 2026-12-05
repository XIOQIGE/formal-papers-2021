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

public import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
public import Papers.arxiv_2101_00608.FibreContraction

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Gibbs Markov Fibre Measures, Boundary Uniformity, and Uniqueness (Lemma 4.12)

This module formalizes Section 4.4 (`\label{sec:gibbsformalism}`, `main.tex`, lines 786–849) of
S. Berghout and E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`).

## Main declarations

1. **Nearest-neighbour Gibbs interaction, Hamiltonian, partition function, and specification
   kernel (`§4.4`, `\eqref{defspec}`, `\eqref{specgamma}`)**:
   `Dynamics.gibbsInteraction`, `Dynamics.gibbsHamiltonian`, `Dynamics.gibbsHamiltonian_eq_tsum`,
   `Dynamics.exp_neg_gibbsHamiltonian_eq_fiberPrefixWeight`, `Dynamics.gibbsPartitionFn`,
   `Dynamics.gibbsSpecKernel`, `Dynamics.gibbsSpecOp`,
   `Dynamics.gibbsSpecOp_eq_fiberAveragingOp`.
2. **Gibbs Markov measures on fibres and DLR characterization (`§4.4`, lines 791–826)**:
   `Dynamics.IsGibbsMarkovMeasure`, `Dynamics.gibbsMarkovMeasures`,
   `Dynamics.isGibbsMarkovMeasure_iff_isFibreEquilibriumState`,
   `Dynamics.IsGibbsMarkovMeasure.measureReal_cylinder_inter_tail`,
   `Dynamics.isClosed_gibbsMarkovMeasures`, `Dynamics.IsGibbsMarkovMeasure.convex_comb`,
   `Dynamics.convex_gibbsMarkovMeasures`,
   `Dynamics.nonempty_gibbsMarkovMeasures_of_nonempty_fiber`,
   `Dynamics.nonempty_gibbsMarkovMeasures_of_isTransitiveNonhomogSFT`,
   `Dynamics.fiberEquilibriumMeasure_mem_gibbsMarkovMeasures`.
3. **Boundary uniformity condition (`\eqref{BBC}`) and Uniqueness Lemma 4.12
   (`\label{lemmaUniq}`)**:
   `Dynamics.SatisfiesBoundaryUniformity`,
   `Dynamics.satisfiesBoundaryUniformity_iff_gibbsSpecOp`,
   `Dynamics.satisfiesBoundaryUniformity_of_isTransitiveNonhomogSFT`,
   `Dynamics.gibbsMarkovMeasure_le_mul_of_bbc`,
   `Dynamics.subsingleton_gibbsMarkovMeasures_of_bbc`,
   `Dynamics.existsUnique_gibbsMarkovMeasure_of_bbc`,
   `Dynamics.existsUnique_gibbsMarkovMeasure_of_isTransitiveNonhomogSFT`,
   `Dynamics.eq_fiberEquilibriumMeasure_of_isGibbsMarkovMeasure`.

## Formalization notes

None. (In `main.tex`, line 811 writes $a_0^n x_{n+1}^\infty \in \tilde{\Omega}_y$ in the index of
$Z_{[0,n]}(x_{n+1}^\infty)$, which is a typographical slip for $\Omega_y$ as written in line 818;
we use $\Omega_y$ throughout.)
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix CompactlySupported

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open Papers.arxiv_2101_00608.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

/-! ### 1. Gibbs Interaction, Hamiltonian, Partition Function, and Specification Kernel -/

section InteractionAndKernel
variable {A B : Type*} [Fintype A] [DecidableEq A]

/-- Nearest-neighbour Gibbs interaction $\Phi_\Lambda(x)$ equal to $-\log Q(x_k, x_{k+1})$ when
$\Lambda = \{k, k + 1\}$ and $0$ otherwise (`main.tex`, lines 801–805). -/
@[expose] noncomputable def gibbsInteraction (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (Λ : Finset ℕ) (x : OneSidedMarkovSpace P.val.supportRel) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, Λ = {k, k + 1} then
    -Real.log (markovBackwardRatio P p (x.1 h.choose) (x.1 (h.choose + 1)))
  else 0

lemma gibbsInteraction_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (Λ : Finset ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsInteraction P p Λ x = (by
      classical
      exact if h : ∃ k : ℕ, Λ = {k, k + 1} then
        -Real.log (markovBackwardRatio P p (x.1 h.choose) (x.1 (h.choose + 1)))
      else 0) := rfl

private lemma eq_of_pair_eq_pair {k j : ℕ} (h : ({k, k + 1} : Finset ℕ) = {j, j + 1}) :
    j = k := by
  have hk : k ∈ ({j, j + 1} : Finset ℕ) := h ▸ Finset.mem_insert_self k {k + 1}
  have hj : j ∈ ({k, k + 1} : Finset ℕ) := h.symm ▸ Finset.mem_insert_self j {j + 1}
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk hj; omega

@[simp, grind =] lemma gibbsInteraction_pair (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (k : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsInteraction P p {k, k + 1} x =
      -Real.log (markovBackwardRatio P p (x.1 k) (x.1 (k + 1))) := by
  classical
  have h : ∃ j : ℕ, ({k, k + 1} : Finset ℕ) = {j, j + 1} := ⟨k, rfl⟩
  rw [gibbsInteraction_def, dite_eq_left h, eq_of_pair_eq_pair h.choose_spec]

lemma gibbsInteraction_of_not_pair (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {Λ : Finset ℕ} (h : ¬ ∃ k : ℕ, Λ = {k, k + 1})
    (x : OneSidedMarkovSpace P.val.supportRel) : gibbsInteraction P p Λ x = 0 := by
  classical
  rw [gibbsInteraction_def, dite_eq_right h]

/-- Finite-volume Hamiltonian $H_{[0,n]}(x) = \sum_{\Lambda \cap [0,n] \ne \varnothing}
\Phi_\Lambda(x)$ (`main.tex`, `\eqref{specgamma}`, line 809). -/
@[expose] noncomputable def gibbsHamiltonian (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), gibbsInteraction P p {k, k + 1} x

lemma gibbsHamiltonian_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsHamiltonian P p n x =
      ∑ k ∈ Finset.range (n + 1), gibbsInteraction P p {k, k + 1} x := rfl

@[simp, grind =] lemma gibbsHamiltonian_apply (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsHamiltonian P p n x =
      ∑ k ∈ Finset.range (n + 1), -Real.log (markovBackwardRatio P p (x.1 k) (x.1 (k + 1))) := by
  simp [gibbsHamiltonian_def]

/-- Series identity identifying `gibbsHamiltonian P p n x` with the full interaction sum over all
finite subsets $\Lambda \subseteq \mathbb{N}$ intersecting $[0, n]$ (`main.tex`, line 809). -/
theorem gibbsHamiltonian_eq_tsum (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    ∑' Λ : Finset ℕ, (if ¬ Disjoint Λ (Finset.range (n + 1)) then
        gibbsInteraction P p Λ x else 0) = gibbsHamiltonian P p n x := by
  classical
  let S : Finset (Finset ℕ) := (Finset.range (n + 1)).image fun k ↦ {k, k + 1}
  have hsupp : ∀ Λ : Finset ℕ, Λ ∉ S →
      (if ¬ Disjoint Λ (Finset.range (n + 1)) then gibbsInteraction P p Λ x else 0) = 0 := by
    intro Λ hΛ
    by_cases hdisj : Disjoint Λ (Finset.range (n + 1))
    · rw [ite_eq_right (not_not.mpr hdisj)]
    · rw [ite_eq_left hdisj]
      by_cases hpair : ∃ k : ℕ, Λ = {k, k + 1}
      · obtain ⟨k, rfl⟩ := hpair
        have hk : k ∈ Finset.range (n + 1) := by
          rw [Finset.disjoint_left] at hdisj; push Not at hdisj
          obtain ⟨m, hm1, hm2⟩ := hdisj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
          rw [Finset.mem_range] at hm2 ⊢; omega
        exact absurd (Finset.mem_image.mpr ⟨k, hk, rfl⟩) hΛ
      · exact gibbsInteraction_of_not_pair P p hpair x
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun k₁ _ k₂ _ h ↦ (eq_of_pair_eq_pair h).symm),
    gibbsHamiltonian_def]
  exact Finset.sum_congr rfl fun k hk ↦
    ite_eq_left (Finset.not_disjoint_iff.mpr ⟨k, Finset.mem_insert_self k {k + 1}, hk⟩)

/-- Boltzmann weight identity $\exp(-H_{[0,n]}(x)) = Q(x_0, x_1) \cdots Q(x_n, x_{n+1})$
(`main.tex`, `\eqref{defspec}`, `\eqref{specgamma}`). -/
theorem exp_neg_gibbsHamiltonian_eq_fiberPrefixWeight
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    Real.exp (-gibbsHamiltonian P p n x) =
      fiberPrefixWeight P p (fun i : Fin (n + 1) ↦ x.1 i.1) (x.1 (n + 1)) := by
  rw [gibbsHamiltonian_apply, ← Finset.sum_neg_distrib]
  simp_rw [neg_neg, Real.exp_sum]
  rw [Finset.prod_congr rfl (fun k _ ↦
      Real.exp_log (markovBackwardRatio_pos_of_supportRel hp_pos (x.2 k))),
    Finset.prod_range_succ, fiberPrefixWeight_apply]
  congr 1
  exact (Fin.prod_univ_eq_prod_range
    (fun k ↦ markovBackwardRatio P p (x.1 k) (x.1 (k + 1))) n).symm

private lemma exp_neg_gibbsHamiltonian_fiberSplice
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (n : ℕ) {a : Fin (n + 1) → A} {x : OneSidedMarkovSpace P.val.supportRel}
    (ha : IsMarkovWord P.val.supportRel a)
    (hax : P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))) :
    Real.exp (-gibbsHamiltonian P p n (fiberSplice n a x)) =
      fiberPrefixWeight P p a (x.1 (n + 1)) := by
  rw [exp_neg_gibbsHamiltonian_eq_fiberPrefixWeight hp_pos,
    fiberSplice_val_gt ha hax (Nat.lt_succ_self n),
    show (fun i : Fin (n + 1) ↦ (fiberSplice n a x).1 i.1) = a from
      funext (fiberSplice_val_fin ha hax)]

private lemma gibbsHamiltonian_fiberSplice_eq_of_coord_eq
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (n : ℕ) {a : Fin (n + 1) → A} {x x' : OneSidedMarkovSpace P.val.supportRel}
    (ha : IsMarkovWord P.val.supportRel a)
    (hax : P.val.supportRel (a (Fin.last n)) (x.1 (n + 1)))
    (hxx' : x.1 (n + 1) = x'.1 (n + 1)) :
    gibbsHamiltonian P p n (fiberSplice n a x) =
      gibbsHamiltonian P p n (fiberSplice n a x') := by
  have hax' : P.val.supportRel (a (Fin.last n)) (x'.1 (n + 1)) := hxx' ▸ hax
  rw [gibbsHamiltonian_apply, gibbsHamiltonian_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [fiberSplice_val_le ha hax (Nat.lt_succ_iff.mp hk),
    fiberSplice_val_le ha hax' (Nat.lt_succ_iff.mp hk)]
  by_cases hkn : k + 1 ≤ n
  · rw [fiberSplice_val_le ha hax hkn, fiberSplice_val_le ha hax' hkn]
  · obtain rfl : k = n := by omega
    rw [fiberSplice_val_gt ha hax (Nat.lt_succ_self k),
      fiberSplice_val_gt ha hax' (Nat.lt_succ_self k), hxx']

section SpecificationKernel
variable {T' : B → B → Prop}

/-- Gibbs partition function $Z_{[0,n]}(x_{n+1}^\infty) = \sum_{a_0^n : a_0^n x_{n+1}^\infty \in
\Omega_y} \exp(-H_{[0,n]}(a_0^n x_{n+1}^\infty))$ (`main.tex`, line 811). -/
@[expose] noncomputable def gibbsPartitionFn (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
      (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧ IsMarkovWord P.val.supportRel a ∧
        P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))),
    Real.exp (-gibbsHamiltonian P p n (fiberSplice n a x))

lemma gibbsPartitionFn_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsPartitionFn P p π hπ y n x = (by
      classical
      exact ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
          (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧ IsMarkovWord P.val.supportRel a ∧
            P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))),
        Real.exp (-gibbsHamiltonian P p n (fiberSplice n a x))) := rfl

lemma gibbsPartitionFn_nonneg (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    0 ≤ gibbsPartitionFn P p π hπ y n x := by
  classical
  rw [gibbsPartitionFn_def]
  exact Finset.sum_nonneg fun a _ ↦ (Real.exp_pos _).le

lemma gibbsPartitionFn_pos_of_mem (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (n : ℕ)
    {x : OneSidedMarkovSpace P.val.supportRel} (hx : x ∈ oneSidedFactorFiber π hπ y) :
    0 < gibbsPartitionFn P p π hπ y n x := by
  classical
  rw [gibbsPartitionFn_def]
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum (fun a _ ↦ (Real.exp_pos _).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (fun i : Fin (n + 1) ↦ x.1 i.1),
      ⟨fun i ↦ ⟨x, hx, rfl⟩, fun j ↦ x.2 j.1, x.2 n⟩⟩))

lemma gibbsPartitionFn_eq_fiberPartitionFn
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsPartitionFn P p π hπ y n x = fiberPartitionFn P p π hπ y n (x.1 (n + 1)) := by
  classical
  rw [gibbsPartitionFn_def, fiberPartitionFn_def]
  refine Finset.sum_subset_zero_on_sdiff (fun a ha ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩) ?_ ?_
  · intro a ha
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at ha
    have hnot : ¬ (IsMarkovWord P.val.supportRel a ∧
        P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))) :=
      fun h ↦ ha.2 ⟨Finset.mem_univ _, ha.1.2, h.1, h.2⟩
    rcases not_and_or.mp hnot with hm | hs
    · exact fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm
    · exact fiberPrefixWeight_eq_zero_of_not_step P p hs
  · intro a ha; have hm := (Finset.mem_filter.mp ha).2
    exact exp_neg_gibbsHamiltonian_fiberSplice hp_pos n hm.2.1 hm.2.2

private lemma gibbsPartitionFn_eq_of_coord_eq
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ)
    {x x' : OneSidedMarkovSpace P.val.supportRel} (hxx' : x.1 (n + 1) = x'.1 (n + 1)) :
    gibbsPartitionFn P p π hπ y n x = gibbsPartitionFn P p π hπ y n x' := by
  classical
  rw [gibbsPartitionFn_def, gibbsPartitionFn_def]
  have hfilt : Finset.univ.filter (fun a : Fin (n + 1) → A ↦
      (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧ IsMarkovWord P.val.supportRel a ∧
        P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))) =
      Finset.univ.filter (fun a : Fin (n + 1) → A ↦
        (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧ IsMarkovWord P.val.supportRel a ∧
          P.val.supportRel (a (Fin.last n)) (x'.1 (n + 1))) := by ext a; simp [hxx']
  rw [hfilt]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hm := (Finset.mem_filter.mp ha).2
  rw [gibbsHamiltonian_fiberSplice_eq_of_coord_eq P p n hm.2.1 hm.2.2 hxx'.symm]

/-- Gibbs specification kernel $\gamma_{[0,n]}(a_0^n \mid x_{n+1}^\infty)$ (`main.tex`,
`\eqref{specgamma}`, line 808). -/
@[expose] noncomputable def gibbsSpecKernel (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (a : Fin (n + 1) → A)
    (x : OneSidedMarkovSpace P.val.supportRel) : ℝ := by
  classical
  exact if (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧ IsMarkovWord P.val.supportRel a ∧
      P.val.supportRel (a (Fin.last n)) (x.1 (n + 1)) then
    Real.exp (-gibbsHamiltonian P p n (fiberSplice n a x)) /
      gibbsPartitionFn P p π hπ y n x
  else 0

lemma gibbsSpecKernel_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (a : Fin (n + 1) → A)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsSpecKernel P p π hπ y n a x = (by
      classical
      exact if (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧
          IsMarkovWord P.val.supportRel a ∧
          P.val.supportRel (a (Fin.last n)) (x.1 (n + 1)) then
        Real.exp (-gibbsHamiltonian P p n (fiberSplice n a x)) /
          gibbsPartitionFn P p π hπ y n x
      else 0) := rfl

lemma gibbsSpecKernel_nonneg (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (a : Fin (n + 1) → A)
    (x : OneSidedMarkovSpace P.val.supportRel) : 0 ≤ gibbsSpecKernel P p π hπ y n a x := by
  classical
  rw [gibbsSpecKernel_def]
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (gibbsPartitionFn_nonneg P p π hπ y n x)
  · exact le_rfl

private lemma gibbsSpecKernel_eq_of_coord_eq
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (a : Fin (n + 1) → A)
    {x x' : OneSidedMarkovSpace P.val.supportRel} (hxx' : x.1 (n + 1) = x'.1 (n + 1)) :
    gibbsSpecKernel P p π hπ y n a x = gibbsSpecKernel P p π hπ y n a x' := by
  classical
  rw [gibbsSpecKernel_def, gibbsSpecKernel_def]
  by_cases ha : (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧
      IsMarkovWord P.val.supportRel a ∧ P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))
  · have ha' : (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧
        IsMarkovWord P.val.supportRel a ∧
        P.val.supportRel (a (Fin.last n)) (x'.1 (n + 1)) := by simpa [hxx'] using ha
    rw [ite_eq_left ha, ite_eq_left ha',
      gibbsHamiltonian_fiberSplice_eq_of_coord_eq P p n ha.2.1 ha.2.2 hxx',
      gibbsPartitionFn_eq_of_coord_eq P p π hπ y n hxx']
  · have ha' : ¬ ((∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧
        IsMarkovWord P.val.supportRel a ∧
        P.val.supportRel (a (Fin.last n)) (x'.1 (n + 1))) := by simpa [hxx'] using ha
    rw [ite_eq_right ha, ite_eq_right ha']

lemma continuous_gibbsSpecKernel [TopologicalSpace A] [DiscreteTopology A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (a : Fin (n + 1) → A) :
    Continuous (gibbsSpecKernel P p π hπ y n a) := by
  classical
  let g : A → ℝ := fun b ↦
    if h : ∃ x : OneSidedMarkovSpace P.val.supportRel, x.1 (n + 1) = b then
      gibbsSpecKernel P p π hπ y n a h.choose
    else 0
  have hfun : gibbsSpecKernel P p π hπ y n a =
      g ∘ fun x : OneSidedMarkovSpace P.val.supportRel ↦ x.1 (n + 1) := by
    ext x
    have hx : ∃ z : OneSidedMarkovSpace P.val.supportRel, z.1 (n + 1) = x.1 (n + 1) := ⟨x, rfl⟩
    dsimp only [Function.comp_apply, g]; rw [dite_eq_left hx]
    exact gibbsSpecKernel_eq_of_coord_eq P p π hπ y n a hx.choose_spec.symm
  rw [hfun]
  exact continuous_of_discreteTopology.comp
    ((continuous_apply (n + 1)).comp continuous_subtype_val)

lemma sum_gibbsSpecKernel_eq_one (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (n : ℕ)
    {x : OneSidedMarkovSpace P.val.supportRel} (hx : x ∈ oneSidedFactorFiber π hπ y) :
    ∑ a : Fin (n + 1) → A, gibbsSpecKernel P p π hπ y n a x = 1 := by
  classical
  simp_rw [gibbsSpecKernel_def]
  rw [← Finset.sum_filter, ← Finset.sum_div, ← gibbsPartitionFn_def]
  exact div_self (gibbsPartitionFn_pos_of_mem P p π hπ n hx).ne'

/-- Gibbs specification averaging operator $(\gamma_{[0,n]} f)(x) =
\sum_{a_0^n : a_0^n x_{n+1}^\infty \in \Omega_y} f(a_0^n x_{n+1}^\infty)
\gamma_{[0,n]}(a_0^n \mid x_{n+1}^\infty)$ (`main.tex`, lines 816–820). -/
@[expose] noncomputable def gibbsSpecOp (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ)
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) : ℝ :=
  ∑ a : Fin (n + 1) → A, gibbsSpecKernel P p π hπ y n a x * f (fiberSplice n a x)

lemma gibbsSpecOp_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ)
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsSpecOp P p π hπ y n f x =
      ∑ a : Fin (n + 1) → A, gibbsSpecKernel P p π hπ y n a x * f (fiberSplice n a x) := rfl

@[simp, grind =] lemma gibbsSpecOp_apply (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ)
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsSpecOp P p π hπ y n f x =
      ∑ a : Fin (n + 1) → A, gibbsSpecKernel P p π hπ y n a x * f (fiberSplice n a x) := rfl

private lemma continuous_sum_finset' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hg i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

lemma continuous_gibbsSpecOp [TopologicalSpace A] [DiscreteTopology A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ)
    {f : OneSidedMarkovSpace P.val.supportRel → ℝ} (hf : Continuous f) :
    Continuous (gibbsSpecOp P p π hπ y n f) := by
  rw [show gibbsSpecOp P p π hπ y n f = fun x ↦
      ∑ a : Fin (n + 1) → A, gibbsSpecKernel P p π hπ y n a x * f (fiberSplice n a x) from
    funext (gibbsSpecOp_def P p π hπ y n f)]
  exact continuous_sum_finset' Finset.univ fun a _ ↦
    (continuous_gibbsSpecKernel P p π hπ y n a).mul (hf.comp (continuous_fiberSplice n a))

lemma gibbsSpecOp_eq_fiberAveragingOp
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ)
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    gibbsSpecOp P p π hπ y n f x = fiberAveragingOp P p π hπ y n f x := by
  classical
  rw [gibbsSpecOp_def, fiberAveragingOp_def]
  simp_rw [gibbsSpecKernel_def, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hm := (Finset.mem_filter.mp ha).2
  rw [exp_neg_gibbsHamiltonian_fiberSplice hp_pos n hm.2.1 hm.2.2,
    gibbsPartitionFn_eq_fiberPartitionFn P hp_pos π hπ y n x,
    fiberPotentialWeight_apply, fiberSplice_val_gt hm.2.1 hm.2.2 (Nat.lt_succ_self n),
    show (fun i : Fin (n + 1) ↦ (fiberSplice n a x).1 i.1) = a from
      funext (fiberSplice_val_fin hm.2.1 hm.2.2)]

end SpecificationKernel
end InteractionAndKernel

/-! ### 2. Gibbs Markov Measures on Fibres and DLR Characterization -/

section GibbsMeasures
variable {A B : Type*} [Fintype A] [DecidableEq A] {T' : B → B → Prop}

/-- A Borel probability measure `ρ` supported on `oneSidedFactorFiber π hπ y` is a **Gibbs Markov
measure** (`\gibbs_{\Oo_y}(\Phi)`, `main.tex`, lines 791–826) if it satisfies the
Dobrushin–Lanford–Ruelle (DLR) equations `∫ γ_{[0,n]} f dρ = ∫ f dρ` for all `n` and continuous
`f : C(Ω, ℝ)`. -/
@[expose] def IsGibbsMarkovMeasure [TopologicalSpace A] [MeasurableSpace A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (ρ : Measure (OneSidedMarkovSpace P.val.supportRel)) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ (oneSidedFactorFiber π hπ y)ᶜ = 0 ∧
    ∀ (n : ℕ) (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)),
      ∫ x, gibbsSpecOp P p π hπ y n f x ∂ρ = ∫ x, f x ∂ρ

lemma isGibbsMarkovMeasure_def [TopologicalSpace A] [MeasurableSpace A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (ρ : Measure (OneSidedMarkovSpace P.val.supportRel)) :
    IsGibbsMarkovMeasure P p π hπ y ρ =
      (IsProbabilityMeasure ρ ∧ ρ (oneSidedFactorFiber π hπ y)ᶜ = 0 ∧
        ∀ (n : ℕ) (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)),
          ∫ x, gibbsSpecOp P p π hπ y n f x ∂ρ = ∫ x, f x ∂ρ) := rfl

@[simp, grind =] lemma isGibbsMarkovMeasure_iff [TopologicalSpace A] [MeasurableSpace A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {ρ : Measure (OneSidedMarkovSpace P.val.supportRel)} :
    IsGibbsMarkovMeasure P p π hπ y ρ ↔
      IsProbabilityMeasure ρ ∧ ρ (oneSidedFactorFiber π hπ y)ᶜ = 0 ∧
        ∀ (n : ℕ) (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)),
          ∫ x, gibbsSpecOp P p π hπ y n f x ∂ρ = ∫ x, f x ∂ρ := Iff.rfl

lemma IsGibbsMarkovMeasure.isProbabilityMeasure [TopologicalSpace A] [MeasurableSpace A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {ρ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (h : IsGibbsMarkovMeasure P p π hπ y ρ) : IsProbabilityMeasure ρ := h.1

lemma IsGibbsMarkovMeasure.fiber_compl_eq_zero [TopologicalSpace A] [MeasurableSpace A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {ρ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (h : IsGibbsMarkovMeasure P p π hπ y ρ) : ρ (oneSidedFactorFiber π hπ y)ᶜ = 0 := h.2.1

lemma IsGibbsMarkovMeasure.integral_gibbsSpecOp [TopologicalSpace A] [MeasurableSpace A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {ρ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (h : IsGibbsMarkovMeasure P p π hπ y ρ) (n : ℕ)
    (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    ∫ x, gibbsSpecOp P p π hπ y n f x ∂ρ = ∫ x, f x ∂ρ := h.2.2 n f

/-- Set of Gibbs Markov probability measures `\gibbs_{\Oo_y}(\Phi)` on `OneSidedMarkovSpace`
(`main.tex`, line 811). -/
@[expose] def gibbsMarkovMeasures [TopologicalSpace A] [MeasurableSpace A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') :
    Set (ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)) :=
  {ρ : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel) |
    IsGibbsMarkovMeasure P p π hπ y (ρ : Measure _)}

lemma gibbsMarkovMeasures_def [TopologicalSpace A] [MeasurableSpace A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') :
    gibbsMarkovMeasures P p π hπ y =
      {ρ : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel) |
        IsGibbsMarkovMeasure P p π hπ y (ρ : Measure _)} := rfl

@[simp, grind =] lemma mem_gibbsMarkovMeasures_iff [TopologicalSpace A] [MeasurableSpace A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {ρ : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)} :
    ρ ∈ gibbsMarkovMeasures P p π hπ y ↔ IsGibbsMarkovMeasure P p π hπ y (ρ : Measure _) :=
  Iff.rfl

/-- Equivalence between Gibbs Markov measures for `\Phi` on `\Omega_y` and non-homogeneous
fibre equilibrium states for `G^y` (`main.tex`, lines 821–826). -/
theorem isGibbsMarkovMeasure_iff_isFibreEquilibriumState
    [TopologicalSpace A] [MeasurableSpace A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (ρ : Measure (OneSidedMarkovSpace P.val.supportRel)) :
    IsGibbsMarkovMeasure P p π hπ y ρ ↔ IsFibreEquilibriumState P p π hπ y ρ := by
  simp_rw [isGibbsMarkovMeasure_def, isFibreEquilibriumState_def,
    gibbsSpecOp_eq_fiberAveragingOp P hp_pos π hπ y]

section PolishGibbsMeasures
variable [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

private noncomputable def gibbsKernelMeasure
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') (n : ℕ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    Measure (OneSidedMarkovSpace P.val.supportRel) :=
  Measure.sum fun a : Fin (n + 1) → A ↦
    ENNReal.ofReal (gibbsSpecKernel P p π hπ y n a x) • Measure.dirac (fiberSplice n a x)

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
private lemma isProbabilityMeasure_gibbsKernelMeasure
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) {y : OneSidedMarkovSpace T'} (n : ℕ)
    {x : OneSidedMarkovSpace P.val.supportRel} (hx : x ∈ oneSidedFactorFiber π hπ y) :
    IsProbabilityMeasure (gibbsKernelMeasure P p π hπ y n x) := ⟨by
  rw [gibbsKernelMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ gibbsSpecKernel_nonneg P p π hπ y n a x),
    sum_gibbsSpecKernel_eq_one P p π hπ n hx, ENNReal.ofReal_one]⟩

private lemma integral_gibbsKernelMeasure
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) {y : OneSidedMarkovSpace T'} (n : ℕ)
    {x : OneSidedMarkovSpace P.val.supportRel} (hx : x ∈ oneSidedFactorFiber π hπ y)
    {g : OneSidedMarkovSpace P.val.supportRel → ℝ} {M : ℝ}
    (hg_bdd : ∀ z, |g z| ≤ M) (hg_meas : Measurable g) :
    ∫ z, g z ∂(gibbsKernelMeasure P p π hπ y n x) = gibbsSpecOp P p π hπ y n g x := by
  have : IsProbabilityMeasure (gibbsKernelMeasure P p π hπ y n x) :=
    isProbabilityMeasure_gibbsKernelMeasure P p π hπ n hx
  have hg_sum : Integrable g (gibbsKernelMeasure P p π hπ y n x) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M
      (Eventually.of_forall fun z ↦ Real.norm_eq_abs (g z) ▸ hg_bdd z)
  rw [gibbsKernelMeasure] at hg_sum ⊢
  rw [integral_sum_measure hg_sum, tsum_fintype, gibbsSpecOp_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (gibbsSpecKernel_nonneg P p π hπ y n a x)]

/-- Specification disintegration identity (`main.tex`, `\eqref{defspec}`, lines 792–796): for any
`n`, prefix word `a : Fin (n + 1) → A`, and measurable tail event `E` depending only on coordinates
`k > n`, `ρ.real ([a] ∩ E) = ∫ x in E, gibbsSpecKernel P p π hπ y n a x ∂ρ`. -/
theorem IsGibbsMarkovMeasure.measureReal_cylinder_inter_tail
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {ρ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hρ : IsGibbsMarkovMeasure P p π hπ y ρ) (n : ℕ) (a : Fin (n + 1) → A)
    {E : Set (OneSidedMarkovSpace P.val.supportRel)} (hE_meas : MeasurableSet E)
    (hE_tail : ∀ x x' : OneSidedMarkovSpace P.val.supportRel,
      (∀ k : ℕ, n < k → x.1 k = x'.1 k) → (x ∈ E ↔ x' ∈ E)) :
    ρ.real (oneSidedCylinder P.val.supportRel a ∩ E) =
      ∫ x in E, gibbsSpecKernel P p π hπ y n a x ∂ρ := by
  classical
  have : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  let κ : OneSidedMarkovSpace P.val.supportRel →
      Measure (OneSidedMarkovSpace P.val.supportRel) := fun x ↦
    if x ∈ oneSidedFactorFiber π hπ y then gibbsKernelMeasure P p π hπ y n x else Measure.dirac x
  have hκ_meas : Measurable κ := by
    refine Measure.measurable_of_measurable_coe κ fun s hs ↦ ?_
    have hκ₀_s : Measurable fun x ↦ gibbsKernelMeasure P p π hπ y n x s := by
      rw [show (fun x ↦ gibbsKernelMeasure P p π hπ y n x s) = fun x ↦
          ∑ a' : Fin (n + 1) → A, ENNReal.ofReal (gibbsSpecKernel P p π hπ y n a' x) *
            s.indicator 1 (fiberSplice n a' x) from funext fun x ↦ by
        rw [gibbsKernelMeasure, Measure.sum_apply _ hs, tsum_fintype]
        exact Finset.sum_congr rfl fun a' _ ↦ by
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]]
      exact Finset.measurable_sum Finset.univ fun a' _ ↦
        (ENNReal.continuous_ofReal.measurable.comp
          (continuous_gibbsSpecKernel P p π hπ y n a').measurable).mul
          ((measurable_one.indicator hs).comp (continuous_fiberSplice n a').measurable)
    have hdir_s : Measurable fun x : OneSidedMarkovSpace P.val.supportRel ↦ Measure.dirac x s := by
      simp_rw [Measure.dirac_apply' _ hs]; exact measurable_one.indicator hs
    rw [show (fun x ↦ κ x s) = fun x ↦ if x ∈ oneSidedFactorFiber π hπ y then
        gibbsKernelMeasure P p π hπ y n x s else Measure.dirac x s from
      funext fun x ↦ by dsimp only [κ]; split_ifs <;> rfl]
    exact Measurable.ite (measurableSet_oneSidedFactorFiber π hπ y) hκ₀_s hdir_s
  have hκ_prob : ∀ x, IsProbabilityMeasure (κ x) := fun x ↦ by
    dsimp only [κ]; split_ifs with hx
    · exact isProbabilityMeasure_gibbsKernelMeasure P p π hπ n hx
    · exact inferInstance
  have hbind_prob : IsProbabilityMeasure (ρ.bind κ) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]
    simp [(hκ_prob _).measure_univ]⟩
  have hbind_eq_op : ∀ (g : OneSidedMarkovSpace P.val.supportRel → ℝ) (M : ℝ),
      (∀ z, |g z| ≤ M) → Measurable g →
        ∫ z, g z ∂(ρ.bind κ) = ∫ x, gibbsSpecOp P p π hπ y n g x ∂ρ :=
    fun g M hg_bdd hg_meas ↦ by
      rw [Measure.integral_bind hκ_meas.aemeasurable
        (Integrable.of_bound hg_meas.aestronglyMeasurable M
          (Eventually.of_forall fun z ↦ Real.norm_eq_abs (g z) ▸ hg_bdd z))]
      refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hρ.fiber_compl_eq_zero] with x hx
      dsimp only [κ]; rw [ite_eq_left (not_not.mp hx)]
      exact integral_gibbsKernelMeasure P p π hπ n (not_not.mp hx) hg_bdd hg_meas
  have hbind_eq : ρ.bind κ = ρ := by
    refine ext_of_generate_finite (oneSidedCylinders P.val.supportRel)
      generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders P.val.supportRel)
      (fun s hs ↦ ?_) (by simp)
    obtain ⟨m, w, rfl⟩ := mem_oneSidedCylinders_iff.mp hs
    let f : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
      ⟨(oneSidedCylinder P.val.supportRel w).indicator 1,
        continuous_indicator_of_isClopen (isClopen_oneSidedCylinder P.val.supportRel w)⟩
    have heq := hbind_eq_op f 1 (fun z ↦ by
      dsimp only [f]; by_cases hz : z ∈ oneSidedCylinder P.val.supportRel w <;> simp [hz])
      f.continuous.measurable
    rw [hρ.integral_gibbsSpecOp n f] at heq
    change ∫ z, (oneSidedCylinder P.val.supportRel w).indicator
        (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) z ∂(ρ.bind κ) =
      ∫ z, (oneSidedCylinder P.val.supportRel w).indicator
        (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) z ∂ρ at heq
    rw [integral_indicator_one (measurableSet_oneSidedCylinder P.val.supportRel w),
      integral_indicator_one (measurableSet_oneSidedCylinder P.val.supportRel w)] at heq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (ρ.bind κ) _)
      (measure_ne_top ρ _)).mp heq
  let g : OneSidedMarkovSpace P.val.supportRel → ℝ :=
    (oneSidedCylinder P.val.supportRel a ∩ E).indicator 1
  have hg_bdd : ∀ z : OneSidedMarkovSpace P.val.supportRel, |g z| ≤ 1 := fun z ↦ by
    dsimp only [g]; by_cases hz : z ∈ oneSidedCylinder P.val.supportRel a ∩ E <;> simp [hz]
  have hop_g : ∀ x, gibbsSpecOp P p π hπ y n g x =
      E.indicator (gibbsSpecKernel P p π hπ y n a) x := fun x ↦ by
    rw [gibbsSpecOp_def, Finset.sum_eq_single a]
    · by_cases hker : gibbsSpecKernel P p π hπ y n a x = 0
      · rw [hker, zero_mul]; by_cases hxE : x ∈ E <;> simp [Set.indicator, hxE, hker]
      · have hk : (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧
            IsMarkovWord P.val.supportRel a ∧
            P.val.supportRel (a (Fin.last n)) (x.1 (n + 1)) := by
          by_contra hnot; exact hker (by rw [gibbsSpecKernel_def, ite_eq_right hnot])
        have hcyl : fiberSplice n a x ∈ oneSidedCylinder P.val.supportRel a :=
          mem_oneSidedCylinder_iff.mpr fun i ↦ fiberSplice_val_fin hk.2.1 hk.2.2 i
        have htail : fiberSplice n a x ∈ E ↔ x ∈ E :=
          hE_tail (fiberSplice n a x) x (fun k hkn ↦ fiberSplice_val_gt hk.2.1 hk.2.2 hkn)
        dsimp only [g]
        by_cases hxE : x ∈ E
        · have hmem : fiberSplice n a x ∈ oneSidedCylinder P.val.supportRel a ∩ E :=
            ⟨hcyl, htail.mpr hxE⟩
          rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, Set.indicator_of_mem hxE]
        · have hnmem : fiberSplice n a x ∉ oneSidedCylinder P.val.supportRel a ∩ E :=
            fun h ↦ hxE (htail.mp h.2)
          rw [Set.indicator_of_notMem hnmem, mul_zero, Set.indicator_of_notMem hxE]
    · intro a' _ ha'
      by_cases hker : gibbsSpecKernel P p π hπ y n a' x = 0
      · rw [hker, zero_mul]
      · have hk : (∀ i, a' i ∈ activeFiberAlphabet π hπ y i.1) ∧
            IsMarkovWord P.val.supportRel a' ∧
            P.val.supportRel (a' (Fin.last n)) (x.1 (n + 1)) := by
          by_contra hnot; exact hker (by rw [gibbsSpecKernel_def, ite_eq_right hnot])
        have hnmem : fiberSplice n a' x ∉ oneSidedCylinder P.val.supportRel a ∩ E := by
          rintro ⟨hcyl, -⟩; apply ha'; ext i
          rw [← fiberSplice_val_fin hk.2.1 hk.2.2 i]
          exact mem_oneSidedCylinder_iff.mp hcyl i
        dsimp only [g]; rw [Set.indicator_of_notMem hnmem, mul_zero]
    · exact fun ha_univ ↦ absurd (Finset.mem_univ a) ha_univ
  have h1 := hbind_eq_op g 1 hg_bdd
    (measurable_one.indicator ((measurableSet_oneSidedCylinder P.val.supportRel a).inter hE_meas))
  rw [hbind_eq] at h1; simp_rw [hop_g] at h1; dsimp only [g] at h1
  rwa [← integral_indicator_one ((measurableSet_oneSidedCylinder P.val.supportRel a).inter hE_meas),
    ← integral_indicator hE_meas]

/-- The set `gibbsMarkovMeasures P p π hπ y` is closed in the weak-* topology on
`ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)` (`main.tex`, line 811). -/
theorem isClosed_gibbsMarkovMeasures
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') : IsClosed (gibbsMarkovMeasures P p π hπ y) := by
  have : PolishSpace (OneSidedMarkovSpace P.val.supportRel) := inferInstance
  have heq : gibbsMarkovMeasures P p π hπ y =
      ProbabilityMeasure.SupportedOn (oneSidedFactorFiber π hπ y) ∩
        ⋂ (n : ℕ) (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)),
          {ρ : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel) |
            ∫ x, gibbsSpecOp P p π hπ y n f x ∂(ρ : Measure _) =
              ∫ x, f x ∂(ρ : Measure _)} := by
    ext ρ
    simp only [mem_gibbsMarkovMeasures_iff, isGibbsMarkovMeasure_iff, Set.mem_inter_iff,
      ProbabilityMeasure.mem_supportedOn_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hs, hd⟩ ↦ ⟨hs, hd⟩, fun ⟨hs, hd⟩ ↦ ⟨inferInstance, hs, hd⟩⟩
  rw [heq]
  refine (ProbabilityMeasure.isClosed_supportedOn (isClosed_oneSidedFactorFiber π hπ y)).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun f ↦ ?_)
  let g : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
    ⟨gibbsSpecOp P p π hπ y n f, continuous_gibbsSpecOp P p π hπ y n f.continuous⟩
  exact isClosed_eq g.continuous.continuous_integral_probabilityMeasure
    f.continuous.continuous_integral_probabilityMeasure

/-- Convexity of `IsGibbsMarkovMeasure` (`main.tex`, line 811): convex combinations of Gibbs
Markov measures on `\Omega_y` are again Gibbs Markov measures. -/
theorem IsGibbsMarkovMeasure.convex_comb
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {ρ₁ ρ₂ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hρ₁ : IsGibbsMarkovMeasure P p π hπ y ρ₁) (hρ₂ : IsGibbsMarkovMeasure P p π hπ y ρ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsGibbsMarkovMeasure P p π hπ y (ENNReal.ofReal t • ρ₁ + ENNReal.ofReal (1 - t) • ρ₂) := by
  have : IsProbabilityMeasure ρ₁ := hρ₁.isProbabilityMeasure
  have : IsProbabilityMeasure ρ₂ := hρ₂.isProbabilityMeasure
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have : IsFiniteMeasure (ENNReal.ofReal t • ρ₁) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - t) • ρ₂) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  refine ⟨⟨?_⟩, ?_, fun n f ↦ ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ht0 ht1, add_sub_cancel, ENNReal.ofReal_one]
  · simp only [add_apply, smul_apply, smul_eq_mul,
      hρ₁.fiber_compl_eq_zero, hρ₂.fiber_compl_eq_zero, mul_zero, add_zero]
  · have hc : Continuous (gibbsSpecOp P p π hπ y n f) :=
      continuous_gibbsSpecOp P p π hπ y n f.continuous
    rw [integral_add_measure
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_add_measure
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal ht1, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hρ₁.integral_gibbsSpecOp n f, hρ₂.integral_gibbsSpecOp n f]

/-- Convexity of `gibbsMarkovMeasures P p π hπ y` as a subset of `ProbabilityMeasure`
(`main.tex`, line 811). -/
theorem convex_gibbsMarkovMeasures
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') :
    ∀ ⦃ρ₁ ρ₂ : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)⦄,
      ρ₁ ∈ gibbsMarkovMeasures P p π hπ y → ρ₂ ∈ gibbsMarkovMeasures P p π hπ y →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ∀ ρ : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel),
          (ρ : Measure _) =
              ENNReal.ofReal a • (ρ₁ : Measure (OneSidedMarkovSpace P.val.supportRel)) +
              ENNReal.ofReal b • (ρ₂ : Measure (OneSidedMarkovSpace P.val.supportRel)) →
          ρ ∈ gibbsMarkovMeasures P p π hπ y := by
  intro ρ₁ ρ₂ h₁ h₂ a b ha _ hab ρ hρ
  rw [mem_gibbsMarkovMeasures_iff, hρ, show b = 1 - a by linarith]
  exact (mem_gibbsMarkovMeasures_iff.mp h₁).convex_comb
    (mem_gibbsMarkovMeasures_iff.mp h₂) ⟨ha, by linarith⟩

/-- Existence of a Gibbs Markov measure on every nonempty fibre `oneSidedFactorFiber π hπ y`
(`main.tex`, lines 810–811). -/
theorem nonempty_gibbsMarkovMeasures_of_nonempty_fiber
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (hy : (oneSidedFactorFiber π hπ y).Nonempty) :
    (gibbsMarkovMeasures P p π hπ y).Nonempty := by
  classical
  have : Countable A := Finite.to_countable
  have : SecondCountableTopology A := DiscreteTopology.secondCountableTopology_of_countable
  have : PolishSpace (OneSidedMarkovSpace P.val.supportRel) := inferInstance
  have : CompactSpace (ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)) := inferInstance
  have : FirstCountableTopology (ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)) :=
    inferInstance
  obtain ⟨x₀, hx₀⟩ := hy
  let ρN : ℕ → ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel) := fun N ↦
    ⟨gibbsKernelMeasure P p π hπ y N x₀, isProbabilityMeasure_gibbsKernelMeasure P p π hπ N hx₀⟩
  have hρN_supp : ∀ N, ρN N ∈ ProbabilityMeasure.SupportedOn (oneSidedFactorFiber π hπ y) :=
    fun N ↦ by
      rw [ProbabilityMeasure.mem_supportedOn_iff]
      change gibbsKernelMeasure P p π hπ y N x₀ (oneSidedFactorFiber π hπ y)ᶜ = 0
      rw [gibbsKernelMeasure,
        Measure.sum_apply _ (measurableSet_oneSidedFactorFiber π hπ y).compl, tsum_fintype]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_oneSidedFactorFiber π hπ y).compl]
      by_cases ha : (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧
          IsMarkovWord P.val.supportRel a ∧
          P.val.supportRel (a (Fin.last N)) (x₀.1 (N + 1))
      · have hmem : fiberSplice N a x₀ ∈ oneSidedFactorFiber π hπ y :=
          fiberSplice_mem_oneSidedFactorFiber hx₀ ha.2.1 ha.2.2 fun i ↦
            activeFiberAlphabet_subset_naiveFiberAlphabet π hπ y i.1 (ha.1 i)
        rw [Set.indicator_of_notMem (not_not.mpr hmem), mul_zero]
      · rw [gibbsSpecKernel_def, ite_eq_right ha, ENNReal.ofReal_zero, zero_mul]
  have hρN_int : ∀ (N : ℕ) (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)),
      ∫ z, f z ∂(ρN N : Measure _) = gibbsSpecOp P p π hπ y N f x₀ := fun N f ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    exact integral_gibbsKernelMeasure P p π hπ N hx₀ (fun z ↦ hM z (mem_univ z))
      f.continuous.measurable
  have hρN_dlr : ∀ (n N : ℕ), n ≤ N →
      ∀ (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)),
        ∫ z, gibbsSpecOp P p π hπ y n f z ∂(ρN N : Measure _) =
          ∫ z, f z ∂(ρN N : Measure _) := fun n N hnN f ↦ by
    let g : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
      ⟨gibbsSpecOp P p π hπ y n f, continuous_gibbsSpecOp P p π hπ y n f.continuous⟩
    change ∫ z, g z ∂(ρN N : Measure _) = ∫ z, f z ∂(ρN N : Measure _)
    rw [hρN_int N g, hρN_int N f]
    change gibbsSpecOp P p π hπ y N (gibbsSpecOp P p π hπ y n f) x₀ =
      gibbsSpecOp P p π hπ y N f x₀
    rw [gibbsSpecOp_eq_fiberAveragingOp P hp_pos π hπ y N,
      gibbsSpecOp_eq_fiberAveragingOp P hp_pos π hπ y N,
      show gibbsSpecOp P p π hπ y n f = fiberAveragingOp P p π hπ y n f from
        funext (gibbsSpecOp_eq_fiberAveragingOp P hp_pos π hπ y n f),
      fiberAveragingOp_comp_of_le hp_pos π hπ hnN f hx₀]
  obtain ⟨ρ, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq ρN
  refine ⟨ρ, mem_gibbsMarkovMeasures_iff.mpr ⟨inferInstance, ?_, fun n f ↦ ?_⟩⟩
  · have hcl := ProbabilityMeasure.isClosed_supportedOn (isClosed_oneSidedFactorFiber π hπ y)
    exact (ProbabilityMeasure.mem_supportedOn_iff).mp
      (hcl.mem_of_tendsto hφ_lim (Eventually.of_forall fun r ↦ hρN_supp (φ r)))
  · let g : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
      ⟨gibbsSpecOp P p π hπ y n f, continuous_gibbsSpecOp P p π hπ y n f.continuous⟩
    have hg_lim :=
      (g.continuous.continuous_integral_probabilityMeasure.continuousAt.tendsto).comp hφ_lim
    have hf_lim :=
      (f.continuous.continuous_integral_probabilityMeasure.continuousAt.tendsto).comp hφ_lim
    have hev : ∀ᶠ r in atTop,
        ∫ z, g z ∂(ρN (φ r) : Measure _) = ∫ z, f z ∂(ρN (φ r) : Measure _) :=
      eventually_atTop.mpr ⟨n, fun r hr ↦ hρN_dlr n (φ r) (hr.trans (hφ_mono.id_le r)) f⟩
    exact tendsto_nhds_unique (hg_lim.congr' hev) hf_lim

/-- Existence of a Gibbs Markov measure on a transitive fibre (`main.tex`, lines 810–811,
835–836). -/
theorem nonempty_gibbsMarkovMeasures_of_isTransitiveNonhomogSFT
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (hy : (oneSidedFactorFiber π hπ y).Nonempty)
    (_htrans : IsTransitiveNonhomogSFT (activeFiberMatrixSeq π hπ y)) :
    (gibbsMarkovMeasures P p π hπ y).Nonempty :=
  nonempty_gibbsMarkovMeasures_of_nonempty_fiber P hp_pos π hπ hy

/-- Under global surjectivity and fibre transitivity, the Fan–Pollicott equilibrium state
`fiberEquilibriumMeasure` belongs to `gibbsMarkovMeasures`. -/
theorem fiberEquilibriumMeasure_mem_gibbsMarkovMeasures
    [Nonempty A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') :
    (⟨fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y,
        isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y⟩ :
      ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)) ∈
      gibbsMarkovMeasures P p π hπ y :=
  (isGibbsMarkovMeasure_iff_isFibreEquilibriumState P hp_pos π hπ y _).mpr
    (isFibreEquilibriumState_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y)

end PolishGibbsMeasures
end GibbsMeasures

/-! ### 3. Boundary Uniformity Condition (`\eqref{BBC}`) and Uniqueness Lemma 4.12 -/

section BoundaryUniformityAndUniqueness
variable {A B : Type*} [Fintype A] [DecidableEq A] {T' : B → B → Prop}

/-- **Boundary Uniformity Condition (`main.tex`, `\eqref{BBC}`, lines 829–833)**: there exists
`c > 0` such that for every cylinder `[a_0^m]` projecting to `y_0^m` and every `x, x' ∈ Ω_y`,
`(P_n^y 1_{[a_0^m]})(x) ≥ c (P_n^y 1_{[a_0^m]})(x')` for all sufficiently large `n`. -/
@[expose] def SatisfiesBoundaryUniformity (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (a : Fin (m + 1) → A), (∀ i, π (a i) = y.1 i.1) →
    ∀ x ∈ oneSidedFactorFiber π hπ y, ∀ x' ∈ oneSidedFactorFiber π hπ y,
    ∀ᶠ n in atTop,
      c * fiberAveragingOp P p π hπ y n
        ((oneSidedCylinder P.val.supportRel a).indicator 1) x' ≤
      fiberAveragingOp P p π hπ y n
        ((oneSidedCylinder P.val.supportRel a).indicator 1) x

lemma satisfiesBoundaryUniformity_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') :
    SatisfiesBoundaryUniformity P p π hπ y =
      (∃ c : ℝ, 0 < c ∧
        ∀ (m : ℕ) (a : Fin (m + 1) → A), (∀ i, π (a i) = y.1 i.1) →
        ∀ x ∈ oneSidedFactorFiber π hπ y, ∀ x' ∈ oneSidedFactorFiber π hπ y,
        ∀ᶠ n in atTop,
          c * fiberAveragingOp P p π hπ y n
            ((oneSidedCylinder P.val.supportRel a).indicator 1) x' ≤
          fiberAveragingOp P p π hπ y n
            ((oneSidedCylinder P.val.supportRel a).indicator 1) x) := rfl

@[simp, grind =] lemma satisfiesBoundaryUniformity_iff
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'} :
    SatisfiesBoundaryUniformity P p π hπ y ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (m : ℕ) (a : Fin (m + 1) → A), (∀ i, π (a i) = y.1 i.1) →
        ∀ x ∈ oneSidedFactorFiber π hπ y, ∀ x' ∈ oneSidedFactorFiber π hπ y,
        ∀ᶠ n in atTop,
          c * fiberAveragingOp P p π hπ y n
            ((oneSidedCylinder P.val.supportRel a).indicator 1) x' ≤
          fiberAveragingOp P p π hπ y n
            ((oneSidedCylinder P.val.supportRel a).indicator 1) x := Iff.rfl

/-- Equivalence between `SatisfiesBoundaryUniformity` for `fiberAveragingOp` and for
`gibbsSpecOp` (`main.tex`, `\eqref{BBC}`, line 832). -/
theorem satisfiesBoundaryUniformity_iff_gibbsSpecOp
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') :
    SatisfiesBoundaryUniformity P p π hπ y ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (m : ℕ) (a : Fin (m + 1) → A), (∀ i, π (a i) = y.1 i.1) →
        ∀ x ∈ oneSidedFactorFiber π hπ y, ∀ x' ∈ oneSidedFactorFiber π hπ y,
        ∀ᶠ n in atTop,
          c * gibbsSpecOp P p π hπ y n
            ((oneSidedCylinder P.val.supportRel a).indicator 1) x' ≤
          gibbsSpecOp P p π hπ y n
            ((oneSidedCylinder P.val.supportRel a).indicator 1) x := by
  simp_rw [satisfiesBoundaryUniformity_iff, gibbsSpecOp_eq_fiberAveragingOp P hp_pos π hπ y]

end BoundaryUniformityAndUniqueness

end Dynamics

end Papers.arxiv_2101_00608

