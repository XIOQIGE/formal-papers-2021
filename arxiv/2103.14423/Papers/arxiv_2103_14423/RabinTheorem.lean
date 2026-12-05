module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Nur Cakir, Mehwish Saleemi,
   Karl-Heinz Zimmermann, "On the Theory of Stochastic Automata", arXiv:2103.14423 (v1),
   https://arxiv.org/abs/2103.14423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2103_14423.PadicAcceptors

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Normalization of Stochastic Acceptors, Rabin's Theorem, and Cantor's Discontinuum

This module formalizes the third part of Chapter 9 ("Stochastic Acceptors") of Cakir, Saleemi,
and Zimmermann, *On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 4880–5060):
cut-point normalization to any target `\mu \in (0, 1)`, single-initial-state normalization
(``), Rabin's theorem that every stochastic acceptor with an isolated cut point
recognizes a regular language, and the sub-3-adic acceptor whose acceptance probabilities have
closure equal to Cantor's middle-thirds discontinuum (`cantorSet`, with dense isolated cut points
in `[0, 1]`).

## Main declarations

- `exists_acceptor_acceptedLanguage_eq`, `IsLambdaStochastic.of_cutPoint`.
- `StochasticAcceptor.singleInitAcceptor`, `StochasticAcceptor.singleInitAcceptor_wordMatrix_cons`,
  `StochasticAcceptor.singleInitAcceptor_acceptProb_cons`,
  `StochasticAcceptor.singleInitAcceptor_acceptedLanguage`, `exists_singleInit_acceptor`.
- `StochasticAcceptor.IsIsolatedCutPoint`, `isIsolatedCutPoint_iff`,
  `isRegular_of_isIsolatedCutPoint`.
- `cantorAcceptor`, `cantorAcceptor_acceptProb`, `cantorAcceptor_acceptProb_singleton_true`,
  `cantorAcceptor_isIsolatedCutPoint_half`, `cantorAcceptor_acceptedLanguage_half_isRegular`,
  `closure_range_cantorAcceptor_acceptProb`, `isIsolatedCutPoint_of_notMem_cantorSet`,
  `dense_isIsolatedCutPoint_cantorAcceptor`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 9, lines 4880–5060):
  - Cut-point normalization Proposition (line 4883): `exists_acceptor_acceptedLanguage_eq`,
    `IsLambdaStochastic.of_cutPoint`.
  - Initial-state normalization Proposition `` (line 4940):
    `StochasticAcceptor.singleInitAcceptor`,
    `StochasticAcceptor.singleInitAcceptor_acceptedLanguage`, `exists_singleInit_acceptor`.
  - Rabin's Theorem (line 4989): `StochasticAcceptor.IsIsolatedCutPoint`,
    `isIsolatedCutPoint_iff`, `isRegular_of_isIsolatedCutPoint`.
  - Cantor discontinuum example (line 5035): `cantorAcceptor`, `cantorAcceptor_acceptProb`,
    `cantorAcceptor_acceptProb_singleton_true`, `cantorAcceptor_isIsolatedCutPoint_half`,
    `cantorAcceptor_acceptedLanguage_half_isRegular`,
    `closure_range_cantorAcceptor_acceptProb` (on Mathlib's `cantorSet`),
    `isIsolatedCutPoint_of_notMem_cantorSet`, `dense_isIsolatedCutPoint_cantorAcceptor`.

## Formalization Notes

1. In the Cantor discontinuum example (lines 5050–5054 of `arXiv:2103.14423v1`), for
   `x = x_1 \dots x_n \in \{0, 2\}^*`, the final term of `\pi P(x) f` is written with denominator
   `3^{n-1}` rather than `3^n` (on `x = 2`, `\pi P(2) f = 2/3 \ne 2`, see
   `cantorAcceptor_acceptProb_singleton_true`). The exact formula
   `\sum_{k=0}^{n-1} x_{n-k} / 3^{k+1}` is proved in `cantorAcceptor_acceptProb`.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2103_14423

section Normalization

/-- Cut-point normalization: for every stochastic acceptor `A`, cut point `\lambda \in [0, 1]`,
and target cut point `\mu \in (0, 1)`, there exists a stochastic acceptor `B` with
`L_{A, \lambda} = L_{B, \mu}`. -/
theorem exists_acceptor_acceptedLanguage_eq {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) {lam mu : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 < mu) (hmu1 : mu < 1) :
    ∃ (S' : Type) (_ : Fintype S') (B : StochasticAcceptor S' α),
      A.acceptedLanguage lam = B.acceptedLanguage mu := by
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · obtain ⟨σ, hfin, M, hM⟩ := isRegular_acceptedLanguage_zero A
    refine ⟨σ, hfin, StochasticAcceptor.ofDFA M, ?_⟩
    rw [← hM, StochasticAcceptor.ofDFA_acceptedLanguage M hmu0.le hmu1]
  · rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt
    · let B : StochasticAcceptor Unit α :=
        { nonempty := ⟨()⟩, P _ := 1, stochastic _ := isStochasticMatrix_one,
          init := StateDistribution.single (), final _ := false }
      refine ⟨Unit, inferInstance, B, ?_⟩
      rw [StochasticAcceptor.acceptedLanguage_one_eq_zero]
      ext x; rw [Language.zero_def, StochasticAcceptor.mem_acceptedLanguage]
      have hprob0 : B.acceptProb x = 0 := by simp [B, StochasticAcceptor.acceptProb_def]
      rw [hprob0]; exact ⟨False.elim, fun hlt ↦ (not_lt.2 hmu0.le) hlt⟩
    · classical
      let ν : ℝ := if mu ≤ lam then 1 - mu / lam else (mu - lam) / (1 - lam)
      have hν0 : 0 ≤ ν := by
        dsimp [ν]; split_ifs with hle
        · exact sub_nonneg.2 ((div_le_one hlam_pos).2 hle)
        · exact div_nonneg (sub_nonneg.2 (not_le.1 hle).le) (sub_nonneg.2 hlam1)
      have hν1 : ν < 1 := by
        dsimp [ν]; split_ifs with hle
        · linarith [div_pos hmu0 hlam_pos]
        · rw [div_lt_one (sub_pos.2 hlam_lt)]; linarith
      let πB : StateDistribution (Option S) :=
        { toFun := fun u ↦ match u with | none => ν | some s => (1 - ν) * A.init s
          nonneg := fun u ↦ by
            cases u with
            | none => exact hν0
            | some s => exact mul_nonneg (sub_nonneg.2 hν1.le) (A.init.coe_nonneg s)
          sum_eq_one := by
            simp only [Fintype.sum_option, ← Finset.mul_sum, A.init.coe_sum_eq_one, mul_one]; ring }
      let B : StochasticAcceptor (Option S) α :=
        { nonempty := ⟨none⟩
          P a := Matrix.of fun u v ↦ match u, v with
            | none, none => 1 | none, some _ => 0 | some _, none => 0
            | some s, some s' => A.P a s s'
          stochastic a := ⟨fun u v ↦ by cases u <;> cases v <;> simp,
            fun u ↦ by cases u <;> simp [Fintype.sum_option]⟩
          init := πB
          final u := match u with | none => decide (lam < mu) | some s => A.final s }
      have hBmat : ∀ (x : List α) (u v : Option S),
          B.wordMatrix x u v = match u, v with
            | none, none => 1 | none, some _ => 0 | some _, none => 0
            | some s, some s' => A.wordMatrix x s s' := by
        intro x; induction x with
        | nil => intro u v; cases u <;> cases v <;> simp [StochasticAcceptor.wordMatrix_apply]
        | cons a x' ih =>
          intro u v; rw [StochasticAcceptor.wordMatrix_cons, Matrix.mul_apply, Fintype.sum_option]
          simp only [ih]; dsimp [B]; cases u <;> cases v <;> simp [Matrix.mul_apply]
      have hBprob : ∀ x : List α,
          B.acceptProb x = (if lam < mu then ν else 0) + (1 - ν) * A.acceptProb x := by
        intro x; rw [StochasticAcceptor.acceptProb_def, Fintype.sum_option]
        have hnone : B.init none = ν := rfl
        have hsome : ∀ s : S, B.init (some s) = (1 - ν) * A.init s := fun _ ↦ rfl
        have hfin_none : B.finalVec none = if lam < mu then 1 else 0 := by
          simp [B, StochasticAcceptor.finalVec_apply]
        have hfin_some : ∀ s : S, B.finalVec (some s) = A.finalVec s := fun _ ↦ rfl
        simp only [Fintype.sum_option, hnone, hsome, hBmat, hfin_none, hfin_some,
          zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        have hsumA : ∑ s : S, (1 - ν) * A.init s *
            ∑ s' : S, A.wordMatrix x s s' * A.finalVec s' = (1 - ν) * A.acceptProb x := by
          rw [A.acceptProb_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_; simp only [mul_assoc]
        rw [hsumA]; split_ifs <;> ring
      refine ⟨Fin (Fintype.card (Option S)), inferInstance,
        B.reindex (Fintype.equivFin (Option S)), ?_⟩
      ext x; rw [StochasticAcceptor.mem_acceptedLanguage, StochasticAcceptor.mem_acceptedLanguage,
        B.reindex_acceptProb (Fintype.equivFin (Option S)) x, hBprob x]
      by_cases hle : mu ≤ lam
      · have hnot : ¬ lam < mu := not_lt.2 hle
        have hν_eq : ν = 1 - mu / lam := ite_eq_left hle
        rw [ite_eq_right hnot, hν_eq, zero_add, show 1 - (1 - mu / lam) = mu / lam by ring]
        calc lam < A.acceptProb x
            ↔ (mu / lam) * lam < (mu / lam) * A.acceptProb x :=
              (mul_lt_mul_iff_right₀ (div_pos hmu0 hlam_pos)).symm
          _ ↔ mu < (mu / lam) * A.acceptProb x := by rw [div_mul_cancel₀ _ hlam_pos.ne']
      · have hlt : lam < mu := not_le.1 hle
        have hν_eq : ν = (mu - lam) / (1 - lam) := ite_eq_right hle
        rw [ite_eq_left hlt, hν_eq]
        have h1ν_pos : 0 < 1 - (mu - lam) / (1 - lam) := by
          rw [sub_pos, div_lt_one (sub_pos.2 hlam_lt)]; linarith
        have hid : (mu - lam) / (1 - lam) + (1 - (mu - lam) / (1 - lam)) * lam = mu := by
          field_simp [sub_ne_zero.2 hlam_lt.ne']; ring
        rw [← mul_lt_mul_iff_right₀ h1ν_pos]; constructor <;> intro h <;> linarith

/-- Every `\lambda`-stochastic language is `\mu`-stochastic for any `\mu \in (0, 1)`. -/
theorem IsLambdaStochastic.of_cutPoint {α : Type*} {lam mu : ℝ} {L : Language α}
    (h : IsLambdaStochastic lam L) (hmu0 : 0 < mu) (hmu1 : mu < 1) :
    IsLambdaStochastic mu L := by
  obtain ⟨hlam0, hlam1, S, hfin, A, rfl⟩ := h
  obtain ⟨S', hfin', B, hB⟩ := exists_acceptor_acceptedLanguage_eq A hlam0 hlam1 hmu0 hmu1
  exact ⟨hmu0.le, hmu1.le, S', hfin', B, hB.symm⟩

/-- Initial-state normalization construction on `Option S`: adjoins a new initial state `none`
with transition row `\pi P(a)` into `some s'`. -/
noncomputable def StochasticAcceptor.singleInitAcceptor {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) (lam : ℝ) : StochasticAcceptor (Option S) α where
  nonempty := ⟨none⟩
  P a := Matrix.of fun u v ↦ match u, v with
    | none, none => 0
    | none, some s' => ∑ s : S, A.init s * A.P a s s'
    | some _, none => 0
    | some s, some s' => A.P a s s'
  stochastic a := ⟨fun u v ↦ by
    cases u <;> cases v
    · simp
    · exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (A.init.coe_nonneg s) (A.P_nonneg a s _)
    · simp
    · exact A.P_nonneg a _ _,
    fun u ↦ by
      cases u with
      | none =>
        simp only [Fintype.sum_option, Matrix.of_apply, zero_add]; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, A.sum_P_eq_one, mul_one, A.init.coe_sum_eq_one]
      | some s => simp [Fintype.sum_option]⟩
  init := StateDistribution.single none
  final u := match u with
    | none => by classical exact decide (lam < A.acceptProb [])
    | some s => A.final s

@[simp] theorem StochasticAcceptor.singleInitAcceptor_init {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) (lam : ℝ) :
    (A.singleInitAcceptor lam).init = StateDistribution.single none := rfl

/-- Transition matrix of `A.singleInitAcceptor lam` on every nonempty word `a :: x`. -/
theorem StochasticAcceptor.singleInitAcceptor_wordMatrix_cons {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) (lam : ℝ) (a : α) (x : List α) (u v : Option S) :
    (A.singleInitAcceptor lam).wordMatrix (a :: x) u v = match u, v with
      | none, none => 0
      | none, some s' => ∑ s : S, A.init s * A.wordMatrix (a :: x) s s'
      | some _, none => 0
      | some s, some s' => A.wordMatrix (a :: x) s s' := by
  induction x generalizing a u v with
  | nil =>
    rw [StochasticAcceptor.wordMatrix_singleton, StochasticAcceptor.wordMatrix_singleton]
    cases u <;> cases v <;> simp [StochasticAcceptor.singleInitAcceptor]
  | cons b x' ih =>
    rw [StochasticAcceptor.wordMatrix_cons, Matrix.mul_apply, Fintype.sum_option]; simp only [ih]
    cases u <;> cases v
    · simp [StochasticAcceptor.singleInitAcceptor]
    · simp only [StochasticAcceptor.singleInitAcceptor, Matrix.of_apply, zero_mul, zero_add,
        StochasticAcceptor.wordMatrix_cons, Matrix.mul_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    · simp [StochasticAcceptor.singleInitAcceptor]
    · simp [StochasticAcceptor.singleInitAcceptor, StochasticAcceptor.wordMatrix_cons,
        Matrix.mul_apply]

/-- `A.singleInitAcceptor lam` agrees with `A` on acceptance probabilities of all nonempty words. -/
theorem StochasticAcceptor.singleInitAcceptor_acceptProb_cons {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) (lam : ℝ) (a : α) (x : List α) :
    (A.singleInitAcceptor lam).acceptProb (a :: x) = A.acceptProb (a :: x) := by
  classical
  rw [StochasticAcceptor.acceptProb_def, StochasticAcceptor.acceptProb_def]
  simp only [Fintype.sum_option, StochasticAcceptor.singleInitAcceptor_init,
    StateDistribution.single_apply, ↓reduceIte, one_mul, Option.some_ne_none, zero_mul,
    Finset.sum_const_zero, add_zero, StochasticAcceptor.singleInitAcceptor_wordMatrix_cons,
    zero_add, StochasticAcceptor.finalVec_apply]
  have hfin : ∀ s : S, (A.singleInitAcceptor lam).final (some s) = A.final s := fun _ ↦ rfl
  simp_rw [hfin, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- For every real cut point `\lambda`, `A.singleInitAcceptor lam` accepts the same language as
`A` at cut point `\lambda`. -/
theorem StochasticAcceptor.singleInitAcceptor_acceptedLanguage {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) (lam : ℝ) :
    A.acceptedLanguage lam = (A.singleInitAcceptor lam).acceptedLanguage lam := by
  classical
  ext x; cases x with
  | nil =>
    rw [StochasticAcceptor.mem_acceptedLanguage, StochasticAcceptor.mem_acceptedLanguage]
    have hnilB : (A.singleInitAcceptor lam).acceptProb [] =
        if lam < A.acceptProb [] then 1 else 0 := by
      simp [StochasticAcceptor.acceptProb_def, StochasticAcceptor.wordMatrix_apply,
        Fintype.sum_option, StateDistribution.single_apply,
        StochasticAcceptor.finalVec_apply, StochasticAcceptor.singleInitAcceptor]
    rw [hnilB]; split_ifs with hlt
    · exact iff_of_true hlt (lt_of_lt_of_le hlt (A.acceptProb_le_one []))
    · exact iff_of_false hlt (not_lt.2 ((A.acceptProb_nonneg []).trans (not_lt.1 hlt)))
  | cons a x' =>
    rw [StochasticAcceptor.mem_acceptedLanguage, StochasticAcceptor.mem_acceptedLanguage,
      A.singleInitAcceptor_acceptProb_cons]

/-- Every stochastic acceptor `A` with cut point `\lambda` has an equivalent stochastic acceptor `B`
on `Option S` whose initial state distribution is `StateDistribution.single none`. -/
theorem exists_singleInit_acceptor {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) (lam : ℝ) :
    ∃ B : StochasticAcceptor (Option S) α,
      B.init = StateDistribution.single none ∧
        A.acceptedLanguage lam = B.acceptedLanguage lam :=
  ⟨A.singleInitAcceptor lam, rfl, A.singleInitAcceptor_acceptedLanguage lam⟩

end Normalization

section RabinAndCantor

/-- A cut point `\lambda \in [0, 1]` is isolated for `A` if there exists `\Delta > 0` such that
`|\pi P(x) f - \lambda| \ge \Delta` for all words `x`. -/
def StochasticAcceptor.IsIsolatedCutPoint {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ lam ≤ 1 ∧ ∃ Δ : ℝ, 0 < Δ ∧ ∀ x : List α, Δ ≤ |A.acceptProb x - lam|

theorem isIsolatedCutPoint_iff {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) (lam : ℝ) :
    A.IsIsolatedCutPoint lam ↔
      0 ≤ lam ∧ lam ≤ 1 ∧ ∃ Δ : ℝ, 0 < Δ ∧ ∀ x : List α, Δ ≤ |A.acceptProb x - lam| :=
  Iff.rfl

/-- Rabin's theorem: every stochastic acceptor with an isolated cut point recognizes a regular
language. -/
theorem isRegular_of_isIsolatedCutPoint {S α : Type*} [Fintype S]
    (A : StochasticAcceptor S α) {lam : ℝ} (hiso : A.IsIsolatedCutPoint lam) :
    (A.acceptedLanguage lam).IsRegular := by
  classical
  obtain ⟨h0, h1, Δ, hΔ, hsep⟩ := hiso
  let B : StochasticAcceptor (Option S) α := A.singleInitAcceptor lam
  rw [A.singleInitAcceptor_acceptedLanguage lam, Language.isRegular_iff_finite_range_leftQuotient]
  set L : Language α := B.acceptedLanguage lam
  have hBsep : ∀ w : List α, Δ ≤ |B.acceptProb w - lam| := by
    intro w; cases w with
    | nil =>
      have hnilA := hsep []
      have hnilB : B.acceptProb [] = if lam < A.acceptProb [] then 1 else 0 := by
        simp [B, StochasticAcceptor.acceptProb_def, StochasticAcceptor.wordMatrix_apply,
          Fintype.sum_option, StateDistribution.single_apply,
          StochasticAcceptor.finalVec_apply, StochasticAcceptor.singleInitAcceptor]
      rw [hnilB]; split_ifs with hlt
      · rw [abs_of_nonneg (sub_nonneg.2 hlt.le)] at hnilA
        rw [abs_of_nonneg (sub_nonneg.2 h1)]; linarith [A.acceptProb_le_one []]
      · rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 hlt))] at hnilA
        rw [abs_of_nonpos (sub_nonpos.2 h0)]; linarith [A.acceptProb_nonneg []]
    | cons a w' => rw [A.singleInitAcceptor_acceptProb_cons lam a w']; exact hsep (a :: w')
  let γ : List α → (Option S → ℝ) := fun x s' ↦ B.wordMatrix x none s'
  have hγ_mem : ∀ x : List α, γ x ∈ Set.pi Set.univ fun _ : Option S ↦ Set.Icc (0 : ℝ) 1 :=
    fun x s' _ ↦ ⟨B.wordProb_nonneg s' x none, B.wordProb_le_one s' x none⟩
  have hγ_sum : ∀ x : List α, ∑ s' : Option S, γ x s' = 1 := fun x ↦ B.sum_wordProb_eq_one x none
  have hB_append : ∀ x z : List α,
      B.acceptProb (x ++ z) =
        ∑ s' : Option S, γ x s' * (∑ t : Option S, B.wordMatrix z s' t * B.finalVec t) := by
    intro x z; rw [B.acceptProb_append x z]
    refine Finset.sum_congr rfl fun s' _ ↦ congrArg (· * _) ?_
    simp [B, γ, StateDistribution.single_apply]
  have hcard_pos : (0 : ℝ) < Fintype.card (Option S) := Nat.cast_pos.2 Fintype.card_pos
  have hdist_sep : ∀ x y : List α, L.leftQuotient x ≠ L.leftQuotient y →
      4 * Δ / (Fintype.card (Option S) : ℝ) ≤ dist (γ x) (γ y) := by
    have hsep_ordered : ∀ u v : List α,
        (∃ z : List α, u ++ z ∈ L ∧ v ++ z ∉ L) →
          4 * Δ / (Fintype.card (Option S) : ℝ) ≤ dist (γ u) (γ v) := by
      rintro u v ⟨z, huz, hvz⟩
      simp only [L, StochasticAcceptor.mem_acceptedLanguage, not_lt] at huz hvz
      have hu_hi : lam + Δ ≤ B.acceptProb (u ++ z) := by
        have h := hBsep (u ++ z); rw [abs_of_pos (sub_pos.2 huz)] at h; linarith
      have hv_lo : B.acceptProb (v ++ z) ≤ lam - Δ := by
        have h := hBsep (v ++ z); rw [abs_of_nonpos (sub_nonpos.2 hvz)] at h; linarith
      let g : Option S → ℝ := fun s' ↦ ∑ t : Option S, B.wordMatrix z s' t * B.finalVec t
      have hg_half : ∀ s', |g s' - 1 / 2| ≤ 1 / 2 := by
        intro s'
        have h0' : 0 ≤ g s' := Finset.sum_nonneg fun t _ ↦
          mul_nonneg (B.wordProb_nonneg t z s') (B.finalVec_nonneg t)
        have h1' : g s' ≤ 1 := by
          have hle1 : g s' ≤ ∑ t : Option S, B.wordMatrix z s' t * (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (B.finalVec_le_one t) (B.wordProb_nonneg t z s')
          simpa only [mul_one, StochasticAcceptor.wordMatrix_apply, B.sum_wordProb_eq_one] using
            hle1
        rw [abs_le]; constructor <;> linarith
      have hsum_diff : ∑ s' : Option S, (γ u s' - γ v s') = 0 := by
        rw [Finset.sum_sub_distrib, hγ_sum u, hγ_sum v, sub_self]
      have h2Δ : 2 * Δ ≤ (∑ s' : Option S, |γ u s' - γ v s'|) * (1 / 2) := by
        rw [Finset.sum_mul]
        calc 2 * Δ ≤ B.acceptProb (u ++ z) - B.acceptProb (v ++ z) := by linarith
          _ = ∑ s' : Option S, (γ u s' - γ v s') * g s' := by
              rw [hB_append u z, hB_append v z, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun s' _ ↦ by ring
          _ = ∑ s' : Option S, (γ u s' - γ v s') * (g s' - 1 / 2) := by
              have hzero : ∑ s' : Option S, (γ u s' - γ v s') * (1 / 2 : ℝ) = 0 := by
                rw [← Finset.sum_mul, hsum_diff, zero_mul]
              have hsub : ∑ s' : Option S, (γ u s' - γ v s') * (g s' - 1 / 2) =
                  (∑ s' : Option S, (γ u s' - γ v s') * g s') -
                    ∑ s' : Option S, (γ u s' - γ v s') * (1 / 2 : ℝ) := by
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
              linarith
          _ ≤ ∑ s' : Option S, |γ u s' - γ v s'| * |g s' - 1 / 2| :=
              Finset.sum_le_sum fun s' _ ↦
                (abs_mul (γ u s' - γ v s') (g s' - 1 / 2)).symm ▸ le_abs_self _
          _ ≤ ∑ s' : Option S, |γ u s' - γ v s'| * (1 / 2) :=
              Finset.sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (hg_half s') (abs_nonneg _)
      have hsum_dist : ∑ s' : Option S, |γ u s' - γ v s'| ≤
          (Fintype.card (Option S) : ℝ) * dist (γ u) (γ v) := by
        calc ∑ s' : Option S, |γ u s' - γ v s'|
            = ∑ s' : Option S, dist (γ u s') (γ v s') :=
              Finset.sum_congr rfl fun s' _ ↦ (Real.dist_eq _ _).symm
          _ ≤ ∑ _ : Option S, dist (γ u) (γ v) :=
              Finset.sum_le_sum fun s' _ ↦ dist_le_pi_dist (γ u) (γ v) s'
          _ = (Fintype.card (Option S) : ℝ) * dist (γ u) (γ v) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      rw [div_le_iff₀' hcard_pos]; linarith
    intro x y hne
    have hex : ∃ z : List α, (x ++ z ∈ L ∧ y ++ z ∉ L) ∨ (y ++ z ∈ L ∧ x ++ z ∉ L) := by
      by_contra hall; push Not at hall; apply hne; ext z
      simp only [Language.mem_leftQuotient]
      exact ⟨fun hx ↦ (hall z).1 hx, fun hy ↦ (hall z).2 hy⟩
    rcases hex with ⟨z, hxz | hyz⟩
    · exact hsep_ordered x y ⟨z, hxz⟩
    · simpa [dist_comm] using hsep_ordered y x ⟨z, hyz⟩
  let K : Set (Option S → ℝ) := Set.pi Set.univ fun _ : Option S ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let r : ℝ := 2 * Δ / (Fintype.card (Option S) : ℝ)
  have hr : 0 < r := by positivity
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun v : Option S → ℝ ↦ Metric.ball v r)
    (fun _ ↦ Metric.isOpen_ball) (fun v _ ↦ Set.mem_iUnion.2 ⟨v, Metric.mem_ball_self hr⟩)
  have hball : ∀ x : List α, ∃ v ∈ t, γ x ∈ Metric.ball v r := fun x ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using ht (hγ_mem x)
  choose φ hφ_mem hφ_ball using hball
  have hquot_eq : ∀ x y : List α, φ x = φ y → L.leftQuotient x = L.leftQuotient y := by
    intro x y hφ; by_contra hne
    have hsep_xy := hdist_sep x y hne
    have htri : dist (γ x) (γ y) < r + r :=
      (dist_triangle_right (γ x) (γ y) (φ x)).trans_lt
        (add_lt_add (Metric.mem_ball.1 (hφ_ball x)) (hφ ▸ Metric.mem_ball.1 (hφ_ball y)))
    have hrr : r + r = 4 * Δ / (Fintype.card (Option S) : ℝ) := by dsimp [r]; ring
    linarith
  have himg : Set.range L.leftQuotient ⊆
      Set.range (fun v : t ↦
        if h : ∃ x : List α, φ x = v.1 then L.leftQuotient h.choose else 0) := by
    rintro _ ⟨x, rfl⟩; refine ⟨⟨φ x, hφ_mem x⟩, ?_⟩
    have hex : ∃ y : List α, φ y = φ x := ⟨x, rfl⟩
    dsimp only; rw [dite_eq_left hex]; exact hquot_eq hex.choose x hex.choose_spec
  exact (Set.finite_range _).subset himg

/-- Sub-3-adic two-state stochastic acceptor over `Bool` (`false` = `0`, `true` = `2`) whose
acceptance probabilities have closure equal to Cantor's discontinuum. -/
noncomputable def cantorAcceptor : StochasticAcceptor (Fin 2) Bool where
  nonempty := ⟨0⟩
  P b :=
    if b then Matrix.of ![![(1 / 3 : ℝ), 2 / 3], ![0, 1]]
    else Matrix.of ![![(1 : ℝ), 0], ![2 / 3, 1 / 3]]
  stochastic b := by
    cases b <;> exact isStochasticMatrix_fin2 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  init := StateDistribution.single 0
  final s := s == 1

@[simp] theorem cantorAcceptor_P (b : Bool) :
    cantorAcceptor.P b =
      if b then Matrix.of ![![(1 / 3 : ℝ), 2 / 3], ![0, 1]]
      else Matrix.of ![![(1 : ℝ), 0], ![2 / 3, 1 / 3]] := rfl
@[simp] theorem cantorAcceptor_init : cantorAcceptor.init = StateDistribution.single 0 := rfl
@[simp] theorem cantorAcceptor_final (s : Fin 2) : cantorAcceptor.final s = (s == 1) := rfl

private theorem cantorAcceptor_acceptProb_fold (x : List Bool) :
    cantorAcceptor.acceptProb x =
      x.foldl (fun acc b ↦ (if b then (2 / 3 : ℝ) else 0) + (1 / 3 : ℝ) * acc) 0 := by
  have h01 : ∀ b : Bool, cantorAcceptor.P b 0 1 = if b then (2 / 3 : ℝ) else 0 := fun b ↦ by
    cases b <;> simp
  have h11 : ∀ b : Bool,
      cantorAcceptor.P b 1 1 = (if b then (2 / 3 : ℝ) else 0) + (1 / 3 : ℝ) := fun b ↦ by
    cases b
    · simp
    · simp; norm_num
  have hcol := (twoState_affine_wordMatrix_col1 cantorAcceptor
    (fun b : Bool ↦ if b then (2 / 3 : ℝ) else 0) (1 / 3 : ℝ) h01 h11 x).1
  rw [StochasticAcceptor.acceptProb_def]
  simp only [Fin.sum_univ_two, StateDistribution.single_apply, cantorAcceptor_init,
    cantorAcceptor_final, StochasticAcceptor.finalVec_apply, hcol]
  norm_num

/-- Closed-form acceptance probability `\pi P(x) f = \sum_{k=0}^{n-1} x_{n-k} / 3^{k+1}` for
`cantorAcceptor` on `x = x_1 \dots x_n`. -/
@[simp]
theorem cantorAcceptor_acceptProb (x : List Bool) :
    cantorAcceptor.acceptProb x =
      ∑ k : Fin x.length, (if x.reverse[k] then (2 : ℝ) else 0) / 3 ^ (k.val + 1) := by
  rw [cantorAcceptor_acceptProb_fold]
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x' b ih =>
    rw [foldl_affine_append_singleton, ih]
    have hlen : (x' ++ [b]).length = x'.length + 1 := by simp
    rw [Fintype.sum_equiv (finCongr hlen)
      (fun k : Fin (x' ++ [b]).length ↦
        (if (x' ++ [b]).reverse[k] then (2 : ℝ) else 0) / 3 ^ (k.val + 1))
      (fun k : Fin (x'.length + 1) ↦
        (if (b :: x'.reverse)[k] then (2 : ℝ) else 0) / 3 ^ (k.val + 1))
      (fun k ↦ by simp)]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ, Finset.mul_sum]
    have htail : ∑ i : Fin x'.length, (1 / 3 : ℝ) *
        ((if x'.reverse[i] then (2 : ℝ) else 0) / 3 ^ (i.val + 1)) =
        ∑ i : Fin x'.length, (if x'.reverse[i] then (2 : ℝ) else 0) / 3 ^ (i.val + 1 + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    rw [htail]; cases b <;> simp

/-- Witness for the `3^{n-1}` vs `3^n` denominator erratum: on `x = [true]` (`x_1 = 2`),
`\pi P(2) f = 2 / 3 \ne 2`. -/
theorem cantorAcceptor_acceptProb_singleton_true :
    cantorAcceptor.acceptProb [true] = 2 / 3 := by simp

private theorem cantorAcceptor_acceptProb_append_singleton (x' : List Bool) (b : Bool) :
    cantorAcceptor.acceptProb (x' ++ [b]) =
      (if b then (2 / 3 : ℝ) else 0) + (1 / 3 : ℝ) * cantorAcceptor.acceptProb x' := by
  rw [cantorAcceptor_acceptProb_fold, foldl_affine_append_singleton,
    ← cantorAcceptor_acceptProb_fold]

private theorem cantorAcceptor_third_dichotomy (x : List Bool) :
    cantorAcceptor.acceptProb x ≤ 1 / 3 ∨ 2 / 3 ≤ cantorAcceptor.acceptProb x := by
  induction x using List.reverseRecOn with
  | nil => left; simp
  | append_singleton x' b _ =>
    have h0 := cantorAcceptor.acceptProb_nonneg x'
    have h1 := cantorAcceptor.acceptProb_le_one x'
    rw [cantorAcceptor_acceptProb_append_singleton]
    cases b
    · left; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; linarith
    · right; simp only [↓reduceIte]; linarith

/-- `1 / 2` is an isolated cut point of `cantorAcceptor` (with `\Delta = 1 / 6`). -/
theorem cantorAcceptor_isIsolatedCutPoint_half :
    cantorAcceptor.IsIsolatedCutPoint (1 / 2) := by
  refine ⟨by norm_num, by norm_num, 1 / 6, by norm_num, fun x ↦ ?_⟩
  rcases cantorAcceptor_third_dichotomy x with hle | hge
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- The language accepted by `cantorAcceptor` at cut point `1 / 2` is regular. -/
theorem cantorAcceptor_acceptedLanguage_half_isRegular :
    (cantorAcceptor.acceptedLanguage (1 / 2)).IsRegular :=
  isRegular_of_isIsolatedCutPoint cantorAcceptor cantorAcceptor_isIsolatedCutPoint_half

private theorem ofDigitsTerm_cond_two_zero (f : ℕ → Bool) (n : ℕ) :
    Real.ofDigitsTerm (fun i ↦ cond (f i) (2 : Fin 3) 0) n =
      (if f n then (2 : ℝ) else 0) / 3 ^ (n + 1) := by
  cases h : f n <;> simp [Real.ofDigitsTerm, h, div_eq_mul_inv]

/-- The topological closure of `\{\pi P(x) f \mid x \in \Sigma^*\}` for `cantorAcceptor` is
precisely Cantor's discontinuum (`cantorSet`). -/
theorem closure_range_cantorAcceptor_acceptProb :
    closure (Set.range cantorAcceptor.acceptProb) = cantorSet := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_cantorSet) ?_
  · rintro _ ⟨x, rfl⟩
    let f : ℕ → Bool := fun n ↦ if h : n < x.length then x.reverse[n]'(by simpa using h) else false
    let d : ℕ → Fin 3 := fun i ↦ cond (f i) 2 0
    have hmem : Real.ofDigits d ∈ cantorSet := ofDigits_bool_to_fin_three_mem_cantorSet f
    have htail : Real.ofDigits (fun i ↦ d (i + x.length)) = 0 := by
      have hfn : (fun i ↦ Real.ofDigitsTerm (fun j ↦ d (j + x.length)) i) = fun _ ↦ 0 := by
        ext i; simp [Real.ofDigitsTerm, d, f, Nat.not_lt.2 (Nat.le_add_left x.length i)]
      rw [Real.ofDigits, hfn, tsum_zero]
    have heq : cantorAcceptor.acceptProb x = Real.ofDigits d := by
      rw [cantorAcceptor_acceptProb, Real.ofDigits_eq_sum_add_ofDigits d x.length, htail,
        mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ofDigitsTerm_cond_two_zero f k.val]; simp [f, k.isLt]
    exact heq.symm ▸ hmem
  · intro r hr
    let f : ℕ → Bool := (cantorToBinary r).get
    let d : ℕ → Fin 3 := fun i ↦ cond (f i) 2 0
    have hd_eq : d = (cantorToTernary r).get := by
      ext i; simp [d, f, cantorToTernary, Stream'.get_map]
    have hr_eq : Real.ofDigits d = r := hd_eq ▸ ofDigits_cantorToTernary hr
    let x : ℕ → List Bool := fun N ↦ (List.ofFn (fun k : Fin N ↦ f k.val)).reverse
    have hx_prob : ∀ N : ℕ,
        cantorAcceptor.acceptProb (x N) = ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n := by
      intro N; rw [cantorAcceptor_acceptProb]
      have hlen : N = (x N).length := by simp [x]
      rw [← Fin.sum_univ_eq_sum_range]
      exact (Fintype.sum_equiv (finCongr hlen)
        (fun n : Fin N ↦ Real.ofDigitsTerm d n.val)
        (fun k : Fin (x N).length ↦ (if (x N).reverse[k] then (2 : ℝ) else 0) / 3 ^ (k.val + 1))
        (fun k ↦ by rw [ofDigitsTerm_cond_two_zero]; simp [x])).symm
    have htend : Filter.Tendsto (fun N : ℕ ↦ cantorAcceptor.acceptProb (x N)) Filter.atTop
        (nhds r) := by
      rw [← hr_eq]; simp_rw [hx_prob]
      exact Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ⟨x N, rfl⟩)

/-- Every point of `[0, 1] \ cantorSet` is an isolated cut point of `cantorAcceptor`. -/
theorem isIsolatedCutPoint_of_notMem_cantorSet {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hnot : lam ∉ cantorSet) :
    cantorAcceptor.IsIsolatedCutPoint lam := by
  obtain ⟨Δ, hΔ, hball⟩ := Metric.isOpen_iff.1 isClosed_cantorSet.isOpen_compl lam hnot
  refine ⟨h0, h1, Δ, hΔ, fun x ↦ ?_⟩
  by_contra hlt; rw [not_le, ← Real.dist_eq] at hlt
  exact hball hlt (closure_range_cantorAcceptor_acceptProb ▸ subset_closure ⟨x, rfl⟩)

private theorem cantorMid_mem_Ioo_and_notMem_preCantorSet (k : ℕ) (d : ℕ → Fin 3)
    (hd : ∀ i, d i ≠ 1) :
    let m := (∑ i ∈ Finset.range k, Real.ofDigitsTerm d i) + 1 / (2 * (3 : ℝ) ^ k)
    0 < m ∧ m < 1 ∧ m ∉ preCantorSet (k + 1) := by
  induction k generalizing d with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
    refine ⟨by norm_num, by norm_num, ?_⟩
    rintro (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩) <;>
      · simp only [preCantorSet_zero, Set.mem_Icc] at hy; linarith
  | succ k ih =>
    let d' : ℕ → Fin 3 := fun i ↦ d (i + 1)
    obtain ⟨hm0, hm1, hm_not⟩ := ih d' fun i ↦ hd (i + 1)
    set m' := (∑ i ∈ Finset.range k, Real.ofDigitsTerm d' i) + 1 / (2 * (3 : ℝ) ^ k)
    have hsum : ∑ i ∈ Finset.range (k + 1), Real.ofDigitsTerm d i =
        ((d 0 : ℕ) : ℝ) / 3 + (∑ i ∈ Finset.range k, Real.ofDigitsTerm d' i) / 3 := by
      rw [Finset.sum_range_succ', Finset.sum_div, add_comm]
      congr 1
      · simp [Real.ofDigitsTerm, div_eq_mul_inv]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Real.ofDigitsTerm, d', pow_succ', mul_inv, div_eq_mul_inv]; ring
    have hm_eq : (∑ i ∈ Finset.range (k + 1), Real.ofDigitsTerm d i) +
        1 / (2 * (3 : ℝ) ^ (k + 1)) = (((d 0 : ℕ) : ℝ) + m') / 3 := by
      rw [hsum]; dsimp only [m']; rw [pow_succ']; ring
    rw [hm_eq]
    have h0 := hd 0
    generalize d 0 = x at h0 ⊢
    fin_cases x
    · refine ⟨by simp; linarith, by simp; linarith, ?_⟩
      rintro (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩)
      · exact hm_not ((by simp at heq; linarith : y = m') ▸ hy)
      · have hy0 := (preCantorSet_subset_unitInterval hy).1; simp at heq; linarith
    · exact absurd rfl h0
    · refine ⟨by simp; linarith, by simp; linarith, ?_⟩
      rintro (⟨y, hy, heq⟩ | ⟨y, hy, heq⟩)
      · have hy1 := (preCantorSet_subset_unitInterval hy).2; simp at heq; linarith
      · exact hm_not ((by simp at heq; linarith : y = m') ▸ hy)

/-- The set of isolated cut points of `cantorAcceptor` is dense in `[0, 1]`. -/
theorem dense_isIsolatedCutPoint_cantorAcceptor :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ lam ∈ Set.Ioo a b, cantorAcceptor.IsIsolatedCutPoint lam := by
  intro a b ha hab hb
  by_cases hinter : (Set.Ioo a b ∩ cantorSet).Nonempty
  · obtain ⟨r, hr_ioo, hr_c⟩ := hinter
    let d : ℕ → Fin 3 := (cantorToTernary r).get
    have hd : ∀ i, d i ≠ 1 := fun _ ↦ cantorToTernary_ne_one
    have hr_eq : Real.ofDigits d = r := ofDigits_cantorToTernary hr_c
    have hgap : 0 < min (r - a) (b - r) := lt_min (sub_pos.2 hr_ioo.1) (sub_pos.2 hr_ioo.2)
    obtain ⟨k, hk⟩ := exists_pow_gt_nat (by norm_num : 2 ≤ 3) (1 / min (r - a) (b - r))
    have hk_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have hk_lt : 1 / (3 : ℝ) ^ k < min (r - a) (b - r) := by
      rw [one_div] at hk ⊢; exact (inv_lt_comm₀ hk_pos hgap).2 hk
    let base : ℝ := ∑ i ∈ Finset.range k, Real.ofDigitsTerm d i
    have hr_split : r = base + ((3 : ℝ) ^ k)⁻¹ * Real.ofDigits (fun i ↦ d (i + k)) :=
      hr_eq ▸ Real.ofDigits_eq_sum_add_ofDigits d k
    have hr_lo : base ≤ r := by
      rw [hr_split]
      linarith [mul_nonneg (inv_nonneg.2 hk_pos.le) (Real.ofDigits_nonneg (fun i ↦ d (i + k)))]
    have hr_hi : r ≤ base + 1 / (3 : ℝ) ^ k := by
      rw [hr_split, one_div]
      have hle := Real.ofDigits_le_one (fun i ↦ d (i + k))
      nlinarith [inv_nonneg.2 hk_pos.le]
    let lam : ℝ := base + 1 / (2 * (3 : ℝ) ^ k)
    have hlam_ioo : lam ∈ Set.Ioo a b := by
      have h1 : 1 / (3 : ℝ) ^ k < r - a := hk_lt.trans_le (min_le_left _ _)
      have h2 : 1 / (3 : ℝ) ^ k < b - r := hk_lt.trans_le (min_le_right _ _)
      have hpos_half : 0 < 1 / (2 * (3 : ℝ) ^ k) := by positivity
      have hle1 : 1 / (2 * (3 : ℝ) ^ k) ≤ 1 / (3 : ℝ) ^ k :=
        div_le_div_of_nonneg_left zero_le_one hk_pos (by linarith)
      dsimp [lam]; constructor <;> linarith
    have hlam_not : lam ∉ cantorSet := fun hmem ↦
      (cantorMid_mem_Ioo_and_notMem_preCantorSet k d hd).2.2 (Set.mem_iInter.1 hmem (k + 1))
    exact ⟨lam, hlam_ioo,
      isIsolatedCutPoint_of_notMem_cantorSet
        (ha.trans hlam_ioo.1.le) (hlam_ioo.2.le.trans hb) hlam_not⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    let lam : ℝ := (a + b) / 2
    have hlam_ioo : lam ∈ Set.Ioo a b := by dsimp [lam]; constructor <;> linarith
    have hlam_not : lam ∉ cantorSet := fun hmem ↦ by
      have hmem' : lam ∈ Set.Ioo a b ∩ cantorSet := ⟨hlam_ioo, hmem⟩
      rw [hinter] at hmem'; exact hmem'
    exact ⟨lam, hlam_ioo,
      isIsolatedCutPoint_of_notMem_cantorSet
        (ha.trans hlam_ioo.1.le) (hlam_ioo.2.le.trans hb) hlam_not⟩

end RabinAndCantor

end Papers.arxiv_2103_14423
