module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2111_07643.ClosureConsistency
public import Papers.arxiv_2111_07643.ClosureDecompositions

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moment Closure Examples 1–3 and Erdős–Rényi Asymptotics

Formalization of Section `\ref{sec:clex}` (lines 1201–1308) of Bert Wuyts and Jan Sieber,
*"Mean-field models of dynamics on networks via moment closure: an automated procedure"*
(`arXiv:2111.07643`): motif constructors (`nodeMotif`, `edgeMotif`, `chainThreeMotif`,
`triangleMotif`, `starThreeMotif`), Example 1 (`P₃` closure, Keeling regular closure, triple
variance identity, ER Poisson closure, and footnote `1` large-`N` cycle/chain limits `L(N) → κ^m`,
`C(N)/N → κ^{m-1}`), Example 2 (`K₃` MF1 closure, literal `\eqref{eq:MFtria}` `K₃` erratum
witness, and Kirkwood/Keeling clustering closure), and Example 3 (`K_{1,3}` chordal closure and
House–Keeling 3-clique closure `\eqref{eq:clstar2}`).

## Main declarations

* `Papers.arxiv_2111_07643.nodeMotif`, `edgeMotif`, `chainThreeMotif`, `triangleMotif`,
  `starThreeMotif`
* `Papers.arxiv_2111_07643.isDistChordal_one_pathGraph_three`, `path3_normMotif_closure`,
  `path3_unnorm_closure_iff`, `path3_regular_triangleFree_closure`,
  `path3_add_triangle_eq_card_mul_var_add_mean`, `path3_er_poisson_closure`
* `Papers.arxiv_2111_07643.erExpectedCycleCount`, `erExpectedChainCount`,
  `tendsto_erExpectedCycleCount`, `tendsto_erExpectedChainCount_div`,
  `tendsto_erExpectedCycleCount_ratio`
* `Papers.arxiv_2111_07643.triangle_mf1_normMotif_closure`, `triangle_mf1_unnorm_iff`,
  `counterexample_literal_MFtria_complete_three`, `triangle_consistencyExponent_eq_zero`,
  `triangle_kirkwood_unnorm_iff`, `keeling_kirkwood_closure`
* `Papers.arxiv_2111_07643.starThreeGraph_isAcyclic`, `isDistChordal_one_starThreeGraph`,
  `starThree_normMotif_closure`, `starThree_adHoc_consistencyExponent`,
  `starThreeMarkovDist_clstar2_exact`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:clex}` (`\eqref{eq:mclosabcn}`–`\eqref{eq:clstar2}` and ER footnote 1):
    all definitions and theorems above.

## Formalization Notes

- Compiled `\eqref{eq:MFtria}` (line 1274) writes normalized `⟦abc^△⟧` on the left-hand side of
  the unnormalized right-hand side `[K₃][a][b][c]/[K₁]³`, failing by `[K₃] = 6` on `(K₃, all 0)`
  (`counterexample_literal_MFtria_complete_three`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open Filter ProbabilityTheory
open scoped Topology

section ClosureExamples

/-- 1-node motif `x^{K_1}`. -/
def nodeMotif {n : ℕ} (a : Fin n) : Motif 1 n where a := ⊤; x _ := a
theorem nodeMotif_def {n : ℕ} (a : Fin n) : nodeMotif a = ⟨⊤, fun _ ↦ a⟩ := rfl
@[simp] theorem nodeMotif_a {n : ℕ} (a : Fin n) : (nodeMotif a).a = ⊤ := rfl
@[simp] theorem nodeMotif_x {n : ℕ} (a : Fin n) : (nodeMotif a).x = fun _ ↦ a := rfl

/-- 2-node edge motif `(a, b)^{K_2}`. -/
def edgeMotif {n : ℕ} (a b : Fin n) : Motif 2 n where a := ⊤; x := ![a, b]
theorem edgeMotif_def {n : ℕ} (a b : Fin n) : edgeMotif a b = ⟨⊤, ![a, b]⟩ := rfl
@[simp] theorem edgeMotif_a {n : ℕ} (a b : Fin n) : (edgeMotif a b).a = ⊤ := rfl
@[simp] theorem edgeMotif_x {n : ℕ} (a b : Fin n) : (edgeMotif a b).x = ![a, b] := rfl

/-- 3-chain motif `(a, b, c)^{P_3}`. -/
def chainThreeMotif {n : ℕ} (a b c : Fin n) : Motif 3 n where
  a := SimpleGraph.pathGraph 3; x := ![a, b, c]
theorem chainThreeMotif_def {n : ℕ} (a b c : Fin n) :
    chainThreeMotif a b c = ⟨SimpleGraph.pathGraph 3, ![a, b, c]⟩ := rfl
@[simp] theorem chainThreeMotif_a {n : ℕ} (a b c : Fin n) :
    (chainThreeMotif a b c).a = SimpleGraph.pathGraph 3 := rfl
@[simp] theorem chainThreeMotif_x {n : ℕ} (a b c : Fin n) :
    (chainThreeMotif a b c).x = ![a, b, c] := rfl

/-- 3-triangle motif `(a, b, c)^{K_3}`. -/
def triangleMotif {n : ℕ} (a b c : Fin n) : Motif 3 n where a := ⊤; x := ![a, b, c]
theorem triangleMotif_def {n : ℕ} (a b c : Fin n) :
    triangleMotif a b c = ⟨⊤, ![a, b, c]⟩ := rfl
@[simp] theorem triangleMotif_a {n : ℕ} (a b c : Fin n) : (triangleMotif a b c).a = ⊤ := rfl
@[simp] theorem triangleMotif_x {n : ℕ} (a b c : Fin n) :
    (triangleMotif a b c).x = ![a, b, c] := rfl

/-- 3-star motif `(a, b, c, d)^{K_{1,3}}` with hub `b` at position `1`. -/
def starThreeMotif {n : ℕ} (a b c d : Fin n) : Motif 4 n where
  a := starThreeGraph; x := ![a, b, c, d]
theorem starThreeMotif_def {n : ℕ} (a b c d : Fin n) :
    starThreeMotif a b c d = ⟨starThreeGraph, ![a, b, c, d]⟩ := rfl
@[simp] theorem starThreeMotif_a {n : ℕ} (a b c d : Fin n) :
    (starThreeMotif a b c d).a = starThreeGraph := rfl
@[simp] theorem starThreeMotif_x {n : ℕ} (a b c d : Fin n) :
    (starThreeMotif a b c d).x = ![a, b, c, d] := rfl

private def singleEmb {m : ℕ} (i : Fin m) : Fin 1 ↪ Fin m :=
  ⟨![i], fun p q _ ↦ Subsingleton.elim p q⟩

private def pairEmb {m : ℕ} (i j : Fin m) (hij : i ≠ j) : Fin 2 ↪ Fin m :=
  ⟨![i, j], fun p q h ↦ by fin_cases p <;> fin_cases q <;> simp_all⟩

private lemma gm_cyl {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
    {H : SimpleGraph W} {p : (W → Fin k) → ℝ} (hp : IsProbDist p)
    (hGM : IsGlobalMarkov H (configCondIndep hp)) {A B C : Set W}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hsep : H.Separates A B C)
    (x : W → Fin k) :
    cylinderMarginal p (A ∪ B ∪ C) x * cylinderMarginal p C x =
      cylinderMarginal p (A ∪ C) x * cylinderMarginal p (B ∪ C) x :=
  (configCondIndep_iff_cylinderMarginal_of_disjoint hp hAB).mp (hGM hAB hAC hBC hsep) x

private lemma cyl_single_exp {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}
    (G : SimpleGraph V) {P : (V → Fin n) → ℝ} (hHom : IsSpatiallyHomogeneous G P m)
    {M : Motif m n} (hm : 1 ≤ m) (hocc : 0 < unlabeledCount G M.a)
    {ι₀ : Fin m ↪ V} (hι₀ : graphOccursAt G M.a ι₀) (i : Fin m) :
    cylinderMarginal (motifMarginalLaw P ι₀) ({i} : Set (Fin m)) M.x =
      ∑ X : V → Fin n, P X * normMotifCount G X (nodeMotif (M.x i)) := by
  have hr : Set.range (singleEmb i) = {i} := by
    ext q; exact ⟨fun ⟨p, hp⟩ ↦ by rw [Subsingleton.elim p 0] at hp; exact hp.symm,
      fun hq ↦ ⟨0, hq.symm⟩⟩
  have hN : M.restrict (singleEmb i) = nodeMotif (M.x i) := by
    apply Motif.ext
    · ext p q; simp [Subsingleton.elim p q]
    · ext p; rw [Subsingleton.elim p 0]; rfl
  rw [← hr, cylinderMarginal_motifMarginalLaw_range_eq_motifProb, hN]
  exact motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom hm
    (hN ▸ unlabeledCount_restrict_pos G hocc _) (hN ▸ graphOccursAt_restrict G hι₀ _)

private lemma cyl_pair_exp {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}
    (G : SimpleGraph V) {P : (V → Fin n) → ℝ} (hHom : IsSpatiallyHomogeneous G P m)
    {M : Motif m n} (hm : 2 ≤ m) (hocc : 0 < unlabeledCount G M.a)
    {ι₀ : Fin m ↪ V} (hι₀ : graphOccursAt G M.a ι₀) {i j : Fin m} (hij : i ≠ j)
    (hadj : M.a.Adj i j) :
    cylinderMarginal (motifMarginalLaw P ι₀) ({i, j} : Set (Fin m)) M.x =
      ∑ X : V → Fin n, P X * normMotifCount G X (edgeMotif (M.x i) (M.x j)) := by
  have hr : Set.range (pairEmb i j hij) = {i, j} := by
    ext q; refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) (fun h2 ↦ ⟨1, h2.symm⟩)⟩
    rintro ⟨p, rfl⟩; fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hN : M.restrict (pairEmb i j hij) = edgeMotif (M.x i) (M.x j) := by
    apply Motif.ext
    · ext p q; fin_cases p <;> fin_cases q <;> dsimp
      · exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
      · exact iff_of_true hadj (by decide)
      · exact iff_of_true hadj.symm (by decide)
      · exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
    · ext p; fin_cases p <;> rfl
  rw [← hr, cylinderMarginal_motifMarginalLaw_range_eq_motifProb, hN]
  exact motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom hm
    (hN ▸ unlabeledCount_restrict_pos G hocc _) (hN ▸ graphOccursAt_restrict G hι₀ _)

/-- `SimpleGraph.pathGraph 3` is `1`-chordal. -/
theorem isDistChordal_one_pathGraph_three : (SimpleGraph.pathGraph 3).IsDistChordal 1 := by
  rw [SimpleGraph.isDistChordal_one_iff, SimpleGraph.isChordal_iff]; intro u c hc _ _
  have hle : c.length ≤ 3 := by
    have hs := c.length_support
    have hl : c.support.tail.length = c.length := by
      cases hp : c.support with
      | nil => exact absurd hp (SimpleGraph.Walk.support_ne_nil c)
      | cons _ tl => simp only [hp, List.length_cons, Nat.succ.injEq] at hs; simp [hs]
    rw [← hl]; exact (List.Nodup.length_le_card hc.support_nodup).trans_eq (Fintype.card_fin 3)
  omega

/-- **Example 1 (`\eqref{eq:mclosabcn}`)**: on a spatially homogeneous Markov network at `d = 1`
containing `P₃`, `⟨[[b]]⟩ * ⟨[[abc]]⟩ = ⟨[[ab]]⟩ * ⟨[[bc]]⟩`. -/
theorem path3_normMotif_closure {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) {P : (V → Fin n) → ℝ} (hP : IsProbDist P)
    (hHom : IsSpatiallyHomogeneous G P 3) (hocc : 0 < unlabeledCount G (SimpleGraph.pathGraph 3))
    (hGM : ∀ ι : Fin 3 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 3) ι →
      IsGlobalMarkov (SimpleGraph.pathGraph 3) (configCondIndep (isProbDist_motifMarginalLaw hP ι)))
    (a b c : Fin n) :
    let exp := fun {m : ℕ} (M : Motif m n) ↦ ∑ X : V → Fin n, P X * normMotifCount G X M
    (exp (nodeMotif b) * exp (chainThreeMotif a b c) = exp (edgeMotif a b) * exp (edgeMotif b c)) ∧
      (exp (nodeMotif b) ≠ 0 → exp (chainThreeMotif a b c) =
        exp (edgeMotif a b) * exp (edgeMotif b c) / exp (nodeMotif b)) := by
  classical
  obtain ⟨ι₀, hι₀⟩ := exists_graphOccursAt_of_pos hocc
  have hsep : (SimpleGraph.pathGraph 3).Separates {0} {2} {1} := by
    rw [SimpleGraph.separates_iff]; rintro u rfl v rfl p
    cases p with
    | @cons _ w _ hadj q =>
      have hw : w = 1 := by fin_cases w <;> [skip; rfl; skip] <;>
        (rw [SimpleGraph.pathGraph_adj] at hadj; omega)
      subst hw; exact ⟨1, List.mem_cons_of_mem _ q.start_mem_support, rfl⟩
  have hfac := gm_cyl (isProbDist_motifMarginalLaw hP ι₀) (hGM ι₀ hι₀)
    (by simp) (by simp) (by simp) hsep (chainThreeMotif a b c).x
  rw [show ({0} : Set (Fin 3)) ∪ {2} ∪ {1} = Set.univ from by ext q; fin_cases q <;> simp,
    show ({0} : Set (Fin 3)) ∪ {1} = {0, 1} from by ext q; fin_cases q <;> simp,
    show ({2} : Set (Fin 3)) ∪ {1} = {1, 2} from by ext q; fin_cases q <;> simp,
    cylinderMarginal_univ, motifMarginalLaw_motif_x,
    motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom le_rfl hocc hι₀,
    cyl_single_exp G hHom (by omega) hocc hι₀ 1,
    cyl_pair_exp G hHom (by omega) hocc hι₀ (by decide)
      (by rw [chainThreeMotif_a, SimpleGraph.pathGraph_adj]; decide),
    cyl_pair_exp G hHom (by omega) hocc hι₀ (by decide)
      (by rw [chainThreeMotif_a, SimpleGraph.pathGraph_adj]; decide)] at hfac
  exact ⟨(mul_comm _ _).trans hfac, fun hb ↦ eq_div_of_mul_eq hb hfac⟩

/-- **Unnormalized 3-chain closure identity (`\eqref{eq:mclosabc}`)**: under positive counts,
`[[abc]] = [[ab]][[bc]]/[[b]] ↔ [abc] = [P₃]([K₁]/[K₂]²)([ab][bc]/[b])`. -/
theorem path3_unnorm_closure_iff {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V)
    (X : V → Fin n) (a b c : Fin n)
    (hP3 : 0 < unlabeledCount G (SimpleGraph.pathGraph 3))
    (hK2 : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 2)))
    (hb : motifCount G X (nodeMotif b) ≠ 0) :
    normMotifCount G X (chainThreeMotif a b c) =
        normMotifCount G X (edgeMotif a b) * normMotifCount G X (edgeMotif b c) /
          normMotifCount G X (nodeMotif b) ↔
      (motifCount G X (chainThreeMotif a b c) : ℝ) =
        (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) *
          ((unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) /
            (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) ^ 2) *
          ((motifCount G X (edgeMotif a b) : ℝ) * (motifCount G X (edgeMotif b c) : ℝ) /
            (motifCount G X (nodeMotif b) : ℝ)) := by
  simp only [normMotifCount_def, chainThreeMotif_a, edgeMotif_a, nodeMotif_a]
  constructor <;> intro h <;> field_simp [(Nat.cast_pos.mpr hP3).ne', (Nat.cast_pos.mpr hK2).ne',
    Nat.cast_ne_zero.mpr hb] at h ⊢ <;> linarith

/-- **Keeling regular triangle-free 3-chain closure (`\eqref{eq:mclosabchom}`)**:
`[P₃][K₁]/[K₂]² = (κ - 1)/κ`. -/
theorem path3_regular_triangleFree_closure {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ) (hκ : 1 ≤ κ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) *
        (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) /
        (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) ^ 2 = ((κ : ℝ) - 1) / (κ : ℝ) := by
  rw [unlabeledCount_complete_one, unlabeledCount_complete_two_eq_sum_degree,
    path3_eq_regular_triangleFree G κ hreg htf,
    show (∑ v : V, G.degree v) = κ * Fintype.card V from by
      simp_rw [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]]
  push_cast [hκ]
  field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card V : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (by omega) : (κ : ℝ) ≠ 0)]

/-- **Variance formula for triple counts (`\eqref{eq:motUNL3ER}`)**:
`[P₃] + [K₃] = N * (Var(κ) + μ² - μ)`. -/
theorem path3_add_triangle_eq_card_mul_var_add_mean {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let N : ℝ := Fintype.card V
    let μ : ℝ := (∑ v : V, (G.degree v : ℝ)) / N
    let var : ℝ := (∑ v : V, ((G.degree v : ℝ) - μ) ^ 2) / N
    (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) +
        (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) = N * (var + μ ^ 2 - μ) := by
  intro N μ var; have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnat : ((unlabeledCount G (SimpleGraph.pathGraph 3) +
      unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℕ) : ℝ) =
      ∑ v : V, ((G.degree v * (G.degree v - 1) : ℕ) : ℝ) := by
    exact_mod_cast path3_add_triangle_eq_sum_degree_mul_pred G
  push_cast at hnat
  have htri : ((unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) +
      (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ)) =
      ∑ v : V, ((G.degree v : ℝ) ^ 2 - (G.degree v : ℝ)) := by
    rw [hnat]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hp
    · simp [h0]
    · rw [Nat.cast_sub (Nat.succ_le_of_lt hp), Nat.cast_one]; ring
  have hdeg : (∑ v : V, (G.degree v : ℝ)) = N * μ := by dsimp only [μ]; field_simp [hN]
  have hvar : var = (∑ v : V, (G.degree v : ℝ) ^ 2) / N - μ ^ 2 := by
    dsimp only [var]
    have h2 : ∀ v : V, 2 * (G.degree v : ℝ) * μ = (2 * μ) * (G.degree v : ℝ) := fun _ ↦ by ring
    rw [show (∑ v : V, ((G.degree v : ℝ) - μ) ^ 2) =
        (∑ v : V, (G.degree v : ℝ) ^ 2) - 2 * μ * (∑ v : V, (G.degree v : ℝ)) + N * μ ^ 2 from by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N], hdeg]
    field_simp [hN]; ring
  rw [htri, hvar, Finset.sum_sub_distrib, hdeg]; field_simp [hN]; ring

/-- **Erdős–Rényi Poisson-limit closure (`\eqref{eq:mclosabcER}`)**: `[P₃] = κ² N` and
`[P₃][K₁]/[K₂]² = 1`. -/
theorem path3_er_poisson_closure {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} (hκ : κ ≠ 0)
    (hmean : (∑ v : V, (G.degree v : ℝ)) / Fintype.card V = κ)
    (hvar : (∑ v : V, ((G.degree v : ℝ) - κ) ^ 2) / Fintype.card V = κ)
    (htri : unlabeledCount G (⊤ : SimpleGraph (Fin 3)) = 0) :
    (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) = κ ^ 2 * Fintype.card V ∧
      (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) *
          (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) /
          (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) ^ 2 = 1 := by
  have hm := path3_add_triangle_eq_card_mul_var_add_mean G; dsimp only at hm
  rw [htri, Nat.cast_zero, add_zero, hmean, hvar] at hm
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp3 : (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) = κ ^ 2 * Fintype.card V := by
    rw [hm]; ring
  have hk2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) = κ * Fintype.card V := by
    rw [unlabeledCount_complete_two_eq_sum_degree]; push_cast
    field_simp [hN] at hmean ⊢; exact hmean
  exact ⟨hp3, by rw [hp3, unlabeledCount_complete_one, hk2]; field_simp [hN, hκ]⟩

/-- Expected ordered `m`-node cycle count `L(N) = (N! / (N - m)!) * (κ / (N - 1))^m` in an
Erdős–Rényi network (footnote 1 of `\ref{sec:clex}`). -/
noncomputable def erExpectedCycleCount (m : ℕ) (κ : ℝ) (N : ℕ) : ℝ :=
  ((N.factorial : ℝ) / ((N - m).factorial : ℝ)) * (κ / ((N : ℝ) - 1)) ^ m

/-- Expected ordered `m`-node non-cycling chain count
`C(N) = (N! / (N - m)!) * (1 - κ / (N - 1)) * (κ / (N - 1))^(m - 1)` in an Erdős–Rényi
network (footnote 1 of `\ref{sec:clex}`). -/
noncomputable def erExpectedChainCount (m : ℕ) (κ : ℝ) (N : ℕ) : ℝ :=
  ((N.factorial : ℝ) / ((N - m).factorial : ℝ)) * (1 - κ / ((N : ℝ) - 1)) *
    (κ / ((N : ℝ) - 1)) ^ (m - 1)

private lemma descFactorial_real_eq_prod {N m : ℕ} (hm : m ≤ N) :
    ((N.factorial : ℝ) / ((N - m).factorial : ℝ)) =
      ∏ k ∈ Finset.range m, ((N : ℝ) - k) := by
  have hpos : ((N - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [← Nat.factorial_mul_descFactorial hm, Nat.cast_mul, mul_div_cancel_left₀ _ hpos,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Nat.cast_sub ((Finset.mem_range.mp hk).le.trans hm)]

private lemma tendsto_sub_div_sub_one (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (-(k : ℝ) + 1 * (N : ℝ)) / (-1 + 1 * (N : ℝ))) atTop (𝓝 1) := by
  simpa using tendsto_add_mul_div_add_mul_atTop_nhds (-(k : ℝ)) (-1) 1 (d := (1 : ℝ)) one_ne_zero

/-- **ER cycle asymptotic limit (footnote 1 / `\cite{Note1}`)**:
`lim_{N → ∞} L(N) = κ^m`. -/
theorem tendsto_erExpectedCycleCount (m : ℕ) (κ : ℝ) :
    Tendsto (erExpectedCycleCount m κ) atTop (𝓝 (κ ^ m)) := by
  have hev : (fun N : ℕ ↦ ∏ k ∈ Finset.range m,
        κ * ((-(k : ℝ) + 1 * (N : ℝ)) / (-1 + 1 * (N : ℝ)))) =ᶠ[atTop]
      erExpectedCycleCount m κ := by
    refine Filter.eventually_atTop.mpr ⟨max m 2, fun N hN ↦ ?_⟩
    have hm : m ≤ N := (le_max_left m 2).trans hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_right m 2).trans hN
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    have hN1' : (-1 + 1 * (N : ℝ)) ≠ 0 := by linarith
    rw [erExpectedCycleCount, descFactorial_real_eq_prod hm,
      show (κ / ((N : ℝ) - 1)) ^ m = ∏ _ ∈ Finset.range m, (κ / ((N : ℝ) - 1)) from by
        rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show (-1 + 1 * (N : ℝ)) = (N : ℝ) - 1 by ring]
    field_simp [hN1]; ring
  refine Tendsto.congr' hev ?_
  have hprod : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range m,
      κ * ((-(k : ℝ) + 1 * (N : ℝ)) / (-1 + 1 * (N : ℝ))))
      atTop (𝓝 (∏ _ ∈ Finset.range m, κ * 1)) :=
    tendsto_finsetProd _ fun k _ ↦ tendsto_const_nhds.mul (tendsto_sub_div_sub_one k)
  simpa using hprod

/-- **ER chain asymptotic limit (footnote 1 / `\cite{Note1}`)**: for `1 ≤ m`,
`lim_{N → ∞} C(N) / N = κ^{m - 1}`. -/
theorem tendsto_erExpectedChainCount_div (m : ℕ) (hm : 1 ≤ m) (κ : ℝ) :
    Tendsto (fun N : ℕ ↦ erExpectedChainCount m κ N / (N : ℝ)) atTop (𝓝 (κ ^ (m - 1))) := by
  have hev : (fun N : ℕ ↦ (1 - κ * ((N : ℝ) + (-1))⁻¹) *
        ∏ k ∈ Finset.range (m - 1),
          κ * ((-((k + 1 : ℕ) : ℝ) + 1 * (N : ℝ)) / (-1 + 1 * (N : ℝ)))) =ᶠ[atTop]
      (fun N : ℕ ↦ erExpectedChainCount m κ N / (N : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨max m 2, fun N hN ↦ ?_⟩
    have hmN : m ≤ N := (le_max_left m 2).trans hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_right m 2).trans hN
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    have hdesc : ((N.factorial : ℝ) / ((N - m).factorial : ℝ)) =
        (∏ k ∈ Finset.range (m - 1), ((N : ℝ) - ((k + 1 : ℕ) : ℝ))) * (N : ℝ) := by
      rw [descFactorial_real_eq_prod hmN]
      conv_lhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm).symm]
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero]
    dsimp only [erExpectedChainCount]
    rw [hdesc, show (κ / ((N : ℝ) - 1)) ^ (m - 1) =
        ∏ _ ∈ Finset.range (m - 1), (κ / ((N : ℝ) - 1)) from by
      rw [Finset.prod_const, Finset.card_range]]
    have hrw1 : 1 - κ * ((N : ℝ) + (-1))⁻¹ = 1 - κ / ((N : ℝ) - 1) := by ring
    have hrw2 : (∏ k ∈ Finset.range (m - 1),
          κ * ((-((k + 1 : ℕ) : ℝ) + 1 * (N : ℝ)) / (-1 + 1 * (N : ℝ)))) =
        (∏ k ∈ Finset.range (m - 1), ((N : ℝ) - ((k + 1 : ℕ) : ℝ))) *
          (∏ _ ∈ Finset.range (m - 1), (κ / ((N : ℝ) - 1))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [show (-1 + 1 * (N : ℝ)) = (N : ℝ) - 1 by ring]
      field_simp [hN1]; ring
    rw [hrw1, hrw2]; field_simp [hN0]
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun N : ℕ ↦ 1 - κ * ((N : ℝ) + (-1))⁻¹) atTop (𝓝 (1 - κ * 0)) := by
    refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
    have ht := (tendsto_mul_add_inv_atTop_nhds_zero 1 (-1) one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_mul] using ht
  have h2 : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range (m - 1),
      κ * ((-((k + 1 : ℕ) : ℝ) + 1 * (N : ℝ)) / (-1 + 1 * (N : ℝ))))
      atTop (𝓝 (∏ _ ∈ Finset.range (m - 1), κ * 1)) :=
    tendsto_finsetProd _ fun k _ ↦ tendsto_const_nhds.mul (tendsto_sub_div_sub_one (k + 1))
  simpa using h1.mul h2

/-- **ER vanishing cycle-to-triple ratio (footnote 1 / `\cite{Note1}`)**: for `1 ≤ m` and `κ ≠ 0`,
`lim_{N → ∞} L(N) / (L(N) + C(N)) = 0`. -/
theorem tendsto_erExpectedCycleCount_ratio (m : ℕ) (hm : 1 ≤ m) {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun N : ℕ ↦
        erExpectedCycleCount m κ N / (erExpectedCycleCount m κ N + erExpectedChainCount m κ N))
      atTop (𝓝 0) := by
  have hLdiv : Tendsto (fun N : ℕ ↦ erExpectedCycleCount m κ N / (N : ℝ)) atTop (𝓝 0) := by
    have ht := (tendsto_erExpectedCycleCount m κ).mul tendsto_inv_atTop_nhds_zero_nat
    simpa only [mul_zero, div_eq_mul_inv] using ht
  have hev : (fun N : ℕ ↦ (erExpectedCycleCount m κ N / (N : ℝ)) /
        (erExpectedCycleCount m κ N / (N : ℝ) + erExpectedChainCount m κ N / (N : ℝ))) =ᶠ[atTop]
      (fun N : ℕ ↦ erExpectedCycleCount m κ N /
        (erExpectedCycleCount m κ N + erExpectedChainCount m κ N)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  refine Tendsto.congr' hev ?_
  have hquot : Tendsto (fun N : ℕ ↦ (erExpectedCycleCount m κ N / (N : ℝ)) /
      (erExpectedCycleCount m κ N / (N : ℝ) + erExpectedChainCount m κ N / (N : ℝ)))
      atTop (𝓝 (0 / (0 + κ ^ (m - 1)))) :=
    hLdiv.div (hLdiv.add (tendsto_erExpectedChainCount_div m hm κ))
      (by simp [pow_ne_zero (m - 1) hκ])
  simpa only [zero_div] using hquot

/-- **Example 2 (`d = 0` triangle MF1 closure)**: `⟨[[abc^△]]⟩ = ⟨[[a]]⟩⟨[[b]]⟩⟨[[c]]⟩`. -/
theorem triangle_mf1_normMotif_closure {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) {P : (V → Fin n) → ℝ} (hP : IsProbDist P)
    (hHom : IsSpatiallyHomogeneous G P 3) (hocc : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 3)))
    (hGM : ∀ ι : Fin 3 ↪ V, graphOccursAt G (⊤ : SimpleGraph (Fin 3)) ι →
      IsGlobalMarkov ((⊤ : SimpleGraph (Fin 3)).graphPower 0)
        (configCondIndep (isProbDist_motifMarginalLaw hP ι))) (a b c : Fin n) :
    let exp := fun {m : ℕ} (M : Motif m n) ↦ ∑ X : V → Fin n, P X * normMotifCount G X M
    exp (triangleMotif a b c) = exp (nodeMotif a) * exp (nodeMotif b) * exp (nodeMotif c) := by
  classical
  obtain ⟨ι₀, hι₀⟩ := exists_graphOccursAt_of_pos hocc
  have hGM0 := hGM ι₀ hι₀; rw [SimpleGraph.graphPower_zero] at hGM0
  have hbot : ∀ A B : Set (Fin 3), Disjoint A B → (⊥ : SimpleGraph (Fin 3)).Separates A B ∅ := by
    intro A B hAB _ ha _ hb p; cases p with
    | nil => exact (Set.disjoint_left.mp hAB ha hb).elim
    | cons hadj _ => exact False.elim hadj
  have hci1 := gm_cyl (isProbDist_motifMarginalLaw hP ι₀) hGM0
    (Set.disjoint_singleton.mpr (by decide)) (Set.disjoint_empty _) (Set.disjoint_empty _)
    (hbot {0} {1} (Set.disjoint_singleton.mpr (by decide))) (triangleMotif a b c).x
  have hci2 := gm_cyl (isProbDist_motifMarginalLaw hP ι₀) hGM0
    (by simp) (Set.disjoint_empty _) (Set.disjoint_empty _)
    (hbot {0, 1} {2} (by simp)) (triangleMotif a b c).x
  have hp_empty : cylinderMarginal (motifMarginalLaw P ι₀) ∅ (triangleMotif a b c).x = 1 := by
    rw [cylinderMarginal_empty, (isProbDist_motifMarginalLaw hP ι₀).sum_eq_one]
  rw [show ({0, 1} : Set (Fin 3)) ∪ {2} ∪ ∅ = Set.univ from by ext q; fin_cases q <;> simp,
    Set.union_empty, Set.union_empty, cylinderMarginal_univ, hp_empty, mul_one] at hci2
  rw [show ({0} : Set (Fin 3)) ∪ {1} ∪ ∅ = {0, 1} from by ext q; fin_cases q <;> simp,
    Set.union_empty, Set.union_empty, hp_empty, mul_one] at hci1
  have hprod : motifMarginalLaw P ι₀ (triangleMotif a b c).x =
      cylinderMarginal (motifMarginalLaw P ι₀) {0} (triangleMotif a b c).x *
        cylinderMarginal (motifMarginalLaw P ι₀) {1} (triangleMotif a b c).x *
        cylinderMarginal (motifMarginalLaw P ι₀) {2} (triangleMotif a b c).x := by
    rw [hci2, hci1]
  rw [motifMarginalLaw_motif_x,
    motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom le_rfl hocc hι₀,
    cyl_single_exp G hHom (by omega) hocc hι₀ 0, cyl_single_exp G hHom (by omega) hocc hι₀ 1,
    cyl_single_exp G hHom (by omega) hocc hι₀ 2] at hprod
  exact hprod

/-- **Repaired `\eqref{eq:MFtria}`**: `[[abc^△]] = [[a]][[b]][[c]] ↔ [abc^△] = [K₃][a][b][c]/[K₁]³`.
-/
theorem triangle_mf1_unnorm_iff {V : Type*} [Fintype V] [Nonempty V] {n : ℕ}
    (G : SimpleGraph V) (X : V → Fin n) (a b c : Fin n)
    (hK3 : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 3))) :
    normMotifCount G X (triangleMotif a b c) =
        normMotifCount G X (nodeMotif a) * normMotifCount G X (nodeMotif b) *
          normMotifCount G X (nodeMotif c) ↔
      (motifCount G X (triangleMotif a b c) : ℝ) =
        (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) *
          (motifCount G X (nodeMotif a) : ℝ) * (motifCount G X (nodeMotif b) : ℝ) *
          (motifCount G X (nodeMotif c) : ℝ) /
          (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) ^ 3 := by
  simp only [normMotifCount_def, triangleMotif_a, nodeMotif_a]
  have h2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) ≠ 0 := by
    rw [unlabeledCount_complete_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor <;> intro h <;> field_simp [(Nat.cast_pos.mpr hK3).ne', h2] at h ⊢ <;> linarith

/-- **Erratum witness for literal `\eqref{eq:MFtria}` (line 1274)** on `K₃` (`X = fun _ ↦ 0`):
`[[000^△]] = 1` mismatches `[K₃][0]³/[K₁]³ = 6`. -/
theorem counterexample_literal_MFtria_complete_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let X : Fin 3 → Fin 2 := fun _ ↦ 0
    let M : Motif 3 2 := triangleMotif 0 0 0
    unlabeledCount G (⊤ : SimpleGraph (Fin 3)) = 6 ∧
      (normMotifCount G X M = normMotifCount G X (nodeMotif 0) ^ 3) ∧
      ((motifCount G X M : ℝ) = (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) *
        (motifCount G X (nodeMotif 0) : ℝ) ^ 3 /
        (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) ^ 3) ∧
      (normMotifCount G X M ≠ (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) *
        (motifCount G X (nodeMotif 0) : ℝ) ^ 3 /
        (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) ^ 3) := by
  classical
  have hK3 : unlabeledCount (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) = 6 := by
    rw [unlabeledCount_def, Finset.filter_eq_self.mpr, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin]; · decide
    · intro ι _; rw [graphOccursAt_iff]; exact fun p q ↦ by simp [ι.injective.eq_iff]
  have hM : motifCount (⊤ : SimpleGraph (Fin 3)) (fun _ : Fin 3 ↦ (0 : Fin 2))
      (triangleMotif 0 0 0) = 6 := by
    rw [motifCount_def, Finset.filter_eq_self.mpr, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin]; · decide
    · intro ι _; rw [motifOccursAt_iff]
      exact ⟨fun p q ↦ by simp [ι.injective.eq_iff], fun p ↦ by fin_cases p <;> rfl⟩
  have h0 : motifCount (⊤ : SimpleGraph (Fin 3)) (fun _ : Fin 3 ↦ (0 : Fin 2))
      (nodeMotif 0) = 3 := by
    rw [motifCount_def, Finset.filter_eq_self.mpr, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin]; · decide
    · intro ι _; rw [motifOccursAt_iff]
      exact ⟨fun p q ↦ by simp [Subsingleton.elim p q], fun _ ↦ rfl⟩
  have hK1 : unlabeledCount (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 1)) = 3 :=
    unlabeledCount_complete_one _
  refine ⟨hK3, ?_, ?_, ?_⟩ <;>
    simp only [normMotifCount_def, triangleMotif_a, nodeMotif_a, hM, hK3, h0, hK1] <;> norm_num

/-- For `K₃` with three `1`-cliques and three singleton overlaps, `consistencyExponent = 0`
(`\eqref{eq:PAtriaN}`). -/
theorem triangle_consistencyExponent_eq_zero :
    let J : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    let L : Fin 3 → Finset (Fin 3) := ![{0}, {1}, {2}]
    ∀ p : Fin 3, consistencyExponent J L p = 0 := fun p ↦ by
  rw [consistencyExponent_def, Fin.sum_univ_three, Fin.sum_univ_three]; fin_cases p <;> decide

/-- **Kirkwood unnormalized triangle closure (`\eqref{eq:PAtria}` from `\eqref{eq:PAtriaN}`)**. -/
theorem triangle_kirkwood_unnorm_iff {V : Type*} [Fintype V] [Nonempty V] {n : ℕ}
    (G : SimpleGraph V) (X : V → Fin n) (a b c : Fin n)
    (hK3 : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 3)))
    (hK2 : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 2)))
    (ha : motifCount G X (nodeMotif a) ≠ 0) (hb : motifCount G X (nodeMotif b) ≠ 0)
    (hc : motifCount G X (nodeMotif c) ≠ 0) :
    normMotifCount G X (triangleMotif a b c) =
        (normMotifCount G X (edgeMotif a b) * normMotifCount G X (edgeMotif b c) *
          normMotifCount G X (edgeMotif c a)) /
          (normMotifCount G X (nodeMotif a) * normMotifCount G X (nodeMotif b) *
            normMotifCount G X (nodeMotif c)) ↔
      (motifCount G X (triangleMotif a b c) : ℝ) =
        (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) *
          ((unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) ^ 3 /
            (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) ^ 3) *
          (((motifCount G X (edgeMotif a b) : ℝ) * (motifCount G X (edgeMotif b c) : ℝ) *
              (motifCount G X (edgeMotif c a) : ℝ)) /
            ((motifCount G X (nodeMotif a) : ℝ) * (motifCount G X (nodeMotif b) : ℝ) *
              (motifCount G X (nodeMotif c) : ℝ))) := by
  simp only [normMotifCount_def, triangleMotif_a, edgeMotif_a, nodeMotif_a]
  have h3 : (unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) ≠ 0 := by
    rw [unlabeledCount_complete_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor <;> intro h <;> field_simp [(Nat.cast_pos.mpr hK3).ne', (Nat.cast_pos.mpr hK2).ne',
    h3, Nat.cast_ne_zero.mpr ha, Nat.cast_ne_zero.mpr hb, Nat.cast_ne_zero.mpr hc] at h ⊢ <;>
    linarith

/-- **Keeling triangle count and clustering formula** for a `κ`-regular graph with
`0 < [K₃] + [P₃]`. -/
theorem keeling_kirkwood_closure {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (κ : ℕ) (hreg : G.IsRegularOfDegree κ)
    (htri_pos : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 3)) +
      unlabeledCount G (SimpleGraph.pathGraph 3)) :
    let φ : ℝ := (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) /
      ((unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) +
        (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ))
    (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) =
        φ * (κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ) ∧
      (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) *
          ((unlabeledCount G (⊤ : SimpleGraph (Fin 1)) : ℝ) ^ 3 /
            (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) ^ 3) =
        ((κ : ℝ) - 1) / (κ : ℝ) ^ 2 * φ * (Fintype.card V : ℝ) := by
  intro φ; have hsum_nat := path3_add_triangle_eq_sum_degree_mul_pred G
  simp_rw [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_nat
  have h2κ : 2 ≤ κ := by
    by_contra hlt
    have h0 : κ * (κ - 1) = 0 := by rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp
    rw [h0, mul_zero] at hsum_nat; omega
  have hN_pos : 0 < Fintype.card V := by
    by_contra h0; have : Fintype.card V = 0 := by omega
    rw [this, zero_mul] at hsum_nat; omega
  have hsum_r : (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) +
      (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) =
      (κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ) := by
    have hc : ((unlabeledCount G (⊤ : SimpleGraph (Fin 3)) +
        unlabeledCount G (SimpleGraph.pathGraph 3) : ℕ) : ℝ) =
        ((κ * (κ - 1) * Fintype.card V : ℕ) : ℝ) := by
      exact_mod_cast (show unlabeledCount G (⊤ : SimpleGraph (Fin 3)) +
        unlabeledCount G (SimpleGraph.pathGraph 3) = κ * (κ - 1) * Fintype.card V by
          rw [add_comm, hsum_nat]; ring)
    push_cast [(by omega : 1 ≤ κ)] at hc; exact hc
  have hden : (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) +
      (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) ≠ 0 := by
    rw [← Nat.cast_add]; exact (Nat.cast_pos.mpr htri_pos).ne'
  have hK3 : (unlabeledCount G (⊤ : SimpleGraph (Fin 3)) : ℝ) =
      φ * (κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ) := by
    rw [show φ * (κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ) =
        φ * ((κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ)) by ring, ← hsum_r]
    dsimp only [φ]; field_simp [hden]
  refine ⟨hK3, ?_⟩
  rw [hK3, unlabeledCount_complete_one, unlabeledCount_complete_two_eq_sum_degree,
    show (∑ v : V, G.degree v) = κ * Fintype.card V from by
      simp_rw [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]]
  push_cast
  field_simp [(Nat.cast_ne_zero.mpr hN_pos.ne' : (Fintype.card V : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (by omega) : (κ : ℝ) ≠ 0)]

/-- `starThreeGraph` is acyclic and `1`-chordal. -/
theorem starThreeGraph_isAcyclic : starThreeGraph.IsAcyclic := by
  intro u c hc; have h3 : 3 ≤ c.length := hc.three_le_length
  have hs0 : ∀ i, i + 1 ≤ c.length → c.getVert i ≠ 1 → c.getVert (i + 1) = 1 := fun i hi hne ↦
    (starThreeGraph_adj.mp (c.adj_getVert_succ hi)).elim (fun h ↦ absurd h.1 hne) And.left
  have hs1 : ∀ i, i + 1 ≤ c.length → c.getVert i = 1 → c.getVert (i + 1) ≠ 1 := fun i hi heq ↦
    (starThreeGraph_adj.mp (c.adj_getVert_succ hi)).elim And.right (fun h ↦ absurd heq h.2)
  by_cases h0 : c.getVert 0 = 1
  · have h2 := hs0 1 (by omega) (hs1 0 (by omega) h0)
    have h02 := hc.getVert_injOn' (by simp) (by simp; omega) (h0.trans h2.symm); omega
  · have h1 := hs0 0 (by omega) h0; have h2 := hs1 1 (by omega) h1
    by_cases hl3 : c.length = 3
    · have h30 : c.getVert 3 = c.getVert 0 := by rw [← hl3, c.getVert_length, c.getVert_zero]
      rcases starThreeGraph_adj.mp (h30 ▸ c.adj_getVert_succ (i := 2) (by omega)) with
        ⟨hc2, _⟩ | ⟨hc0, _⟩
      exacts [h2 hc2, h0 hc0]
    · have h13 := hc.getVert_injOn' (by simp; omega) (by simp; omega)
        (h1.trans (hs0 2 (by omega) h2).symm); omega

theorem isDistChordal_one_starThreeGraph : starThreeGraph.IsDistChordal 1 :=
  (SimpleGraph.isDistChordal_one_iff _).mpr starThreeGraph_isAcyclic.isChordal

private lemma starThree_separates (A B : Finset (Fin 4)) (hA : (1 : Fin 4) ∉ A)
    (hAB : Disjoint A B) :
    starThreeGraph.Separates (A : Set (Fin 4)) (B : Set (Fin 4))
      (({1} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [SimpleGraph.separates_iff]; intro a ha b hb p
  cases p with
  | nil => exact (Finset.disjoint_left.mp hAB ha hb).elim
  | @cons _ w _ hadj q =>
    rcases starThreeGraph_adj.mp hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd (Finset.mem_coe.mp ha) hA
    · exact ⟨1, List.mem_cons_of_mem _ q.start_mem_support, by simp⟩

/-- **Example 3 (`\eqref{eq:clstar1}`)**: on a spatially homogeneous Markov network at `d = 1`
containing `K_{1,3}`, `⟨[[b]]⟩² * ⟨[[abcd^tre]]⟩ = ⟨[[ab]]⟩⟨[[bc]]⟩⟨[[bd]]⟩`. -/
theorem starThree_normMotif_closure {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) {P : (V → Fin n) → ℝ} (hP : IsProbDist P)
    (hHom : IsSpatiallyHomogeneous G P 4) (hocc : 0 < unlabeledCount G starThreeGraph)
    (hGM : ∀ ι : Fin 4 ↪ V, graphOccursAt G starThreeGraph ι →
      IsGlobalMarkov starThreeGraph (configCondIndep (isProbDist_motifMarginalLaw hP ι)))
    (a b c d : Fin n) :
    let exp := fun {m : ℕ} (M : Motif m n) ↦ ∑ X : V → Fin n, P X * normMotifCount G X M
    (exp (nodeMotif b) ^ 2 * exp (starThreeMotif a b c d) =
        exp (edgeMotif a b) * exp (edgeMotif b c) * exp (edgeMotif b d)) ∧
      (exp (nodeMotif b) ≠ 0 → exp (starThreeMotif a b c d) =
        exp (edgeMotif a b) * exp (edgeMotif b c) * exp (edgeMotif b d) /
          exp (nodeMotif b) ^ 2) := by
  classical
  obtain ⟨ι₀, hι₀⟩ := exists_graphOccursAt_of_pos hocc
  have hci1 := gm_cyl (isProbDist_motifMarginalLaw hP ι₀) (hGM ι₀ hι₀)
    (Finset.disjoint_coe.mpr (by decide)) (Finset.disjoint_coe.mpr (by decide))
    (Finset.disjoint_coe.mpr (by decide)) (starThree_separates {0} {2, 3} (by decide) (by decide))
    (starThreeMotif a b c d).x
  have hci2 := gm_cyl (isProbDist_motifMarginalLaw hP ι₀) (hGM ι₀ hι₀)
    (Finset.disjoint_coe.mpr (by decide)) (Finset.disjoint_coe.mpr (by decide))
    (Finset.disjoint_coe.mpr (by decide)) (starThree_separates {2} {3} (by decide) (by decide))
    (starThreeMotif a b c d).x
  simp only [← Finset.coe_union] at hci1 hci2
  rw [show ({0} ∪ {2, 3} ∪ {1} : Finset (Fin 4)) = Finset.univ from by decide,
    Finset.coe_univ, cylinderMarginal_univ,
    show ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} from by decide,
    show ({2, 3} ∪ {1} : Finset (Fin 4)) = {1, 2, 3} from by decide] at hci1
  rw [show ({2} ∪ {3} ∪ {1} : Finset (Fin 4)) = {1, 2, 3} from by decide,
    show ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} from by decide,
    show ({3} ∪ {1} : Finset (Fin 4)) = {1, 3} from by decide] at hci2
  have hmul : motifMarginalLaw P ι₀ (starThreeMotif a b c d).x *
        (cylinderMarginal (motifMarginalLaw P ι₀) (({1} : Finset (Fin 4)) : Set (Fin 4))
          (starThreeMotif a b c d).x) ^ 2 =
      cylinderMarginal (motifMarginalLaw P ι₀) (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
          (starThreeMotif a b c d).x *
        cylinderMarginal (motifMarginalLaw P ι₀) (({1, 2} : Finset (Fin 4)) : Set (Fin 4))
          (starThreeMotif a b c d).x *
        cylinderMarginal (motifMarginalLaw P ι₀) (({1, 3} : Finset (Fin 4)) : Set (Fin 4))
          (starThreeMotif a b c d).x := by
    calc _ = (motifMarginalLaw P ι₀ (starThreeMotif a b c d).x *
          cylinderMarginal (motifMarginalLaw P ι₀) (({1} : Finset (Fin 4)) : Set (Fin 4))
            (starThreeMotif a b c d).x) *
          cylinderMarginal (motifMarginalLaw P ι₀) (({1} : Finset (Fin 4)) : Set (Fin 4))
            (starThreeMotif a b c d).x := by ring
      _ = cylinderMarginal (motifMarginalLaw P ι₀) (({0, 1} : Finset (Fin 4)) : Set (Fin 4))
            (starThreeMotif a b c d).x *
          (cylinderMarginal (motifMarginalLaw P ι₀) (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))
              (starThreeMotif a b c d).x *
            cylinderMarginal (motifMarginalLaw P ι₀) (({1} : Finset (Fin 4)) : Set (Fin 4))
              (starThreeMotif a b c d).x) := by
          rw [hci1]; ring
      _ = _ := by rw [hci2]; ring
  simp only [Finset.coe_insert, Finset.coe_singleton] at hmul
  rw [motifMarginalLaw_motif_x,
    motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom le_rfl hocc hι₀,
    cyl_single_exp G hHom (by omega) hocc hι₀ 1,
    cyl_pair_exp G hHom (by omega) hocc hι₀ (by decide)
      (by rw [starThreeMotif_a, starThreeGraph_adj]; decide),
    cyl_pair_exp G hHom (by omega) hocc hι₀ (by decide)
      (by rw [starThreeMotif_a, starThreeGraph_adj]; decide),
    cyl_pair_exp G hHom (by omega) hocc hι₀ (by decide)
      (by rw [starThreeMotif_a, starThreeGraph_adj]; decide)] at hmul
  exact ⟨(mul_comm _ _).trans hmul, fun hb ↦ eq_div_of_mul_eq (pow_ne_zero 2 hb) hmul⟩

/-- **Ad-hoc `K_{1,3}` 3-clique consistency (`\eqref{eq:clstar2}`)**:
`consistencyExponent` is `1` at the hub `1` and `0` at leaves `0, 2, 3`. -/
theorem starThree_adHoc_consistencyExponent :
    let J : Fin 3 → Finset (Fin 4) := ![{0, 1, 2}, {0, 1, 3}, {1, 2, 3}]
    let L : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {1, 3}]
    (consistencyExponent J L = ![0, 1, 0, 0]) ∧
      ∀ (u : Fin 4 → ℝ), (∀ p, u p ≠ 0) →
        ((u 0 * u 1 * u 2) * (u 0 * u 1 * u 3) * (u 2 * u 1 * u 3) * u 1) /
          ((u 0 * u 1) * (u 1 * u 2) * (u 1 * u 3)) = u 0 * u 1 * u 2 * u 3 := by
  refine ⟨funext fun p ↦ ?_, fun u hu ↦ ?_⟩
  · rw [consistencyExponent_def, Fin.sum_univ_three, Fin.sum_univ_three]; fin_cases p <;> decide
  · field_simp [hu 0, hu 1, hu 2, hu 3]

/-- **Exactness of `\eqref{eq:clstar2}` on `starThreeMarkovDist`** for every `x : Fin 4 → Fin 2`. -/
theorem starThreeMarkovDist_clstar2_exact (x : Fin 4 → Fin 2) :
    let pS := fun S : Finset (Fin 4) ↦ cylinderMarginal starThreeMarkovDist (S : Set (Fin 4)) x
    pS {0, 1, 2} * pS {0, 1, 3} * pS {1, 2, 3} * pS {1} /
        (pS {0, 1} * pS {1, 2} * pS {1, 3}) = starThreeMarkovDist x := by
  classical
  intro pS; have hm := isGlobalMarkov_starThreeMarkovDist
  have hci02 := gm_cyl isProbDist_starThreeMarkovDist hm (Finset.disjoint_coe.mpr (by decide))
    (Finset.disjoint_coe.mpr (by decide)) (Finset.disjoint_coe.mpr (by decide))
    (starThree_separates {0} {2} (by decide) (by decide)) x
  have hci03 := gm_cyl isProbDist_starThreeMarkovDist hm (Finset.disjoint_coe.mpr (by decide))
    (Finset.disjoint_coe.mpr (by decide)) (Finset.disjoint_coe.mpr (by decide))
    (starThree_separates {0} {3} (by decide) (by decide)) x
  have hci12 := gm_cyl isProbDist_starThreeMarkovDist hm (Finset.disjoint_coe.mpr (by decide))
    (Finset.disjoint_coe.mpr (by decide)) (Finset.disjoint_coe.mpr (by decide))
    (starThree_separates {0} {2, 3} (by decide) (by decide)) x
  simp only [← Finset.coe_union, show ({0} ∪ {2} ∪ {1} : Finset (Fin 4)) = {0, 1, 2} from by decide,
    show ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} from by decide,
    show ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} from by decide] at hci02
  simp only [← Finset.coe_union, show ({0} ∪ {3} ∪ {1} : Finset (Fin 4)) = {0, 1, 3} from by decide,
    show ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} from by decide,
    show ({3} ∪ {1} : Finset (Fin 4)) = {1, 3} from by decide] at hci03
  simp only [← Finset.coe_union, show (({0} ∪ {2, 3} ∪ {1} : Finset (Fin 4)) : Set (Fin 4)) =
      Set.univ from by ext i; fin_cases i <;> simp, cylinderMarginal_univ,
    show ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} from by decide,
    show ({2, 3} ∪ {1} : Finset (Fin 4)) = {1, 2, 3} from by decide] at hci12
  have hne : ∀ S : Finset (Fin 4), pS S ≠ 0 :=
    fun S ↦ (cylinderMarginal_pos_of_pos starThreeMarkovDist_pos _ x).ne'
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _))]
  apply mul_right_cancel₀ (hne {1})
  have h02' : pS {0, 1, 2} * pS {1} = pS {0, 1} * pS {1, 2} := hci02
  have h03' : pS {0, 1, 3} * pS {1} = pS {0, 1} * pS {1, 3} := hci03
  have h12' : pS {0, 1} * pS {1, 2, 3} = starThreeMarkovDist x * pS {1} := hci12.symm
  calc pS {0, 1, 2} * pS {0, 1, 3} * pS {1, 2, 3} * pS {1} * pS {1}
      = (pS {0, 1, 2} * pS {1}) * (pS {0, 1, 3} * pS {1}) * pS {1, 2, 3} := by ring
    _ = (pS {0, 1} * pS {1, 2}) * (pS {0, 1} * pS {1, 3}) * pS {1, 2, 3} := by rw [h02', h03']
    _ = (pS {0, 1} * pS {1, 2, 3}) * (pS {0, 1} * pS {1, 2} * pS {1, 3}) := by ring
    _ = starThreeMarkovDist x * (pS {0, 1} * pS {1, 2} * pS {1, 3}) * pS {1} := by rw [h12']; ring

end ClosureExamples

end Papers.arxiv_2111_07643
