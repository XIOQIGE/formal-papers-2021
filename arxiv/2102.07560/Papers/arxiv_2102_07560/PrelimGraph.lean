module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.UnitGainLaplacian

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Gain Laplacian Quadratic Forms, Average 2-Degrees, and Largest Eigenvalue Bounds

Formalizes the graph-theoretic preliminaries from Section 2 (`\label{sec:prelim}`,
`lines 128–156`) of M. Rajesh Kannan, Navish Kumar, and Shivaramakrishna Pragada,
*Bounds for the extremal eigenvalues of gain Laplacian matrices*
(`Extremal-eig-lap-03-05.tex`, `arXiv:2102.07560`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Walk-reversal real part and eq. `(2.1)` (`\label{eq: switching equi}`)**:
  `re_walkGain_reverse`, `adjMatrix_switch`, `isSwitchingEquiv_iff_adjMatrix_conj`.
- **Lemma 2.1 (`\label{lemma:unorm hermitian}`) & Remark 2.1 (`lines 138–146`)**:
  `edgeDiffNormSq`, `edgeDiffNormSq_def`, `edgeDiffNormSq_mk_of_adj`,
  `edgeDiffNormSq_mk_of_not_adj`, `edgeDiffNormSq_mk_eq_adjMatrix`, `edgeDiffNormSq_nonneg`,
  `re_dotProduct_star_lapMatrix_mulVec_edgeFinset`,
  `dotProduct_star_lapMatrix_mulVec_edgeFinset`,
  `re_dotProduct_star_lapMatrix_mulVec_lt`, `dotProduct_star_lapMatrix_mulVec_lt`.
- **Average $2$-degree and adjacent pairs**:
  `avgTwoDegree`, `avgTwoDegree_def`, `avgTwoDegree_nonneg`,
  `avgTwoDegree_eq_zero_of_degree_eq_zero`, `one_le_avgTwoDegree`, `avgTwoDegree_pos`,
  `avgTwoDegree_le_maxDegree`, `degree_mul_avgTwoDegree`, `degree_mul_degree_add_avgTwoDegree`,
  `avgTwoDegree_eq_of_isRegularOfDegree`, `adjPairs`, `adjPairs_def`, `mem_adjPairs`,
  `adjPairs_nonempty_of_edgeFinset`.
- **Theorem 2.2 (`\label{theorem:upperbounds-beta_n}`)**:
  `signlessLapSpectralRadius_le_two_mul_maxDegree`,
  `signlessLapSpectralRadius_le_sup'_degree_add_avgTwoDegree`,
  `signlessLapSpectralRadius_le_sup'_degree_add_degree`,
  `signlessLapSpectralRadius_le_sup'_weighted_avgTwoDegree`,
  `maxLapEigenvalue_le_two_mul_maxDegree`,
  `maxLapEigenvalue_le_sup'_degree_add_avgTwoDegree`,
  `maxLapEigenvalue_le_sup'_degree_add_degree`,
  `maxLapEigenvalue_le_sup'_weighted_avgTwoDegree`,
  `isSwitchingEquiv_negOne_of_eq_two_mul_maxDegree`,
  `isSwitchingEquiv_negOne_of_eq_sup'_degree_add_avgTwoDegree`,
  `isSwitchingEquiv_negOne_of_eq_sup'_degree_add_degree`,
  `isSwitchingEquiv_negOne_of_eq_sup'_weighted_avgTwoDegree`.

## Source correspondence

Corresponds to `Extremal-eig-lap-03-05.tex`, Section 2
(`\label{sec:prelim}`, `lines 128–156`):
- Cycle orientation real-part invariance (`line 129`) and eq. `(2.1)` (`\label{eq: switching equi}`,
  `lines 131–135`): `re_walkGain_reverse`, `adjMatrix_switch`,
  `isSwitchingEquiv_iff_adjMatrix_conj`.
- Lemma 2.1 (`\label{lemma:unorm hermitian}`, `lines 138–143`) and Remark 2.1 (`lines 144–146`):
  `re_dotProduct_star_lapMatrix_mulVec_edgeFinset`,
  `dotProduct_star_lapMatrix_mulVec_edgeFinset`,
  `re_dotProduct_star_lapMatrix_mulVec_lt`, `dotProduct_star_lapMatrix_mulVec_lt`.
- Theorem 2.2 (`\label{theorem:upperbounds-beta_n}`, `lines 147–156`):
  `avgTwoDegree`, `maxLapEigenvalue_le_two_mul_maxDegree`,
  `maxLapEigenvalue_le_sup'_degree_add_avgTwoDegree`,
  `maxLapEigenvalue_le_sup'_degree_add_degree`,
  `maxLapEigenvalue_le_sup'_weighted_avgTwoDegree`, and connected equality necessity
  `isSwitchingEquiv_negOne_of_eq_*`.

## Formalization notes

- In Theorem 2.2 (`\label{theorem:upperbounds-beta_n}`, `line 155`), the biconditional equality
  claim `Φ ~ (G, -)` holds in the forward direction (equality implies `Φ ~ (G, -)` when `G` is
  connected), whereas the converse fails on connected non-regular graphs such as `(P_4, -)`,
  where `q(P_4) = 2 + √2 < 7 / 2` is strictly smaller than all four upper bounds (i)–(iv).
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2102_07560

open SimpleGraph SimpleGraph.UnitGain

/-! ### 1. Quadratic Form of the Gain Laplacian -/

section QuadraticForm

variable {V : Type*} {G : SimpleGraph V}

private lemma norm_sub_ofAdj_sq_symm (φ : G.UnitGain) (x : V → ℂ) {u v : V} (h : G.Adj u v) :
    ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 = ‖x v - (φ.ofAdj h.symm : ℂ) * x u‖ ^ 2 := by
  have hmul : (φ.ofAdj h : ℂ) * (φ.ofAdj h.symm : ℂ) = 1 := by
    have hc : φ.ofAdj h * φ.ofAdj h.symm = 1 := by rw [UnitGain.ofAdj_symm φ h, mul_inv_cancel]
    calc (φ.ofAdj h : ℂ) * (φ.ofAdj h.symm : ℂ)
        = ((φ.ofAdj h * φ.ofAdj h.symm : Circle) : ℂ) := (Circle.coe_mul _ _).symm
      _ = ((1 : Circle) : ℂ) := congrArg ((↑) : Circle → ℂ) hc
      _ = 1 := Circle.coe_one
  have hid : x u - (φ.ofAdj h : ℂ) * x v =
      -((φ.ofAdj h : ℂ) * (x v - (φ.ofAdj h.symm : ℂ) * x u)) := by
    calc
      x u - (φ.ofAdj h : ℂ) * x v
          = ((φ.ofAdj h : ℂ) * (φ.ofAdj h.symm : ℂ)) * x u - (φ.ofAdj h : ℂ) * x v := by
            rw [hmul, one_mul]
      _ = -((φ.ofAdj h : ℂ) * (x v - (φ.ofAdj h.symm : ℂ) * x u)) := by ring
  rw [hid, norm_neg, norm_mul, Circle.norm_coe, one_mul]

/-- Edge energy contribution `‖x u - φ(u, v) x v‖ ^ 2` on an undirected pair `s(u, v) : Sym2 V`
(evaluating to `0` when `u` and `v` are not adjacent). -/
noncomputable def edgeDiffNormSq [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) :
    Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0, by
    intro u v
    by_cases h : G.Adj u v
    · simp only [h, h.symm, ↓reduceDIte]
      exact norm_sub_ofAdj_sq_symm φ x h
    · have h' : ¬ G.Adj v u := fun hadj ↦ h hadj.symm
      simp only [h, h', ↓reduceDIte]⟩

/-- Definitional expansion of `edgeDiffNormSq`. -/
theorem edgeDiffNormSq_def [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) (e : Sym2 V) :
    edgeDiffNormSq φ x e =
      Sym2.lift ⟨fun u v ↦ if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0, by
        intro u v
        by_cases h : G.Adj u v
        · simp only [h, h.symm, ↓reduceDIte]
          exact norm_sub_ofAdj_sq_symm φ x h
        · have h' : ¬ G.Adj v u := fun hadj ↦ h hadj.symm
          simp only [h, h', ↓reduceDIte]⟩ e := by
  rfl

/-- Evaluation of `edgeDiffNormSq` on an adjacent vertex pair `s(u, v)`. -/
@[simp, grind =]
theorem edgeDiffNormSq_mk_of_adj [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) {u v : V}
    (h : G.Adj u v) :
    edgeDiffNormSq φ x s(u, v) = ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 := by
  rw [edgeDiffNormSq_def, Sym2.lift_mk]
  simp only [h, ↓reduceDIte]

/-- Evaluation of `edgeDiffNormSq` on a non-adjacent vertex pair `s(u, v)`. -/
@[simp, grind =]
theorem edgeDiffNormSq_mk_of_not_adj [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) {u v : V}
    (h : ¬ G.Adj u v) :
    edgeDiffNormSq φ x s(u, v) = 0 := by
  rw [edgeDiffNormSq_def, Sym2.lift_mk]
  simp only [h, ↓reduceDIte]

/-- Evaluation of `edgeDiffNormSq` on an adjacent pair `s(u, v)` in terms of `φ.adjMatrix`. -/
theorem edgeDiffNormSq_mk_eq_adjMatrix [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) {u v : V}
    (h : G.Adj u v) :
    edgeDiffNormSq φ x s(u, v) = ‖x u - φ.adjMatrix u v * x v‖ ^ 2 := by
  rw [edgeDiffNormSq_mk_of_adj φ x h, φ.adjMatrix_apply_of_adj h]

/-- Nonnegativity of `edgeDiffNormSq`. -/
theorem edgeDiffNormSq_nonneg [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) (e : Sym2 V) :
    0 ≤ edgeDiffNormSq φ x e := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases h : G.Adj u v
    · rw [edgeDiffNormSq_mk_of_adj φ x h]
      positivity
    · rw [edgeDiffNormSq_mk_of_not_adj φ x h]

private lemma sum_adj_sym2_eq_two_mul_sum_edgeFinset [Fintype V]
    [DecidableRel G.Adj] (F : Sym2 V → ℝ) :
    (∑ u : V, ∑ v : V, if G.Adj u v then F s(u, v) else 0) =
      2 * ∑ e ∈ G.edgeFinset, F e := by
  classical
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then F s(u, v) else 0) = ∑ d : G.Dart, F d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    refine Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
      (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩
    · intro p _; exact Finset.mem_univ _
    · intro d _; cases d; rfl
    · intro p _; rfl
    · intro d _; rfl
  have h2 : (∑ d : G.Dart, F d.edge) = 2 * ∑ e ∈ G.edgeFinset, F e := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
      (t := G.edgeFinset) (g := SimpleGraph.Dart.edge)
      (fun d _ ↦ (G.mem_edgeFinset).mpr d.edge_mem) (fun d ↦ F d.edge)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases e with ⟨u, v⟩
    have huv : G.Adj u v := (G.mem_edgeFinset).mp he
    let d₀ : G.Dart := ⟨(u, v), huv⟩
    have hset : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact SimpleGraph.dart_edge_eq_iff d d₀
    rw [hset, Finset.sum_pair d₀.symm_ne.symm]
    change F d₀.edge + F d₀.symm.edge = 2 * F s(u, v)
    rw [SimpleGraph.Dart.edge_symm]
    change F s(u, v) + F s(u, v) = 2 * F s(u, v)
    ring
  exact h1.trans h2

/-- Real part of the gain Laplacian quadratic form expressed as a sum over `G.edgeFinset`. -/
theorem re_dotProduct_star_lapMatrix_mulVec_edgeFinset [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) :
    (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)).re = ∑ e ∈ G.edgeFinset, edgeDiffNormSq φ x e := by
  rw [φ.re_dotProduct_star_lapMatrix_mulVec x]
  have hsum :
      (∑ u : V, ∑ v : V, if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then edgeDiffNormSq φ x s(u, v) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with h
    · rw [edgeDiffNormSq_mk_of_adj φ x h]
    · rfl
  rw [hsum, sum_adj_sym2_eq_two_mul_sum_edgeFinset]
  ring

/-- Complex identity for the gain Laplacian quadratic form as a cast real sum over
`G.edgeFinset`. -/
theorem dotProduct_star_lapMatrix_mulVec_edgeFinset [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) :
    star x ⬝ᵥ (φ.lapMatrix *ᵥ x) =
      ((∑ e ∈ G.edgeFinset, edgeDiffNormSq φ x e : ℝ) : ℂ) := by
  rw [φ.dotProduct_star_lapMatrix_mulVec_eq x]
  have hre :
      (∑ u : V, ∑ v : V, if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) / 2 =
        ∑ e ∈ G.edgeFinset, edgeDiffNormSq φ x e := by
    rw [← φ.re_dotProduct_star_lapMatrix_mulVec x,
      re_dotProduct_star_lapMatrix_mulVec_edgeFinset φ x]
  rw [hre]

/-- Real part of the gain Laplacian quadratic form summed over ordered adjacent pairs `i < j`. -/
theorem re_dotProduct_star_lapMatrix_mulVec_lt [Fintype V] [DecidableEq V] [LinearOrder V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) :
    (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)).re =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
        ‖x i - φ.adjMatrix i j * x j‖ ^ 2 := by
  rw [φ.re_dotProduct_star_lapMatrix_mulVec x]
  have hsplit :
      (∑ i : V, ∑ j : V, if h : G.Adj i j then ‖x i - (φ.ofAdj h : ℂ) * x j‖ ^ 2 else 0) =
        2 * ∑ i : V, ∑ j : V,
          if i < j ∧ G.Adj i j then ‖x i - φ.adjMatrix i j * x j‖ ^ 2 else 0 := by
    have hpt : ∀ i j : V,
        (if h : G.Adj i j then ‖x i - (φ.ofAdj h : ℂ) * x j‖ ^ 2 else 0) =
          (if i < j ∧ G.Adj i j then ‖x i - φ.adjMatrix i j * x j‖ ^ 2 else 0) +
          (if j < i ∧ G.Adj j i then ‖x j - φ.adjMatrix j i * x i‖ ^ 2 else 0) := by
      intro i j
      by_cases h : G.Adj i j
      · rcases lt_trichotomy i j with hij | rfl | hji
        · have hnot : ¬ (j < i ∧ G.Adj j i) := fun h' ↦ (lt_asymm hij h'.1)
          simp only [h, hij, true_and, hnot, ↓reduceDIte, ↓reduceIte, add_zero,
            φ.adjMatrix_apply_of_adj h]
        · exact absurd rfl h.ne
        · have hij : ¬ i < j := lt_asymm hji
          simp only [h, h.symm, hji, hij, false_and, true_and, ↓reduceDIte, ↓reduceIte, zero_add,
            φ.adjMatrix_apply_of_adj h.symm]
          exact norm_sub_ofAdj_sq_symm φ x h
      · have h' : ¬ G.Adj j i := fun hadj ↦ h hadj.symm
        simp only [h, h', and_false, ↓reduceDIte, ↓reduceIte, add_zero]
    have hsum :
        (∑ i : V, ∑ j : V, if h : G.Adj i j then ‖x i - (φ.ofAdj h : ℂ) * x j‖ ^ 2 else 0) =
          (∑ i : V, ∑ j : V,
            if i < j ∧ G.Adj i j then ‖x i - φ.adjMatrix i j * x j‖ ^ 2 else 0) +
          (∑ i : V, ∑ j : V,
            if j < i ∧ G.Adj j i then ‖x j - φ.adjMatrix j i * x i‖ ^ 2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
    rw [hsum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ if j < i ∧ G.Adj j i then ‖x j - φ.adjMatrix j i * x i‖ ^ 2 else 0),
      two_mul]
  rw [hsplit]
  have hfilt :
      (∑ i : V, ∑ j : V,
        if i < j ∧ G.Adj i j then ‖x i - φ.adjMatrix i j * x j‖ ^ 2 else 0) =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
        ‖x i - φ.adjMatrix i j * x j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← Finset.sum_filter]
  rw [hfilt]
  ring

/-- Complex identity for the gain Laplacian quadratic form summed over ordered adjacent pairs
`i < j`. -/
theorem dotProduct_star_lapMatrix_mulVec_lt [Fintype V] [DecidableEq V] [LinearOrder V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (x : V → ℂ) :
    star x ⬝ᵥ (φ.lapMatrix *ᵥ x) =
      ((∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
        ‖x i - φ.adjMatrix i j * x j‖ ^ 2 : ℝ) : ℂ) := by
  rw [φ.dotProduct_star_lapMatrix_mulVec_eq x]
  have hre := re_dotProduct_star_lapMatrix_mulVec_lt φ x
  rw [φ.re_dotProduct_star_lapMatrix_mulVec x] at hre
  rw [hre]

end QuadraticForm

/-! ### 2. Average 2-Degree, Adjacent Pairs, and Upper Bounds on the Largest Eigenvalue -/

section AvgTwoDegree

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The average $2$-degree of a vertex `v` in a finite simple graph `G`:
`(∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ)`
(evaluating to `0` by totalized real division when `G.degree v = 0`). -/
noncomputable def avgTwoDegree (v : V) : ℝ :=
  (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ)

/-- Definitional expansion of `avgTwoDegree`. -/
theorem avgTwoDegree_def (v : V) :
    avgTwoDegree G v = (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ) := by
  rfl

/-- Nonnegativity of `avgTwoDegree`. -/
theorem avgTwoDegree_nonneg (v : V) : 0 ≤ avgTwoDegree G v := by
  rw [avgTwoDegree_def]
  positivity

/-- When a vertex has degree `0`, its average $2$-degree is `0`. -/
theorem avgTwoDegree_eq_zero_of_degree_eq_zero {v : V} (hv : G.degree v = 0) :
    avgTwoDegree G v = 0 := by
  rw [avgTwoDegree_def, hv, Nat.cast_zero, div_zero]

/-- For a vertex of positive degree, its average $2$-degree is at least `1`. -/
theorem one_le_avgTwoDegree {v : V} (hv : 0 < G.degree v) : 1 ≤ avgTwoDegree G v := by
  rw [avgTwoDegree_def, one_le_div (Nat.cast_pos.mpr hv)]
  have hsum : (G.degree v : ℝ) = ∑ _ ∈ G.neighborFinset v, (1 : ℝ) := by
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  rw [hsum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
  have hu_pos : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
  exact_mod_cast hu_pos

/-- Positivity of `avgTwoDegree` at a vertex of positive degree. -/
theorem avgTwoDegree_pos {v : V} (hv : 0 < G.degree v) : 0 < avgTwoDegree G v :=
  lt_of_lt_of_le zero_lt_one (one_le_avgTwoDegree G hv)

/-- Every vertex's average $2$-degree is at most the maximum degree of `G`. -/
theorem avgTwoDegree_le_maxDegree (v : V) : avgTwoDegree G v ≤ G.maxDegree := by
  by_cases hv : 0 < G.degree v
  · rw [avgTwoDegree_def, div_le_iff₀ (Nat.cast_pos.mpr hv)]
    calc
      ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)
          ≤ ∑ _ ∈ G.neighborFinset v, (G.maxDegree : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree u)
      _ = (G.maxDegree : ℝ) * (G.degree v : ℝ) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  · have hv0 : G.degree v = 0 := Nat.eq_zero_of_not_pos hv
    rw [avgTwoDegree_eq_zero_of_degree_eq_zero G hv0]
    exact Nat.cast_nonneg _

/-- Multiplication identity `(G.degree v : ℝ) * avgTwoDegree G v = ∑ u ∈ N(v), d_u`,
valid unconditionally for all vertices `v`. -/
theorem degree_mul_avgTwoDegree (v : V) :
    (G.degree v : ℝ) * avgTwoDegree G v = ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
  by_cases hv : 0 < G.degree v
  · rw [avgTwoDegree_def, mul_div_cancel₀ _ (Nat.cast_pos.mpr hv).ne']
  · have hv0 : G.degree v = 0 := Nat.eq_zero_of_not_pos hv
    have hN : G.neighborFinset v = ∅ :=
      Finset.card_eq_zero.mp (by rwa [G.card_neighborFinset_eq_degree])
    rw [hv0, Nat.cast_zero, zero_mul, hN, Finset.sum_empty]

/-- Unconditional neighbor-sum identity `d_v * (d_v + m_v) = ∑ u ∈ N(v), (d_v + d_u)`. -/
theorem degree_mul_degree_add_avgTwoDegree (v : V) :
    (G.degree v : ℝ) * ((G.degree v : ℝ) + avgTwoDegree G v) =
      ∑ u ∈ G.neighborFinset v, ((G.degree v : ℝ) + (G.degree u : ℝ)) := by
  rw [mul_add, degree_mul_avgTwoDegree G v, Finset.sum_add_distrib, Finset.sum_const,
    G.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- On a `d`-regular graph with `0 < d`, every vertex has average $2$-degree equal to `d`. -/
theorem avgTwoDegree_eq_of_isRegularOfDegree {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d) (v : V) :
    avgTwoDegree G v = d := by
  rw [avgTwoDegree_def, hd.degree_eq v]
  have hsum : ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) = (d : ℝ) * (d : ℝ) := by
    calc
      ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)
          = ∑ _ ∈ G.neighborFinset v, (d : ℝ) :=
            Finset.sum_congr rfl fun u _ ↦ by rw [hd.degree_eq u]
      _ = (d : ℝ) * (d : ℝ) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hd.degree_eq v, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hd_pos).ne']

/-- Finset of ordered adjacent vertex pairs `(u, v)` of a finite simple graph `G`. -/
def adjPairs : Finset (V × V) :=
  Finset.univ.filter fun p ↦ G.Adj p.1 p.2

/-- Definitional expansion of `adjPairs`. -/
theorem adjPairs_def : adjPairs G = Finset.univ.filter fun p ↦ G.Adj p.1 p.2 := by
  rfl

/-- Membership characterization for `adjPairs`. -/
@[simp, grind =]
theorem mem_adjPairs {p : V × V} : p ∈ adjPairs G ↔ G.Adj p.1 p.2 := by
  simp [adjPairs_def]

/-- Nonemptiness of `G.edgeFinset` implies nonemptiness of `adjPairs G`. -/
theorem adjPairs_nonempty_of_edgeFinset (he : G.edgeFinset.Nonempty) : (adjPairs G).Nonempty := by
  obtain ⟨e, he_mem⟩ := he
  rcases e with ⟨u, v⟩
  exact ⟨(u, v), (mem_adjPairs G).mpr ((G.mem_edgeFinset).mp he_mem)⟩

end AvgTwoDegree

section SignlessUpperBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma signlessLapSpectralRadius_pos_of_edgeFinset_nonempty
    (he : G.edgeFinset.Nonempty) : 0 < G.signlessLapSpectralRadius := by
  classical
  obtain ⟨e, he_mem⟩ := he
  rcases e with ⟨a, b⟩
  have hab : G.Adj a b := (G.mem_edgeFinset).mp he_mem
  have ha_deg : 0 < G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
  let δ : V → ℝ := Pi.single a 1
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by
    have := congrFun h0 a
    simp [δ] at this
  have hδ1 : δ ⬝ᵥ δ = 1 := by
    simp [δ, dotProduct, Pi.single_apply]
  have hQδ : δ ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ δ) = (G.degree a : ℝ) := by
    simp [δ, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdeg_le : (G.degree a : ℝ) ≤ G.signlessLapSpectralRadius := by
    refine G.le_signlessLapSpectralRadius_of_dotProduct_mulVec hδ_ne ?_
    rw [hδ1, hQδ, mul_one]
  exact lt_of_lt_of_le (Nat.cast_pos.mpr ha_deg) hdeg_le

/-- Degree bound for the signless Laplacian spectral radius: `q(G) ≤ 2 Δ(G)`. -/
theorem signlessLapSpectralRadius_le_two_mul_maxDegree :
    G.signlessLapSpectralRadius ≤ 2 * (G.maxDegree : ℝ) := by
  by_cases he : G.edgeFinset.Nonempty
  · obtain ⟨v, _, hmer⟩ := G.exists_pos_degree_signlessLapSpectralRadius_le_degree_add_avg he
    have hdeg : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
    have havg : avgTwoDegree G v ≤ G.maxDegree := avgTwoDegree_le_maxDegree G v
    rw [← avgTwoDegree_def G v] at hmer
    linarith
  · have hbot : G = ⊥ := G.edgeFinset_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he)
    subst hbot
    rw [signlessLapSpectralRadius_bot]
    positivity

/-- Edge-wise `(degree + avgTwoDegree)` bound for the signless Laplacian spectral radius. -/
theorem signlessLapSpectralRadius_le_sup'_degree_add_avgTwoDegree (he : G.edgeFinset.Nonempty) :
    G.signlessLapSpectralRadius ≤
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ (G.degree p.1 : ℝ) + avgTwoDegree G p.1 := by
  obtain ⟨v, hv, hmer⟩ := G.exists_pos_degree_signlessLapSpectralRadius_le_degree_add_avg he
  have hNv : (G.neighborFinset v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have := G.card_neighborFinset_eq_degree v
    rw [h0, Finset.card_empty] at this
    omega
  obtain ⟨w, hw⟩ := hNv
  have hvw : (v, w) ∈ adjPairs G := (mem_adjPairs G).mpr ((G.mem_neighborFinset v w).mp hw)
  rw [← avgTwoDegree_def G v] at hmer
  exact hmer.trans (Finset.le_sup' (fun p : V × V ↦ (G.degree p.1 : ℝ) + avgTwoDegree G p.1) hvw)

/-- Edge-wise degree-sum bound for the signless Laplacian spectral radius:
`q(G) ≤ max_{u ~ v} (d_u + d_v)`. -/
theorem signlessLapSpectralRadius_le_sup'_degree_add_degree (he : G.edgeFinset.Nonempty) :
    G.signlessLapSpectralRadius ≤
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ (G.degree p.1 : ℝ) + (G.degree p.2 : ℝ) := by
  classical
  obtain ⟨p₀, _⟩ := adjPairs_nonempty_of_edgeFinset G he
  have : Nonempty V := ⟨p₀.1⟩
  have hq_pos : 0 < G.signlessLapSpectralRadius :=
    signlessLapSpectralRadius_pos_of_edgeFinset_nonempty G he
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hxu_pos : 0 < x u := by
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    obtain ⟨w, hw_ne⟩ := Function.ne_iff.mp hx_ne
    have hw_pos : 0 < x w := (hx_nn w).lt_of_ne' hw_ne
    exact hw_pos.trans_le (hu_max w (Finset.mem_univ w))
  have hNu : (G.neighborFinset u).Nonempty := by
    by_contra hnu
    rw [Finset.not_nonempty_iff_eq_empty] at hnu
    have hdeg0 : G.degree u = 0 := by rw [← G.card_neighborFinset_eq_degree, hnu, Finset.card_empty]
    have hrow := congrFun heig u
    rw [G.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hdeg0, Nat.cast_zero,
      zero_mul, hnu, Finset.sum_empty, add_zero] at hrow
    have h0 : x u = 0 := (mul_eq_zero.mp hrow.symm).resolve_left hq_pos.ne'
    exact hxu_pos.ne' h0
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image (G.neighborFinset u) x hNu
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv_mem
  have hqu : G.signlessLapSpectralRadius * x u ≤ (G.degree u : ℝ) * (x u + x v) := by
    have hrow := congrFun heig u
    rw [G.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hsum : ∑ k ∈ G.neighborFinset u, x k ≤ (G.degree u : ℝ) * x v := by
      calc
        ∑ k ∈ G.neighborFinset u, x k ≤ ∑ _ ∈ G.neighborFinset u, x v :=
          Finset.sum_le_sum fun k hk ↦ hv_max k hk
        _ = (G.degree u : ℝ) * x v := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [← hrow, mul_add]
    exact add_le_add le_rfl hsum
  have hqv : G.signlessLapSpectralRadius * x v ≤ (G.degree v : ℝ) * (x u + x v) := by
    have hrow := congrFun heig v
    rw [G.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hsum : ∑ k ∈ G.neighborFinset v, x k ≤ (G.degree v : ℝ) * x u := by
      calc
        ∑ k ∈ G.neighborFinset v, x k ≤ ∑ _ ∈ G.neighborFinset v, x u :=
          Finset.sum_le_sum fun k _ ↦ hu_max k (Finset.mem_univ k)
        _ = (G.degree v : ℝ) * x u := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [← hrow, add_comm (x u) (x v), mul_add]
    exact add_le_add le_rfl hsum
  have hxuv_pos : 0 < x u + x v := add_pos_of_pos_of_nonneg hxu_pos (hx_nn v)
  have hadd : G.signlessLapSpectralRadius * (x u + x v) ≤
      ((G.degree u : ℝ) + (G.degree v : ℝ)) * (x u + x v) := by
    rw [mul_add, add_mul]
    exact add_le_add hqu hqv
  have hle : G.signlessLapSpectralRadius ≤ (G.degree u : ℝ) + (G.degree v : ℝ) :=
    le_of_mul_le_mul_right hadd hxuv_pos
  exact hle.trans (Finset.le_sup' (fun p : V × V ↦ (G.degree p.1 : ℝ) + (G.degree p.2 : ℝ))
    ((mem_adjPairs G (p := (u, v))).mpr huv))

/-- Weighted average $2$-degree bound for the signless Laplacian spectral radius. -/
theorem signlessLapSpectralRadius_le_sup'_weighted_avgTwoDegree (he : G.edgeFinset.Nonempty) :
    G.signlessLapSpectralRadius ≤
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ ((G.degree p.1 : ℝ) * ((G.degree p.1 : ℝ) + avgTwoDegree G p.1) +
            (G.degree p.2 : ℝ) * ((G.degree p.2 : ℝ) + avgTwoDegree G p.2)) /
          ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ)) := by
  classical
  obtain ⟨p₀, _⟩ := adjPairs_nonempty_of_edgeFinset G he
  have : Nonempty V := ⟨p₀.1⟩
  have hq_pos : 0 < G.signlessLapSpectralRadius :=
    signlessLapSpectralRadius_pos_of_edgeFinset_nonempty G he
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  let ratio : V × V → ℝ := fun p ↦ (x p.1 + x p.2) / ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ))
  obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ :=
    Finset.exists_max_image (adjPairs G) ratio (adjPairs_nonempty_of_edgeFinset G he)
  have huv : G.Adj u v := (mem_adjPairs G).mp huv_mem
  have hdeg_pos_of_adj : ∀ {a b : V}, G.Adj a b → (0 : ℝ) < (G.degree a : ℝ) + (G.degree b : ℝ) :=
    fun {a b} hab ↦ by
      have ha : 0 < G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
      have hb : 0 < G.degree b := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm⟩
      positivity
  have hduv_pos : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := hdeg_pos_of_adj huv
  have hxuv_pos : 0 < x u + x v := by
    by_contra hle0
    have hzero_pair : ∀ {a b : V}, G.Adj a b → x a + x b = 0 := fun {a b} hab ↦ by
      have hrat := huv_max (a, b) ((mem_adjPairs G).mpr hab)
      have hnonpos : ratio (u, v) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle0) hduv_pos.le
      have hnonpos' : (x a + x b) / ((G.degree a : ℝ) + (G.degree b : ℝ)) ≤ 0 := hrat.trans hnonpos
      have hab_pos := hdeg_pos_of_adj hab
      have hmul := mul_le_mul_of_nonneg_right hnonpos' hab_pos.le
      rw [div_mul_cancel₀ _ hab_pos.ne', zero_mul] at hmul
      exact le_antisymm hmul (add_nonneg (hx_nn a) (hx_nn b))
    have hx_zero : ∀ a : V, x a = 0 := fun a ↦ by
      by_cases ha : 0 < G.degree a
      · rw [← G.card_neighborFinset_eq_degree] at ha
        obtain ⟨b, hb⟩ := Finset.card_pos.mp ha
        have hsum0 := hzero_pair ((G.mem_neighborFinset a b).mp hb)
        have hxa := hx_nn a
        have hxb := hx_nn b
        linarith
      · have ha0 : G.degree a = 0 := Nat.eq_zero_of_not_pos ha
        have hN : G.neighborFinset a = ∅ :=
          Finset.card_eq_zero.mp (by rwa [G.card_neighborFinset_eq_degree])
        have hrow := congrFun heig a
        rw [G.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ha0, Nat.cast_zero,
          zero_mul, hN, Finset.sum_empty, add_zero] at hrow
        exact (mul_eq_zero.mp hrow.symm).resolve_left hq_pos.ne'
    have hx0 : x = 0 := funext hx_zero
    simp [hx0] at hx1
  have hrow_sum : ∀ a : V, G.signlessLapSpectralRadius * x a =
      ∑ k ∈ G.neighborFinset a, (x a + x k) := fun a ↦ by
    have hrow := congrFun heig a
    rw [G.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← hrow, Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
  have hneighbor_le : ∀ a : V, ∑ k ∈ G.neighborFinset a, (x a + x k) ≤
      ratio (u, v) * ((G.degree a : ℝ) * ((G.degree a : ℝ) + avgTwoDegree G a)) := fun a ↦ by
    rw [degree_mul_degree_add_avgTwoDegree G a, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hak : G.Adj a k := (G.mem_neighborFinset a k).mp hk
    have hrat := huv_max (a, k) ((mem_adjPairs G).mpr hak)
    have hden_pos := hdeg_pos_of_adj hak
    dsimp only [ratio] at hrat ⊢
    rwa [div_le_iff₀ hden_pos] at hrat
  have hmul_le : G.signlessLapSpectralRadius * (x u + x v) ≤
      ratio (u, v) * ((G.degree u : ℝ) * ((G.degree u : ℝ) + avgTwoDegree G u) +
        (G.degree v : ℝ) * ((G.degree v : ℝ) + avgTwoDegree G v)) := by
    calc
      G.signlessLapSpectralRadius * (x u + x v)
          = G.signlessLapSpectralRadius * x u + G.signlessLapSpectralRadius * x v := by ring
      _ = ∑ k ∈ G.neighborFinset u, (x u + x k) + ∑ k ∈ G.neighborFinset v, (x v + x k) := by
          rw [hrow_sum u, hrow_sum v]
      _ ≤ ratio (u, v) * ((G.degree u : ℝ) * ((G.degree u : ℝ) + avgTwoDegree G u)) +
            ratio (u, v) * ((G.degree v : ℝ) * ((G.degree v : ℝ) + avgTwoDegree G v)) :=
          add_le_add (hneighbor_le u) (hneighbor_le v)
      _ = ratio (u, v) * ((G.degree u : ℝ) * ((G.degree u : ℝ) + avgTwoDegree G u) +
            (G.degree v : ℝ) * ((G.degree v : ℝ) + avgTwoDegree G v)) := by ring
  have hq_le : G.signlessLapSpectralRadius ≤
      ((G.degree u : ℝ) * ((G.degree u : ℝ) + avgTwoDegree G u) +
        (G.degree v : ℝ) * ((G.degree v : ℝ) + avgTwoDegree G v)) /
      ((G.degree u : ℝ) + (G.degree v : ℝ)) := by
    have hrewrite :
        ratio (u, v) * ((G.degree u : ℝ) * ((G.degree u : ℝ) + avgTwoDegree G u) +
            (G.degree v : ℝ) * ((G.degree v : ℝ) + avgTwoDegree G v)) =
          (((G.degree u : ℝ) * ((G.degree u : ℝ) + avgTwoDegree G u) +
              (G.degree v : ℝ) * ((G.degree v : ℝ) + avgTwoDegree G v)) /
            ((G.degree u : ℝ) + (G.degree v : ℝ))) * (x u + x v) := by
      dsimp only [ratio]
      ring
    rw [hrewrite] at hmul_le
    exact le_of_mul_le_mul_right hmul_le hxuv_pos
  exact hq_le.trans (Finset.le_sup' (fun p : V × V ↦
    ((G.degree p.1 : ℝ) * ((G.degree p.1 : ℝ) + avgTwoDegree G p.1) +
        (G.degree p.2 : ℝ) * ((G.degree p.2 : ℝ) + avgTwoDegree G p.2)) /
      ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ))) huv_mem)

end SignlessUpperBounds

section UpperBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Maximum-degree upper bound for the largest gain Laplacian eigenvalue: `λₙ(Φ) ≤ 2 Δ(G)`. -/
theorem maxLapEigenvalue_le_two_mul_maxDegree (φ : G.UnitGain) :
    φ.maxLapEigenvalue ≤ 2 * (G.maxDegree : ℝ) :=
  φ.maxLapEigenvalue_le_signlessLapSpectralRadius.trans
    (signlessLapSpectralRadius_le_two_mul_maxDegree G)

/-- Edge-wise `(degree + avgTwoDegree)` upper bound for the largest gain Laplacian eigenvalue. -/
theorem maxLapEigenvalue_le_sup'_degree_add_avgTwoDegree (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) :
    φ.maxLapEigenvalue ≤
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ (G.degree p.1 : ℝ) + avgTwoDegree G p.1 :=
  φ.maxLapEigenvalue_le_signlessLapSpectralRadius.trans
    (signlessLapSpectralRadius_le_sup'_degree_add_avgTwoDegree G he)

/-- Edge-wise degree-sum upper bound for the largest gain Laplacian eigenvalue:
`λₙ(Φ) ≤ max_{u ~ v} (d_u + d_v)`. -/
theorem maxLapEigenvalue_le_sup'_degree_add_degree (φ : G.UnitGain) (he : G.edgeFinset.Nonempty) :
    φ.maxLapEigenvalue ≤
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ (G.degree p.1 : ℝ) + (G.degree p.2 : ℝ) :=
  φ.maxLapEigenvalue_le_signlessLapSpectralRadius.trans
    (signlessLapSpectralRadius_le_sup'_degree_add_degree G he)

/-- Weighted average $2$-degree upper bound for the largest gain Laplacian eigenvalue. -/
theorem maxLapEigenvalue_le_sup'_weighted_avgTwoDegree (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) :
    φ.maxLapEigenvalue ≤
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ ((G.degree p.1 : ℝ) * ((G.degree p.1 : ℝ) + avgTwoDegree G p.1) +
            (G.degree p.2 : ℝ) * ((G.degree p.2 : ℝ) + avgTwoDegree G p.2)) /
          ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ)) :=
  φ.maxLapEigenvalue_le_signlessLapSpectralRadius.trans
    (signlessLapSpectralRadius_le_sup'_weighted_avgTwoDegree G he)

private lemma isSwitchingEquiv_negOne_of_maxLapEigenvalue_eq_of_le (hG : G.Connected)
    {φ : G.UnitGain} {B : ℝ} (hB : G.signlessLapSpectralRadius ≤ B)
    (heq : φ.maxLapEigenvalue = B) : φ.IsSwitchingEquiv (-1) :=
  (UnitGain.Connected.maxLapEigenvalue_eq_signlessLapSpectralRadius_iff hG φ).mp
    (le_antisymm φ.maxLapEigenvalue_le_signlessLapSpectralRadius (heq ▸ hB))

/-- Connected equality necessity for `maxLapEigenvalue_le_two_mul_maxDegree`: if `G` is connected
and `λₙ(Φ) = 2 Δ(G)`, then `Φ` is switching equivalent to `(G, -)`. -/
theorem isSwitchingEquiv_negOne_of_eq_two_mul_maxDegree
    (hG : G.Connected) {φ : G.UnitGain} (heq : φ.maxLapEigenvalue = 2 * (G.maxDegree : ℝ)) :
    φ.IsSwitchingEquiv (-1) :=
  isSwitchingEquiv_negOne_of_maxLapEigenvalue_eq_of_le hG
    (signlessLapSpectralRadius_le_two_mul_maxDegree G) heq

/-- Connected equality necessity for `maxLapEigenvalue_le_sup'_degree_add_avgTwoDegree`: if `G` is
connected with at least one edge and `λₙ(Φ) = max_{u ~ v} (d_u + m_u)`, then `Φ` is switching
equivalent to `(G, -)`. -/
theorem isSwitchingEquiv_negOne_of_eq_sup'_degree_add_avgTwoDegree
    (hG : G.Connected) {φ : G.UnitGain} (he : G.edgeFinset.Nonempty)
    (heq : φ.maxLapEigenvalue =
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ (G.degree p.1 : ℝ) + avgTwoDegree G p.1) :
    φ.IsSwitchingEquiv (-1) :=
  isSwitchingEquiv_negOne_of_maxLapEigenvalue_eq_of_le hG
    (signlessLapSpectralRadius_le_sup'_degree_add_avgTwoDegree G he) heq

/-- Connected equality necessity for `maxLapEigenvalue_le_sup'_degree_add_degree`: if `G` is
connected with at least one edge and `λₙ(Φ) = max_{u ~ v} (d_u + d_v)`, then `Φ` is switching
equivalent to `(G, -)`. -/
theorem isSwitchingEquiv_negOne_of_eq_sup'_degree_add_degree
    (hG : G.Connected) {φ : G.UnitGain} (he : G.edgeFinset.Nonempty)
    (heq : φ.maxLapEigenvalue =
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ (G.degree p.1 : ℝ) + (G.degree p.2 : ℝ)) :
    φ.IsSwitchingEquiv (-1) :=
  isSwitchingEquiv_negOne_of_maxLapEigenvalue_eq_of_le hG
    (signlessLapSpectralRadius_le_sup'_degree_add_degree G he) heq

/-- Connected equality necessity for `maxLapEigenvalue_le_sup'_weighted_avgTwoDegree`: if `G` is
connected with at least one edge and `λₙ(Φ)` attains the weighted `avgTwoDegree` bound, then `Φ`
is switching equivalent to `(G, -)`. -/
theorem isSwitchingEquiv_negOne_of_eq_sup'_weighted_avgTwoDegree
    (hG : G.Connected) {φ : G.UnitGain} (he : G.edgeFinset.Nonempty)
    (heq : φ.maxLapEigenvalue =
      (adjPairs G).sup' (adjPairs_nonempty_of_edgeFinset G he)
        fun p ↦ ((G.degree p.1 : ℝ) * ((G.degree p.1 : ℝ) + avgTwoDegree G p.1) +
            (G.degree p.2 : ℝ) * ((G.degree p.2 : ℝ) + avgTwoDegree G p.2)) /
          ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ))) :
    φ.IsSwitchingEquiv (-1) :=
  isSwitchingEquiv_negOne_of_maxLapEigenvalue_eq_of_le hG
    (signlessLapSpectralRadius_le_sup'_weighted_avgTwoDegree G he) heq

end UpperBounds

/-! ### 4. Walk-Reversal Real Part and Adjacency Switching Conjugation -/

section SwitchingAdj

variable {V : Type*} {G : SimpleGraph V}

/-- The real part of a walk gain is invariant under walk reversal. -/
theorem re_walkGain_reverse (φ : G.UnitGain) {u v : V} (p : G.Walk u v) :
    (p.reverse.gain φ : ℂ).re = (p.gain φ : ℂ).re := by
  rw [Walk.gain_reverse, Circle.coe_inv_eq_conj, Complex.conj_re]

/-- Switching by `ζ` conjugates `φ.adjMatrix` by the diagonal unitary `switchingUnitary ζ`. -/
theorem adjMatrix_switch [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (φ : G.UnitGain)
    (ζ : V → Circle) :
    (φ.switch ζ).adjMatrix =
      star (switchingUnitary ζ : Matrix V V ℂ) * φ.adjMatrix *
        (switchingUnitary ζ : Matrix V V ℂ) :=
  φ.adjMatrix_switch_switchingUnitary ζ

/-- Two unit gains are switching equivalent if and only if their adjacency matrices are conjugated
by `switchingUnitary ζ` for some vertex potential `ζ : V → Circle`. -/
theorem isSwitchingEquiv_iff_adjMatrix_conj [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (φ₁ φ₂ : G.UnitGain) :
    φ₁.IsSwitchingEquiv φ₂ ↔
      ∃ ζ : V → Circle,
        φ₂.adjMatrix =
          star (switchingUnitary ζ : Matrix V V ℂ) * φ₁.adjMatrix *
            (switchingUnitary ζ : Matrix V V ℂ) := by
  rw [isSwitchingEquiv_iff]
  refine ⟨fun ⟨ζ, h⟩ ↦ ⟨ζ, by rw [← h]; exact adjMatrix_switch φ₁ ζ⟩, fun ⟨ζ, h⟩ ↦ ⟨ζ, ?_⟩⟩
  rw [← adjMatrix_switch φ₁ ζ] at h
  ext u v huv
  have hij := congrArg (fun M : Matrix V V ℂ ↦ M u v) h.symm
  rwa [(φ₁.switch ζ).adjMatrix_apply_of_adj huv, φ₂.adjMatrix_apply_of_adj huv] at hij

end SwitchingAdj

end Papers.arxiv_2102_07560
