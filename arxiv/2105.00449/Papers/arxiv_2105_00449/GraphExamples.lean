module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Akira Sakai,
   Hisayoshi Toyokawa, Yuki Ueda, "Stability of energy landscape for Ising models",
   arXiv:2105.00449, https://arxiv.org/abs/2105.00449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00449.GroundStateStability
public import PaperLib.Combinatorics.Chessboard.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Graph Family Examples and Comparison Between Approaches

Concrete graph-family calculations comparing the $L^\infty$-perturbation approach (`thmLinfty`)
and the order-preservation approach (`thmop`) across complete graphs $K_N$, $N \times M$ King's
graphs, and star graphs $S_k$ ($k \ge 3$), proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2105.00449».one_sub_regularizedGamma_antitone`: antitonicity of the chi-squared
  upper tail probability $1 - \gamma(s; x)$ in the cutoff parameter $x$.
- `Papers.«arxiv-2105.00449».maxDegree_completeGraph`,
  `Papers.«arxiv-2105.00449».completeGraph_op_param_eq`,
  `Papers.«arxiv-2105.00449».graphSizeParam_completeGraph`,
  `Papers.«arxiv-2105.00449».completeGraph_op_lt_graphSizeParam`,
  `Papers.«arxiv-2105.00449».card_linkDiffSet_completeGraph`,
  `Papers.«arxiv-2105.00449».card_linkDiffSet_add_spinDiffSet_completeGraph_le`,
  `Papers.«arxiv-2105.00449».prob_groundState_gap_le_completeGraph`,
  `Papers.«arxiv-2105.00449».completeGraph_bound_comparison`: complete-graph comparison and
  sharper `ex:completegraph` probability lower bound.
- `Papers.«arxiv-2105.00449».degree_kingGraph_rectBoard_le_eight`,
  `Papers.«arxiv-2105.00449».degree_kingGraph_rectBoard_corner`,
  `Papers.«arxiv-2105.00449».degree_kingGraph_rectBoard_side`,
  `Papers.«arxiv-2105.00449».degree_kingGraph_rectBoard_interior`,
  `Papers.«arxiv-2105.00449».maxDegree_kingGraph_rectBoard`,
  `Papers.«arxiv-2105.00449».card_edgeFinset_kingGraph_rectBoard`,
  `Papers.«arxiv-2105.00449».graphSizeParam_kingGraph_rectBoard`,
  `Papers.«arxiv-2105.00449».kingGraph_op_lt_graphSizeParam`,
  `Papers.«arxiv-2105.00449».kingGraph_op_sharper_than_Linfty`: vertex degrees, edge count, and
  asymptotic bound comparison for $N \times M$ King's graphs.
- `Papers.«arxiv-2105.00449».maxDegree_starGraph`,
  `Papers.«arxiv-2105.00449».starGraph_op_param_eq`,
  `Papers.«arxiv-2105.00449».card_edgeFinset_starGraph`,
  `Papers.«arxiv-2105.00449».graphSizeParam_starGraph`,
  `Papers.«arxiv-2105.00449».graphSizeParam_lt_starGraph_op`,
  `Papers.«arxiv-2105.00449».starGraph_Linfty_sharper_than_op`: degree, size, and reverse bound
  comparison on star graphs $S_k$ for $k \ge 3$.

## Source correspondence
From `Paper_Stability.tex` (`arXiv:2105.00449`):
- Section 3.3 (lines 522–598 and 620–625): `one_sub_regularizedGamma_antitone`, Example 1
  (`ex:completegraph`, lines 530–558), Example 2 ($N \times M$ King's graph, lines 562–581), and
  Example 3 (star graph $S_k$, $k \ge 3$, lines 585–598).

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2105_00449

open Finset ProbabilityTheory SimpleGraph MeasureTheory Combinatorics.Chessboard TauCeti

section ComparisonHelper

/-- Antitonicity of the chi-squared upper tail probability $1 - \gamma(s; x)$ in the cutoff
parameter $x$. -/
theorem one_sub_regularizedGamma_antitone {s A B : ℝ} (hAB : A ≤ B) :
    1 - regularizedGamma (s / 2) (B / 2) ≤ 1 - regularizedGamma (s / 2) (A / 2) := by
  have h : regularizedGamma (s / 2) (A / 2) ≤ regularizedGamma (s / 2) (B / 2) :=
    regularizedGamma_monotone (s / 2) (by linarith)
  linarith

end ComparisonHelper

section CompleteGraphExample

/-- Maximum degree of the complete graph $K_N$ on `Fin N` equals $N - 1$ (with $0 - 1 = 0$). -/
theorem maxDegree_completeGraph (N : ℕ) : (completeGraph (Fin N)).maxDegree = N - 1 := by
  rw [SimpleGraph.maxDegree_top, Fintype.card_fin]

/-- Order-preservation graph parameter $\frac{\deg K_N + 1}{2}|V| = \frac{N^2}{2}$ for $K_N$. -/
theorem completeGraph_op_param_eq (N : ℕ) :
    ((completeGraph (Fin N)).maxDegree + 1 : ℝ) * (N : ℝ) / 2 = (N : ℝ) ^ 2 / 2 := by
  rw [maxDegree_completeGraph]
  cases N with
  | zero => simp
  | succ n =>
    push_cast
    ring

private lemma card_edgeFinset_completeGraph (N : ℕ) :
    (completeGraph (Fin N)).edgeFinset.card = N.choose 2 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Graph size parameter $k_{K_N} = |E| + |V| = \frac{N(N+1)}{2}$ for the complete graph $K_N$.
-/
theorem graphSizeParam_completeGraph (N : ℕ) :
    (graphSizeParam (completeGraph (Fin N)) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  rw [graphSizeParam_eq_card_edgeFinset_add, card_edgeFinset_completeGraph, Fintype.card_fin,
    Nat.choose_two_right]
  cases N with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h2 : 2 ∣ (n + 1) * n := mul_comm n (n + 1) ▸ (Nat.even_mul_succ_self n).two_dvd
    rw [Nat.cast_add, Nat.cast_div h2 (by norm_num)]
    push_cast
    ring

/-- For $N \ge 1$, the order-preservation parameter $\frac{\deg K_N + 1}{2}|V|$ is strictly
smaller than $k_{K_N}$. -/
theorem completeGraph_op_lt_graphSizeParam {N : ℕ} (hN : 1 ≤ N) :
    ((completeGraph (Fin N)).maxDegree + 1 : ℝ) * (N : ℝ) / 2 <
      (graphSizeParam (completeGraph (Fin N)) : ℝ) := by
  rw [completeGraph_op_param_eq, graphSizeParam_completeGraph]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- Explicit link disagreement cardinality on $K_N$:
$|W_{\sigma,\tau}| = |D_{\sigma,\tau}|(N - |D_{\sigma,\tau}|)$. -/
theorem card_linkDiffSet_completeGraph (N : ℕ) (σ τ : Fin N → Bool) :
    (linkDiffSet (completeGraph (Fin N)) σ τ).card =
      (spinDiffSet σ τ).card * (N - (spinDiffSet σ τ).card) := by
  classical
  let D : Finset (Fin N) := spinDiffSet σ τ
  have hbij :
      (D ×ˢ (Finset.univ \ D)).card = (linkDiffSet (completeGraph (Fin N)) σ τ).card := by
    refine Finset.card_bij
      (fun p hp ↦ ⟨s(p.1, p.2), ?_⟩)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun b hb ↦ ?_)
    · have h1 : p.1 ∈ D := (Finset.mem_product.mp hp).1
      have h2 : p.2 ∉ D := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun hxy ↦ h2 (hxy ▸ h1)
    · have h1 : p.1 ∈ D := (Finset.mem_product.mp hp).1
      have h2 : p.2 ∉ D := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
      have hadj : (completeGraph (Fin N)).Adj p.1 p.2 := by
        rw [SimpleGraph.top_adj]
        exact fun hxy ↦ h2 (hxy ▸ h1)
      exact (mem_linkDiffSet_iff_xor (completeGraph (Fin N)) σ τ hadj).mpr (Or.inl ⟨h1, h2⟩)
    · have hp₁1 : p₁.1 ∈ D := (Finset.mem_product.mp hp₁).1
      have hp₂2 : p₂.2 ∉ D := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).2).2
      have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Prod.ext hx hy
      · exact absurd (hx ▸ hp₁1) hp₂2
    · obtain ⟨e, he⟩ := b
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : (completeGraph (Fin N)).Adj x y := he
        have hxor := (mem_linkDiffSet_iff_xor (completeGraph (Fin N)) σ τ hadj).mp hb
        rcases hxor with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact ⟨(x, y),
            Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩, rfl⟩
        · exact ⟨(y, x),
            Finset.mem_product.mpr ⟨hy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩,
            Subtype.ext Sym2.eq_swap⟩
  rw [← hbij, Finset.card_product, card_compl_spinDiffSet, Fintype.card_fin]

/-- Exact formula $|W_{\sigma,\tau}| + |D_{\sigma,\tau}| = |D_{\sigma,\tau}|(N + 1 -
|D_{\sigma,\tau}|)$ on $K_N$. -/
theorem card_linkDiffSet_add_spinDiffSet_completeGraph_eq (N : ℕ) (σ τ : Fin N → Bool) :
    ((linkDiffSet (completeGraph (Fin N)) σ τ).card : ℝ) + (spinDiffSet σ τ).card =
      (spinDiffSet σ τ).card * ((N : ℝ) + 1 - (spinDiffSet σ τ).card) := by
  have hle : (spinDiffSet σ τ).card ≤ N := by
    simpa [Fintype.card_fin] using card_spinDiffSet_le σ τ
  rw [card_linkDiffSet_completeGraph, Nat.cast_mul, Nat.cast_sub hle]
  ring

/-- Sharp quadratic overlap bound on $K_N$:
$|W_{\sigma,\tau}| + |D_{\sigma,\tau}| \le \frac{(N+1)^2}{4}$. -/
theorem card_linkDiffSet_add_spinDiffSet_completeGraph_le (N : ℕ) (σ τ : Fin N → Bool) :
    ((linkDiffSet (completeGraph (Fin N)) σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤
      ((N : ℝ) + 1) ^ 2 / 4 := by
  rw [card_linkDiffSet_add_spinDiffSet_completeGraph_eq]
  nlinarith [sq_nonneg (((spinDiffSet σ τ).card : ℝ) - ((N : ℝ) + 1) / 2)]

/-- Sharper ground-state stability probability lower bound on the complete graph $K_N$
derived from the exact quadratic overlap bound $|W_{\sigma,\tau}| + |D_{\sigma,\tau}| \le
(N + 1)^2 / 4$. -/
theorem prob_groundState_gap_le_completeGraph
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (N : ℕ)
    {J J' : (completeGraph (Fin N)).edgeSet → Ω → ℝ} {h h' : Fin N → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim J h) P)
    (hJ_law : ∀ b, HasLaw (J b) (gaussianReal 0 1) P)
    (hh_law : ∀ x, HasLaw (h x) (gaussianReal 0 1) P)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hpert : ∀ ω, IsPerturbedWithin (completeGraph (Fin N)) δ
      (fun b ↦ J b ω) (fun b ↦ J' b ω) (fun x ↦ h x ω) (fun x ↦ h' x ω))
    {σG σG' : Ω → Fin N → Bool}
    (hσG : ∀ ω, IsGroundState
      (isingEnergy (completeGraph (Fin N)) (fun b ↦ J b ω) (fun x ↦ h x ω)) (σG ω))
    (hσG' : ∀ ω, IsGroundState
      (isingEnergy (completeGraph (Fin N)) (fun b ↦ J' b ω) (fun x ↦ h' x ω)) (σG' ω)) :
    1 - regularizedGamma ((graphSizeParam (completeGraph (Fin N)) : ℝ) / 2)
        ((δ ^ 2 * ((N : ℝ) + 1) ^ 4 / (4 * ε ^ 2)) / 2) ≤
      P.real {ω |
        0 ≤ isingEnergy (completeGraph (Fin N)) (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy (completeGraph (Fin N)) (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
          isingEnergy (completeGraph (Fin N)) (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
            isingEnergy (completeGraph (Fin N)) (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
            ε * totalMargin
              (isingEnergy (completeGraph (Fin N)) (fun b ↦ J b ω) (fun x ↦ h x ω))} := by
  cases N with
  | zero =>
    have hk0 : graphSizeParam (completeGraph (Fin 0)) = 0 := by
      rw [graphSizeParam_eq_card_edgeFinset_add, card_edgeFinset_completeGraph]
      simp
    have hreg : regularizedGamma ((graphSizeParam (completeGraph (Fin 0)) : ℝ) / 2)
        ((δ ^ 2 * ((0 : ℝ) + 1) ^ 4 / (4 * ε ^ 2)) / 2) = 0 := by
      rw [hk0]
      exact regularizedGamma_eq_zero_of_nonpos_left (by norm_num) _
    have huniv :
        {ω |
          0 ≤ isingEnergy (completeGraph (Fin 0)) (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
              isingEnergy (completeGraph (Fin 0)) (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
            isingEnergy (completeGraph (Fin 0)) (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
              isingEnergy (completeGraph (Fin 0)) (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
              ε * totalMargin
                (isingEnergy (completeGraph (Fin 0)) (fun b ↦ J b ω) (fun x ↦ h x ω))} =
          Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro ω
      have hσ_eq : σG' ω = σG ω := Subsingleton.elim _ _
      rw [Set.mem_ofPred_eq, hσ_eq, sub_self]
      exact ⟨le_rfl, mul_nonneg hε.le (totalMargin_nonneg _)⟩
    have huniv1 : P.real Set.univ = 1 := by simp [Measure.real_def]
    simp only [Nat.cast_zero]
    rw [hreg, sub_zero, huniv, huniv1]
  | succ n =>
    let G := completeGraph (Fin (n + 1))
    have hk_pos : 0 < graphSizeParam G := by
      rw [graphSizeParam_eq_card_edgeFinset_add, Fintype.card_fin]
      omega
    let c : ℝ := δ ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ 4 / (4 * ε ^ 2)
    have heq :=
      prob_couplingsEnergy_ge_eq_one_sub_regularizedGamma G hk_pos hindep hJ_law hh_law c
    have hsub :
        P.real {ω | c ≤ couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)} ≤
          P.real {ω |
            0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ∧
              isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
                isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) ≤
                ε * totalMargin (isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω))} := by
      refine measureReal_mono fun ω hω ↦ ?_
      change c ≤ couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) at hω
      have hnonneg : 0 ≤ δ * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / (2 * ε) := by positivity
      have hcsq : c = (δ * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / (2 * ε)) ^ 2 := by
        dsimp [c]
        ring
      have hsqrt :
          δ * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / (2 * ε) ≤
            Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) := by
        rw [← Real.sqrt_sq hnonneg, ← hcsq]
        exact Real.sqrt_le_sqrt hω
      have hgap0 : 0 ≤ isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG' ω) -
          isingEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω) (σG ω) :=
        sub_nonneg.mpr (isGroundState_le (hσG ω) (σG' ω))
      have hlink := isingEnergy_groundState_sub_le_link_spin G (hpert ω) (hσG' ω) (σG := σG ω)
      have hcomb := card_linkDiffSet_add_spinDiffSet_completeGraph_le (n + 1) (σG ω) (σG' ω)
      have hmul1 :
          2 * δ * (((linkDiffSet G (σG ω) (σG' ω)).card : ℝ) +
              ((spinDiffSet (σG ω) (σG' ω)).card : ℝ)) ≤
            2 * δ * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
      have hmul2 :
          2 * δ * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 / 4) ≤
            ε * Real.sqrt (couplingsEnergy G (fun b ↦ J b ω) (fun x ↦ h x ω)) := by
        have h1 :
            2 * δ * ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 / 4) =
              ε * (δ * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 / (2 * ε)) := by
          field_simp [ne_of_gt hε]
          ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hsqrt hε.le
      have hmargin := sqrt_couplingsEnergy_le_totalMargin G (fun b ↦ J b ω) (fun x ↦ h x ω)
      exact ⟨hgap0,
        hlink.trans (hmul1.trans (hmul2.trans (mul_le_mul_of_nonneg_left hmargin hε.le)))⟩
    exact heq.symm.le.trans hsub

/-- For $N \ge 3$, the exact quadratic overlap parameter $\frac{(N+1)^2}{4}$ is strictly
smaller than the general order-preservation parameter $\frac{\deg K_N + 1}{2}|V|$. -/
theorem completeGraph_sharper_than_op {N : ℕ} (hN : 3 ≤ N) :
    ((N : ℝ) + 1) ^ 2 / 4 < ((completeGraph (Fin N)).maxDegree + 1 : ℝ) * (N : ℝ) / 2 := by
  rw [completeGraph_op_param_eq]
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

/-- Comparison of probability lower bounds on $K_N$ for $N \ge 3$: the exact complete-graph
bound improves on the general order-preservation bound, which in turn improves on the uniform
$L^\infty$ bound. -/
theorem completeGraph_bound_comparison {N : ℕ} (hN : 3 ≤ N) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) :
    1 - regularizedGamma ((graphSizeParam (completeGraph (Fin N)) : ℝ) / 2)
        (((2 * δ * (graphSizeParam (completeGraph (Fin N)) : ℝ) / ε) ^ 2) / 2) ≤
      1 - regularizedGamma ((graphSizeParam (completeGraph (Fin N)) : ℝ) / 2)
        (((δ * (Fintype.card (Fin N) : ℝ) *
          (((completeGraph (Fin N)).maxDegree : ℝ) + 1) / ε) ^ 2) / 2) ∧
    1 - regularizedGamma ((graphSizeParam (completeGraph (Fin N)) : ℝ) / 2)
        (((δ * (Fintype.card (Fin N) : ℝ) *
          (((completeGraph (Fin N)).maxDegree : ℝ) + 1) / ε) ^ 2) / 2) ≤
      1 - regularizedGamma ((graphSizeParam (completeGraph (Fin N)) : ℝ) / 2)
        ((δ ^ 2 * ((N : ℝ) + 1) ^ 4 / (4 * ε ^ 2)) / 2) := by
  have hop_lt_k := completeGraph_op_lt_graphSizeParam (by omega : 1 ≤ N)
  have hex_lt_op := completeGraph_sharper_than_op hN
  have hscale : 0 ≤ 2 * δ / ε := by positivity
  have h1 :
      (δ * (Fintype.card (Fin N) : ℝ) * (((completeGraph (Fin N)).maxDegree : ℝ) + 1) / ε) ^ 2 ≤
        (2 * δ * (graphSizeParam (completeGraph (Fin N)) : ℝ) / ε) ^ 2 := by
    have heq :
        δ * (Fintype.card (Fin N) : ℝ) * (((completeGraph (Fin N)).maxDegree : ℝ) + 1) / ε =
          (2 * δ / ε) * (((completeGraph (Fin N)).maxDegree + 1 : ℝ) * (N : ℝ) / 2) := by
      rw [Fintype.card_fin]
      ring
    have heq2 :
        2 * δ * (graphSizeParam (completeGraph (Fin N)) : ℝ) / ε =
          (2 * δ / ε) * (graphSizeParam (completeGraph (Fin N)) : ℝ) := by
      ring
    rw [heq, heq2]
    refine pow_le_pow_left₀ (mul_nonneg hscale (by positivity)) ?_ 2
    exact mul_le_mul_of_nonneg_left hop_lt_k.le hscale
  have h2 :
      δ ^ 2 * ((N : ℝ) + 1) ^ 4 / (4 * ε ^ 2) ≤
        (δ * (Fintype.card (Fin N) : ℝ) *
          (((completeGraph (Fin N)).maxDegree : ℝ) + 1) / ε) ^ 2 := by
    have heq1 :
        δ ^ 2 * ((N : ℝ) + 1) ^ 4 / (4 * ε ^ 2) =
          ((2 * δ / ε) * (((N : ℝ) + 1) ^ 2 / 4)) ^ 2 := by
      ring
    have heq2 :
        δ * (Fintype.card (Fin N) : ℝ) * (((completeGraph (Fin N)).maxDegree : ℝ) + 1) / ε =
          (2 * δ / ε) * (((completeGraph (Fin N)).maxDegree + 1 : ℝ) * (N : ℝ) / 2) := by
      rw [Fintype.card_fin]
      ring
    rw [heq1, heq2]
    refine pow_le_pow_left₀ (mul_nonneg hscale (by positivity)) ?_ 2
    exact mul_le_mul_of_nonneg_left hex_lt_op.le hscale
  exact ⟨one_sub_regularizedGamma_antitone h1, one_sub_regularizedGamma_antitone h2⟩

end CompleteGraphExample

section KingGraphExample

private def kingOffsets : Finset (ℤ × ℤ) :=
  (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).erase (0, 0)

private lemma kingOffsets_card : kingOffsets.card = 8 := by decide

private lemma kingGraph_degree_eq_card_filter (N M : ℕ) (u : rectBoard N M) :
    (kingGraph (rectBoard N M)).degree u =
      (kingOffsets.filter fun d : ℤ × ℤ ↦
        1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun v _ ↦ (v.1.1 - u.1.1, v.1.2 - u.1.2))
    (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ ?_)
    (fun d hd ↦ ?_)
  · have hadj : kingAdj u.1 v.1 := ((kingGraph (rectBoard N M)).mem_neighborFinset u v).mp hv
    rw [kingAdj_def] at hadj
    have hv_mem := mem_rectBoard_iff.mp v.2
    have hdiff : (v.1.1 - u.1.1, v.1.2 - u.1.2) ∈ kingOffsets := by
      simp only [kingOffsets, Finset.mem_erase, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, ne_eq, Prod.ext_iff]
      have h1 : |u.1.1 - v.1.1| ≤ 1 := hadj.2.1
      have h2 : |u.1.2 - v.1.2| ≤ 1 := hadj.2.2
      rw [abs_le] at h1 h2
      have hne : u.1 ≠ v.1 := hadj.1
      rw [ne_eq, Prod.ext_iff] at hne
      omega
    rw [Finset.mem_filter]
    refine ⟨hdiff, ?_⟩
    dsimp only
    omega
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · rw [Finset.mem_filter] at hd
    have hv_mem : (u.1.1 + d.1, u.1.2 + d.2) ∈ rectBoard N M :=
      mem_rectBoard_iff.mpr hd.2
    have hadj : kingAdj u.1 (u.1.1 + d.1, u.1.2 + d.2) := by
      have hd0 : d ∈ kingOffsets := hd.1
      simp only [kingOffsets, Finset.mem_erase, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, ne_eq, Prod.ext_iff] at hd0
      rw [kingAdj_def]
      refine ⟨?_, ?_, ?_⟩
      · simp only [ne_eq, Prod.ext_iff]; omega
      · simp only [sub_add_cancel_left, abs_neg]; exact abs_le.mpr ⟨by omega, by omega⟩
      · simp only [sub_add_cancel_left, abs_neg]; exact abs_le.mpr ⟨by omega, by omega⟩
    refine ⟨⟨(u.1.1 + d.1, u.1.2 + d.2), hv_mem⟩,
      ((kingGraph (rectBoard N M)).mem_neighborFinset u _).mpr hadj, ?_⟩
    ext <;> dsimp <;> omega

/-- Every vertex in an $N \times M$ King's graph has degree at most $8$. -/
theorem degree_kingGraph_rectBoard_le_eight (N M : ℕ) (u : rectBoard N M) :
    (kingGraph (rectBoard N M)).degree u ≤ 8 := by
  rw [kingGraph_degree_eq_card_filter, ← kingOffsets_card]
  exact Finset.card_filter_le _ _

/-- Every corner vertex of an $N \times M$ King's graph with $N, M \ge 2$ has degree $3$. -/
theorem degree_kingGraph_rectBoard_corner {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {u : rectBoard N M} (hx : u.1.1 = 1 ∨ u.1.1 = N) (hy : u.1.2 = 1 ∨ u.1.2 = M) :
    (kingGraph (rectBoard N M)).degree u = 3 := by
  rw [kingGraph_degree_eq_card_filter]
  have hu := mem_rectBoard_iff.mp u.2
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hfilt :
        (kingOffsets.filter fun d : ℤ × ℤ ↦
          1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
          kingOffsets.filter (fun d : ℤ × ℤ ↦ 0 ≤ d.1 ∧ 0 ≤ d.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, kingOffsets, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff]
      omega
    rw [hfilt]
    decide
  · have hfilt :
        (kingOffsets.filter fun d : ℤ × ℤ ↦
          1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
          kingOffsets.filter (fun d : ℤ × ℤ ↦ 0 ≤ d.1 ∧ d.2 ≤ 0) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, kingOffsets, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff]
      omega
    rw [hfilt]
    decide
  · have hfilt :
        (kingOffsets.filter fun d : ℤ × ℤ ↦
          1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
          kingOffsets.filter (fun d : ℤ × ℤ ↦ d.1 ≤ 0 ∧ 0 ≤ d.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, kingOffsets, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff]
      omega
    rw [hfilt]
    decide
  · have hfilt :
        (kingOffsets.filter fun d : ℤ × ℤ ↦
          1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
          kingOffsets.filter (fun d : ℤ × ℤ ↦ d.1 ≤ 0 ∧ d.2 ≤ 0) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, kingOffsets, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff]
      omega
    rw [hfilt]
    decide

/-- Every non-corner boundary (side) vertex of an $N \times M$ King's graph with $N, M \ge 2$ has
degree $5$. -/
theorem degree_kingGraph_rectBoard_side {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {u : rectBoard N M}
    (hside :
      ((u.1.1 = 1 ∨ u.1.1 = N) ∧ 1 < u.1.2 ∧ u.1.2 < M) ∨
        ((1 < u.1.1 ∧ u.1.1 < N) ∧ (u.1.2 = 1 ∨ u.1.2 = M))) :
    (kingGraph (rectBoard N M)).degree u = 5 := by
  rw [kingGraph_degree_eq_card_filter]
  have hu := mem_rectBoard_iff.mp u.2
  rcases hside with ⟨hx | hx, hy1, hyM⟩ | ⟨⟨hx1, hxN⟩, hy | hy⟩
  · have hfilt :
        (kingOffsets.filter fun d : ℤ × ℤ ↦
          1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
          kingOffsets.filter (fun d : ℤ × ℤ ↦ 0 ≤ d.1) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, kingOffsets, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff]
      omega
    rw [hfilt]
    decide
  · have hfilt :
        (kingOffsets.filter fun d : ℤ × ℤ ↦
          1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
          kingOffsets.filter (fun d : ℤ × ℤ ↦ d.1 ≤ 0) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, kingOffsets, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff]
      omega
    rw [hfilt]
    decide
  · have hfilt :
        (kingOffsets.filter fun d : ℤ × ℤ ↦
          1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
          kingOffsets.filter (fun d : ℤ × ℤ ↦ 0 ≤ d.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, kingOffsets, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff]
      omega
    rw [hfilt]
    decide
  · have hfilt :
        (kingOffsets.filter fun d : ℤ × ℤ ↦
          1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
          kingOffsets.filter (fun d : ℤ × ℤ ↦ d.2 ≤ 0) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, kingOffsets, Finset.mem_erase, Finset.mem_product,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff]
      omega
    rw [hfilt]
    decide

/-- Every interior vertex of an $N \times M$ King's graph has degree $8$. -/
theorem degree_kingGraph_rectBoard_interior {N M : ℕ} {u : rectBoard N M}
    (hx1 : 1 < u.1.1) (hxN : u.1.1 < N) (hy1 : 1 < u.1.2) (hyM : u.1.2 < M) :
    (kingGraph (rectBoard N M)).degree u = 8 := by
  rw [kingGraph_degree_eq_card_filter]
  have hfilt :
      kingOffsets.filter (fun d : ℤ × ℤ ↦
        1 ≤ u.1.1 + d.1 ∧ u.1.1 + d.1 ≤ N ∧ 1 ≤ u.1.2 + d.2 ∧ u.1.2 + d.2 ≤ M) =
        kingOffsets := by
    refine Finset.filter_true_of_mem fun ⟨a, b⟩ hd ↦ ?_
    simp only [kingOffsets, Finset.mem_erase, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at hd
    omega
  rw [hfilt, kingOffsets_card]

/-- Maximum degree of the $N \times M$ King's graph equals $8$ for $N, M \ge 3$. -/
theorem maxDegree_kingGraph_rectBoard {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    (kingGraph (rectBoard N M)).maxDegree = 8 := by
  let u₀ : rectBoard N M := ⟨(2, 2), mem_rectBoard_iff.mpr (by omega)⟩
  have hdeg : (kingGraph (rectBoard N M)).degree u₀ = 8 :=
    degree_kingGraph_rectBoard_interior (by dsimp [u₀]; omega) (by dsimp [u₀]; omega)
      (by dsimp [u₀]; omega) (by dsimp [u₀]; omega)
  exact le_antisymm
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ 8 (degree_kingGraph_rectBoard_le_eight N M))
    (hdeg ▸ SimpleGraph.degree_le_maxDegree _ u₀)

/-- Order-preservation parameter $\frac{\deg G + 1}{2}|V| = \frac{9}{2}NM$ for the $N \times M$
King's graph with $N, M \ge 3$. -/
theorem kingGraph_op_param_eq {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ((kingGraph (rectBoard N M)).maxDegree + 1 : ℝ) * (Fintype.card (rectBoard N M) : ℝ) / 2 =
      (9 / 2 : ℝ) * N * M := by
  rw [maxDegree_kingGraph_rectBoard hN hM, card_rectBoard, Nat.cast_mul]
  norm_num
  ring

private def rectPtZ (N M : ℕ) (x y : ℤ) (hx1 : 1 ≤ x) (hxN : x ≤ N)
    (hy1 : 1 ≤ y) (hyM : y ≤ M) : rectBoard N M :=
  ⟨(x, y), mem_rectBoard_iff.mpr ⟨hx1, hxN, hy1, hyM⟩⟩

private noncomputable def kingEdgeEquiv (N M : ℕ) :
    (Fin (N - 1) × Fin M) ⊕ (Fin N × Fin (M - 1)) ⊕
      (Fin (N - 1) × Fin (M - 1)) ⊕ (Fin (N - 1) × Fin (M - 1)) ≃
      (kingGraph (rectBoard N M)).edgeSet := by
  let toFun :
      (Fin (N - 1) × Fin M) ⊕ (Fin N × Fin (M - 1)) ⊕
        (Fin (N - 1) × Fin (M - 1)) ⊕ (Fin (N - 1) × Fin (M - 1)) →
        (kingGraph (rectBoard N M)).edgeSet
    | Sum.inl p =>
      ⟨s(rectPtZ N M ((p.1 : ℤ) + 1) ((p.2 : ℤ) + 1)
            (by omega) (by omega) (by omega) (by omega),
          rectPtZ N M ((p.1 : ℤ) + 2) ((p.2 : ℤ) + 1)
            (by omega) (by omega) (by omega) (by omega)),
        by
          rw [SimpleGraph.mem_edgeSet, kingGraph_adj, kingAdj_def]
          refine ⟨?_, ?_, ?_⟩ <;> simp [rectPtZ, Prod.ext_iff]⟩
    | Sum.inr (Sum.inl p) =>
      ⟨s(rectPtZ N M ((p.1 : ℤ) + 1) ((p.2 : ℤ) + 1)
            (by omega) (by omega) (by omega) (by omega),
          rectPtZ N M ((p.1 : ℤ) + 1) ((p.2 : ℤ) + 2)
            (by omega) (by omega) (by omega) (by omega)),
        by
          rw [SimpleGraph.mem_edgeSet, kingGraph_adj, kingAdj_def]
          refine ⟨?_, ?_, ?_⟩ <;> simp [rectPtZ, Prod.ext_iff]⟩
    | Sum.inr (Sum.inr (Sum.inl p)) =>
      ⟨s(rectPtZ N M ((p.1 : ℤ) + 1) ((p.2 : ℤ) + 1)
            (by omega) (by omega) (by omega) (by omega),
          rectPtZ N M ((p.1 : ℤ) + 2) ((p.2 : ℤ) + 2)
            (by omega) (by omega) (by omega) (by omega)),
        by
          rw [SimpleGraph.mem_edgeSet, kingGraph_adj, kingAdj_def]
          refine ⟨?_, ?_, ?_⟩ <;> simp [rectPtZ, Prod.ext_iff]⟩
    | Sum.inr (Sum.inr (Sum.inr p)) =>
      ⟨s(rectPtZ N M ((p.1 : ℤ) + 1) ((p.2 : ℤ) + 2)
            (by omega) (by omega) (by omega) (by omega),
          rectPtZ N M ((p.1 : ℤ) + 2) ((p.2 : ℤ) + 1)
            (by omega) (by omega) (by omega) (by omega)),
        by
          rw [SimpleGraph.mem_edgeSet, kingGraph_adj, kingAdj_def]
          refine ⟨?_, ?_, ?_⟩ <;> simp [rectPtZ, Prod.ext_iff]⟩
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro a b hab
    have hval : (toFun a).1 = (toFun b).1 := congrArg Subtype.val hab
    rcases a with p | p | p | p <;> rcases b with q | q | q | q <;>
      dsimp only [toFun] at hval <;>
      rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [rectPtZ, Subtype.mk.injEq, Prod.mk.injEq] at h1 h2 <;>
      (try omega)
    · congr 1; ext <;> omega
    · congr 2; ext <;> omega
    · congr 3; ext <;> omega
    · congr 3; ext <;> omega
  · intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : kingAdj u.1 v.1 := he
      rw [kingAdj_def] at hadj
      have hu := mem_rectBoard_iff.mp u.2
      have hv := mem_rectBoard_iff.mp v.2
      have hdx : |u.1.1 - v.1.1| ≤ 1 := hadj.2.1
      have hdy : |u.1.2 - v.1.2| ≤ 1 := hadj.2.2
      rw [abs_le] at hdx hdy
      have hne : u.1 ≠ v.1 := hadj.1
      rcases lt_trichotomy u.1.1 v.1.1 with hx | hx | hx <;>
        rcases lt_trichotomy u.1.2 v.1.2 with hy | hy | hy
      · refine ⟨Sum.inr (Sum.inr (Sum.inl (⟨(u.1.1 - 1).toNat, by omega⟩,
            ⟨(u.1.2 - 1).toNat, by omega⟩))), Subtype.ext ?_⟩
        dsimp only [toFun]
        congr 1 <;> ext <;> dsimp [rectPtZ] <;> omega
      · refine ⟨Sum.inl (⟨(u.1.1 - 1).toNat, by omega⟩, ⟨(u.1.2 - 1).toNat, by omega⟩),
          Subtype.ext ?_⟩
        dsimp only [toFun]
        congr 1 <;> ext <;> dsimp [rectPtZ] <;> omega
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (⟨(u.1.1 - 1).toNat, by omega⟩,
            ⟨(v.1.2 - 1).toNat, by omega⟩))), Subtype.ext ?_⟩
        dsimp only [toFun]
        congr 1 <;> ext <;> dsimp [rectPtZ] <;> omega
      · refine ⟨Sum.inr (Sum.inl (⟨(u.1.1 - 1).toNat, by omega⟩, ⟨(u.1.2 - 1).toNat, by omega⟩)),
          Subtype.ext ?_⟩
        dsimp only [toFun]
        congr 1 <;> ext <;> dsimp [rectPtZ] <;> omega
      · exact False.elim (hne (Prod.ext hx hy))
      · refine ⟨Sum.inr (Sum.inl (⟨(v.1.1 - 1).toNat, by omega⟩, ⟨(v.1.2 - 1).toNat, by omega⟩)),
          Subtype.ext ?_⟩
        dsimp only [toFun]
        rw [Sym2.eq_swap]
        congr 1 <;> ext <;> dsimp [rectPtZ] <;> omega
      · refine ⟨Sum.inr (Sum.inr (Sum.inr (⟨(v.1.1 - 1).toNat, by omega⟩,
            ⟨(u.1.2 - 1).toNat, by omega⟩))), Subtype.ext ?_⟩
        dsimp only [toFun]
        rw [Sym2.eq_swap]
        congr 1 <;> ext <;> dsimp [rectPtZ] <;> omega
      · refine ⟨Sum.inl (⟨(v.1.1 - 1).toNat, by omega⟩, ⟨(v.1.2 - 1).toNat, by omega⟩),
          Subtype.ext ?_⟩
        dsimp only [toFun]
        rw [Sym2.eq_swap]
        congr 1 <;> ext <;> dsimp [rectPtZ] <;> omega
      · refine ⟨Sum.inr (Sum.inr (Sum.inl (⟨(v.1.1 - 1).toNat, by omega⟩,
            ⟨(v.1.2 - 1).toNat, by omega⟩))), Subtype.ext ?_⟩
        dsimp only [toFun]
        rw [Sym2.eq_swap]
        congr 1 <;> ext <;> dsimp [rectPtZ] <;> omega

/-- Number of edges of the $N \times M$ King's graph for $N, M \ge 1$:
$|E| = 4NM + 2 - 3(N + M)$. -/
theorem card_edgeFinset_kingGraph_rectBoard {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (kingGraph (rectBoard N M)).edgeFinset.card = 4 * N * M + 2 - 3 * (N + M) := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (kingEdgeEquiv N M)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hid :
      n * (m + 1) + ((n + 1) * m + (n * m + n * m)) + 3 * ((n + 1) + (m + 1)) =
        4 * (n + 1) * (m + 1) + 2 := by
    ring
  omega

/-- Graph size parameter $k_G = 5NM - 3(N + M) + 2$ for the $N \times M$ King's graph with
$N, M \ge 1$. -/
theorem graphSizeParam_kingGraph_rectBoard {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (graphSizeParam (kingGraph (rectBoard N M)) : ℝ) =
      (5 : ℝ) * N * M - 3 * ((N : ℝ) + M) + 2 := by
  rw [graphSizeParam_eq_card_edgeFinset_add, card_edgeFinset_kingGraph_rectBoard hN hM,
    card_rectBoard]
  have hle : 3 * (N + M) ≤ 4 * N * M + 2 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    simp only [Nat.succ_eq_add_one]
    have h4 : 3 * ((n + 1) + (m + 1)) + (4 * n * m + n + m) = 4 * (n + 1) * (m + 1) + 2 := by
      ring
    exact Nat.le.intro h4
  rw [Nat.cast_add, Nat.cast_sub hle]
  push_cast
  ring

/-- For an $N \times M$ King's graph with $N > 6$, $M > 6$, and $(N - 6)(M - 6) > 32$, the
order-preservation parameter $\frac{\deg G + 1}{2}|V|$ is strictly smaller than $k_G$. -/
theorem kingGraph_op_lt_graphSizeParam {N M : ℕ} (hN : 6 < N) (hM : 6 < M)
    (hNM : 32 < (N - 6) * (M - 6)) :
    ((kingGraph (rectBoard N M)).maxDegree + 1 : ℝ) * (Fintype.card (rectBoard N M) : ℝ) / 2 <
      (graphSizeParam (kingGraph (rectBoard N M)) : ℝ) := by
  rw [kingGraph_op_param_eq (by omega) (by omega),
    graphSizeParam_kingGraph_rectBoard (by omega) (by omega)]
  have hNM' : (32 : ℝ) < ((N - 6 : ℕ) : ℝ) * ((M - 6 : ℕ) : ℝ) := by exact_mod_cast hNM
  rw [Nat.cast_sub (by omega : 6 ≤ N), Nat.cast_sub (by omega : 6 ≤ M)] at hNM'
  push_cast at hNM'
  linarith

/-- Concrete sufficient condition $N, M \ge 13$ ensuring $\frac{\deg G + 1}{2}|V| < k_G$ on the
$N \times M$ King's graph. -/
theorem kingGraph_op_lt_graphSizeParam_of_thirteen_le {N M : ℕ} (hN : 13 ≤ N) (hM : 13 ≤ M) :
    ((kingGraph (rectBoard N M)).maxDegree + 1 : ℝ) * (Fintype.card (rectBoard N M) : ℝ) / 2 <
      (graphSizeParam (kingGraph (rectBoard N M)) : ℝ) := by
  have hNM : 32 < (N - 6) * (M - 6) := by
    have h1 : 7 ≤ N - 6 := by omega
    have h2 : 7 ≤ M - 6 := by omega
    nlinarith
  exact kingGraph_op_lt_graphSizeParam (by omega) (by omega) hNM

/-- On sufficiently large $N \times M$ King's graphs ($N, M > 6$ and $(N - 6)(M - 6) > 32$), the
order-preservation probability lower bound is at least the uniform $L^\infty$ lower bound. -/
theorem kingGraph_op_sharper_than_Linfty {N M : ℕ} (hN : 6 < N) (hM : 6 < M)
    (hNM : 32 < (N - 6) * (M - 6)) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) :
    1 - regularizedGamma ((graphSizeParam (kingGraph (rectBoard N M)) : ℝ) / 2)
        (((2 * δ * (graphSizeParam (kingGraph (rectBoard N M)) : ℝ) / ε) ^ 2) / 2) ≤
      1 - regularizedGamma ((graphSizeParam (kingGraph (rectBoard N M)) : ℝ) / 2)
        (((δ * (Fintype.card (rectBoard N M) : ℝ) *
          (((kingGraph (rectBoard N M)).maxDegree : ℝ) + 1) / ε) ^ 2) / 2) := by
  have hop_lt := kingGraph_op_lt_graphSizeParam hN hM hNM
  have hscale : 0 ≤ 2 * δ / ε := by positivity
  have hcut :
      (δ * (Fintype.card (rectBoard N M) : ℝ) *
        (((kingGraph (rectBoard N M)).maxDegree : ℝ) + 1) / ε) ^ 2 ≤
        (2 * δ * (graphSizeParam (kingGraph (rectBoard N M)) : ℝ) / ε) ^ 2 := by
    have h1 :
        δ * (Fintype.card (rectBoard N M) : ℝ) *
          (((kingGraph (rectBoard N M)).maxDegree : ℝ) + 1) / ε =
          (2 * δ / ε) * (((kingGraph (rectBoard N M)).maxDegree + 1 : ℝ) *
            (Fintype.card (rectBoard N M) : ℝ) / 2) := by
      ring
    have h2 :
        2 * δ * (graphSizeParam (kingGraph (rectBoard N M)) : ℝ) / ε =
          (2 * δ / ε) * (graphSizeParam (kingGraph (rectBoard N M)) : ℝ) := by
      ring
    rw [h1, h2]
    refine pow_le_pow_left₀ (mul_nonneg hscale (by positivity)) ?_ 2
    exact mul_le_mul_of_nonneg_left hop_lt.le hscale
  exact one_sub_regularizedGamma_antitone hcut

end KingGraphExample

section StarGraphExample

/-- Maximum degree of the star graph $S_k$ on `Fin (k + 1)` centered at `0` equals $k$. -/
theorem maxDegree_starGraph (k : ℕ) : (starGraph (0 : Fin (k + 1))).maxDegree = k := by
  have hle : ∀ v : Fin (k + 1), (starGraph (0 : Fin (k + 1))).degree v ≤ k := by
    intro v
    by_cases hv : v = 0
    · subst hv
      rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
    · rw [SimpleGraph.degree_starGraph_of_ne_center hv]
      have hk : k ≠ 0 := by
        intro hk0
        subst hk0
        exact hv (Fin.ext (by omega))
      omega
  have h0 : (starGraph (0 : Fin (k + 1))).degree 0 = k := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
  exact le_antisymm
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ k hle)
    (le_trans (le_of_eq h0.symm)
      (SimpleGraph.degree_le_maxDegree (starGraph (0 : Fin (k + 1))) 0))

/-- Order-preservation parameter $\frac{\deg S_k + 1}{2}|V| = \frac{(k + 1)^2}{2}$ for $S_k$. -/
theorem starGraph_op_param_eq (k : ℕ) :
    ((starGraph (0 : Fin (k + 1))).maxDegree + 1 : ℝ) *
      (Fintype.card (Fin (k + 1)) : ℝ) / 2 = ((k : ℝ) + 1) ^ 2 / 2 := by
  rw [maxDegree_starGraph, Fintype.card_fin]
  push_cast
  ring

/-- Number of edges of the star graph $S_k$ equals $k$. -/
theorem card_edgeFinset_starGraph (k : ℕ) :
    (starGraph (0 : Fin (k + 1))).edgeFinset.card = k := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (starGraph (0 : Fin (k + 1)))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 1)))] at hsum
  have h0 : (starGraph (0 : Fin (k + 1))).degree 0 = k := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
  have hrest :
      ∑ v ∈ Finset.univ.erase (0 : Fin (k + 1)), (starGraph (0 : Fin (k + 1))).degree v = k := by
    have hcongr :
        ∑ v ∈ Finset.univ.erase (0 : Fin (k + 1)), (starGraph (0 : Fin (k + 1))).degree v =
          ∑ _v ∈ Finset.univ.erase (0 : Fin (k + 1)), 1 :=
      Finset.sum_congr rfl fun v hv ↦
        SimpleGraph.degree_starGraph_of_ne_center (Finset.mem_erase.mp hv).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul, mul_one]
  rw [h0, hrest] at hsum
  omega

/-- Graph size parameter $k_{S_k} = |E| + |V| = 2k + 1$ for the star graph $S_k$. -/
theorem graphSizeParam_starGraph (k : ℕ) :
    graphSizeParam (starGraph (0 : Fin (k + 1))) = 2 * k + 1 := by
  rw [graphSizeParam_eq_card_edgeFinset_add, card_edgeFinset_starGraph, Fintype.card_fin]
  omega

/-- For star graphs $S_k$ with $k \ge 3$, $k_{S_k} < \frac{\deg S_k + 1}{2}|V|$. -/
theorem graphSizeParam_lt_starGraph_op {k : ℕ} (hk : 3 ≤ k) :
    (graphSizeParam (starGraph (0 : Fin (k + 1))) : ℝ) <
      ((starGraph (0 : Fin (k + 1))).maxDegree + 1 : ℝ) *
        (Fintype.card (Fin (k + 1)) : ℝ) / 2 := by
  rw [graphSizeParam_starGraph, starGraph_op_param_eq]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  nlinarith

/-- On star graphs $S_k$ with $k \ge 3$, the uniform $L^\infty$ probability lower bound is at
least the order-preservation lower bound. -/
theorem starGraph_Linfty_sharper_than_op {k : ℕ} (hk : 3 ≤ k) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) :
    1 - regularizedGamma ((graphSizeParam (starGraph (0 : Fin (k + 1))) : ℝ) / 2)
        (((δ * (Fintype.card (Fin (k + 1)) : ℝ) *
          ((starGraph (0 : Fin (k + 1))).maxDegree + 1 : ℝ) / ε) ^ 2) / 2) ≤
      1 - regularizedGamma ((graphSizeParam (starGraph (0 : Fin (k + 1))) : ℝ) / 2)
        (((2 * δ * (graphSizeParam (starGraph (0 : Fin (k + 1))) : ℝ) / ε) ^ 2) / 2) := by
  have hk_lt := graphSizeParam_lt_starGraph_op hk
  have hscale : 0 ≤ 2 * δ / ε := by positivity
  have hcut :
      (2 * δ * (graphSizeParam (starGraph (0 : Fin (k + 1))) : ℝ) / ε) ^ 2 ≤
        (δ * (Fintype.card (Fin (k + 1)) : ℝ) *
          ((starGraph (0 : Fin (k + 1))).maxDegree + 1 : ℝ) / ε) ^ 2 := by
    have h1 :
        2 * δ * (graphSizeParam (starGraph (0 : Fin (k + 1))) : ℝ) / ε =
          (2 * δ / ε) * (graphSizeParam (starGraph (0 : Fin (k + 1))) : ℝ) := by
      ring
    have h2 :
        δ * (Fintype.card (Fin (k + 1)) : ℝ) *
          ((starGraph (0 : Fin (k + 1))).maxDegree + 1 : ℝ) / ε =
          (2 * δ / ε) * (((starGraph (0 : Fin (k + 1))).maxDegree + 1 : ℝ) *
            (Fintype.card (Fin (k + 1)) : ℝ) / 2) := by
      ring
    rw [h1, h2]
    refine pow_le_pow_left₀ (mul_nonneg hscale (Nat.cast_nonneg _)) ?_ 2
    exact mul_le_mul_of_nonneg_left hk_lt.le hscale
  exact one_sub_regularizedGamma_antitone hcut

end StarGraphExample

section NonVacuity

/-- Intended-domain sanity check on $K_4$, the $13 \times 13$ King's graph, and the star graph
$S_3$ verifying concrete degrees, edge counts, size parameters, overlap bounds, and probability
bound comparisons at $\delta = \varepsilon = 1 / 100$. -/
theorem graphExamples_nonVacuity :
    let K4 := completeGraph (Fin 4)
    let σ : Fin 4 → Bool := fun _ ↦ true
    let τ : Fin 4 → Bool := fun i ↦ (i : ℕ) < 2
    let KG := kingGraph (rectBoard 13 13)
    let uCorner : rectBoard 13 13 := ⟨(1, 1), mem_rectBoard_iff.mpr (by omega)⟩
    let uSide : rectBoard 13 13 := ⟨(1, 2), mem_rectBoard_iff.mpr (by omega)⟩
    let uInt : rectBoard 13 13 := ⟨(2, 2), mem_rectBoard_iff.mpr (by omega)⟩
    let S3 := starGraph (0 : Fin 4)
    (K4.maxDegree = 3 ∧ graphSizeParam K4 = 10 ∧
        (spinDiffSet σ τ).card = 2 ∧ (linkDiffSet K4 σ τ).card = 4 ∧
        ((linkDiffSet K4 σ τ).card : ℝ) + (spinDiffSet σ τ).card ≤ ((4 : ℝ) + 1) ^ 2 / 4 ∧
        ((4 : ℝ) + 1) ^ 2 / 4 < ((K4.maxDegree + 1 : ℝ) * (4 : ℝ) / 2) ∧
        1 - regularizedGamma ((graphSizeParam K4 : ℝ) / 2)
            (((2 * (1 / 100 : ℝ) * (graphSizeParam K4 : ℝ) / (1 / 100 : ℝ)) ^ 2) / 2) ≤
          1 - regularizedGamma ((graphSizeParam K4 : ℝ) / 2)
            ((((1 / 100 : ℝ) * (Fintype.card (Fin 4) : ℝ) *
              ((K4.maxDegree : ℝ) + 1) / (1 / 100 : ℝ)) ^ 2) / 2) ∧
        1 - regularizedGamma ((graphSizeParam K4 : ℝ) / 2)
            ((((1 / 100 : ℝ) * (Fintype.card (Fin 4) : ℝ) *
              ((K4.maxDegree : ℝ) + 1) / (1 / 100 : ℝ)) ^ 2) / 2) ≤
          1 - regularizedGamma ((graphSizeParam K4 : ℝ) / 2)
            (((1 / 100 : ℝ) ^ 2 * ((4 : ℝ) + 1) ^ 4 / (4 * (1 / 100 : ℝ) ^ 2)) / 2)) ∧
      (KG.degree uCorner = 3 ∧ KG.degree uSide = 5 ∧ KG.degree uInt = 8 ∧
        KG.maxDegree = 8 ∧ KG.edgeFinset.card = 600 ∧ graphSizeParam KG = 769 ∧
        ((KG.maxDegree + 1 : ℝ) * (Fintype.card (rectBoard 13 13) : ℝ) / 2 <
          (graphSizeParam KG : ℝ)) ∧
        1 - regularizedGamma ((graphSizeParam KG : ℝ) / 2)
            (((2 * (1 / 100 : ℝ) * (graphSizeParam KG : ℝ) / (1 / 100 : ℝ)) ^ 2) / 2) ≤
          1 - regularizedGamma ((graphSizeParam KG : ℝ) / 2)
            ((((1 / 100 : ℝ) * (Fintype.card (rectBoard 13 13) : ℝ) *
              ((KG.maxDegree : ℝ) + 1) / (1 / 100 : ℝ)) ^ 2) / 2)) ∧
      (S3.maxDegree = 3 ∧ S3.edgeFinset.card = 3 ∧ graphSizeParam S3 = 7 ∧
        ((graphSizeParam S3 : ℝ) <
          (S3.maxDegree + 1 : ℝ) * (Fintype.card (Fin 4) : ℝ) / 2) ∧
        1 - regularizedGamma ((graphSizeParam S3 : ℝ) / 2)
            ((((1 / 100 : ℝ) * (Fintype.card (Fin 4) : ℝ) *
              ((S3.maxDegree : ℝ) + 1) / (1 / 100 : ℝ)) ^ 2) / 2) ≤
          1 - regularizedGamma ((graphSizeParam S3 : ℝ) / 2)
            (((2 * (1 / 100 : ℝ) * (graphSizeParam S3 : ℝ) / (1 / 100 : ℝ)) ^ 2) / 2)) := by
  dsimp only
  have hD4 : spinDiffSet (fun _ : Fin 4 ↦ true) (fun i : Fin 4 ↦ (i : ℕ) < 2) = {2, 3} := by
    ext x
    fin_cases x <;> simp
  have hD4_card :
      (spinDiffSet (fun _ : Fin 4 ↦ true) (fun i : Fin 4 ↦ (i : ℕ) < 2)).card = 2 := by
    rw [hD4]
    decide
  have hW4_card :
      (linkDiffSet (completeGraph (Fin 4))
        (fun _ : Fin 4 ↦ true) (fun i : Fin 4 ↦ (i : ℕ) < 2)).card = 4 := by
    rw [card_linkDiffSet_completeGraph, hD4_card]
  have hK4_cmp := completeGraph_bound_comparison (N := 4) (by norm_num)
    (δ := (1 / 100 : ℝ)) (ε := (1 / 100 : ℝ)) (by norm_num) (by norm_num)
  have hKG_cmp := kingGraph_op_sharper_than_Linfty (N := 13) (M := 13)
    (by norm_num) (by norm_num) (by norm_num)
    (δ := (1 / 100 : ℝ)) (ε := (1 / 100 : ℝ)) (by norm_num) (by norm_num)
  have hS3_cmp := starGraph_Linfty_sharper_than_op (k := 3) (by norm_num)
    (δ := (1 / 100 : ℝ)) (ε := (1 / 100 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨⟨maxDegree_completeGraph 4, ?_, hD4_card, hW4_card,
      card_linkDiffSet_add_spinDiffSet_completeGraph_le 4 _ _,
      completeGraph_sharper_than_op (N := 4) (by norm_num), hK4_cmp.1, hK4_cmp.2⟩,
    ⟨degree_kingGraph_rectBoard_corner (N := 13) (M := 13) (by norm_num) (by norm_num)
        (Or.inl rfl) (Or.inl rfl),
      degree_kingGraph_rectBoard_side (N := 13) (M := 13) (by norm_num) (by norm_num)
        (Or.inl ⟨Or.inl rfl, by dsimp; omega, by dsimp; omega⟩),
      degree_kingGraph_rectBoard_interior (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega),
      maxDegree_kingGraph_rectBoard (N := 13) (M := 13) (by norm_num) (by norm_num),
      ?_, ?_,
      kingGraph_op_lt_graphSizeParam_of_thirteen_le
        (N := 13) (M := 13) (by norm_num) (by norm_num),
      hKG_cmp⟩,
    ⟨maxDegree_starGraph 3, card_edgeFinset_starGraph 3, graphSizeParam_starGraph 3,
      graphSizeParam_lt_starGraph_op (k := 3) (by norm_num), hS3_cmp⟩⟩
  · rw [graphSizeParam_eq_card_edgeFinset_add, card_edgeFinset_completeGraph, Fintype.card_fin]
    decide
  · rw [card_edgeFinset_kingGraph_rectBoard (N := 13) (M := 13) (by norm_num) (by norm_num)]
  · rw [graphSizeParam_eq_card_edgeFinset_add,
      card_edgeFinset_kingGraph_rectBoard (N := 13) (M := 13) (by norm_num) (by norm_num),
      card_rectBoard]

end NonVacuity

end Papers.arxiv_2105_00449
