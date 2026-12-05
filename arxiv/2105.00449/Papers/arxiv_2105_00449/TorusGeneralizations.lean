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

public import Papers.arxiv_2105_00449.OrderPreservation
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Probability.Distributions.FoldedNormal.Basic
import TauCeti.Probability.Distributions.FoldedNormal.Moments

/-!
# Higher-Dimensional Discrete Torus Energy Margin Bounds

Canonical $d$-dimensional discrete torus graph $(\mathbb{Z}/(n+3)\mathbb{Z})^d$ via
`SimpleGraph.boxPower`, edge enumeration, deterministic upper bound and almost sure $\limsup$
bound on the normalized total energy margin $R_H / N$ for i.i.d. standard Gaussian couplings, and
two deterministic lower bounds: the Cauchy–Schwarz bound with factor $1 / \sqrt{d N}$ and the
exact bound $R_H \ge N^{-1/2} \sum_b |J_b|$ proved via a $3d$-matching decomposition. All results
are proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2105.00449».torusGraph`, `Papers.«arxiv-2105.00449».torusGraph_def`,
  `Papers.«arxiv-2105.00449».torusGraph_adj`: canonical $d$-dimensional discrete torus graph on
  `Fin d → Fin L`.
- `Papers.«arxiv-2105.00449».torusEdgeEquiv`, `Papers.«arxiv-2105.00449».card_edgeSet_torusGraph`:
  edge bijection `(Fin d → Fin (n + 3)) × Fin d ≃ (torusGraph d (n + 3)).edgeSet` and edge count
  $d (n + 3)^d$.
- `Papers.«arxiv-2105.00449».totalMargin_isingEnergy_zero_le`,
  `Papers.«arxiv-2105.00449».totalMargin_torusGraph_edgeSet_le`,
  `Papers.«arxiv-2105.00449».totalMargin_torusGraph_le`: deterministic upper bound
  $R_H \le 2 \sum_b |J_b|$.
- `Papers.«arxiv-2105.00449».limsup_totalMargin_torusGraph_ae`: almost sure asymptotic bound
  $\limsup_n R_{H_n} / (n + 3)^d \le 2 d \sqrt{2 / \pi}$.
- `Papers.«arxiv-2105.00449».sum_abs_div_sqrt_edge_le_totalMargin`: Cauchy–Schwarz lower bound
  $(d N)^{-1/2} \sum_b |J_b| \le R_H$ for $d \ge 1$.
- `Papers.«arxiv-2105.00449».two_mul_sum_abs_matching_le_totalMargin`,
  `Papers.«arxiv-2105.00449».sum_abs_div_sqrt_card_le_totalMargin`: matching lower bound and
  $N^{-1/2} \sum_b |J_b| \le R_H$ for all $d, n \in \mathbb{N}$.
- `Papers.«arxiv-2105.00449».torusGraph_two_three_sanity`: concrete verification on
  `torusGraph 2 3`.

## Source correspondence
From `Paper_Stability.tex` (`arXiv:2105.00449`):
- Section 4.2 (`Generalizations`, lines 846–888): `torusGraph`, `totalMargin_torusGraph_le`,
  `limsup_totalMargin_torusGraph_ae` (Equation (4.13), lines 880–882),
  `sum_abs_div_sqrt_edge_le_totalMargin`, `sum_abs_div_sqrt_card_le_totalMargin` (Equation
  (4.14), lines 883–886).

## Formalization Notes
None in this module. Note that in Section 4.2 (lines 883–886), invoking Lemma 3.1
with Cauchy–Schwarz directly yields $(d N)^{-1/2} \sum_b |J_b| \le R_H$
(`sum_abs_div_sqrt_edge_le_totalMargin`), whereas the displayed inequality
$N^{-1/2} \sum_b |J_b| \le R_H$ (`sum_abs_div_sqrt_card_le_totalMargin`) remains true for all $d$
and $n$ and is proved here via a $3d$-matching decomposition.
-/

public section

namespace Papers.arxiv_2105_00449

open Finset Function ProbabilityTheory SimpleGraph MeasureTheory Filter

section TorusCarrier

/-- Canonical $d$-dimensional discrete torus graph on vertex set `Fin d → Fin L`, defined as the
$d$-fold Cartesian box power of `cycleGraph L`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Fin d → Fin L) :=
  SimpleGraph.boxPower d (cycleGraph L)

/-- Definitional unfolding of `torusGraph`. -/
theorem torusGraph_def (d L : ℕ) :
    torusGraph d L = SimpleGraph.boxPower d (cycleGraph L) := by
  rfl

@[simp]
theorem torusGraph_adj {d L : ℕ} {x y : Fin d → Fin L} :
    (torusGraph d L).Adj x y ↔
      ∃ k : Fin d, (cycleGraph L).Adj (x k) (y k) ∧ ∀ j : Fin d, j ≠ k → x j = y j := by
  rw [torusGraph_def, SimpleGraph.boxPower_adj]

/-- Decidable adjacency relation on `torusGraph d L`. -/
instance instDecidableRelTorusGraphAdj (d L : ℕ) : DecidableRel (torusGraph d L).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.boxPower d (cycleGraph L)).Adj)

private lemma torusEdge_adj (d n : ℕ) (x : Fin d → Fin (n + 3)) (k : Fin d) :
    (torusGraph d (n + 3)).Adj x (Function.update x k (x k + 1)) := by
  rw [torusGraph_adj]
  refine ⟨k, ?_, fun j hj ↦ by simp [hj]⟩
  rw [SimpleGraph.cycleGraph_adj]
  right
  simp

private lemma one_ne_zero_fin_add_three (n : ℕ) : (1 : Fin (n + 3)) ≠ 0 := by
  intro h
  have hv : (1 : Fin (n + 3)).val = (0 : Fin (n + 3)).val := congrArg Fin.val h
  change 1 % (n + 3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma two_ne_zero_fin_add_three' (n : ℕ) : (2 : Fin (n + 3)) ≠ 0 := by
  intro h
  have hv : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val := congrArg Fin.val h
  change 2 % (n + 3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Canonical equivalence between `(Fin d → Fin (n + 3)) × Fin d` and the edge set of
`torusGraph d (n + 3)`, sending `(x, k)` to the edge `{x, Function.update x k (x k + 1)}`. -/
noncomputable def torusEdgeEquiv (d n : ℕ) :
    (Fin d → Fin (n + 3)) × Fin d ≃ (torusGraph d (n + 3)).edgeSet :=
  Equiv.ofBijective
    (fun p ↦ ⟨s(p.1, Function.update p.1 p.2 (p.1 p.2 + 1)), torusEdge_adj d n p.1 p.2⟩) <| by
    constructor
    · rintro ⟨x, k⟩ ⟨x', k'⟩ h
      have hs : s(x, Function.update x k (x k + 1)) = s(x', Function.update x' k' (x' k' + 1)) :=
        congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨hx, hupd⟩ | ⟨h1, h2⟩
      · subst hx
        have hk : k = k' := by
          by_contra hne
          have hev := congrFun hupd k
          simp only [Function.update_self, Function.update_of_ne hne] at hev
          have h10 : (1 : Fin (n + 3)) = 0 := by
            calc (1 : Fin (n + 3)) = x k + 1 - x k := (add_sub_cancel_left (x k) 1).symm
              _ = x k - x k := by rw [hev]
              _ = 0 := sub_self _
          exact one_ne_zero_fin_add_three n h10
        subst hk
        rfl
      · exfalso
        have hk : k = k' := by
          by_contra hne
          have hevx : x k = x' k := by
            have := congrFun h1 k
            simpa [Function.update_of_ne hne] using this
          have hevy : x k + 1 = x' k := by
            have := congrFun h2 k
            simpa using this
          rw [hevx] at hevy
          have h10 : (1 : Fin (n + 3)) = 0 := by
            calc (1 : Fin (n + 3)) = (x' k + 1) - x' k := (add_sub_cancel_left (x' k) 1).symm
              _ = x' k - x' k := by rw [hevy]
              _ = 0 := sub_self _
          exact one_ne_zero_fin_add_three n h10
        subst hk
        have hx1 : x k = x' k + 1 := by
          have := congrFun h1 k
          simpa using this
        have hx2 : x k + 1 = x' k := by
          have := congrFun h2 k
          simpa using this
        have h20 : (2 : Fin (n + 3)) = 0 := by
          calc (2 : Fin (n + 3)) = 1 + 1 := rfl
            _ = x k + (1 + 1) - x k := (add_sub_cancel_left (x k) (1 + 1)).symm
            _ = (x k + 1) + 1 - x k := by rw [add_assoc]
            _ = x' k + 1 - x k := by rw [hx2]
            _ = x k - x k := by rw [← hx1]
            _ = 0 := sub_self _
        exact two_ne_zero_fin_add_three' n h20
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (torusGraph d (n + 3)).Adj u v := he
        obtain ⟨k, hadj, hother⟩ := torusGraph_adj.mp huv
        rcases SimpleGraph.cycleGraph_adj.mp hadj with h1 | h2
        · refine ⟨(v, k), Subtype.ext ?_⟩
          dsimp only
          have hupd : Function.update v k (v k + 1) = u := by
            funext j
            by_cases hj : j = k
            · subst hj
              simp only [Function.update_self]
              calc v j + 1 = v j + (u j - v j) := by rw [h1]
                _ = u j := add_sub_cancel _ _
            · rw [Function.update_of_ne hj]
              exact (hother j hj).symm
          rw [hupd]
          exact Sym2.eq_swap
        · refine ⟨(u, k), Subtype.ext ?_⟩
          dsimp only
          have hupd : Function.update u k (u k + 1) = v := by
            funext j
            by_cases hj : j = k
            · subst hj
              simp only [Function.update_self]
              calc u j + 1 = u j + (v j - u j) := by rw [h2]
                _ = v j := add_sub_cancel _ _
            · rw [Function.update_of_ne hj]
              exact hother j hj
          rw [hupd]

@[simp]
theorem torusEdgeEquiv_apply (d n : ℕ) (p : (Fin d → Fin (n + 3)) × Fin d) :
    (torusEdgeEquiv d n p).1 = s(p.1, Function.update p.1 p.2 (p.1 p.2 + 1)) := by
  rfl

/-- The $d$-dimensional discrete torus `torusGraph d (n + 3)` has $d (n + 3)^d$ edges. -/
theorem card_edgeSet_torusGraph (d n : ℕ) :
    Fintype.card (torusGraph d (n + 3)).edgeSet = d * (n + 3) ^ d := by
  rw [← Fintype.card_congr (torusEdgeEquiv d n), Fintype.card_prod, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, mul_comm]

end TorusCarrier

section UpperBoundAndLimsup

/-- Deterministic upper bound on the total energy margin of any zero-field Ising Hamiltonian:
$R_H \le 2 \sum_{b \in E} |J_b|$. -/
theorem totalMargin_isingEnergy_zero_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (J : G.edgeSet → ℝ) :
    totalMargin (isingEnergy G J 0) ≤ 2 * ∑ b : G.edgeSet, |J b| := by
  have hH_le : ∀ σ : V → Bool, |isingEnergy G J 0 σ| ≤ ∑ b : G.edgeSet, |J b| := fun σ ↦ by
    rw [isingEnergy_def]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, abs_neg]
    calc |∑ b : G.edgeSet, J b * edgeSpinProd σ b.1|
        ≤ ∑ b : G.edgeSet, |J b * edgeSpinProd σ b.1| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : G.edgeSet, |J b| := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [abs_mul, abs_edgeSpinProd, mul_one]
  refine totalMargin_le_of_forall _ fun ξ η ↦ ?_
  calc |isingEnergy G J 0 ξ - isingEnergy G J 0 η|
      ≤ |isingEnergy G J 0 ξ| + |isingEnergy G J 0 η| := abs_sub _ _
    _ ≤ (∑ b : G.edgeSet, |J b|) + ∑ b : G.edgeSet, |J b| :=
        add_le_add (hH_le ξ) (hH_le η)
    _ = 2 * ∑ b : G.edgeSet, |J b| := by ring

/-- Upper bound on the total energy margin of the $d$-dimensional torus in terms of edge
couplings. -/
theorem totalMargin_torusGraph_edgeSet_le (d n : ℕ) (J : (torusGraph d (n + 3)).edgeSet → ℝ) :
    totalMargin (isingEnergy (torusGraph d (n + 3)) J 0) ≤
      2 * ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| :=
  totalMargin_isingEnergy_zero_le (torusGraph d (n + 3)) J

/-- Upper bound on the total energy margin of the $d$-dimensional torus indexed by
`(Fin d → Fin (n + 3)) × Fin d`. -/
theorem totalMargin_torusGraph_le (d n : ℕ) (J : (torusGraph d (n + 3)).edgeSet → ℝ) :
    totalMargin (isingEnergy (torusGraph d (n + 3)) J 0) ≤
      2 * ∑ p : (Fin d → Fin (n + 3)) × Fin d, |J (torusEdgeEquiv d n p)| := by
  have hsum : ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| =
      ∑ p : (Fin d → Fin (n + 3)) × Fin d, |J (torusEdgeEquiv d n p)| :=
    (Equiv.sum_comp (torusEdgeEquiv d n) (fun b ↦ |J b|)).symm
  rw [← hsum]
  exact totalMargin_torusGraph_edgeSet_le d n J

/-- Almost sure $\limsup$ upper bound for the normalized total energy margin on the
$d$-dimensional discrete torus with standard Gaussian couplings that are pairwise independent along
each coordinate direction. -/
theorem limsup_totalMargin_torusGraph_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (d : ℕ) (Jseq : Fin d → ℕ → Ω → ℝ)
    (hindep : ∀ k, Pairwise ((· ⟂ᵢ[P] ·) on Jseq k))
    (hJ : ∀ k i, HasLaw (Jseq k i) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P,
      Filter.limsup
        (fun n : ℕ ↦
          totalMargin
            (isingEnergy (torusGraph d (n + 3))
              (fun b ↦ let p := (torusEdgeEquiv d n).symm b;
                Jseq p.2 (Fintype.equivFin (Fin d → Fin (n + 3)) p.1).val ω) 0) /
            (((n + 3) ^ d : ℕ) : ℝ))
        atTop ≤ 2 * (d : ℝ) * Real.sqrt (2 / Real.pi) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hzero : ∀ n : ℕ,
        totalMargin
          (isingEnergy (torusGraph 0 (n + 3))
            (fun b ↦ let p := (torusEdgeEquiv 0 n).symm b;
              Jseq p.2 (Fintype.equivFin (Fin 0 → Fin (n + 3)) p.1).val ω) 0) /
          (((n + 3) ^ 0 : ℕ) : ℝ) = 0 := fun n ↦ by
      have hcard : Fintype.card (torusGraph 0 (n + 3)).edgeSet = 0 := by
        rw [card_edgeSet_torusGraph, zero_mul]
      have : IsEmpty (torusGraph 0 (n + 3)).edgeSet := Fintype.card_eq_zero_iff.mp hcard
      have hle :
          totalMargin
            (isingEnergy (torusGraph 0 (n + 3))
              (fun b ↦ let p := (torusEdgeEquiv 0 n).symm b;
                Jseq p.2 (Fintype.equivFin (Fin 0 → Fin (n + 3)) p.1).val ω) 0) ≤ 0 := by
        have h := totalMargin_torusGraph_edgeSet_le 0 n
          (fun b ↦ let p := (torusEdgeEquiv 0 n).symm b;
            Jseq p.2 (Fintype.equivFin (Fin 0 → Fin (n + 3)) p.1).val ω)
        simpa using h
      have heq :
          totalMargin
            (isingEnergy (torusGraph 0 (n + 3))
              (fun b ↦ let p := (torusEdgeEquiv 0 n).symm b;
                Jseq p.2 (Fintype.equivFin (Fin 0 → Fin (n + 3)) p.1).val ω) 0) = 0 :=
        le_antisymm hle (totalMargin_nonneg _)
      simp [heq]
    simp_rw [hzero, Filter.limsup_const]
    norm_num
  · have hk_ae : ∀ k : Fin d,
        ∀ᵐ ω ∂P,
          Tendsto
            (fun m : ℕ ↦ (∑ i ∈ Finset.range m, |Jseq k i ω|) / (m : ℝ))
            atTop (nhds (Real.sqrt (2 / Real.pi))) := fun k ↦ by
      let X : ℕ → Ω → ℝ := fun i ω ↦ |Jseq k i ω|
      have hX_law : ∀ i, HasLaw (X i) (TauCeti.Probability.foldedNormalMeasure 0 1) P :=
        fun i ↦ by
          simpa [X] using
            (hJ k i).abs_gaussianReal_foldedNormalMeasure (one_ne_zero : (1 : NNReal) ≠ 0)
      have hX_int : Integrable (X 0) P := by
        simpa using (hX_law 0).integrable_pow_foldedNormalMeasure 1
      have hX_indep : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun i j hij ↦
        (hindep k hij).comp continuous_abs.measurable continuous_abs.measurable
      have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
        (hX_law i).identDistrib (hX_law 0)
      have hX_mean : ∫ ω, X 0 ω ∂P = Real.sqrt (2 / Real.pi) := by
        simpa using (hX_law 0).integral_foldedNormalMeasure zero_lt_one
      have hSLLN := strong_law_ae_real X hX_int hX_indep hX_ident
      rwa [hX_mean] at hSLLN
    filter_upwards [ae_all_iff.mpr hk_ae] with ω hω
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (n + 3) ^ d) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_self_pow hd0 (n + 3)) (tendsto_add_atTop_nat 3)
    have hterm : ∀ k : Fin d,
        Tendsto
          (fun n : ℕ ↦
            (∑ i ∈ Finset.range ((n + 3) ^ d), |Jseq k i ω|) / (((n + 3) ^ d : ℕ) : ℝ))
          atTop (nhds (Real.sqrt (2 / Real.pi))) := fun k ↦
      (hω k).comp hpow_atTop
    have hsum_lim :
        Tendsto
          (fun n : ℕ ↦
            2 * ∑ k : Fin d,
              (∑ i ∈ Finset.range ((n + 3) ^ d), |Jseq k i ω|) / (((n + 3) ^ d : ℕ) : ℝ))
          atTop (nhds (2 * (d : ℝ) * Real.sqrt (2 / Real.pi))) := by
      have hfin := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun k _ ↦ hterm k
      have hconst :
          ∑ _k : Fin d, Real.sqrt (2 / Real.pi) = (d : ℝ) * Real.sqrt (2 / Real.pi) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst] at hfin
      simpa only [mul_assoc] using hfin.const_mul 2
    let u : ℕ → ℝ := fun n ↦
      totalMargin
        (isingEnergy (torusGraph d (n + 3))
          (fun b ↦ let p := (torusEdgeEquiv d n).symm b;
            Jseq p.2 (Fintype.equivFin (Fin d → Fin (n + 3)) p.1).val ω) 0) /
        (((n + 3) ^ d : ℕ) : ℝ)
    let v : ℕ → ℝ := fun n ↦
      2 * ∑ k : Fin d,
        (∑ i ∈ Finset.range ((n + 3) ^ d), |Jseq k i ω|) / (((n + 3) ^ d : ℕ) : ℝ)
    have hle : ∀ n : ℕ, u n ≤ v n := fun n ↦ by
      have hN_pos : (0 : ℝ) < (((n + 3) ^ d : ℕ) : ℝ) := by positivity
      have hup := totalMargin_torusGraph_le d n
        (fun b ↦ let p := (torusEdgeEquiv d n).symm b;
          Jseq p.2 (Fintype.equivFin (Fin d → Fin (n + 3)) p.1).val ω)
      have hsimp :
          ∑ p : (Fin d → Fin (n + 3)) × Fin d,
              |let q := (torusEdgeEquiv d n).symm (torusEdgeEquiv d n p);
               Jseq q.2 (Fintype.equivFin (Fin d → Fin (n + 3)) q.1).val ω| =
            ∑ k : Fin d, ∑ i ∈ Finset.range ((n + 3) ^ d), |Jseq k i ω| := by
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type_right]
        dsimp only
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcard : Fintype.card (Fin d → Fin (n + 3)) = (n + 3) ^ d := by
          simp
        rw [Fintype.sum_equiv (Fintype.equivFin (Fin d → Fin (n + 3)))
          (fun x ↦ |Jseq k (Fintype.equivFin (Fin d → Fin (n + 3)) x).val ω|)
          (fun i ↦ |Jseq k i.val ω|) (fun _ ↦ rfl)]
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ |Jseq k i ω|), hcard]
      rw [hsimp] at hup
      have hdiv := div_le_div_of_nonneg_right hup hN_pos.le
      calc u n
          ≤ (2 * ∑ k : Fin d, ∑ i ∈ Finset.range ((n + 3) ^ d), |Jseq k i ω|) /
              (((n + 3) ^ d : ℕ) : ℝ) := hdiv
        _ = v n := by
            dsimp only [v]
            rw [mul_div_assoc, Finset.sum_div]
    have hcob : atTop.IsCoboundedUnder (· ≤ ·) u :=
      Filter.isCoboundedUnder_le_of_le atTop fun n ↦
        div_nonneg (totalMargin_nonneg _) (Nat.cast_nonneg _)
    exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall hle) hcob
      hsum_lim.isBoundedUnder_le).trans_eq hsum_lim.limsup_eq

end UpperBoundAndLimsup

section LowerBounds

/-- Cauchy–Schwarz lower bound on the $d$-dimensional discrete torus (`d ≥ 1`):
$(d (n + 3)^d)^{-1/2} \sum_b |J_b| \le R_H$. -/
theorem sum_abs_div_sqrt_edge_le_totalMargin (d n : ℕ) (hd : 1 ≤ d)
    (J : (torusGraph d (n + 3)).edgeSet → ℝ) :
    (∑ b : (torusGraph d (n + 3)).edgeSet, |J b|) /
        Real.sqrt ((d : ℝ) * (((n + 3) ^ d : ℕ) : ℝ)) ≤
      totalMargin (isingEnergy (torusGraph d (n + 3)) J 0) := by
  have hden_pos : 0 < Real.sqrt ((d : ℝ) * (((n + 3) ^ d : ℕ) : ℝ)) := by
    refine Real.sqrt_pos.mpr ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpow_pos : (0 : ℝ) < (((n + 3) ^ d : ℕ) : ℝ) := by positivity
    exact mul_pos hd_pos hpow_pos
  have hcs :
      (∑ b : (torusGraph d (n + 3)).edgeSet, |J b|) ^ 2 ≤
        ((d : ℝ) * (((n + 3) ^ d : ℕ) : ℝ)) *
          couplingsEnergy (torusGraph d (n + 3)) J 0 := by
    let Euniv : Finset (torusGraph d (n + 3)).edgeSet := Finset.univ
    have hsq := sq_sum_le_card_mul_sum_sq (s := Euniv) (f := fun b ↦ |J b|)
    have hcard : (Euniv.card : ℝ) = (d : ℝ) * (((n + 3) ^ d : ℕ) : ℝ) := by
      dsimp only [Euniv]
      rw [Finset.card_univ, card_edgeSet_torusGraph]
      push_cast
      rfl
    have hcoup :
        couplingsEnergy (torusGraph d (n + 3)) J 0 =
          ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| ^ 2 := by
      rw [couplingsEnergy_def]
      simp [sq_abs]
    simpa only [Euniv, hcard, hcoup] using hsq
  have hsqrt :
      ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| ≤
        Real.sqrt ((d : ℝ) * (((n + 3) ^ d : ℕ) : ℝ)) *
          Real.sqrt (couplingsEnergy (torusGraph d (n + 3)) J 0) := by
    calc ∑ b : (torusGraph d (n + 3)).edgeSet, |J b|
        = Real.sqrt ((∑ b : (torusGraph d (n + 3)).edgeSet, |J b|) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
      _ ≤ Real.sqrt (((d : ℝ) * (((n + 3) ^ d : ℕ) : ℝ)) *
            couplingsEnergy (torusGraph d (n + 3)) J 0) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt ((d : ℝ) * (((n + 3) ^ d : ℕ) : ℝ)) *
            Real.sqrt (couplingsEnergy (torusGraph d (n + 3)) J 0) :=
          Real.sqrt_mul (by positivity) _
  have hdiv :
      (∑ b : (torusGraph d (n + 3)).edgeSet, |J b|) /
          Real.sqrt ((d : ℝ) * (((n + 3) ^ d : ℕ) : ℝ)) ≤
        Real.sqrt (couplingsEnergy (torusGraph d (n + 3)) J 0) :=
    (div_le_iff₀ hden_pos).mpr (by simpa [mul_comm] using hsqrt)
  exact hdiv.trans (sqrt_couplingsEnergy_le_totalMargin (torusGraph d (n + 3)) J 0)

private lemma sym2_eq_of_mem_of_mem_of_ne {V : Type*} {e : Sym2 V} {x y u v : V}
    (hne : x ≠ y) (he : e = s(u, v)) (hx : x ∈ e) (hy : y ∈ e) :
    s(x, y) = e := by
  subst he
  simp only [Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

private lemma sum_eq_zero_of_involutive {α : Type*} [Fintype α] (g : α → α)
    (hg : Function.Involutive g) (f : α → ℝ) (hf : ∀ a, f (g a) = -f a) :
    ∑ a : α, f a = 0 := by
  have h : ∑ a : α, f a = ∑ a : α, f (g a) := (Equiv.sum_comp hg.toPerm f).symm
  simp_rw [hf, Finset.sum_neg_distrib] at h
  linarith

private lemma isingSpin_beq_mul_isingSpin_beq (a b c d : Bool) :
    isingSpin (a == b) * isingSpin (c == d) =
      (isingSpin a * isingSpin c) * (isingSpin b * isingSpin d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num

private lemma isingSpin_decide_nonneg (r : ℝ) :
    r * (isingSpin true * isingSpin (decide (0 ≤ r))) = |r| := by
  by_cases hr : 0 ≤ r
  · simp [hr, abs_of_nonneg hr]
  · simp [hr, abs_of_neg (lt_of_not_ge hr)]

private lemma isingSpin_not_decide_nonneg (r : ℝ) :
    r * (isingSpin true * isingSpin !(decide (0 ≤ r))) = -|r| := by
  by_cases hr : 0 ≤ r
  · simp [hr, abs_of_nonneg hr]
  · simp [hr, abs_of_neg (lt_of_not_ge hr)]

/-- For any finite simple graph `G` and any matching `M` (pairwise vertex-disjoint edges),
$2 \sum_{b \in M} |J_b| \le R_H$. -/
theorem two_mul_sum_abs_matching_le_totalMargin {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (J : G.edgeSet → ℝ) (M : Finset G.edgeSet)
    (hM : ∀ b₁ ∈ M, ∀ b₂ ∈ M, b₁ ≠ b₂ → ∀ v : V, v ∈ b₁.1 → v ∉ b₂.1) :
    2 * ∑ b ∈ M, |J b| ≤ totalMargin (isingEnergy G J 0) := by
  classical
  have hex : ∀ e : M, ∃ u v : V, u ≠ v ∧ e.1.1 = s(u, v) := fun e ↦ by
    obtain ⟨e', he'⟩ := e.1
    induction e' using Sym2.ind with
    | _ u v => exact ⟨u, v, G.ne_of_adj he', rfl⟩
  let uEnd : M → V := fun e ↦ Classical.choose (hex e)
  let vEnd : M → V := fun e ↦ Classical.choose (Classical.choose_spec (hex e))
  have huv_ne : ∀ e : M, uEnd e ≠ vEnd e := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (hex e))).1
  have he_eq : ∀ e : M, e.1.1 = s(uEnd e, vEnd e) := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (hex e))).2
  have huniq : ∀ (e : M) {v : V} (hv : v ∈ e.1.1) (h : ∃ e' : M, v ∈ e'.1.1),
      Classical.choose h = e := fun e v hv h ↦ by
    by_contra hne
    have hne1 : (Classical.choose h).1 ≠ e.1 := fun heq ↦ hne (Subtype.ext heq)
    exact hM (Classical.choose h).1 (Classical.choose h).2 e.1 e.2 hne1 v
      (Classical.choose_spec h) hv
  let σ₀ : V → Bool := fun x ↦
    if h : ∃ e : M, x ∈ e.1.1 then
      if x = uEnd (Classical.choose h) then true else decide (0 ≤ J (Classical.choose h).1)
    else true
  let τ₀ : V → Bool := fun x ↦
    if h : ∃ e : M, x ∈ e.1.1 then
      if x = uEnd (Classical.choose h) then true else !(decide (0 ≤ J (Classical.choose h).1))
    else true
  have hσ₀ : ∀ e : M, J e.1 * edgeSpinProd σ₀ e.1.1 = |J e.1| := fun e ↦ by
    have hu_mem : uEnd e ∈ e.1.1 := by rw [he_eq e]; simp
    have hv_mem : vEnd e ∈ e.1.1 := by rw [he_eq e]; simp
    have hu_ex : ∃ e' : M, uEnd e ∈ e'.1.1 := ⟨e, hu_mem⟩
    have hv_ex : ∃ e' : M, vEnd e ∈ e'.1.1 := ⟨e, hv_mem⟩
    have hσu : σ₀ (uEnd e) = true := by
      dsimp only [σ₀]
      rw [dite_eq_left hu_ex, huniq e hu_mem hu_ex, ite_eq_left rfl]
    have hσv : σ₀ (vEnd e) = decide (0 ≤ J e.1) := by
      dsimp only [σ₀]
      rw [dite_eq_left hv_ex, huniq e hv_mem hv_ex, ite_eq_right (huv_ne e).symm]
    rw [he_eq e, edgeSpinProd_mk, hσu, hσv, isingSpin_decide_nonneg]
  have hτ₀ : ∀ e : M, J e.1 * edgeSpinProd τ₀ e.1.1 = -|J e.1| := fun e ↦ by
    have hu_mem : uEnd e ∈ e.1.1 := by rw [he_eq e]; simp
    have hv_mem : vEnd e ∈ e.1.1 := by rw [he_eq e]; simp
    have hu_ex : ∃ e' : M, uEnd e ∈ e'.1.1 := ⟨e, hu_mem⟩
    have hv_ex : ∃ e' : M, vEnd e ∈ e'.1.1 := ⟨e, hv_mem⟩
    have hτu : τ₀ (uEnd e) = true := by
      dsimp only [τ₀]
      rw [dite_eq_left hu_ex, huniq e hu_mem hu_ex, ite_eq_left rfl]
    have hτv : τ₀ (vEnd e) = !(decide (0 ≤ J e.1)) := by
      dsimp only [τ₀]
      rw [dite_eq_left hv_ex, huniq e hv_mem hv_ex, ite_eq_right (huv_ne e).symm]
    rw [he_eq e, edgeSpinProd_mk, hτu, hτv, isingSpin_not_decide_nonneg]
  let T := (M → Bool) × (V → Bool)
  let mask : T → V → Bool := fun p x ↦
    if h : ∃ e : M, x ∈ e.1.1 then p.1 (Classical.choose h) else p.2 x
  let pert : (V → Bool) → T → V → Bool := fun σ p x ↦ (σ x == mask p x)
  have hsum_edge_mem : ∀ (σ : V → Bool) (b : G.edgeSet) (hb : b ∈ M),
      ∑ p : T, edgeSpinProd (pert σ p) b.1 = (Fintype.card T : ℝ) * edgeSpinProd σ b.1 := by
    intro σ b hb
    obtain ⟨e', he'⟩ := b
    induction e' using Sym2.ind with
    | _ x y =>
      have hx_ex : ∃ e : M, x ∈ e.1.1 := ⟨⟨⟨s(x, y), he'⟩, hb⟩, by simp⟩
      have hy_ex : ∃ e : M, y ∈ e.1.1 := ⟨⟨⟨s(x, y), he'⟩, hb⟩, by simp⟩
      have hterm : ∀ p : T, edgeSpinProd (pert σ p) s(x, y) = edgeSpinProd σ s(x, y) := fun p ↦ by
        have hmx : mask p x = p.1 ⟨⟨s(x, y), he'⟩, hb⟩ := by
          dsimp only [mask]
          rw [dite_eq_left hx_ex, huniq ⟨⟨s(x, y), he'⟩, hb⟩ (by simp) hx_ex]
        have hmy : mask p y = p.1 ⟨⟨s(x, y), he'⟩, hb⟩ := by
          dsimp only [mask]
          rw [dite_eq_left hy_ex, huniq ⟨⟨s(x, y), he'⟩, hb⟩ (by simp) hy_ex]
        simp only [edgeSpinProd_mk, pert]
        rw [isingSpin_beq_mul_isingSpin_beq, hmx, hmy, ← sq, isingSpin_sq, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_edge_notMem : ∀ (σ : V → Bool) (b : G.edgeSet), b ∉ M →
      ∑ p : T, edgeSpinProd (pert σ p) b.1 = 0 := by
    intro σ b hb
    obtain ⟨e', he'⟩ := b
    induction e' using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := G.ne_of_adj he'
      have hprod :
          ∑ p : T, edgeSpinProd (pert σ p) s(x, y) =
            edgeSpinProd σ s(x, y) * ∑ p : T, isingSpin (mask p x) * isingSpin (mask p y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [edgeSpinProd_mk, pert]
        exact isingSpin_beq_mul_isingSpin_beq _ _ _ _
      rw [hprod]
      suffices hzero : ∑ p : T, isingSpin (mask p x) * isingSpin (mask p y) = 0 by
        rw [hzero, mul_zero]
      by_cases hx : ∃ e : M, x ∈ e.1.1
      · by_cases hy : ∃ e : M, y ∈ e.1.1
        · let e₁ := Classical.choose hx
          let e₂ := Classical.choose hy
          have he₁₂ : e₁ ≠ e₂ := by
            intro heq
            have hy1 : y ∈ e₁.1.1 := heq ▸ Classical.choose_spec hy
            have hs : s(x, y) = e₁.1.1 :=
              sym2_eq_of_mem_of_mem_of_ne hxy (he_eq e₁) (Classical.choose_spec hx) hy1
            have hbe : (⟨s(x, y), he'⟩ : G.edgeSet) = e₁.1 := Subtype.ext hs
            exact hb (hbe ▸ e₁.2)
          let g : T → T := fun p ↦ (Function.update p.1 e₁ (!p.1 e₁), p.2)
          have hg : Function.Involutive g := fun p ↦ by
            ext1
            · ext e
              by_cases h : e = e₁
              · subst h; simp [g]
              · simp [g, h]
            · rfl
          refine sum_eq_zero_of_involutive g hg _ fun p ↦ ?_
          have hmx : mask (g p) x = !mask p x := by
            dsimp only [mask, g]
            rw [dite_eq_left hx, dite_eq_left hx, Function.update_self]
          have hmy : mask (g p) y = mask p y := by
            dsimp only [mask, g]
            rw [dite_eq_left hy, dite_eq_left hy, Function.update_of_ne he₁₂.symm]
          rw [hmx, hmy, isingSpin_not, neg_mul]
        · let g : T → T := fun p ↦ (p.1, Function.update p.2 y (!p.2 y))
          have hg : Function.Involutive g := fun p ↦ by
            ext1
            · rfl
            · ext z
              by_cases h : z = y
              · subst h; simp [g]
              · simp [g, h]
          refine sum_eq_zero_of_involutive g hg _ fun p ↦ ?_
          have hmx : mask (g p) x = mask p x := by
            dsimp only [mask, g]
            rw [dite_eq_left hx, dite_eq_left hx]
          have hmy : mask (g p) y = !mask p y := by
            dsimp only [mask, g]
            rw [dite_eq_right hy, dite_eq_right hy, Function.update_self]
          rw [hmx, hmy, isingSpin_not, mul_neg]
      · let g : T → T := fun p ↦ (p.1, Function.update p.2 x (!p.2 x))
        have hg : Function.Involutive g := fun p ↦ by
          ext1
          · rfl
          · ext z
            by_cases h : z = x
            · subst h; simp [g]
            · simp [g, h]
        refine sum_eq_zero_of_involutive g hg _ fun p ↦ ?_
        have hmx : mask (g p) x = !mask p x := by
          dsimp only [mask, g]
          rw [dite_eq_right hx, dite_eq_right hx, Function.update_self]
        have hmy : mask (g p) y = mask p y := by
          dsimp only [mask, g]
          by_cases hy : ∃ e : M, y ∈ e.1.1
          · rw [dite_eq_left hy, dite_eq_left hy]
          · rw [dite_eq_right hy, dite_eq_right hy, Function.update_of_ne hxy.symm]
        rw [hmx, hmy, isingSpin_not, neg_mul]
  have hsum_energy : ∀ σ : V → Bool,
      ∑ p : T, isingEnergy G J 0 (pert σ p) =
        -(Fintype.card T : ℝ) * ∑ b ∈ M, J b * edgeSpinProd σ b.1 := fun σ ↦ by
    simp only [isingEnergy_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hsplit :
        (∑ b : G.edgeSet, ∑ p : T, J b * edgeSpinProd (pert σ p) b.1) =
          ∑ b ∈ M, (Fintype.card T : ℝ) * (J b * edgeSpinProd σ b.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
      have h1 :
          ∑ b ∈ Finset.univ.filter (· ∈ M), ∑ p : T, J b * edgeSpinProd (pert σ p) b.1 =
            ∑ b ∈ M, (Fintype.card T : ℝ) * (J b * edgeSpinProd σ b.1) := by
        have hfilt : Finset.univ.filter (· ∈ M) = M := by
          ext b; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [← Finset.mul_sum, hsum_edge_mem σ b hb]
        ring
      have h2 :
          ∑ b ∈ Finset.univ.filter (· ∉ M), ∑ p : T, J b * edgeSpinProd (pert σ p) b.1 = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [← Finset.mul_sum, hsum_edge_notMem σ b (Finset.mem_filter.mp hb).2, mul_zero]
      rw [h1, h2, add_zero]
    rw [hsplit, ← Finset.mul_sum]
    ring
  have hpos_sum : ∑ p : T, isingEnergy G J 0 (pert σ₀ p) =
      -(Fintype.card T : ℝ) * ∑ b ∈ M, |J b| := by
    rw [hsum_energy σ₀]
    congr 1
    exact Finset.sum_congr rfl fun b hb ↦ hσ₀ ⟨b, hb⟩
  have hneg_sum : ∑ p : T, isingEnergy G J 0 (pert τ₀ p) =
      (Fintype.card T : ℝ) * ∑ b ∈ M, |J b| := by
    rw [hsum_energy τ₀]
    have hsub : ∑ b ∈ M, J b * edgeSpinProd τ₀ b.1 = -∑ b ∈ M, |J b| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb ↦ hτ₀ ⟨b, hb⟩
    rw [hsub]
    ring
  have hdiff_sum :
      ∑ p : T, (isingEnergy G J 0 (pert τ₀ p) - isingEnergy G J 0 (pert σ₀ p)) =
        2 * (Fintype.card T : ℝ) * ∑ b ∈ M, |J b| := by
    rw [Finset.sum_sub_distrib, hneg_sum, hpos_sum]
    ring
  have hupper :
      ∑ p : T, (isingEnergy G J 0 (pert τ₀ p) - isingEnergy G J 0 (pert σ₀ p)) ≤
        (Fintype.card T : ℝ) * totalMargin (isingEnergy G J 0) := by
    calc ∑ p : T, (isingEnergy G J 0 (pert τ₀ p) - isingEnergy G J 0 (pert σ₀ p))
        ≤ ∑ _p : T, totalMargin (isingEnergy G J 0) :=
          Finset.sum_le_sum fun p _ ↦
            (le_abs_self _).trans (abs_sub_le_totalMargin _ _ _)
      _ = (Fintype.card T : ℝ) * totalMargin (isingEnergy G J 0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : Nonempty T := ⟨(fun _ ↦ true, fun _ ↦ true)⟩
  have hT_pos : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (Fintype.card T : ℝ) * (2 * ∑ b ∈ M, |J b|) ≤
      (Fintype.card T : ℝ) * totalMargin (isingEnergy G J 0) := by
    linarith [hdiff_sum, hupper]
  exact le_of_mul_le_mul_left hmul hT_pos

private lemma four_mul_three_pow_ge_nine_mul_sq (d : ℕ) (hd : 1 ≤ d) : 9 * d ^ 2 ≤ 4 * 3 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    rcases k with _ | _ | m
    · norm_num
    · norm_num
    · have hk : 1 ≤ m + 2 := by omega
      have hih := ih hk
      have hstep : 9 * (m + 3) ^ 2 ≤ 3 * (9 * (m + 2) ^ 2) := by
        nlinarith
      calc 9 * (m + 3) ^ 2 ≤ 3 * (9 * (m + 2) ^ 2) := hstep
        _ ≤ 3 * (4 * 3 ^ (m + 2)) := by gcongr
        _ = 4 * 3 ^ (m + 3) := by ring

private def torusMatchingBucket (d n : ℕ) (p : (Fin d → Fin (n + 3)) × Fin d) : Fin d × Fin 3 :=
  (p.2,
    if (p.1 p.2).val = n + 2 then 0
    else if (p.1 p.2).val % 2 = 0 then 1
    else 2)

private lemma torusMatchingBucket_eq (d n : ℕ) (x : Fin d → Fin (n + 3)) (k k₀ : Fin d)
    (c : Fin 3) (h : torusMatchingBucket d n (x, k) = (k₀, c)) :
    k = k₀ ∧
      ((c = 0 ∧ (x k).val = n + 2) ∨
       (c ≠ 0 ∧ (x k).val < n + 2 ∧ (x k).val % 2 = if c = 1 then 0 else 1)) := by
  dsimp only [torusMatchingBucket] at h
  rw [Prod.mk.injEq] at h
  refine ⟨h.1, ?_⟩
  have hlt : (x k).val < n + 3 := (x k).isLt
  by_cases h1 : (x k).val = n + 2
  · left
    exact ⟨by simpa [h1] using h.2.symm, h1⟩
  · by_cases h2 : (x k).val % 2 = 0
    · right
      have hc : c = 1 := by simpa [h1, h2] using h.2.symm
      exact ⟨by simp [hc], by omega, by simp [hc, h2]⟩
    · right
      have hc : c = 2 := by simpa [h1, h2] using h.2.symm
      exact ⟨by simp [hc], by omega, by simp [hc]; omega⟩

private lemma torusMatching_disjoint (d n : ℕ) (kc : Fin d × Fin 3) :
    let P := (Finset.univ : Finset ((Fin d → Fin (n + 3)) × Fin d)).filter
      fun p ↦ torusMatchingBucket d n p = kc
    let M := P.image (torusEdgeEquiv d n)
    ∀ b₁ ∈ M, ∀ b₂ ∈ M, b₁ ≠ b₂ → ∀ v : Fin d → Fin (n + 3), v ∈ b₁.1 → v ∉ b₂.1 := by
  intro P M b₁ hb₁ b₂ hb₂ hne v hv₁ hv₂
  rcases Finset.mem_image.mp hb₁ with ⟨⟨x, kx⟩, hpx, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨⟨y, ky⟩, hpy, rfl⟩
  obtain ⟨k₀, c⟩ := kc
  obtain ⟨hkx, hcx⟩ := torusMatchingBucket_eq d n x kx k₀ c (Finset.mem_filter.mp hpx).2
  obtain ⟨hky, hcy⟩ := torusMatchingBucket_eq d n y ky k₀ c (Finset.mem_filter.mp hpy).2
  subst kx
  subst ky
  simp only [torusEdgeEquiv_apply, Sym2.mem_iff] at hv₁ hv₂
  have hother : ∀ j : Fin d, j ≠ k₀ → x j = y j := fun j hj ↦ by
    have hvx : v j = x j := by
      rcases hv₁ with rfl | rfl
      · rfl
      · simp [Function.update_of_ne hj]
    have hvy : v j = y j := by
      rcases hv₂ with rfl | rfl
      · rfl
      · simp [Function.update_of_ne hj]
    exact hvx.symm.trans hvy
  have hcoord : x k₀ = y k₀ := by
    have hvk₁ : v k₀ = x k₀ ∨ v k₀ = x k₀ + 1 := by
      rcases hv₁ with rfl | rfl
      · left; rfl
      · right; simp
    have hvk₂ : v k₀ = y k₀ ∨ v k₀ = y k₀ + 1 := by
      rcases hv₂ with rfl | rfl
      · left; rfl
      · right; simp
    have h1val : (1 : Fin (n + 3)).val = 1 := by
      change 1 % (n + 3) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rcases hcx with ⟨rfl, hx0⟩ | ⟨hc0, hxlt, hx2⟩
    · rcases hcy with ⟨_, hy0⟩ | ⟨hcne, _⟩
      · exact Fin.ext (hx0.trans hy0.symm)
      · exact absurd rfl hcne
    · rcases hcy with ⟨rfl, _⟩ | ⟨_, hylt, hy2⟩
      · exact absurd rfl hc0
      · have hxv : (x k₀ + 1).val = (x k₀).val + 1 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        have hyv : (y k₀ + 1).val = (y k₀).val + 1 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        have hvx' : (v k₀).val = (x k₀).val ∨ (v k₀).val = (x k₀).val + 1 := by
          rcases hvk₁ with h | h
          · left; rw [h]
          · right; rw [h, hxv]
        have hvy' : (v k₀).val = (y k₀).val ∨ (v k₀).val = (y k₀).val + 1 := by
          rcases hvk₂ with h | h
          · left; rw [h]
          · right; rw [h, hyv]
        exact Fin.ext (by omega)
  have hxy_eq : x = y := funext fun j ↦ by
    by_cases hj : j = k₀
    · subst hj; exact hcoord
    · exact hother j hj
  subst hxy_eq
  exact hne rfl

/-- Exact lower bound on the total energy margin of the $d$-dimensional discrete torus
`torusGraph d (n + 3)` for all $d, n \in \mathbb{N}$:
$(n + 3)^{-d/2} \sum_b |J_b| \le R_H$. -/
theorem sum_abs_div_sqrt_card_le_totalMargin (d n : ℕ) (J : (torusGraph d (n + 3)).edgeSet → ℝ) :
    (∑ b : (torusGraph d (n + 3)).edgeSet, |J b|) / Real.sqrt (((n + 3) ^ d : ℕ) : ℝ) ≤
      totalMargin (isingEnergy (torusGraph d (n + 3)) J 0) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hcard : Fintype.card (torusGraph 0 (n + 3)).edgeSet = 0 := by
      rw [card_edgeSet_torusGraph, zero_mul]
    have : IsEmpty (torusGraph 0 (n + 3)).edgeSet := Fintype.card_eq_zero_iff.mp hcard
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div]
    exact totalMargin_nonneg _
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    let bucketSum : Fin d × Fin 3 → ℝ := fun kc ↦
      ∑ b ∈ ((Finset.univ : Finset ((Fin d → Fin (n + 3)) × Fin d)).filter
        fun p ↦ torusMatchingBucket d n p = kc).image (torusEdgeEquiv d n), |J b|
    have htotal : ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| =
        ∑ kc : Fin d × Fin 3, bucketSum kc := by
      rw [← Equiv.sum_comp (torusEdgeEquiv d n) (fun b ↦ |J b|)]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset ((Fin d → Fin (n + 3)) × Fin d))
        (torusMatchingBucket d n) (fun p ↦ |J (torusEdgeEquiv d n p)|)]
      refine Finset.sum_congr rfl fun kc _ ↦ ?_
      dsimp only [bucketSum]
      rw [Finset.sum_image]
      intro p _ q _ hpq
      exact (torusEdgeEquiv d n).injective hpq
    have hne : (Finset.univ : Finset (Fin d × Fin 3)).Nonempty :=
      ⟨(⟨0, hd⟩, 0), Finset.mem_univ _⟩
    obtain ⟨kc₀, _, hkc₀⟩ := Finset.exists_max_image Finset.univ bucketSum hne
    have hpigeon :
        ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| ≤ (3 * (d : ℝ)) * bucketSum kc₀ := by
      rw [htotal]
      calc ∑ kc : Fin d × Fin 3, bucketSum kc
          ≤ ∑ _kc : Fin d × Fin 3, bucketSum kc₀ :=
            Finset.sum_le_sum fun kc _ ↦ hkc₀ kc (Finset.mem_univ kc)
        _ = (3 * (d : ℝ)) * bucketSum kc₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hmatch : 2 * bucketSum kc₀ ≤ totalMargin (isingEnergy (torusGraph d (n + 3)) J 0) :=
      two_mul_sum_abs_matching_le_totalMargin (torusGraph d (n + 3)) J _
        (torusMatching_disjoint d n kc₀)
    have hpow_ge : 9 * (d : ℝ) ^ 2 ≤ 4 * (((n + 3) ^ d : ℕ) : ℝ) := by
      have h1 : 9 * d ^ 2 ≤ 4 * 3 ^ d := four_mul_three_pow_ge_nine_mul_sq d hd
      have h2 : 3 ^ d ≤ (n + 3) ^ d := Nat.pow_le_pow_left (by omega) d
      have h3 : 9 * d ^ 2 ≤ 4 * (n + 3) ^ d := h1.trans (Nat.mul_le_mul_left 4 h2)
      exact_mod_cast h3
    have hsqrt_ineq :
        3 * (d : ℝ) ≤ 2 * Real.sqrt (((n + 3) ^ d : ℕ) : ℝ) := by
      have hsq : (3 * (d : ℝ)) ^ 2 ≤ (2 * Real.sqrt (((n + 3) ^ d : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        linarith
      have hsqrt_le := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt_le
      exact hsqrt_le
    have hN_pos : 0 < Real.sqrt (((n + 3) ^ d : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by positivity)
    have hd_pos : (0 : ℝ) < 3 * (d : ℝ) := by positivity
    have hcoeff :
        (1 : ℝ) / Real.sqrt (((n + 3) ^ d : ℕ) : ℝ) ≤ 2 / (3 * (d : ℝ)) := by
      rw [div_le_div_iff₀ hN_pos hd_pos]
      simpa [mul_comm] using hsqrt_ineq
    have hsum_nonneg : 0 ≤ ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc (∑ b : (torusGraph d (n + 3)).edgeSet, |J b|) / Real.sqrt (((n + 3) ^ d : ℕ) : ℝ)
        = ((1 : ℝ) / Real.sqrt (((n + 3) ^ d : ℕ) : ℝ)) *
            ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| := by ring
      _ ≤ (2 / (3 * (d : ℝ))) * ∑ b : (torusGraph d (n + 3)).edgeSet, |J b| :=
          mul_le_mul_of_nonneg_right hcoeff hsum_nonneg
      _ ≤ (2 / (3 * (d : ℝ))) * ((3 * (d : ℝ)) * bucketSum kc₀) :=
          mul_le_mul_of_nonneg_left hpigeon (by positivity)
      _ = 2 * bucketSum kc₀ := by
          have h3d : (3 * (d : ℝ)) ≠ 0 := hd_pos.ne'
          field_simp [h3d]
      _ ≤ totalMargin (isingEnergy (torusGraph d (n + 3)) J 0) := hmatch

end LowerBounds

section NonVacuity

/-- Intended-domain non-vacuity sanity check on the two-dimensional $3 \times 3$ discrete torus
`torusGraph 2 3` ($d = 2$, $L = 3$, $N = 9$, $|E| = 18$): verifies the vertex count, edge count,
graph size parameter, upper bound, Cauchy–Schwarz lower bound, and exact $N^{-1/2}$ lower bound.
-/
theorem torusGraph_two_three_sanity :
    let G := torusGraph 2 (0 + 3)
    let J : G.edgeSet → ℝ := fun _ ↦ 1
    Fintype.card (Fin 2 → Fin (0 + 3)) = 9 ∧
      Fintype.card G.edgeSet = 18 ∧
      graphSizeParam G = 27 ∧
      (∑ b : G.edgeSet, |J b|) = 18 ∧
      totalMargin (isingEnergy G J 0) ≤ 36 ∧
      (18 : ℝ) / Real.sqrt 18 ≤ totalMargin (isingEnergy G J 0) ∧
      (6 : ℝ) ≤ totalMargin (isingEnergy G J 0) := by
  intro G J
  have hV : Fintype.card (Fin 2 → Fin (0 + 3)) = 9 := by
    simp
  have hE : Fintype.card G.edgeSet = 18 := by
    rw [card_edgeSet_torusGraph]
    norm_num
  have hkG : graphSizeParam G = 27 := by
    rw [graphSizeParam_def, hE, hV]
  have hsum : ∑ b : G.edgeSet, |J b| = 18 := by
    simp [J, hE]
  have hup : totalMargin (isingEnergy G J 0) ≤ 36 := by
    have h := totalMargin_torusGraph_edgeSet_le 2 0 J
    rw [hsum] at h
    linarith
  have hcs : (18 : ℝ) / Real.sqrt 18 ≤ totalMargin (isingEnergy G J 0) := by
    have h := sum_abs_div_sqrt_edge_le_totalMargin 2 0 (by omega) J
    have hden : (((2 : ℕ) : ℝ) * (((0 + 3) ^ 2 : ℕ) : ℝ)) = 18 := by norm_num
    rw [hsum, hden] at h
    exact h
  have hcard : (6 : ℝ) ≤ totalMargin (isingEnergy G J 0) := by
    have h := sum_abs_div_sqrt_card_le_totalMargin 2 0 J
    have hden : (((0 + 3) ^ 2 : ℕ) : ℝ) = 3 ^ 2 := by norm_num
    rw [hsum, hden, Real.sqrt_sq (by norm_num)] at h
    linarith
  exact ⟨hV, hE, hkG, hsum, hup, hcs, hcard⟩

end NonVacuity

end Papers.arxiv_2105_00449
