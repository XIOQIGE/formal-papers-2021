module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Adrian Chavez Velasco, Radhakrishna
   Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal, "Optimal Design of Membrane Cascades for
   Gaseous and Liquid Mixtures via MINLP", arXiv:2102.05226 (v1),
   https://arxiv.org/abs/2102.05226. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_05226.Defs
public import «Papers».arxiv_2102_05226.McCormickEnvelope
public import PaperLib.Optimization.Convex.McCormick.Envelope
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Superstructure Mass Balances, Global Conservation, and Single-Arc Routing

Formalization under standard Lean axioms of the $N$-stage membrane cascade superstructure mass
balances, implied component-$B$ conservation, exact redundancy versus McCormick-relaxation
non-redundancy of splitter component-$A$ balances, telescoping global mass and component-$A$
conservation across all mixers, stages, and splitters, and binary single-arc splitter routing in
Jose Adrian Chavez Velasco, Radhakrishna Tumbalam Gooty, Mohit Tawarmalani, and Rakesh Agrawal,
*Optimal Design of Membrane Cascades for Gaseous and Liquid Mixtures via MINLP*
(`arXiv:2102.05226v1`).

## Main declarations

- **Implied component-$B$ and splitter component-$A$ balances, and relaxation non-redundancy**:
  - `Papers.«arxiv-2102.05226».IsSuperstructureBalance.stage_compB_balance`,
    `Papers.«arxiv-2102.05226».IsSuperstructureBalance.mixer_compB_balance`,
    `Papers.«arxiv-2102.05226».IsSuperstructureBalance.retSplitter_compA_of_overall`,
    `Papers.«arxiv-2102.05226».IsSuperstructureBalance.permSplitter_compA_of_overall`,
    `Papers.«arxiv-2102.05226».splitter_cmb_not_implied_in_relaxation`.
- **Telescoping global conservation and stagewise permeator balance**:
  - `Papers.«arxiv-2102.05226».IsSuperstructureBalance.global_overall_balance`,
    `Papers.«arxiv-2102.05226».IsSuperstructureBalance.global_compA_balance`,
    `Papers.«arxiv-2102.05226».IsCascadeFeasible.isPermeatorOverallBalance`.
- **Single-arc binary splitter routing**:
  - `Papers.«arxiv-2102.05226».IsSingleArcRouting.existsUnique_feedStage`,
    `Papers.«arxiv-2102.05226».IsSingleArcRouting.feedFlow_eq_total_at_active`,
    `Papers.«arxiv-2102.05226».IsSingleArcRouting.retSplitter_single_arc`,
    `Papers.«arxiv-2102.05226».IsSingleArcRouting.permSplitter_single_arc`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Superstructure mass balances and component-$B$ / splitter-balance remarks (lines 644–696, 744,
  and 965–969): `IsSuperstructureBalance.stage_compB_balance`,
  `IsSuperstructureBalance.mixer_compB_balance`,
  `IsSuperstructureBalance.retSplitter_compA_of_overall`,
  `IsSuperstructureBalance.permSplitter_compA_of_overall`,
  `splitter_cmb_not_implied_in_relaxation`,
  `IsSuperstructureBalance.global_overall_balance`,
  `IsSuperstructureBalance.global_compA_balance`,
  `IsCascadeFeasible.isPermeatorOverallBalance`.
- Restricting flows along single active splitter arcs (lines 401–406, 707–734, and 751):
  `IsSingleArcRouting.existsUnique_feedStage`,
  `IsSingleArcRouting.feedFlow_eq_total_at_active`,
  `IsSingleArcRouting.retSplitter_single_arc`,
  `IsSingleArcRouting.permSplitter_single_arc`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

open PaperLib

/-! ### 1. Implied component-$B$ balances, splitter balances, and global conservation -/

section SuperstructureConservation

/-- Component-$B$ mass balance around membrane stage $j$ implied by the stage overall mass balance
and component-$A$ mass balance:
$f_j^{\mathrm{in}} (1 - x_j^{\mathrm{in}}) = f_j^{\mathrm{per}} (1 - y_j^{\mathrm{per}}) +
f_j^{\mathrm{out}} (1 - x_j^{\mathrm{out}})$. -/
theorem IsSuperstructureBalance.stage_compB_balance {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp) (j : Fin N) :
    fl.fIn j * (1 - comp.xIn j) =
      fl.fPer j * (1 - comp.yPer j) + fl.fOut j * (1 - comp.xOut j) := by
  have homb := hbal.stage_omb j
  have hcmb := hbal.stage_cmb j
  linarith

/-- Component-$B$ mass balance around stage mixer $\mathcal{M}_j$ implied by the mixer overall
mass balance and component-$A$ mass balance. -/
theorem IsSuperstructureBalance.mixer_compB_balance {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp) (j : Fin N) :
    fl.fIn j * (1 - comp.xIn j) =
      (if h : 1 ≤ j.val ∧ j.val + 1 < N then
          fl.fOut ⟨j.val - 1, by omega⟩ * (1 - comp.xOut ⟨j.val - 1, by omega⟩) else 0) +
      (if j.val + 1 = N then fl.fOut1 * (1 - comp.xOut ⟨N - 2, by omega⟩) else 0) +
      (if h : j.val + 1 < N then
          fl.fRecy1 ⟨j.val + 1, h⟩ * (1 - comp.yPer ⟨j.val + 1, h⟩) else 0) +
      (if h : j.val + 2 < N then
          fl.fRecy2 ⟨j.val + 2, h⟩ * (1 - comp.yPer ⟨j.val + 2, h⟩) else 0) +
      fl.fFeed j * (1 - XF) := by
  have homb := hbal.mixer_omb j
  have hcmb := hbal.mixer_cmb j
  have hdiff :
      fl.fIn j * (1 - comp.xIn j) = fl.fIn j - fl.fIn j * comp.xIn j := by ring
  rw [hdiff, hcmb, homb]
  split_ifs <;> ring

/-- Exact redundancy of the retentate-splitter component-$A$ balances around $\mathcal{O}_{N-1}$
and $\mathcal{O}_N$ in the unrelaxed formulation: implied by multiplying the overall splitter
balances by $x_{N-1}^{\mathrm{out}}$ and $x_N^{\mathrm{out}}$. -/
theorem IsSuperstructureBalance.retSplitter_compA_of_overall {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp) :
    fl.fOut ⟨N - 2, by omega⟩ * comp.xOut ⟨N - 2, by omega⟩ =
        fl.fOut1 * comp.xOut ⟨N - 2, by omega⟩ +
          fl.fOutBypass ⟨N - 2, by omega⟩ * comp.xOut ⟨N - 2, by omega⟩ ∧
      fl.fOut ⟨N - 1, by omega⟩ * comp.xOut ⟨N - 1, by omega⟩ =
        fl.fOutBypass ⟨N - 1, by omega⟩ * comp.xOut ⟨N - 1, by omega⟩ := by
  rw [hbal.ret_split_prev_omb, hbal.ret_split_last_omb]
  exact ⟨by ring, rfl⟩

/-- Exact redundancy of the permeate-splitter component-$A$ balance around $\mathcal{S}_j$ in the
unrelaxed formulation: implied by multiplying the overall splitter balance by
$y_j^{\mathrm{per}}$. -/
theorem IsSuperstructureBalance.permSplitter_compA_of_overall {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp) (j : Fin N) :
    fl.fPer j * comp.yPer j =
      (if 1 ≤ j.val then fl.fRecy1 j * comp.yPer j else 0) +
      (if 2 ≤ j.val then fl.fRecy2 j * comp.yPer j else 0) +
      (if j.val ≤ 1 then fl.fPerBypass j * comp.yPer j else 0) := by
  rw [hbal.perm_split_omb j]
  split_ifs <;> ring

/-- McCormick convex/concave bilinear envelope over a general flow-composition box
$[0, f^{\mathrm{up}}] \times [x^{\mathrm{lo}}, x^{\mathrm{up}}]$, instantiated from
`Optimization.InBilinearMcCormick`. -/
abbrev IsBoxMcCormickBilinear (fUp xLo xUp f x w : ℝ) : Prop :=
  Optimization.InBilinearMcCormick 0 fUp xLo xUp f x w

lemma isBoxMcCormickBilinear_iff (fUp xLo xUp f x w : ℝ) :
    IsBoxMcCormickBilinear fUp xLo xUp f x w ↔
      xLo * f ≤ w ∧ xUp * f + fUp * x - fUp * xUp ≤ w ∧
        w ≤ xUp * f ∧ w ≤ xLo * f + fUp * x - fUp * xLo := by
  dsimp only [IsBoxMcCormickBilinear]
  simp only [Optimization.inBilinearMcCormick_iff, Optimization.mccormickLower₁_apply,
    Optimization.mccormickLower₂_apply, Optimization.mccormickUpper₁_apply,
    Optimization.mccormickUpper₂_apply, zero_mul, zero_add, sub_zero]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, ?_, h3, ?_⟩ <;> linarith

theorem isBoxMcCormickBilinear_def (fUp xLo xUp f x w : ℝ) :
    IsBoxMcCormickBilinear fUp xLo xUp f x w =
      (xLo * f ≤ w ∧ xUp * f + fUp * x - fUp * xUp ≤ w ∧
        w ≤ xUp * f ∧ w ≤ xLo * f + fUp * x - fUp * xLo) :=
  propext (isBoxMcCormickBilinear_iff fUp xLo xUp f x w)

/-- Non-redundancy of splitter component-$A$ mass balances in the McCormick bilinear relaxation:
when bilinear flow-times-composition products $f \cdot x$ are replaced by auxiliary variables in
their individual McCormick envelopes over $[0, f^{\mathrm{up}}] \times [x^{\mathrm{lo}},
x^{\mathrm{up}}]$ ($f^{\mathrm{up}} > 0$, $x^{\mathrm{lo}} < x^{\mathrm{up}}$), the overall
splitter balance $f^{\mathrm{tot}} = f_1 + f_2$ does not imply the relaxed component-$A$ splitter
balance $w^{\mathrm{tot}} = w_1 + w_2$ (and on $[0, 1]^2$, `IsBoxMcCormickBilinear 1 0 1` coincides
with `IsMcCormickBilinear`). -/
theorem splitter_cmb_not_implied_in_relaxation {fUp xLo xUp : ℝ}
    (hfUp : 0 < fUp) (hx : xLo < xUp) :
    (∀ a b w : ℝ, IsBoxMcCormickBilinear 1 0 1 a b w ↔ IsMcCormickBilinear a b w) ∧
    ∃ fTot f1 f2 x wTot w1 w2 : ℝ,
      fTot ∈ Set.Icc 0 fUp ∧ f1 ∈ Set.Icc 0 fUp ∧ f2 ∈ Set.Icc 0 fUp ∧
      x ∈ Set.Icc xLo xUp ∧
      fTot = f1 + f2 ∧
      IsBoxMcCormickBilinear fUp xLo xUp fTot x wTot ∧
      IsBoxMcCormickBilinear fUp xLo xUp f1 x w1 ∧
      IsBoxMcCormickBilinear fUp xLo xUp f2 x w2 ∧
      wTot ≠ w1 + w2 := by
  refine ⟨fun a b w ↦ ?_, ?_⟩
  · simp only [isBoxMcCormickBilinear_iff, zero_mul, one_mul, zero_add, sub_zero]
  · let x := (xLo + xUp) / 2
    have hf12 : fUp / 2 ∈ Set.Icc 0 fUp := ⟨by linarith, by linarith⟩
    have hx_mem : x ∈ Set.Icc xLo xUp := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hw_tot : IsBoxMcCormickBilinear fUp xLo xUp fUp x (fUp * x) :=
      (isBoxMcCormickBilinear_iff ..).mpr
        ⟨by dsimp [x]; nlinarith, by dsimp [x]; nlinarith,
          by dsimp [x]; nlinarith, by dsimp [x]; nlinarith⟩
    have hw_half : IsBoxMcCormickBilinear fUp xLo xUp (fUp / 2) x (fUp * xLo / 2) :=
      (isBoxMcCormickBilinear_iff ..).mpr
        ⟨by linarith, by dsimp [x]; nlinarith,
          by nlinarith, by dsimp [x]; nlinarith⟩
    refine ⟨fUp, fUp / 2, fUp / 2, x, fUp * x, fUp * xLo / 2, fUp * xLo / 2,
      ⟨hfUp.le, le_rfl⟩, hf12, hf12, hx_mem, by ring, hw_tot, hw_half, hw_half, ?_⟩
    intro heq
    have hzero : fUp * (xUp - xLo) = 0 := by dsimp [x] at heq; linarith
    linarith [mul_pos hfUp (sub_pos.mpr hx)]

private lemma sum_shift_prev_lt_last {N : ℕ} (g : Fin N → ℝ) :
    (∑ j : Fin N, if h : 1 ≤ j.val ∧ j.val + 1 < N then g ⟨j.val - 1, by omega⟩ else 0) =
      ∑ i : Fin N, if i.val + 2 < N then g i else 0 := by
  let gNat (m : ℕ) : ℝ := if hm : m < N then g ⟨m, hm⟩ else 0
  have hlhs :
      (∑ j : Fin N, if h : 1 ≤ j.val ∧ j.val + 1 < N then g ⟨j.val - 1, by omega⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 1 ≤ j.val ∧ j.val + 1 < N), gNat (j.val - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : 1 ≤ j.val ∧ j.val + 1 < N
    · have hm : j.val - 1 < N := by omega
      simp [h, gNat, hm]
    · simp [h]
  rw [hlhs, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (j : Fin N) (hj : j ∈ Finset.univ.filter (fun j : Fin N ↦ 1 ≤ j.val ∧ j.val + 1 < N)) ↦
      (⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro j hj
    have hcond := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro i hi
    have hcond := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val + 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext rfl⟩
  · intro j hj
    have hcond := (Finset.mem_filter.mp hj).2
    have hm : j.val - 1 < N := by omega
    simp [gNat, hm]

private lemma sum_shift_succ1 {N : ℕ} (g : Fin N → ℝ) :
    (∑ j : Fin N, if h : j.val + 1 < N then g ⟨j.val + 1, h⟩ else 0) =
      ∑ i : Fin N, if 1 ≤ i.val then g i else 0 := by
  let gNat (m : ℕ) : ℝ := if hm : m < N then g ⟨m, hm⟩ else 0
  have hlhs : (∑ j : Fin N, if h : j.val + 1 < N then g ⟨j.val + 1, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N), gNat (j.val + 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j.val + 1 < N
    · simp [h, gNat]
    · simp [h]
  rw [hlhs, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (j : Fin N) (hj : j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 1 < N)) ↦
      (⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩
  · intro j hj
    have hcond := (Finset.mem_filter.mp hj).2
    simp [gNat, hcond]

private lemma sum_shift_succ2 {N : ℕ} (g : Fin N → ℝ) :
    (∑ j : Fin N, if h : j.val + 2 < N then g ⟨j.val + 2, h⟩ else 0) =
      ∑ i : Fin N, if 2 ≤ i.val then g i else 0 := by
  let gNat (m : ℕ) : ℝ := if hm : m < N then g ⟨m, hm⟩ else 0
  have hlhs : (∑ j : Fin N, if h : j.val + 2 < N then g ⟨j.val + 2, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 2 < N), gNat (j.val + 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j.val + 2 < N
    · simp [h, gNat]
    · simp [h]
  rw [hlhs, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (j : Fin N) (hj : j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val + 2 < N)) ↦
      (⟨j.val + 2, (Finset.mem_filter.mp hj).2⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro i hi
    have h2 := (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val - 2, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩
  · intro j hj
    have hcond := (Finset.mem_filter.mp hj).2
    simp [gNat, hcond]

private lemma sum_ite_eq_last {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    (∑ j : Fin N, if j.val + 1 = N then c else 0) = c := by
  rw [← Finset.sum_filter]
  have hsing : Finset.univ.filter (fun j : Fin N ↦ j.val + 1 = N) = {⟨N - 1, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hsing, Finset.sum_singleton]

private lemma sum_le_one_eq_pair {N : ℕ} (hN : 2 ≤ N) (g : Fin N → ℝ) :
    (∑ j : Fin N, if j.val ≤ 1 then g j else 0) =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  rw [← Finset.sum_filter]
  have hpair : Finset.univ.filter (fun j : Fin N ↦ j.val ≤ 1) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hpair, Finset.sum_pair]
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma sum_split_last_two {N : ℕ} (hN : 2 ≤ N) (g : Fin N → ℝ) :
    (∑ i : Fin N, g i) =
      (∑ i : Fin N, if i.val + 2 < N then g i else 0) +
        g ⟨N - 2, by omega⟩ + g ⟨N - 1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.val + 2 < N)]
  rw [Finset.sum_filter]
  have hrest : Finset.univ.filter (fun i : Fin N ↦ ¬ i.val + 2 < N) =
      {⟨N - 2, by omega⟩, ⟨N - 1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hrest, Finset.sum_pair]
  · ring
  · intro h
    have := congrArg Fin.val h
    dsimp at this
    omega

/-- Global overall mass conservation across the $N$-stage superstructure ($N \ge 2$): summing all
mixer, stage, and splitter overall mass balances telescopes identically to
$F = F^{\mathrm{per}} + F^{\mathrm{out}}$. -/
theorem IsSuperstructureBalance.global_overall_balance {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp) :
    F = FPer + FOut := by
  have hsum_in : (∑ j : Fin N, fl.fIn j) =
      (∑ i : Fin N, if i.val + 2 < N then fl.fOut i else 0) +
        fl.fOut1 +
        (∑ i : Fin N, if 1 ≤ i.val then fl.fRecy1 i else 0) +
        (∑ i : Fin N, if 2 ≤ i.val then fl.fRecy2 i else 0) + F := by
    calc
      ∑ j : Fin N, fl.fIn j
        = ∑ j : Fin N,
            ((if h : 1 ≤ j.val ∧ j.val + 1 < N then fl.fOut ⟨j.val - 1, by omega⟩ else 0) +
              (if j.val + 1 = N then fl.fOut1 else 0) +
              (if h : j.val + 1 < N then fl.fRecy1 ⟨j.val + 1, h⟩ else 0) +
              (if h : j.val + 2 < N then fl.fRecy2 ⟨j.val + 2, h⟩ else 0) +
              fl.fFeed j) :=
            Finset.sum_congr rfl fun j _ ↦ hbal.mixer_omb j
      _ = (∑ j : Fin N, if h : 1 ≤ j.val ∧ j.val + 1 < N then
              fl.fOut ⟨j.val - 1, by omega⟩ else 0) +
            (∑ j : Fin N, if j.val + 1 = N then fl.fOut1 else 0) +
            (∑ j : Fin N, if h : j.val + 1 < N then fl.fRecy1 ⟨j.val + 1, h⟩ else 0) +
            (∑ j : Fin N, if h : j.val + 2 < N then fl.fRecy2 ⟨j.val + 2, h⟩ else 0) +
            (∑ j : Fin N, fl.fFeed j) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by
            rw [sum_shift_prev_lt_last, sum_ite_eq_last (by omega), sum_shift_succ1,
              sum_shift_succ2, hbal.feed_split_omb]
  have hsum_stage : (∑ j : Fin N, fl.fIn j) =
      (∑ j : Fin N, fl.fPer j) + (∑ j : Fin N, fl.fOut j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hbal.stage_omb j
  have hsum_per : (∑ j : Fin N, fl.fPer j) =
      (∑ i : Fin N, if 1 ≤ i.val then fl.fRecy1 i else 0) +
        (∑ i : Fin N, if 2 ≤ i.val then fl.fRecy2 i else 0) + FPer := by
    calc
      ∑ j : Fin N, fl.fPer j
        = ∑ j : Fin N,
            ((if 1 ≤ j.val then fl.fRecy1 j else 0) +
              (if 2 ≤ j.val then fl.fRecy2 j else 0) +
              (if j.val ≤ 1 then fl.fPerBypass j else 0)) :=
            Finset.sum_congr rfl fun j _ ↦ hbal.perm_split_omb j
      _ = (∑ j : Fin N, if 1 ≤ j.val then fl.fRecy1 j else 0) +
            (∑ j : Fin N, if 2 ≤ j.val then fl.fRecy2 j else 0) +
            (∑ j : Fin N, if j.val ≤ 1 then fl.fPerBypass j else 0) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by
            rw [sum_le_one_eq_pair hN, hbal.perm_prod_omb]
  have hsum_out : (∑ j : Fin N, fl.fOut j) =
      (∑ i : Fin N, if i.val + 2 < N then fl.fOut i else 0) + fl.fOut1 + FOut := by
    rw [sum_split_last_two hN, hbal.ret_split_prev_omb, hbal.ret_split_last_omb]
    linarith [hbal.ret_prod_omb]
  linarith

/-- Global component-$A$ mass conservation across the $N$-stage superstructure ($N \ge 2$):
summing all mixer, stage, and splitter component-$A$ balances telescopes identically to
$F X^F = F^{\mathrm{per}} Y^{\mathrm{per}} + F^{\mathrm{out}} X^{\mathrm{out}}$. -/
theorem IsSuperstructureBalance.global_compA_balance {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp) :
    F * XF = FPer * YPer + FOut * XOut := by
  have hsum_in : (∑ j : Fin N, fl.fIn j * comp.xIn j) =
      (∑ i : Fin N, if i.val + 2 < N then fl.fOut i * comp.xOut i else 0) +
        fl.fOut1 * comp.xOut ⟨N - 2, by omega⟩ +
        (∑ i : Fin N, if 1 ≤ i.val then fl.fRecy1 i * comp.yPer i else 0) +
        (∑ i : Fin N, if 2 ≤ i.val then fl.fRecy2 i * comp.yPer i else 0) + F * XF := by
    calc
      ∑ j : Fin N, fl.fIn j * comp.xIn j
        = ∑ j : Fin N,
            ((if h : 1 ≤ j.val ∧ j.val + 1 < N then
                fl.fOut ⟨j.val - 1, by omega⟩ * comp.xOut ⟨j.val - 1, by omega⟩ else 0) +
              (if j.val + 1 = N then fl.fOut1 * comp.xOut ⟨N - 2, by omega⟩ else 0) +
              (if h : j.val + 1 < N then
                fl.fRecy1 ⟨j.val + 1, h⟩ * comp.yPer ⟨j.val + 1, h⟩ else 0) +
              (if h : j.val + 2 < N then
                fl.fRecy2 ⟨j.val + 2, h⟩ * comp.yPer ⟨j.val + 2, h⟩ else 0) +
              fl.fFeed j * XF) :=
            Finset.sum_congr rfl fun j _ ↦ hbal.mixer_cmb j
      _ = (∑ j : Fin N, if h : 1 ≤ j.val ∧ j.val + 1 < N then
              fl.fOut ⟨j.val - 1, by omega⟩ * comp.xOut ⟨j.val - 1, by omega⟩ else 0) +
            (∑ j : Fin N, if j.val + 1 = N then fl.fOut1 * comp.xOut ⟨N - 2, by omega⟩ else 0) +
            (∑ j : Fin N, if h : j.val + 1 < N then
              fl.fRecy1 ⟨j.val + 1, h⟩ * comp.yPer ⟨j.val + 1, h⟩ else 0) +
            (∑ j : Fin N, if h : j.val + 2 < N then
              fl.fRecy2 ⟨j.val + 2, h⟩ * comp.yPer ⟨j.val + 2, h⟩ else 0) +
            (∑ j : Fin N, fl.fFeed j * XF) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by
            rw [sum_shift_prev_lt_last (fun i ↦ fl.fOut i * comp.xOut i),
              sum_ite_eq_last (by omega),
              sum_shift_succ1 (fun i ↦ fl.fRecy1 i * comp.yPer i),
              sum_shift_succ2 (fun i ↦ fl.fRecy2 i * comp.yPer i),
              ← Finset.sum_mul, hbal.feed_split_omb]
  have hsum_stage : (∑ j : Fin N, fl.fIn j * comp.xIn j) =
      (∑ j : Fin N, fl.fPer j * comp.yPer j) + (∑ j : Fin N, fl.fOut j * comp.xOut j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hbal.stage_cmb j
  have hsum_per : (∑ j : Fin N, fl.fPer j * comp.yPer j) =
      (∑ i : Fin N, if 1 ≤ i.val then fl.fRecy1 i * comp.yPer i else 0) +
        (∑ i : Fin N, if 2 ≤ i.val then fl.fRecy2 i * comp.yPer i else 0) + FPer * YPer := by
    calc
      ∑ j : Fin N, fl.fPer j * comp.yPer j
        = ∑ j : Fin N,
            ((if 1 ≤ j.val then fl.fRecy1 j * comp.yPer j else 0) +
              (if 2 ≤ j.val then fl.fRecy2 j * comp.yPer j else 0) +
              (if j.val ≤ 1 then fl.fPerBypass j * comp.yPer j else 0)) :=
            Finset.sum_congr rfl fun j _ ↦ hbal.permSplitter_compA_of_overall j
      _ = (∑ j : Fin N, if 1 ≤ j.val then fl.fRecy1 j * comp.yPer j else 0) +
            (∑ j : Fin N, if 2 ≤ j.val then fl.fRecy2 j * comp.yPer j else 0) +
            (∑ j : Fin N, if j.val ≤ 1 then fl.fPerBypass j * comp.yPer j else 0) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by
            rw [sum_le_one_eq_pair hN (fun i ↦ fl.fPerBypass i * comp.yPer i), hbal.perm_prod_cmb]
  have hret := hbal.retSplitter_compA_of_overall
  have hsum_out : (∑ j : Fin N, fl.fOut j * comp.xOut j) =
      (∑ i : Fin N, if i.val + 2 < N then fl.fOut i * comp.xOut i else 0) +
        fl.fOut1 * comp.xOut ⟨N - 2, by omega⟩ + FOut * XOut := by
    rw [sum_split_last_two hN (fun i ↦ fl.fOut i * comp.xOut i), hret.1, hret.2]
    linarith [hbal.ret_prod_cmb]
  linarith

/-- Every stage $j$ of a feasible cascade `IsCascadeFeasible` satisfies `IsPermeatorOverallBalance`
with stage cut $\theta_j$. -/
theorem IsCascadeFeasible.isPermeatorOverallBalance {N : ℕ} {hN : 2 ≤ N}
    {S CA CB F XF FPer YPer FOut XOut u k : ℝ}
    {fl : CascadeFlows N} {comp : CascadeCompositions N} {rt : CascadeRouting N}
    {θ zIn zOut : Fin N → ℝ} {bnd : CascadeBounds N}
    (hfeas : IsCascadeFeasible hN S CA CB F XF FPer YPer FOut XOut u k fl comp rt θ zIn zOut bnd)
    (j : Fin N) :
    IsPermeatorOverallBalance (fl.fIn j) (fl.fOut j) (fl.fPer j) (θ j)
      (comp.xIn j) (comp.xOut j) (comp.yPer j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hfeas.stage_cut_eq j, mul_comm]
  · linarith [hfeas.balance.stage_omb j]
  · linarith [hfeas.balance.stage_cmb j]

end SuperstructureConservation

/-! ### 2. Single-arc binary splitter routing -/

section SingleArcRouting

/-- Under `IsSingleArcRouting`, there is a unique stage $j^* \in \mathrm{Fin}\,N$ receiving the
feed ($\omega_{j^*}^F = 1$ and $\omega_j^F = 0$ for all $j \neq j^*$). -/
theorem IsSingleArcRouting.existsUnique_feedStage {N : ℕ} {hN : 2 ≤ N}
    {fl : CascadeFlows N} {rt : CascadeRouting N}
    {fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp : Fin N → ℝ} {fOut1Up : ℝ}
    (hrt : IsSingleArcRouting hN fl rt fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp
      fOut1Up) :
    ∃! jStar : Fin N, rt.ωFeed jStar = 1 := by
  have hex : ∃ jStar : Fin N, rt.ωFeed jStar = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : Fin N, rt.ωFeed j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ (hrt.ωFeed_bin j).eq_zero_of_ne_one (hall j)
    linarith [hrt.feed_split_sum]
  obtain ⟨jStar, hjStar⟩ := hex
  refine ⟨jStar, hjStar, ?_⟩
  intro j hj
  by_contra hne
  have hsum_ge : rt.ωFeed j + rt.ωFeed jStar ≤ ∑ k : Fin N, rt.ωFeed k := by
    have hpair : ({j, jStar} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (fun k _ _ ↦ (hrt.ωFeed_bin k).nonneg)
    rwa [Finset.sum_pair hne] at hle
  linarith [hrt.feed_split_sum]

/-- Under `IsSingleArcRouting` and `IsSuperstructureBalance`, the entire feed $F$ is directed to
the unique active feed stage $j^*$, while every other feed arc carries zero flow. -/
theorem IsSingleArcRouting.feedFlow_eq_total_at_active {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    {rt : CascadeRouting N}
    {fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp : Fin N → ℝ} {fOut1Up : ℝ}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp)
    (hrt : IsSingleArcRouting hN fl rt fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp fOut1Up)
    {jStar : Fin N} (hjStar : rt.ωFeed jStar = 1) :
    fl.fFeed jStar = F ∧ ∀ j : Fin N, j ≠ jStar → fl.fFeed j = 0 := by
  have huniq := hrt.existsUnique_feedStage
  have hzero : ∀ j : Fin N, j ≠ jStar → fl.fFeed j = 0 := by
    intro j hjne
    have hω0 : rt.ωFeed j = 0 :=
      (hrt.ωFeed_bin j).eq_zero_of_ne_one fun h1 ↦ hjne (huniq.unique h1 hjStar)
    have hb := hrt.feed_bounds j
    rw [hω0, zero_mul] at hb
    linarith
  refine ⟨?_, hzero⟩
  have hsum : ∑ j : Fin N, fl.fFeed j = fl.fFeed jStar := by
    rw [Finset.sum_eq_single jStar]
    · intro j _ hjne
      exact hzero j hjne
    · intro hnot
      exact absurd (Finset.mem_univ jStar) hnot
  linarith [hbal.feed_split_omb]

/-- Under `IsSingleArcRouting`, splitter $\mathcal{O}_{N-1}$ directs the entire retentate of stage
$N - 1$ either to stage $N$ (with zero bypass flow to $\mathcal{R}$) or to the retentate product
mixer $\mathcal{R}$ (with zero flow to stage $N$). -/
theorem IsSingleArcRouting.retSplitter_single_arc {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    {rt : CascadeRouting N}
    {fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp : Fin N → ℝ} {fOut1Up : ℝ}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp)
    (hrt : IsSingleArcRouting hN fl rt fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp
      fOut1Up) :
    (fl.fOut1 = fl.fOut ⟨N - 2, by omega⟩ ∧ fl.fOutBypass ⟨N - 2, by omega⟩ = 0) ∨
      (fl.fOut1 = 0 ∧ fl.fOutBypass ⟨N - 2, by omega⟩ = fl.fOut ⟨N - 2, by omega⟩) := by
  rcases hrt.ωOut1_bin with h0 | h1
  · right
    have hb := hrt.out1_bounds
    rw [h0, zero_mul] at hb
    have hf0 : fl.fOut1 = 0 := by linarith
    exact ⟨hf0, by linarith [hbal.ret_split_prev_omb]⟩
  · left
    have hbp0 : rt.ωOutBypassPrev = 0 := by linarith [hrt.ret_split_prev_sum]
    have hb := hrt.outBypassPrev_bounds
    rw [hbp0, zero_mul] at hb
    have hfb0 : fl.fOutBypass ⟨N - 2, by omega⟩ = 0 := by linarith
    exact ⟨by linarith [hbal.ret_split_prev_omb], hfb0⟩

private lemma recy1_zero_of_ite_zero {N : ℕ} {fl : CascadeFlows N} {rt : CascadeRouting N}
    {fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp : Fin N → ℝ} {fOut1Up : ℝ} {hN : 2 ≤ N}
    (hrt : IsSingleArcRouting hN fl rt fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp fOut1Up)
    {j : Fin N} (h0 : (if 1 ≤ j.val then rt.ωRecy1 j else 0) = 0) :
    (1 ≤ j.val → fl.fRecy1 j = 0) ∧ (if 1 ≤ j.val then fl.fRecy1 j else 0) = 0 := by
  have hf : 1 ≤ j.val → fl.fRecy1 j = 0 := fun hj ↦ by
    have hω : rt.ωRecy1 j = 0 := by simpa [hj] using h0
    have hb := hrt.recy1_bounds j hj
    rw [hω, zero_mul] at hb; linarith
  exact ⟨hf, by split_ifs with hj <;> [exact hf hj; rfl]⟩

private lemma recy2_zero_of_ite_zero {N : ℕ} {fl : CascadeFlows N} {rt : CascadeRouting N}
    {fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp : Fin N → ℝ} {fOut1Up : ℝ} {hN : 2 ≤ N}
    (hrt : IsSingleArcRouting hN fl rt fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp fOut1Up)
    {j : Fin N} (h0 : (if 2 ≤ j.val then rt.ωRecy2 j else 0) = 0) :
    (2 ≤ j.val → fl.fRecy2 j = 0) ∧ (if 2 ≤ j.val then fl.fRecy2 j else 0) = 0 := by
  have hf : 2 ≤ j.val → fl.fRecy2 j = 0 := fun hj ↦ by
    have hω : rt.ωRecy2 j = 0 := by simpa [hj] using h0
    have hb := hrt.recy2_bounds j hj
    rw [hω, zero_mul] at hb; linarith
  exact ⟨hf, by split_ifs with hj <;> [exact hf hj; rfl]⟩

private lemma perBypass_zero_of_ite_zero {N : ℕ} {fl : CascadeFlows N} {rt : CascadeRouting N}
    {fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp : Fin N → ℝ} {fOut1Up : ℝ} {hN : 2 ≤ N}
    (hrt : IsSingleArcRouting hN fl rt fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp fOut1Up)
    {j : Fin N} (h0 : (if j.val ≤ 1 then rt.ωPerBypass j else 0) = 0) :
    (j.val ≤ 1 → fl.fPerBypass j = 0) ∧ (if j.val ≤ 1 then fl.fPerBypass j else 0) = 0 := by
  have hf : j.val ≤ 1 → fl.fPerBypass j = 0 := fun hj ↦ by
    have hω : rt.ωPerBypass j = 0 := by simpa [hj] using h0
    have hb := hrt.perBypass_bounds j hj
    rw [hω, zero_mul] at hb; linarith
  exact ⟨hf, by split_ifs with hj <;> [exact hf hj; rfl]⟩

/-- Under `IsSingleArcRouting`, each permeate splitter $\mathcal{S}_j$ directs its entire permeate
stream along a single active outgoing arc. -/
theorem IsSingleArcRouting.permSplitter_single_arc {N : ℕ} {hN : 2 ≤ N}
    {F XF FPer YPer FOut XOut : ℝ} {fl : CascadeFlows N} {comp : CascadeCompositions N}
    {rt : CascadeRouting N}
    {fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp : Fin N → ℝ} {fOut1Up : ℝ}
    (hbal : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp)
    (hrt : IsSingleArcRouting hN fl rt fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp fOut1Up)
    (j : Fin N) :
    (1 ≤ j.val ∧ fl.fRecy1 j = fl.fPer j ∧
        (2 ≤ j.val → fl.fRecy2 j = 0) ∧ (j.val ≤ 1 → fl.fPerBypass j = 0)) ∨
    (2 ≤ j.val ∧ fl.fRecy2 j = fl.fPer j ∧
        (1 ≤ j.val → fl.fRecy1 j = 0) ∧ (j.val ≤ 1 → fl.fPerBypass j = 0)) ∨
    (j.val ≤ 1 ∧ fl.fPerBypass j = fl.fPer j ∧
        (1 ≤ j.val → fl.fRecy1 j = 0) ∧ (2 ≤ j.val → fl.fRecy2 j = 0)) := by
  have hsum := hrt.perm_split_sum j
  have homb := hbal.perm_split_omb j
  have hnn1 : 0 ≤ (if 1 ≤ j.val then rt.ωRecy1 j else 0) := by
    split_ifs with h <;> [exact (hrt.ωRecy1_bin j h).nonneg; exact le_rfl]
  have hnn2 : 0 ≤ (if 2 ≤ j.val then rt.ωRecy2 j else 0) := by
    split_ifs with h <;> [exact (hrt.ωRecy2_bin j h).nonneg; exact le_rfl]
  have hnnb : 0 ≤ (if j.val ≤ 1 then rt.ωPerBypass j else 0) := by
    split_ifs with h <;> [exact (hrt.ωPerBypass_bin j h).nonneg; exact le_rfl]
  by_cases h1 : 1 ≤ j.val ∧ rt.ωRecy1 j = 1
  · left
    have h20 : (if 2 ≤ j.val then rt.ωRecy2 j else 0) = 0 := by
      simp only [h1.1, ↓reduceIte, h1.2] at hsum; linarith
    have hb0 : (if j.val ≤ 1 then rt.ωPerBypass j else 0) = 0 := by
      simp only [h1.1, ↓reduceIte, h1.2] at hsum; linarith
    obtain ⟨hf2, ht2⟩ := recy2_zero_of_ite_zero hrt h20
    obtain ⟨hfb, htb⟩ := perBypass_zero_of_ite_zero hrt hb0
    simp only [h1.1, ↓reduceIte, ht2, htb, add_zero] at homb
    exact ⟨h1.1, homb.symm, hf2, hfb⟩
  · have h10 : (if 1 ≤ j.val then rt.ωRecy1 j else 0) = 0 := by
      split_ifs with hj1
      · exact (hrt.ωRecy1_bin j hj1).eq_zero_of_ne_one fun hω ↦ h1 ⟨hj1, hω⟩
      · rfl
    obtain ⟨hf1, ht1⟩ := recy1_zero_of_ite_zero hrt h10
    by_cases h2 : 2 ≤ j.val ∧ rt.ωRecy2 j = 1
    · right; left
      have hb0 : (if j.val ≤ 1 then rt.ωPerBypass j else 0) = 0 := by
        simp only [h10, h2.1, ↓reduceIte, h2.2] at hsum; linarith
      obtain ⟨hfb, htb⟩ := perBypass_zero_of_ite_zero hrt hb0
      simp only [h2.1, ↓reduceIte, ht1, htb, zero_add, add_zero] at homb
      exact ⟨h2.1, homb.symm, hf1, hfb⟩
    · right; right
      have h20 : (if 2 ≤ j.val then rt.ωRecy2 j else 0) = 0 := by
        split_ifs with hj2
        · exact (hrt.ωRecy2_bin j hj2).eq_zero_of_ne_one fun hω ↦ h2 ⟨hj2, hω⟩
        · rfl
      obtain ⟨hf2, ht2⟩ := recy2_zero_of_ite_zero hrt h20
      have hbone : (if j.val ≤ 1 then rt.ωPerBypass j else 0) = 1 := by linarith
      have hjb : j.val ≤ 1 := by by_contra hnot; simp [hnot] at hbone
      simp only [hjb, ↓reduceIte, ht1, ht2, zero_add] at homb
      exact ⟨hjb, homb.symm, hf1, hf2⟩

end SingleArcRouting

end Papers.arxiv_2102_05226
