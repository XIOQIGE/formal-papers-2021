module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Farah, "Cutoff Phenomenon and
   Limiting Profile of a Random Walk on the Symmetric Group", arXiv:2112.04655 (v1),
   https://arxiv.org/abs/2112.04655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositions
public import Mathlib.Combinatorics.Derangements.Finite
public import Papers.arxiv_2112_04655.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Fixed-Point Distribution and Fixed-Shape Asymptotics

Fixed-point Poisson(1) distribution asymptotics on $\mathfrak{S}_n$ and fixed-$(j, \mu)$
dimension and Fourier-multiplier asymptotics for large-first-row partitions $(n - j, \mu)$,
supporting Teyssier's limiting profile theorem in Ahmed Farah, *Cutoff Phenomenon and Limiting
Profile of a Random Walk on the Symmetric Group* (`arXiv:2112.04655v1`), stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- Fixed-point count distribution on $\mathfrak{S}_n$ (via canonical
  `Equiv.Perm.fixedPointCount`): `card_perm_fixedPointCount_eq`,
  `prob_fixedPointCount_le_inv_factorial`, `tendsto_prob_fixedPointCount`.
- Fixed-$(j, \mu)$ dimension and Fourier-multiplier asymptotics as $n \to \infty$:
  `tendsto_finrank_attachFirstRow_div_pow`,
  `tendsto_pow_mul_multiplier_pow_attachFirstRow`,
  `tendsto_finrank_mul_multiplier_pow_attachFirstRow`.

## Source correspondence

- `main.tex` (`arXiv:2112.04655v1`):
  - Section 1 and Section 4 (Teyssier's limiting profile proof machinery):
    fixed-point Poisson(1) limit and fixed-$(j, \mu)$ dimension and multiplier asymptotics on
    large-first-row partitions $(n - j, \mu)$.

## Formalization notes

None in this module; see `Papers/arxiv_2112_04655/README.md`.
-/

public section

open Filter
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2112_04655

/-! ### 1. Fixed-Point Count Distribution on `Equiv.Perm (Fin n)` -/

/-- Exact count of permutations in $\mathfrak{S}_n$ with exactly $x$ fixed points:
$|\{\sigma \in \mathfrak{S}_n : \mathrm{fix}(\sigma) = x\}| = \binom{n}{x}\,D_{n - x}$
for all $n, x \in \mathbb{N}$ (vanishing automatically when $n < x$). -/
theorem card_perm_fixedPointCount_eq (n x : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card =
      n.choose x * numDerangements (n - x) := by
  rw [← Equiv.Perm.rencontres_def, Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements,
    Fintype.card_fin]

private lemma numDerangements_le_factorial (m : ℕ) : numDerangements m ≤ m ! := by
  rw [← card_derangements_fin_eq_numDerangements]
  exact (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_perm, Fintype.card_fin])

/-- Uniform Poisson-dominating bound on the fixed-point probabilities in $\mathfrak{S}_n$:
$\mathbb{P}_n(\mathrm{fix}(\sigma) = x) \le 1 / x!$ for all $n, x \in \mathbb{N}$. -/
theorem prob_fixedPointCount_le_inv_factorial (n x : ℕ) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card : ℝ) /
        (n ! : ℝ) ≤
      1 / (x ! : ℝ) := by
  rw [card_perm_fixedPointCount_eq]
  rcases le_or_gt x n with hxn | hnx
  · have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hxf : (0 : ℝ) < (x ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos x)
    rw [div_le_div_iff₀ hnf hxf, one_mul]
    have hnat : n.choose x * numDerangements (n - x) * x ! ≤ n ! := calc
      n.choose x * numDerangements (n - x) * x !
          ≤ n.choose x * (n - x)! * x ! :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (numDerangements_le_factorial (n - x)))
      _ = n.choose x * x ! * (n - x)! := by ring
      _ = n ! := Nat.choose_mul_factorial_mul_factorial hxn
    exact_mod_cast hnat
  · rw [Nat.choose_eq_zero_of_lt hnx]
    simp only [zero_mul, Nat.cast_zero, zero_div]
    positivity

/-- Convergence of the fixed-point count distribution on $\mathfrak{S}_n$ to $\mathrm{Poiss}(1)$:
for each $x \in \mathbb{N}$, $\mathbb{P}_n(\mathrm{fix}(\sigma) = x) \to e^{-1} / x!$ as
$n \to \infty$. -/
theorem tendsto_prob_fixedPointCount (x : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card : ℝ) /
          (n ! : ℝ))
      atTop (𝓝 (Real.exp (-1) / (x ! : ℝ))) := by
  have hsub : Tendsto (fun n : ℕ ↦ n - x) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + x, fun a ha ↦ by omega⟩
  have hlim : Tendsto
      (fun n : ℕ ↦ ((numDerangements (n - x) : ℝ) / ((n - x)! : ℝ)) / (x ! : ℝ))
      atTop (𝓝 (Real.exp (-1) / (x ! : ℝ))) :=
    (numDerangements_tendsto_inv_e.comp hsub).div_const (x ! : ℝ)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop x] with n hxn
  rw [card_perm_fixedPointCount_eq, Nat.cast_mul]
  have hfac : (n ! : ℝ) = (n.choose x : ℝ) * (x ! : ℝ) * ((n - x)! : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hxn).symm
  have hch_ne : (n.choose x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hxn).ne'
  have hxf_ne : (x ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos x).ne'
  have hnxf_ne : ((n - x)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos (n - x)).ne'
  rw [hfac]
  field_simp [hch_ne, hxf_ne, hnxf_ne]

/-! ### 2. Fixed-$(j, \mu)$ Asymptotics as $n \to \infty$ -/

private lemma factorial_eq_mul_prod_sub {n s : ℕ} (hs : s ≤ n) :
    n ! = (n - s)! * ∏ i ∈ Finset.range s, (n - i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hpred : (n - s) * (n - (s + 1))! = (n - s)! := by
      rw [show n - (s + 1) = n - s - 1 by omega]
      exact Nat.mul_factorial_pred (by omega : n - s ≠ 0)
    calc n ! = (n - s)! * ∏ i ∈ Finset.range s, (n - i) := ih (by omega)
      _ = (n - s) * (n - (s + 1))! * ∏ i ∈ Finset.range s, (n - i) := by rw [hpred]
      _ = (n - (s + 1))! * ∏ i ∈ Finset.range (s + 1), (n - i) := by
          rw [Finset.prod_range_succ]
          ring

private lemma prod_hookLength_insertRow (m : ℕ) (E : YoungDiagram) (hm : E.rowLen 0 ≤ m) :
    ∏ c ∈ (E.insertRow m).cells, (E.insertRow m).hookLength c =
      (∏ c ∈ E.cells, E.hookLength c) * (m - E.rowLen 0)! *
        ∏ c ∈ Finset.range (E.rowLen 0), (m - c + E.colLen c) := by
  let D := E.insertRow m
  let m₁ := E.rowLen 0
  let L := D.cells.filter fun c ↦ 0 < c.1
  let Rtail := (Finset.Ico m₁ m).image fun c ↦ (0, c)
  let Rhead := (Finset.range m₁).image fun c ↦ (0, c)
  have hcells : D.cells = L ∪ (Rtail ∪ Rhead) := by
    ext ⟨i, c⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_Ico,
      Finset.mem_range, YoungDiagram.mem_cells, mem_insertRow_iff_of_rowLen_le hm, D, L, Rtail,
      Rhead]
    rcases i with _ | i'
    · constructor
      · rintro (⟨_, hc⟩ | ⟨h, _⟩)
        · right
          rcases le_or_gt m₁ c with hle | hlt
          · exact Or.inl ⟨c, ⟨hle, hc⟩, rfl⟩
          · exact Or.inr ⟨c, hlt, rfl⟩
        · omega
      · rintro (⟨_, h⟩ | ⟨c', ⟨_, hc'⟩, h⟩ | ⟨c', hc', h⟩)
        · omega
        · left; exact ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2 ▸ hc'⟩
        · left; exact ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2 ▸ (by omega)⟩
    · constructor
      · rintro (⟨h, _⟩ | ⟨_, hE⟩)
        · omega
        · exact Or.inl ⟨Or.inr ⟨Nat.succ_pos _, hE⟩, Nat.succ_pos _⟩
      · rintro (⟨hD, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
        · exact hD
        · exact absurd (Prod.mk.inj h).1 (Nat.succ_ne_zero _).symm
        · exact absurd (Prod.mk.inj h).1 (Nat.succ_ne_zero _).symm
  have hdisj1 : Disjoint L (Rtail ∪ Rhead) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpos := (Finset.mem_filter.mp hp1).2
    rcases Finset.mem_union.mp hp2 with h | h
    · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; omega
    · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; omega
  have hdisj2 : Disjoint Rtail Rhead := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨c₂, hc₂, heq⟩
    have := Finset.mem_Ico.mp hc₁
    have := Finset.mem_range.mp hc₂
    have := (Prod.mk.inj heq).2
    omega
  rw [hcells, Finset.prod_union hdisj1, Finset.prod_union hdisj2, ← mul_assoc]
  have hL : ∏ c ∈ L, D.hookLength c = ∏ c ∈ E.cells, E.hookLength c := by
    symm
    refine Finset.prod_bij (fun c _ ↦ (c.1 + 1, c.2))
      (fun c hc ↦ Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
        ((mem_insertRow_iff_of_rowLen_le hm _).mpr
          (Or.inr ⟨Nat.succ_pos _, (YoungDiagram.mem_cells _).mp hc⟩)), Nat.succ_pos _⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      (fun p hp ↦ by
        have hmem := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hp).1
        have hpos := (Finset.mem_filter.mp hp).2
        rcases (mem_insertRow_iff_of_rowLen_le hm _).mp hmem with ⟨h, _⟩ | ⟨_, hE⟩
        · omega
        · exact ⟨(p.1 - 1, p.2), (YoungDiagram.mem_cells _).mpr hE,
            Prod.ext (Nat.sub_add_cancel hpos) rfl⟩)
      (fun c hc ↦ by
        have hcE : c ∈ E := (YoungDiagram.mem_cells _).mp hc
        have hcol_lt : c.2 < m := lt_of_lt_of_le
          ((YoungDiagram.mem_iff_lt_rowLen.mp hcE).trans_le (E.rowLen_anti 0 c.1 (Nat.zero_le _)))
          hm
        rw [YoungDiagram.hookLength_def, YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
          YoungDiagram.armLength_def, YoungDiagram.legLength_def, YoungDiagram.legLength_def,
          YoungDiagram.rowLen_insertRow_succ hm, YoungDiagram.colLen_insertRow]
        simp only [hcol_lt, ↓reduceIte]
        omega)
  have hRtail : ∏ c ∈ Rtail, D.hookLength c = (m - m₁)! := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
      ← Finset.prod_range_add_one_eq_factorial]
    symm
    refine Finset.prod_bij (fun t _ ↦ m - 1 - t)
      (fun t ht ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp ht; omega))
      (fun t₁ h₁ t₂ h₂ heq ↦ by
        have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
      (fun c hc ↦ ⟨m - 1 - c, Finset.mem_range.mpr (by
        have := Finset.mem_Ico.mp hc; omega), by have := Finset.mem_Ico.mp hc; omega⟩)
      (fun t ht ↦ by
        have htlt := Finset.mem_range.mp ht
        have hcolE : E.colLen (m - 1 - t) = 0 := by
          by_contra hne
          have h0 : (0, m - 1 - t) ∈ E :=
            YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
          have := YoungDiagram.mem_iff_lt_rowLen.mp h0
          omega
        have hlt : m - 1 - t < m := by omega
        rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
          YoungDiagram.rowLen_insertRow_zero_of_le hm, YoungDiagram.colLen_insertRow, hcolE]
        simp only [hlt, ↓reduceIte]
        omega)
  have hRhead : ∏ c ∈ Rhead, D.hookLength c = ∏ c ∈ Finset.range m₁, (m - c + E.colLen c) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hclt : c < m₁ := Finset.mem_range.mp hc
    have hcm : c < m := by omega
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      YoungDiagram.rowLen_insertRow_zero_of_le hm, YoungDiagram.colLen_insertRow]
    simp only [hcm, ↓reduceIte]
    omega
  rw [hL, hRtail, hRhead]

private lemma tendsto_add_div_self (b : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + b) / (n : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) + b / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Fixed-$(j, \mu)$ dimension asymptotic: for fixed $j \in \mathbb{N}$ and $\mu \vdash j$,
$d_{(n - j, \mu)} / n^j \to d_\mu / j!$ as $n \to \infty$. -/
theorem tendsto_finrank_attachFirstRow_div_pow {j : ℕ} (μ : j.Partition) :
    Tendsto
      (fun n : ℕ ↦
        if hn : 2 * j ≤ n then
          (Module.finrank ℂ (TauCeti.spechtModuleℂ (attachFirstRow n μ hn)) : ℝ) / (n : ℝ) ^ j
        else 0)
      atTop
      (𝓝 ((Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) / (j ! : ℝ))) := by
  set E := YoungDiagram.ofPartition μ
  set m₁ := E.rowLen 0
  have hm₁j : m₁ ≤ j := by
    change E.rowLen 0 ≤ j
    rw [← YoungDiagram.card_ofPartition μ, E.rowLen_eq_card (i := 0)]
    exact Finset.card_le_card fun c hc ↦ (YoungDiagram.mem_cells c).mpr (E.mem_row_iff.mp hc).1
  have hnum : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range (j + m₁), (((n : ℝ) - (i : ℝ)) / (n : ℝ)))
      atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg, Finset.prod_const_one] using
      tendsto_finsetProd (Finset.range (j + m₁)) fun i _ ↦ tendsto_add_div_self (-(i : ℝ))
  have hden : Tendsto (fun n : ℕ ↦
        ∏ c ∈ Finset.range m₁, (((n : ℝ) + ((E.colLen c : ℝ) - (j : ℝ) - (c : ℝ))) / (n : ℝ)))
      atTop (𝓝 1) := by
    simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range m₁)
      fun c _ ↦ tendsto_add_div_self ((E.colLen c : ℝ) - (j : ℝ) - (c : ℝ))
  have hlim : Tendsto
      (fun n : ℕ ↦ ((Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) / (j ! : ℝ)) *
        ((∏ i ∈ Finset.range (j + m₁), (((n : ℝ) - (i : ℝ)) / (n : ℝ))) /
          (∏ c ∈ Finset.range m₁,
            (((n : ℝ) + ((E.colLen c : ℝ) - (j : ℝ) - (c : ℝ))) / (n : ℝ)))))
      atTop (𝓝 ((Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) / (j ! : ℝ))) := by
    simpa only [Pi.div_apply, div_one, mul_one] using
      tendsto_const_nhds.mul (hnum.div hden one_ne_zero)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * j))] with n hn
  have h2j : 2 * j ≤ n := le_trans (le_max_right 1 (2 * j)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 (2 * j)) hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [h2j, ↓reduceDIte]
  rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule,
    TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule,
    TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength,
    TauCeti.cast_standardCount_eq_factorial_div_prod_hookLength,
    YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition,
    ofPartition_attachFirstRow]
  have hhook : (∏ c ∈ (E.insertRow (n - j)).cells, ((E.insertRow (n - j)).hookLength c : ℝ)) =
      (∏ c ∈ E.cells, (E.hookLength c : ℝ)) * (((n - j - m₁)! : ℕ) : ℝ) *
        ∏ c ∈ Finset.range m₁, ((n - j - c + E.colLen c : ℕ) : ℝ) := by
    have hnat := prod_hookLength_insertRow (n - j) E (by omega)
    exact_mod_cast hnat
  have hfac : (n ! : ℝ) = (((n - (j + m₁))! : ℕ) : ℝ) *
      ∏ i ∈ Finset.range (j + m₁), ((n - i : ℕ) : ℝ) := by
    exact_mod_cast factorial_eq_mul_prod_sub (by omega : j + m₁ ≤ n)
  have hP1 : ∏ i ∈ Finset.range (j + m₁), (((n : ℝ) - (i : ℝ)) / (n : ℝ)) =
      (∏ i ∈ Finset.range (j + m₁), ((n - i : ℕ) : ℝ)) / (n : ℝ) ^ (j + m₁) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := by have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub hi_le]
  have hP2 : ∏ c ∈ Finset.range m₁,
        (((n : ℝ) + ((E.colLen c : ℝ) - (j : ℝ) - (c : ℝ))) / (n : ℝ)) =
      (∏ c ∈ Finset.range m₁, ((n - j - c + E.colLen c : ℕ) : ℝ)) / (n : ℝ) ^ m₁ := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hc_lt : c < m₁ := Finset.mem_range.mp hc
    rw [Nat.cast_add, Nat.cast_sub (by omega : c ≤ n - j), Nat.cast_sub (by omega : j ≤ n)]
    ring
  rw [hhook, hfac, show n - (j + m₁) = n - j - m₁ by omega, hP1, hP2, pow_add]
  have hEhook_ne : (∏ c ∈ E.cells, (E.hookLength c : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]; exact Nat.cast_ne_zero.mpr (YoungDiagram.prod_hookLength_pos E).ne'
  have hjf_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
  have hrem_ne : (((n - j - m₁)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos (n - j - m₁)).ne'
  have hhead_ne : (∏ c ∈ Finset.range m₁, ((n - j - c + E.colLen c : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c hc ↦ by
      have := Finset.mem_range.mp hc
      exact Nat.cast_ne_zero.mpr (by omega)
  dsimp only [E] at hEhook_ne ⊢
  field_simp [hn0, hEhook_ne, hjf_ne, hrem_ne, hhead_ne]

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hlo : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have h1 : x / (1 + x) ≤ Real.log (1 + x) := by
      have heq : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [hpos.ne']; ring
      linarith
    have h2 : x - 2 * x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]
      have hfac : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
      linarith
    exact h2.trans h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_log_div_self :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ htop
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_sq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le, Real.log_pow]
      ring
    have hle : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    rw [hlog_sq, div_le_div_iff₀ hn_pos hs_pos]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith

/-- Fixed-$(j, \mu)$ Fourier-multiplier power asymptotic: for fixed $j \in \mathbb{N}$,
$\mu \vdash j$, and $c \in \mathbb{R}$,
$n^j\,\theta(n - j, \mu)^{k(n, c)} \to e^{-2cj}$ as $n \to \infty$. -/
theorem tendsto_pow_mul_multiplier_pow_attachFirstRow {j : ℕ} (μ : j.Partition) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        if hn : max 1 (2 * j) ≤ n then
          have : NeZero n := ⟨by omega⟩
          (n : ℝ) ^ j *
            (TauCeti.randomTranspositionMultiplier (attachFirstRow n μ (by omega)) : ℝ) ^
              (cutoffStep n c)
        else 0)
      atTop
      (𝓝 (Real.exp (-2 * c * (j : ℝ)))) := by
  let C : ℝ := (j : ℝ) ^ 2 - (j : ℝ) + 2 * ((YoungDiagram.ofPartition μ).contentSum : ℝ)
  let x : ℕ → ℝ := fun n ↦ -2 * (j : ℝ) / (n : ℝ) + C / (n : ℝ) ^ 2
  have hθ : ∀ (n : ℕ) (hn : max 1 (2 * j) ≤ n),
      have : NeZero n := ⟨by omega⟩
      (TauCeti.randomTranspositionMultiplier (attachFirstRow n μ (by omega)) : ℝ) = 1 + x n := by
    intro n hn _
    have h2j : 2 * j ≤ n := le_trans (le_max_right 1 (2 * j)) hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [TauCeti.randomTranspositionMultiplier_def]
    push_cast
    rw [contentSum_ofPartition_attachFirstRow n μ h2j]
    push_cast
    have hch : 2 * (((n - j).choose 2 : ℕ) : ℝ) =
        ((n : ℝ) - (j : ℝ)) * ((n : ℝ) - (j : ℝ) - 1) := by
      have hnat : 2 * (n - j).choose 2 = (n - j) * (n - j - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - j)).two_dvd]
      rcases Nat.eq_zero_or_pos (n - j) with h0 | hpos
      · have hnj : (n : ℝ) = (j : ℝ) := by exact_mod_cast (by omega : n = j)
        rw [h0]; simp [hnj]
      · have hcast : (2 : ℝ) * (((n - j).choose 2 : ℕ) : ℝ) =
            (((n - j : ℕ) : ℝ) * (((n - j) - 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
        rw [hcast, Nat.cast_sub hpos, Nat.cast_sub (by omega : j ≤ n), Nat.cast_one]
    dsimp only [x, C]
    field_simp [hn0]
    linear_combination hch
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ -2 * (j : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using h1.add h2
  let E : ℕ → ℝ := fun n ↦
    (j : ℝ) * Real.log (n : ℝ) + (cutoffStep n c : ℝ) * Real.log (1 + x n)
  let B : ℝ := 2 * (j : ℝ) + |C|
  have hB_nn : 0 ≤ B := by positivity
  have hE_tend : Tendsto E atTop (𝓝 (-2 * c * (j : ℝ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_lim : Tendsto
        (fun n : ℕ ↦ (|C| / 2 + B ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) +
          (|C * c| + B + 2 * |c| * B ^ 2) / (n : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (|C| / 2 + B ^ 2) * (Real.log (n : ℝ) / (n : ℝ)))
          atTop (𝓝 0) := by simpa using tendsto_log_div_self.const_mul (|C| / 2 + B ^ 2)
      have h2 : Tendsto (fun n : ℕ ↦ (|C * c| + B + 2 * |c| * B ^ 2) / (n : ℝ))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
    filter_upwards [eventually_ge_atTop 2, eventually_cutoffStep_bounds c,
      hx_tend.eventually (Ici_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with n hn2 hcut hxge
    rw [Real.norm_eq_abs]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    set k : ℝ := (cutoffStep n c : ℝ)
    set δ : ℝ := k - ((n : ℝ) * Real.log (n : ℝ) / 2 + c * (n : ℝ))
    have hδ_abs : |δ| ≤ 1 := by
      dsimp only [δ]
      exact abs_le.mpr ⟨by linarith [hcut.2.1], by linarith [hcut.2.2]⟩
    have hx_abs : |x n| ≤ B / (n : ℝ) := by
      have hdiv_le : |C| / (n : ℝ) ^ 2 ≤ |C| / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        exact mul_le_mul_of_nonneg_left (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2) (abs_nonneg C)
      calc |x n| ≤ |-2 * (j : ℝ) / (n : ℝ)| + |C / (n : ℝ) ^ 2| := abs_add_le _ _
        _ = 2 * (j : ℝ) / (n : ℝ) + |C| / (n : ℝ) ^ 2 := by
            rw [abs_div, abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
              abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hn_pos,
              abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
        _ ≤ 2 * (j : ℝ) / (n : ℝ) + |C| / (n : ℝ) := by linarith
        _ = B / (n : ℝ) := by ring
    have hlog_err : |Real.log (1 + x n) - x n| ≤ 2 * B ^ 2 / (n : ℝ) ^ 2 := by
      have hsq : x n ^ 2 ≤ B ^ 2 / (n : ℝ) ^ 2 := by
        rw [← div_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
      have h2sq : 2 * x n ^ 2 ≤ 2 * B ^ 2 / (n : ℝ) ^ 2 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hsq (by norm_num)
      exact (abs_log_one_add_sub_le hxge).trans h2sq
    have hk_nn : 0 ≤ k := Nat.cast_nonneg _
    have hk_le : k ≤ (n : ℝ) * Real.log (n : ℝ) / 2 + |c| * (n : ℝ) := by
      have hle : c * (n : ℝ) ≤ |c| * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) hn_pos.le
      linarith [hcut.2.2]
    have hdecomp : E n - (-2 * c * (j : ℝ)) =
        (C / 2) * (Real.log (n : ℝ) / (n : ℝ)) + (C * c) / (n : ℝ) + δ * x n +
          k * (Real.log (1 + x n) - x n) := by
      dsimp only [E, x, δ, k]
      field_simp [hn_pos.ne']
      ring
    rw [hdecomp]
    have ht1 : |(C / 2) * (Real.log (n : ℝ) / (n : ℝ))| =
        (|C| / 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (div_nonneg hlog_nn hn_pos.le)]
    have ht2 : |(C * c) / (n : ℝ)| = |C * c| / (n : ℝ) := by
      rw [abs_div, abs_of_pos hn_pos]
    have ht3 : |δ * x n| ≤ B / (n : ℝ) := by
      rw [abs_mul]
      calc |δ| * |x n| ≤ 1 * (B / (n : ℝ)) :=
            mul_le_mul hδ_abs hx_abs (abs_nonneg _) zero_le_one
        _ = B / (n : ℝ) := one_mul _
    have ht4 : |k * (Real.log (1 + x n) - x n)| ≤
        B ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) + 2 * |c| * B ^ 2 / (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg hk_nn]
      calc k * |Real.log (1 + x n) - x n|
          ≤ ((n : ℝ) * Real.log (n : ℝ) / 2 + |c| * (n : ℝ)) * (2 * B ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul hk_le hlog_err (abs_nonneg _) (by positivity)
        _ = B ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) + 2 * |c| * B ^ 2 / (n : ℝ) := by
            field_simp [hn_pos.ne']
    have htri : |(C / 2) * (Real.log (n : ℝ) / (n : ℝ)) + (C * c) / (n : ℝ) + δ * x n +
          k * (Real.log (1 + x n) - x n)| ≤
        |(C / 2) * (Real.log (n : ℝ) / (n : ℝ))| + |(C * c) / (n : ℝ)| + |δ * x n| +
          |k * (Real.log (1 + x n) - x n)| := by
      have h1 := abs_add_le
        ((C / 2) * (Real.log (n : ℝ) / (n : ℝ)) + (C * c) / (n : ℝ) + δ * x n)
        (k * (Real.log (1 + x n) - x n))
      have h2 := abs_add_le
        ((C / 2) * (Real.log (n : ℝ) / (n : ℝ)) + (C * c) / (n : ℝ)) (δ * x n)
      have h3 := abs_add_le ((C / 2) * (Real.log (n : ℝ) / (n : ℝ))) ((C * c) / (n : ℝ))
      linarith
    have hsum_eq : (|C| / 2) * (Real.log (n : ℝ) / (n : ℝ)) + |C * c| / (n : ℝ) + B / (n : ℝ) +
          (B ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) + 2 * |c| * B ^ 2 / (n : ℝ)) =
        (|C| / 2 + B ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) +
          (|C * c| + B + 2 * |c| * B ^ 2) / (n : ℝ) := by ring
    linarith
  refine (Real.continuous_exp.continuousAt.tendsto.comp hE_tend).congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * j)),
    hx_tend.eventually (Ici_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with n hn hxge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1x_pos : 0 < 1 + x n := by linarith
  simp only [hn, ↓reduceDIte, Function.comp_apply, E]
  rw [hθ n hn, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn_pos,
    Real.exp_log h1x_pos]

/-- Combined fixed-$(j, \mu)$ asymptotic product: for fixed $j \in \mathbb{N}$, $\mu \vdash j$,
and $c \in \mathbb{R}$,
$d_{(n - j, \mu)}\,\theta(n - j, \mu)^{k(n, c)} \to \frac{d_\mu}{j!} e^{-2cj}$ as
$n \to \infty$. -/
theorem tendsto_finrank_mul_multiplier_pow_attachFirstRow {j : ℕ} (μ : j.Partition) (c : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        if hn : max 1 (2 * j) ≤ n then
          have : NeZero n := ⟨by omega⟩
          (Module.finrank ℂ (TauCeti.spechtModuleℂ (attachFirstRow n μ (by omega))) : ℝ) *
            (TauCeti.randomTranspositionMultiplier (attachFirstRow n μ (by omega)) : ℝ) ^
              (cutoffStep n c)
        else 0)
      atTop
      (𝓝 (((Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) / (j ! : ℝ)) *
        Real.exp (-2 * c * (j : ℝ)))) := by
  refine ((tendsto_finrank_attachFirstRow_div_pow μ).mul
    (tendsto_pow_mul_multiplier_pow_attachFirstRow μ c)).congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * j))] with n hn
  have h2j : 2 * j ≤ n := le_trans (le_max_right 1 (2 * j)) hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [h2j, hn, ↓reduceDIte]
  have hpow : (n : ℝ) ^ j ≠ 0 := pow_ne_zero j hn0
  field_simp [hpow]

end Papers.arxiv_2112_04655
