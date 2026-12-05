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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intermediate Compressor/Pump Count Linearization and Stage-Bypass Constraints

Formalization under standard Lean axioms of the intermediate compressor/pump count formulation,
its equivalence with the McCormick-linearized auxiliary constraints, the mixer-by-mixer
combined-compressor identity, and the stage-bypass permeate splitter constraints in Jose Adrian
Chavez Velasco, Radhakrishna Tumbalam Gooty, Mohit Tawarmalani, and Rakesh Agrawal, *Optimal
Design of Membrane Cascades for Gaseous and Liquid Mixtures via MINLP* (`arXiv:2102.05226v1`,
Section 5.1.2 and Section 5.2).

Stages $1, \dots, N$ are indexed by `Fin N` with `0` representing stage $1$, `1` representing
stage $2$, and `N - 1` representing stage $N$. Accordingly, $j \ge 2$ becomes `1 ≤ j.val`,
$j \ge 3$ becomes `2 ≤ j.val`, and $j \le 2$ becomes `j.val ≤ 1`.

## Main declarations

- **Intermediate compressor/pump count & linearization**:
  - `Papers.«arxiv-2102.05226».bilinearCompressorCount`,
    `Papers.«arxiv-2102.05226».linearCompressorCount`,
    `Papers.«arxiv-2102.05226».IsCompressorLinearized`.
  - `Papers.«arxiv-2102.05226».linearCompressorCount_eq_bilinear`,
    `Papers.«arxiv-2102.05226».exists_linearCompressorCount_le_iff`,
    `Papers.«arxiv-2102.05226».bilinearCompressorCount_eq_sum_mixer_max`,
    `Papers.«arxiv-2102.05226».bilinearCompressorCount_nonneg`,
    `Papers.«arxiv-2102.05226».bilinearCompressorCount_le_sub_one`,
    `Papers.«arxiv-2102.05226».bilinearCompressorCount_mem_Icc`.
  - `Papers.«arxiv-2102.05226».const_comp1_index_one_eq_add`,
    `Papers.«arxiv-2102.05226».const_comp1_index_one_discrepancy`.
- **Stage-bypass permeate splitter constraints & case-study topologies**:
  - `Papers.«arxiv-2102.05226».IsBypassPermeateSplit`,
    `Papers.«arxiv-2102.05226».mu_eq_one_of_stageCut_pos`,
    `Papers.«arxiv-2102.05226».zero_of_mu_eq_zero`,
    `Papers.«arxiv-2102.05226».stageCut_eq_zero_of_mu_eq_zero`.
  - `Papers.«arxiv-2102.05226».case8_fourStage_topology`,
    `Papers.«arxiv-2102.05226».case8_threeStage_bypass_topology`,
    `Papers.«arxiv-2102.05226».case12_fourStage_threePump_topology`,
    `Papers.«arxiv-2102.05226».case12_fourStage_sharedPump_topology`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Section 5.1.2, `\label{const_comp0}` and `\label{const_comp1}`–`\label{const_comp2}`
  (lines 1040–1056): `bilinearCompressorCount`, `linearCompressorCount`, `IsCompressorLinearized`,
  `linearCompressorCount_eq_bilinear`, `exists_linearCompressorCount_le_iff`,
  `bilinearCompressorCount_eq_sum_mixer_max`, `bilinearCompressorCount_nonneg`,
  `bilinearCompressorCount_le_sub_one`, `bilinearCompressorCount_mem_Icc`,
  `const_comp1_index_one_eq_add`, `const_comp1_index_one_discrepancy`.
- Section 5.1.2, `\label{const_comp3}`–`\label{const_comp4}` (lines 1058–1072) and Section 5.2
  (lines 1096–1160): `IsBypassPermeateSplit`, `mu_eq_one_of_stageCut_pos`, `zero_of_mu_eq_zero`,
  `stageCut_eq_zero_of_mu_eq_zero`, `case8_fourStage_topology`,
  `case8_threeStage_bypass_topology`, `case12_fourStage_threePump_topology`,
  `case12_fourStage_sharedPump_topology`.

## Formalization notes

- **Summation lower limit in `\label{const_comp1}`** (`main.tex`,
  line 1047, `arXiv:2102.05226v1`): `\label{const_comp1}` prints
  $\sum_{j=1}^N \omega_j^{\mathrm{recy},1}$, whereas the bilinear compressor count
  `\label{const_comp0}` (line 1042) sums over $j = 2, \dots, N$ (stage $1$ has no preceding mixer
  to recycle into, and `\label{const_comp3}` multiplies $\omega_j^{\mathrm{recy},1}$ by
  $\delta_{j \ge 2}$ while declaring $\omega_j^{\mathrm{recy},1} \in \{0, 1\}$ for all
  $j \in \mathcal{J}$). Accordingly, `linearCompressorCount` uses the repaired lower limit
  $j \ge 2$ (`1 ≤ j.val`), proved equivalent to `bilinearCompressorCount` in
  `exists_linearCompressorCount_le_iff`, while `const_comp1_index_one_eq_add` and
  `const_comp1_index_one_discrepancy` document and witness the discrepancy when
  $\omega_1^{\mathrm{recy},1} = 1$. See `Papers/arxiv-2102.05226/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### 1. Intermediate compressor/pump count and linearization -/

section CompressorCount

/-- Bilinear count of intermediate compressors or pumps in an $N$-stage membrane cascade:
$\sum_{j=2}^N \omega_j^{\mathrm{recy},1} + \sum_{j=3}^N \omega_j^{\mathrm{recy},2} -
\sum_{j=3}^N \omega_{j-1}^{\mathrm{recy},1} \omega_j^{\mathrm{recy},2}$. -/
noncomputable def bilinearCompressorCount {N : ℕ} (ωRecy1 ωRecy2 : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N with 1 ≤ j.val, ωRecy1 j) +
    (∑ j : Fin N with 2 ≤ j.val, ωRecy2 j) -
    (∑ j : Fin N with 2 ≤ j.val, ωRecy1 ⟨j.val - 1, by omega⟩ * ωRecy2 j)

theorem bilinearCompressorCount_def {N : ℕ} (ωRecy1 : Fin N → ℝ) :
    bilinearCompressorCount ωRecy1 = fun ωRecy2 ↦
      (∑ j : Fin N with 1 ≤ j.val, ωRecy1 j) +
        (∑ j : Fin N with 2 ≤ j.val, ωRecy2 j) -
        (∑ j : Fin N with 2 ≤ j.val, ωRecy1 ⟨j.val - 1, by omega⟩ * ωRecy2 j) := rfl

@[simp, grind =]
lemma bilinearCompressorCount_apply {N : ℕ} (ωRecy1 ωRecy2 : Fin N → ℝ) :
    bilinearCompressorCount ωRecy1 ωRecy2 =
      (∑ j : Fin N with 1 ≤ j.val, ωRecy1 j) +
        (∑ j : Fin N with 2 ≤ j.val, ωRecy2 j) -
        (∑ j : Fin N with 2 ≤ j.val, ωRecy1 ⟨j.val - 1, by omega⟩ * ωRecy2 j) := rfl

/-- Linearized count of intermediate compressors or pumps obtained by substituting auxiliary
variables $h_{j-1}$ for $\omega_{j-1}^{\mathrm{recy},1} \omega_j^{\mathrm{recy},2}$ over stages
`2 ≤ j.val`, summing $\omega_j^{\mathrm{recy},1}$ over `1 ≤ j.val`. -/
noncomputable def linearCompressorCount {N : ℕ} (ωRecy1 ωRecy2 h : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N with 1 ≤ j.val, ωRecy1 j) +
    (∑ j : Fin N with 2 ≤ j.val, ωRecy2 j) -
    (∑ j : Fin N with 2 ≤ j.val, h ⟨j.val - 1, by omega⟩)

theorem linearCompressorCount_def {N : ℕ} (ωRecy1 ωRecy2 : Fin N → ℝ) :
    linearCompressorCount ωRecy1 ωRecy2 = fun h ↦
      (∑ j : Fin N with 1 ≤ j.val, ωRecy1 j) +
        (∑ j : Fin N with 2 ≤ j.val, ωRecy2 j) -
        (∑ j : Fin N with 2 ≤ j.val, h ⟨j.val - 1, by omega⟩) := rfl

@[simp, grind =]
lemma linearCompressorCount_apply {N : ℕ} (ωRecy1 ωRecy2 h : Fin N → ℝ) :
    linearCompressorCount ωRecy1 ωRecy2 h =
      (∑ j : Fin N with 1 ≤ j.val, ωRecy1 j) +
        (∑ j : Fin N with 2 ≤ j.val, ωRecy2 j) -
        (∑ j : Fin N with 2 ≤ j.val, h ⟨j.val - 1, by omega⟩) := rfl

/-- Stagewise McCormick linearization constraints linking auxiliary variables $h_{j-1}$ to the
recycle-arc products $\omega_{j-1}^{\mathrm{recy},1} \omega_j^{\mathrm{recy},2}$ for all stages
with `2 ≤ j.val`. -/
def IsCompressorLinearized {N : ℕ} (ωRecy1 ωRecy2 h : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, 2 ≤ j.val →
    IsMcCormickBilinear (ωRecy1 ⟨j.val - 1, by omega⟩) (ωRecy2 j) (h ⟨j.val - 1, by omega⟩)

lemma isCompressorLinearized_def {N : ℕ} (ωRecy1 ωRecy2 h : Fin N → ℝ) :
    IsCompressorLinearized ωRecy1 ωRecy2 h =
      (∀ j : Fin N, 2 ≤ j.val →
        IsMcCormickBilinear (ωRecy1 ⟨j.val - 1, by omega⟩) (ωRecy2 j)
          (h ⟨j.val - 1, by omega⟩)) := rfl

@[simp, grind =]
lemma isCompressorLinearized_iff {N : ℕ} (ωRecy1 ωRecy2 h : Fin N → ℝ) :
    IsCompressorLinearized ωRecy1 ωRecy2 h ↔
      ∀ j : Fin N, 2 ≤ j.val →
        IsMcCormickBilinear (ωRecy1 ⟨j.val - 1, by omega⟩) (ωRecy2 j)
          (h ⟨j.val - 1, by omega⟩) := Iff.rfl

/-- For binary recycle indicators, any auxiliary vector $h$ satisfying `IsCompressorLinearized`
gives `linearCompressorCount ωRecy1 ωRecy2 h = bilinearCompressorCount ωRecy1 ωRecy2`. -/
theorem linearCompressorCount_eq_bilinear {N : ℕ} {ωRecy1 ωRecy2 h : Fin N → ℝ}
    (h1 : ∀ j : Fin N, 1 ≤ j.val → Optimization.IsBinary (ωRecy1 j))
    (h2 : ∀ j : Fin N, 2 ≤ j.val → Optimization.IsBinary (ωRecy2 j))
    (hlin : IsCompressorLinearized ωRecy1 ωRecy2 h) :
    linearCompressorCount ωRecy1 ωRecy2 h = bilinearCompressorCount ωRecy1 ωRecy2 := by
  simp only [linearCompressorCount_apply, bilinearCompressorCount_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
  have hbin1 : Optimization.IsBinary (ωRecy1 ⟨j.val - 1, by omega⟩) :=
    h1 ⟨j.val - 1, by omega⟩ (by dsimp; omega)
  have hbin2 : Optimization.IsBinary (ωRecy2 j) := h2 j hj2
  exact (isMcCormickBilinear_iff_eq_mul_of_isBinary hbin1 hbin2).mp (hlin j hj2)

/-- Feasibility equivalence of the linearized and bilinear compressor-limit inequalities on binary
recycle indicators: there exists $h$ satisfying `IsCompressorLinearized` and
`linearCompressorCount ωRecy1 ωRecy2 h ≤ M` if and only if
`bilinearCompressorCount ωRecy1 ωRecy2 ≤ M`. -/
theorem exists_linearCompressorCount_le_iff {N : ℕ} {ωRecy1 ωRecy2 : Fin N → ℝ} {M : ℝ}
    (h1 : ∀ j : Fin N, 1 ≤ j.val → Optimization.IsBinary (ωRecy1 j))
    (h2 : ∀ j : Fin N, 2 ≤ j.val → Optimization.IsBinary (ωRecy2 j)) :
    (∃ h : Fin N → ℝ, IsCompressorLinearized ωRecy1 ωRecy2 h ∧
      linearCompressorCount ωRecy1 ωRecy2 h ≤ M) ↔
    bilinearCompressorCount ωRecy1 ωRecy2 ≤ M := by
  constructor
  · rintro ⟨h, hlin, hle⟩
    rwa [linearCompressorCount_eq_bilinear h1 h2 hlin] at hle
  · intro hle
    let h : Fin N → ℝ :=
      fun i ↦ if hi : i.val + 1 < N then ωRecy1 i * ωRecy2 ⟨i.val + 1, hi⟩ else 0
    have hlin : IsCompressorLinearized ωRecy1 ωRecy2 h := by
      intro j hj2
      have hbin1 : Optimization.IsBinary (ωRecy1 ⟨j.val - 1, by omega⟩) :=
        h1 ⟨j.val - 1, by omega⟩ (by dsimp; omega)
      have hbin2 : Optimization.IsBinary (ωRecy2 j) := h2 j hj2
      rw [isMcCormickBilinear_iff_eq_mul_of_isBinary hbin1 hbin2]
      have hlt : j.val - 1 + 1 < N := by omega
      have hfin : (⟨j.val - 1 + 1, hlt⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
      simp only [h, dite_eq_left, hlt, hfin]
    exact ⟨h, hlin, by rwa [linearCompressorCount_eq_bilinear h1 h2 hlin]⟩

private lemma binary_add_sub_mul_eq_max {a b : ℝ}
    (ha : Optimization.IsBinary a) (hb : Optimization.IsBinary b) :
    a + b - a * b = max a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma sum_recy1_eq_mixer_sum {N : ℕ} (ωRecy1 : Fin N → ℝ) :
    (∑ j : Fin N with 1 ≤ j.val, ωRecy1 j) =
      ∑ m : Fin (N - 1), ωRecy1 ⟨m.val + 1, by omega⟩ := by
  symm
  refine Finset.sum_nbij (fun m : Fin (N - 1) ↦ (⟨m.val + 1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro m₁ _ m₂ _ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro j hj
    have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro _ _
    rfl

private lemma sum_recy2_eq_mixer_sum {N : ℕ} (f : Fin N → ℝ) :
    (∑ j : Fin N with 2 ≤ j.val, f j) =
      ∑ m : Fin (N - 1), if hm : m.val + 2 < N then f ⟨m.val + 2, hm⟩ else 0 := by
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (N - 1) ↦ m.val + 2 < N)]
  have hzero :
      (∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ ¬ m.val + 2 < N),
        if hm : m.val + 2 < N then f ⟨m.val + 2, hm⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hnot : ¬ m.val + 2 < N := (Finset.mem_filter.mp hm).2
    simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun (m : Fin (N - 1)) (hm : m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦ m.val + 2 < N)) ↦
      (⟨m.val + 2, (Finset.mem_filter.mp hm).2⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro m₁ _ m₂ _ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro j hj
    have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.val - 2, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩
  · intro m hm
    have hlt : m.val + 2 < N := (Finset.mem_filter.mp hm).2
    simp [hlt]

/-- Mixer-by-mixer combined-compressor identity: for binary recycle indicators, the bilinear
compressor count equals the sum over the $N - 1$ recycle-receiving mixers $\mathcal{M}_1, \dots,
\mathcal{M}_{N-1}$ of the binary maximum indicating whether at least one recycle stream enters
that mixer. -/
theorem bilinearCompressorCount_eq_sum_mixer_max {N : ℕ} {ωRecy1 ωRecy2 : Fin N → ℝ}
    (h1 : ∀ j : Fin N, 1 ≤ j.val → Optimization.IsBinary (ωRecy1 j))
    (h2 : ∀ j : Fin N, 2 ≤ j.val → Optimization.IsBinary (ωRecy2 j)) :
    bilinearCompressorCount ωRecy1 ωRecy2 =
      ∑ m : Fin (N - 1),
        max (ωRecy1 ⟨m.val + 1, by omega⟩)
          (if hm : m.val + 2 < N then ωRecy2 ⟨m.val + 2, hm⟩ else 0) := by
  have hprod :
      (∑ j : Fin N with 2 ≤ j.val, ωRecy1 ⟨j.val - 1, by omega⟩ * ωRecy2 j) =
        ∑ j : Fin N with 2 ≤ j.val,
          if h2j : 2 ≤ j.val then ωRecy1 ⟨j.val - 1, by omega⟩ * ωRecy2 j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    simp [hj2]
  rw [bilinearCompressorCount_apply, hprod, sum_recy1_eq_mixer_sum ωRecy1,
    sum_recy2_eq_mixer_sum ωRecy2,
    sum_recy2_eq_mixer_sum (fun j ↦ if h2j : 2 ≤ j.val then
      ωRecy1 ⟨j.val - 1, by omega⟩ * ωRecy2 j else 0)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hb1 : Optimization.IsBinary (ωRecy1 ⟨m.val + 1, by omega⟩) :=
    h1 ⟨m.val + 1, by omega⟩ (by dsimp; omega)
  by_cases hm : m.val + 2 < N
  · have h2le : 2 ≤ (⟨m.val + 2, hm⟩ : Fin N).val := by dsimp; omega
    have hb2 : Optimization.IsBinary (ωRecy2 ⟨m.val + 2, hm⟩) := h2 ⟨m.val + 2, hm⟩ h2le
    have hidx : (⟨(⟨m.val + 2, hm⟩ : Fin N).val - 1, by omega⟩ : Fin N) =
        ⟨m.val + 1, by omega⟩ := Fin.ext (by simp)
    simp only [hm, ↓reduceDIte, h2le, hidx]
    exact binary_add_sub_mul_eq_max hb1 hb2
  · simp only [hm, ↓reduceDIte, add_zero, sub_zero, max_eq_left hb1.nonneg]

/-- Nonnegativity of `bilinearCompressorCount` on binary recycle indicators. -/
theorem bilinearCompressorCount_nonneg {N : ℕ} {ωRecy1 ωRecy2 : Fin N → ℝ}
    (h1 : ∀ j : Fin N, 1 ≤ j.val → Optimization.IsBinary (ωRecy1 j))
    (h2 : ∀ j : Fin N, 2 ≤ j.val → Optimization.IsBinary (ωRecy2 j)) :
    0 ≤ bilinearCompressorCount ωRecy1 ωRecy2 := by
  rw [bilinearCompressorCount_eq_sum_mixer_max h1 h2]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  exact le_trans (h1 ⟨m.val + 1, by omega⟩ (by dsimp; omega)).nonneg (le_max_left _ _)

/-- Upper bound `bilinearCompressorCount ≤ N - 1` on binary recycle indicators: at most one
intermediate compressor is needed per recycle-receiving mixer $\mathcal{M}_1, \dots,
\mathcal{M}_{N-1}$. -/
theorem bilinearCompressorCount_le_sub_one {N : ℕ} {ωRecy1 ωRecy2 : Fin N → ℝ}
    (h1 : ∀ j : Fin N, 1 ≤ j.val → Optimization.IsBinary (ωRecy1 j))
    (h2 : ∀ j : Fin N, 2 ≤ j.val → Optimization.IsBinary (ωRecy2 j)) :
    bilinearCompressorCount ωRecy1 ωRecy2 ≤ ((N - 1 : ℕ) : ℝ) := by
  rw [bilinearCompressorCount_eq_sum_mixer_max h1 h2]
  calc
    ∑ m : Fin (N - 1),
        max (ωRecy1 ⟨m.val + 1, by omega⟩)
          (if hm : m.val + 2 < N then ωRecy2 ⟨m.val + 2, hm⟩ else 0)
      ≤ ∑ _m : Fin (N - 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ ↦ max_le ?_ ?_
        · exact (h1 ⟨m.val + 1, by omega⟩ (by dsimp; omega)).le_one
        · split_ifs with hm
          · exact (h2 ⟨m.val + 2, hm⟩ (by dsimp; omega)).le_one
          · norm_num
    _ = ((N - 1 : ℕ) : ℝ) := by simp

/-- Enclosure of `bilinearCompressorCount` in `[0, (N - 1 : ℕ)]` for binary recycle indicators. -/
theorem bilinearCompressorCount_mem_Icc {N : ℕ} {ωRecy1 ωRecy2 : Fin N → ℝ}
    (h1 : ∀ j : Fin N, 1 ≤ j.val → Optimization.IsBinary (ωRecy1 j))
    (h2 : ∀ j : Fin N, 2 ≤ j.val → Optimization.IsBinary (ωRecy2 j)) :
    bilinearCompressorCount ωRecy1 ωRecy2 ∈ Set.Icc (0 : ℝ) ((N - 1 : ℕ) : ℝ) :=
  ⟨bilinearCompressorCount_nonneg h1 h2, bilinearCompressorCount_le_sub_one h1 h2⟩

/-- Exact difference between summing $\omega_j^{\mathrm{recy},1}$ over all stages `Fin N` ($j = 1,
\dots, N$) versus active recycle stages `1 ≤ j.val` ($j = 2, \dots, N$): the full sum adds the
unused stage-$1$ indicator $\omega_1^{\mathrm{recy},1}$ to `linearCompressorCount`. -/
theorem const_comp1_index_one_eq_add {N : ℕ} (hN : 0 < N) (ωRecy1 ωRecy2 h : Fin N → ℝ) :
    (∑ j : Fin N, ωRecy1 j) +
        (∑ j : Fin N with 2 ≤ j.val, ωRecy2 j) -
        (∑ j : Fin N with 2 ≤ j.val, h ⟨j.val - 1, by omega⟩) =
      ωRecy1 ⟨0, hN⟩ + linearCompressorCount ωRecy1 ωRecy2 h := by
  rw [linearCompressorCount_apply]
  have hsplit : (∑ j : Fin N, ωRecy1 j) =
      ωRecy1 ⟨0, hN⟩ + ∑ j : Fin N with 1 ≤ j.val, ωRecy1 j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ 1 ≤ j.val)]
    have hzero : Finset.univ.filter (fun j : Fin N ↦ ¬ 1 ≤ j.val) = {⟨0, hN⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hzero, Finset.sum_singleton, add_comm]
  linarith

private lemma bilinearCompressorCount_fin4 (ωRecy1 ωRecy2 : Fin 4 → ℝ) :
    bilinearCompressorCount ωRecy1 ωRecy2 =
      ωRecy1 1 + ωRecy1 2 + ωRecy1 3 + (ωRecy2 2 + ωRecy2 3) -
        (ωRecy1 1 * ωRecy2 2 + ωRecy1 2 * ωRecy2 3) := by
  rw [bilinearCompressorCount_apply, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp

/-! ### 2. Stage-bypass permeate splitter constraints and case-study topologies -/

/-- Stage-bypass permeate splitter constraints allowing an inactive stage ($\theta_j = 0$) to set
$\mu_j = 0$ and suppress all outgoing permeate arcs and intermediate compressors. -/
def IsBypassPermeateSplit {N : ℕ}
    (ωRecy1 ωRecy2 ωBypass μ θ : Fin N → ℝ) : Prop :=
  ∀ j : Fin N,
    (if 1 ≤ j.val then ωRecy1 j else 0) +
      (if 2 ≤ j.val then ωRecy2 j else 0) +
      (if j.val ≤ 1 then ωBypass j else 0) = μ j ∧
    Optimization.IsBinary (ωRecy1 j) ∧
    Optimization.IsBinary (ωRecy2 j) ∧
    Optimization.IsBinary (ωBypass j) ∧
    Optimization.IsBinary (μ j) ∧
    θ j ≤ μ j

theorem isBypassPermeateSplit_def {N : ℕ}
    (ωRecy1 ωRecy2 ωBypass μ θ : Fin N → ℝ) :
    IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ =
      (∀ j : Fin N,
        (if 1 ≤ j.val then ωRecy1 j else 0) +
          (if 2 ≤ j.val then ωRecy2 j else 0) +
          (if j.val ≤ 1 then ωBypass j else 0) = μ j ∧
        Optimization.IsBinary (ωRecy1 j) ∧
        Optimization.IsBinary (ωRecy2 j) ∧
        Optimization.IsBinary (ωBypass j) ∧
        Optimization.IsBinary (μ j) ∧
        θ j ≤ μ j) := rfl

@[simp, grind =]
lemma isBypassPermeateSplit_iff {N : ℕ}
    (ωRecy1 ωRecy2 ωBypass μ θ : Fin N → ℝ) :
    IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ ↔
      ∀ j : Fin N,
        (if 1 ≤ j.val then ωRecy1 j else 0) +
          (if 2 ≤ j.val then ωRecy2 j else 0) +
          (if j.val ≤ 1 then ωBypass j else 0) = μ j ∧
        Optimization.IsBinary (ωRecy1 j) ∧
        Optimization.IsBinary (ωRecy2 j) ∧
        Optimization.IsBinary (ωBypass j) ∧
        Optimization.IsBinary (μ j) ∧
        θ j ≤ μ j := Iff.rfl

/-- Concrete 4-stage active cascade counterexample for summing $\omega_j^{\mathrm{recy},1}$ from
$j = 1$ instead of $j = 2$: stages $1$ and $2$ send permeate to product, stages $3$ and $4$ both
recycle to mixer $\mathcal{M}_2$ via a single combined compressor (`bilinearCompressorCount = 1`),
every stage satisfies both the unit permeate-splitter sum and `IsBypassPermeateSplit` with active
stage cut $\theta_j = 1/2$, yet setting $\omega_1^{\mathrm{recy},1} = 1$ forces the $j = 1$ sum
to evaluate to $2$ for every McCormick-valid vector $h$ (violating a bound $M_{\mathrm{comp}} = 1$
that the bilinear count satisfies). -/
theorem const_comp1_index_one_discrepancy :
    ∃ (ωRecy1 ωRecy2 ωBypass μ θ : Fin 4 → ℝ),
      (∀ j : Fin 4,
        (if 1 ≤ j.val then ωRecy1 j else 0) +
          (if 2 ≤ j.val then ωRecy2 j else 0) +
          (if j.val ≤ 1 then ωBypass j else 0) = 1) ∧
      IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ ∧
      (∀ j : Fin 4, θ j ∈ Set.Ioo (0 : ℝ) 1) ∧
      bilinearCompressorCount ωRecy1 ωRecy2 = 1 ∧
      ∀ h : Fin 4 → ℝ, IsCompressorLinearized ωRecy1 ωRecy2 h →
        (∑ j : Fin 4, ωRecy1 j) +
          (∑ j : Fin 4 with 2 ≤ j.val, ωRecy2 j) -
          (∑ j : Fin 4 with 2 ≤ j.val, h ⟨j.val - 1, by omega⟩) = 2 := by
  let ωRecy1 : Fin 4 → ℝ := ![1, 0, 1, 0]
  let ωRecy2 : Fin 4 → ℝ := ![0, 0, 0, 1]
  let ωBypass : Fin 4 → ℝ := ![1, 1, 0, 0]
  let μ : Fin 4 → ℝ := ![1, 1, 1, 1]
  let θ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  have hbin1 : ∀ j : Fin 4, 1 ≤ j.val → Optimization.IsBinary (ωRecy1 j) := by
    intro j _; fin_cases j <;> simp [ωRecy1]
  have hbin2 : ∀ j : Fin 4, 2 ≤ j.val → Optimization.IsBinary (ωRecy2 j) := by
    intro j _; fin_cases j <;> simp [ωRecy2]
  have hbilin : bilinearCompressorCount ωRecy1 ωRecy2 = 1 := by
    rw [bilinearCompressorCount_fin4]
    simp [ωRecy1, ωRecy2]
  refine ⟨ωRecy1, ωRecy2, ωBypass, μ, θ, ?_, ?_, ?_, hbilin, ?_⟩
  · intro j; fin_cases j <;> simp [ωRecy1, ωRecy2, ωBypass]
  · intro j; fin_cases j <;> simp [ωRecy1, ωRecy2, ωBypass, μ, θ] <;> norm_num
  · intro j; fin_cases j <;> simp [θ] <;> norm_num
  · intro h hlin
    rw [const_comp1_index_one_eq_add (by decide : 0 < 4) ωRecy1 ωRecy2 h,
      linearCompressorCount_eq_bilinear hbin1 hbin2 hlin, hbilin]
    simp [ωRecy1]
    norm_num

/-- Under `IsBypassPermeateSplit`, any stage with positive stage cut $\theta_j > 0$ must have
$\mu_j = 1$. -/
theorem mu_eq_one_of_stageCut_pos {N : ℕ} {ωRecy1 ωRecy2 ωBypass μ θ : Fin N → ℝ}
    (hsplit : IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ) {j : Fin N}
    (hθ : 0 < θ j) : μ j = 1 := by
  obtain ⟨_, _, _, _, hμbin, hθμ⟩ := hsplit j
  rcases hμbin with h0 | h1
  · linarith
  · exact h1

/-- Under `IsBypassPermeateSplit`, setting $\mu_j = 0$ forces every active outgoing permeate arc
indicator at stage $j$ to vanish. -/
theorem zero_of_mu_eq_zero {N : ℕ} {ωRecy1 ωRecy2 ωBypass μ θ : Fin N → ℝ}
    (hsplit : IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ) {j : Fin N}
    (hμ : μ j = 0) :
    (1 ≤ j.val → ωRecy1 j = 0) ∧
    (2 ≤ j.val → ωRecy2 j = 0) ∧
    (j.val ≤ 1 → ωBypass j = 0) := by
  obtain ⟨hsum, h1, h2, hb, _, _⟩ := hsplit j
  have h1nn : 0 ≤ (if 1 ≤ j.val then ωRecy1 j else 0) := by
    split_ifs
    · exact h1.nonneg
    · exact le_rfl
  have h2nn : 0 ≤ (if 2 ≤ j.val then ωRecy2 j else 0) := by
    split_ifs
    · exact h2.nonneg
    · exact le_rfl
  have hbnn : 0 ≤ (if j.val ≤ 1 then ωBypass j else 0) := by
    split_ifs
    · exact hb.nonneg
    · exact le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hj1
    have : (if 1 ≤ j.val then ωRecy1 j else 0) = 0 := by linarith
    simpa [hj1] using this
  · intro hj2
    have : (if 2 ≤ j.val then ωRecy2 j else 0) = 0 := by linarith
    simpa [hj2] using this
  · intro hjb
    have : (if j.val ≤ 1 then ωBypass j else 0) = 0 := by linarith
    simpa [hjb] using this

/-- Under `IsBypassPermeateSplit`, if stage $j$ has nonnegative stage cut $\theta_j \ge 0$ and
$\mu_j = 0$, then $\theta_j = 0$ (the stage is bypassed). -/
theorem stageCut_eq_zero_of_mu_eq_zero {N : ℕ} {ωRecy1 ωRecy2 ωBypass μ θ : Fin N → ℝ}
    (hsplit : IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ) {j : Fin N}
    (hθ : 0 ≤ θ j) (hμ : μ j = 0) : θ j = 0 := by
  have hle := (hsplit j).2.2.2.2.2
  linarith

/-- Propylene/propane optimal 4-stage cascade topology (2 intermediate compressors): stages 1 and 2
send permeate to product, stages 3 and 4 recycle to the preceding stage, giving
`bilinearCompressorCount = 2`. -/
theorem case8_fourStage_topology :
    let ωRecy1 : Fin 4 → ℝ := ![0, 0, 1, 1]
    let ωRecy2 : Fin 4 → ℝ := ![0, 0, 0, 0]
    let ωBypass : Fin 4 → ℝ := ![1, 1, 0, 0]
    let μ : Fin 4 → ℝ := ![1, 1, 1, 1]
    let θ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ ∧
    bilinearCompressorCount ωRecy1 ωRecy2 = 2 := by
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> norm_num
  · rw [bilinearCompressorCount_fin4]
    simp
    norm_num

/-- Propylene/propane optimal 1-intermediate-compressor cascade topology ($M_{\mathrm{comp}} = 1$,
3 active stages + 1 bypassed stage): stages 1 and 2 send permeate to product, stage 3 recycles to
stage 2, and stage 4 is bypassed ($\mu_4 = 0$, $\theta_4 = 0$), giving
`bilinearCompressorCount = 1`. -/
theorem case8_threeStage_bypass_topology :
    let ωRecy1 : Fin 4 → ℝ := ![0, 0, 1, 0]
    let ωRecy2 : Fin 4 → ℝ := ![0, 0, 0, 0]
    let ωBypass : Fin 4 → ℝ := ![1, 1, 0, 0]
    let μ : Fin 4 → ℝ := ![1, 1, 1, 0]
    let θ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 0]
    IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ ∧
    bilinearCompressorCount ωRecy1 ωRecy2 = 1 := by
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> norm_num
  · rw [bilinearCompressorCount_fin4]
    simp

/-- Xylene-isomer optimal 4-stage cascade topology (3 intermediate pumps): stage 1 sends permeate
to product and stages 2, 3, 4 each recycle to the immediately preceding stage, giving
`bilinearCompressorCount = 3`. -/
theorem case12_fourStage_threePump_topology :
    let ωRecy1 : Fin 4 → ℝ := ![0, 1, 1, 1]
    let ωRecy2 : Fin 4 → ℝ := ![0, 0, 0, 0]
    let ωBypass : Fin 4 → ℝ := ![1, 0, 0, 0]
    let μ : Fin 4 → ℝ := ![1, 1, 1, 1]
    let θ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ ∧
    bilinearCompressorCount ωRecy1 ωRecy2 = 3 := by
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> norm_num
  · rw [bilinearCompressorCount_fin4]
    simp
    norm_num

/-- Xylene-isomer optimal 4-stage cascade with 2 intermediate pumps ($M_{\mathrm{comp}} = 2$,
shared pump at mixer $\mathcal{M}_1$): stages 2 and 3 both send permeate to mixer $\mathcal{M}_1$
so the bilinear shared-pump subtraction term $\omega_2^{\mathrm{recy},1}
\omega_3^{\mathrm{recy},2} = 1$ activates, while stage 4 recycles to stage 3, giving
`bilinearCompressorCount = 2` with all four stages active. -/
theorem case12_fourStage_sharedPump_topology :
    let ωRecy1 : Fin 4 → ℝ := ![0, 1, 0, 1]
    let ωRecy2 : Fin 4 → ℝ := ![0, 0, 1, 0]
    let ωBypass : Fin 4 → ℝ := ![1, 0, 0, 0]
    let μ : Fin 4 → ℝ := ![1, 1, 1, 1]
    let θ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    IsBypassPermeateSplit ωRecy1 ωRecy2 ωBypass μ θ ∧
    bilinearCompressorCount ωRecy1 ωRecy2 = 2 := by
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> norm_num
  · rw [bilinearCompressorCount_fin4]
    simp
    norm_num

end CompressorCount

end Papers.arxiv_2102_05226
