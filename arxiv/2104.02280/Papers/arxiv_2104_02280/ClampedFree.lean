module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan
   Amanbek, "Inverse properties of a class of pentadiagonal matrices related to higher order
   difference operators", arXiv:2104.02280 (v1), https://arxiv.org/abs/2104.02280. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02280.FixedPointEngine
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clamped-Free Pentadiagonal Matrix, Explicit Inverse, Exact Norms, and Discrete Monotonicity

Formalizes Section `` (Eqs. `\eqref{eq5}`--`\eqref{eq7}`, ``,
``, ``, ``, ``, ``) of
`preprint_fixed_point_iteration_pentadiagonal_matrices.tex`
(`arXiv:2104.02280v1`) under standard Lean axioms: row evaluations, sparsity, non-symmetry, and
non-diagonal dominance of `clampedFreeMat n` ($n \ge 5$); explicit inverse `clampedFreeInvMat n`;
entrywise positivity and row/column monotonicity; exact `Matrix.lpOpNorm` values for
$p \in \{1, \infty\}$ and the Schur/Hölder $\ell^2$ bound; discrete convexity, strict monotonicity,
and positivity for $A u > 0$ and discrete beam solutions; and fixed-point convergence at $h = 1 / n$
with a concrete $n = 5$, $K = 1$ witness.
-/

public section

namespace Papers.arxiv_2104_02280

open scoped ENNReal NNReal Matrix

/-! ### Clamped-free pentadiagonal finite-difference matrix -/

private lemma sum_fin_3 {n : ℕ} (f : Fin n → ℝ) {a b c : Fin n} (h1 : a.1 < b.1) (h2 : b.1 < c.1)
    (hz : ∀ j : Fin n, j.1 ≠ a.1 → j.1 ≠ b.1 → j.1 ≠ c.1 → f j = 0) :
    (∑ j : Fin n, f j) = f a + f b + f c := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset (Fin n))) fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hz j (mt Fin.ext hj.1) (mt Fin.ext hj.2.1) (mt Fin.ext hj.2.2)]
  simp [Fin.ext_iff, show a.1 ≠ b.1 by omega, show a.1 ≠ c.1 by omega, show b.1 ≠ c.1 by omega]
  ring

private lemma sum_fin_4 {n : ℕ} (f : Fin n → ℝ) {a b c d : Fin n} (h1 : a.1 < b.1) (h2 : b.1 < c.1)
    (h3 : c.1 < d.1)
    (hz : ∀ j : Fin n, j.1 ≠ a.1 → j.1 ≠ b.1 → j.1 ≠ c.1 → j.1 ≠ d.1 → f j = 0) :
    (∑ j : Fin n, f j) = f a + f b + f c + f d := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n))) fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hz j (mt Fin.ext hj.1) (mt Fin.ext hj.2.1) (mt Fin.ext hj.2.2.1) (mt Fin.ext hj.2.2.2)]
  simp [Fin.ext_iff, show a.1 ≠ b.1 by omega, show a.1 ≠ c.1 by omega, show a.1 ≠ d.1 by omega,
    show b.1 ≠ c.1 by omega, show b.1 ≠ d.1 by omega, show c.1 ≠ d.1 by omega]; ring

private lemma sum_fin_5 {n : ℕ} (f : Fin n → ℝ) {a b c d e : Fin n} (h1 : a.1 < b.1)
    (h2 : b.1 < c.1) (h3 : c.1 < d.1) (h4 : d.1 < e.1)
    (hz : ∀ j : Fin n, j.1 ≠ a.1 → j.1 ≠ b.1 → j.1 ≠ c.1 → j.1 ≠ d.1 → j.1 ≠ e.1 → f j = 0) :
    (∑ j : Fin n, f j) = f a + f b + f c + f d + f e := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d, e} : Finset (Fin n))) fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hz j (mt Fin.ext hj.1) (mt Fin.ext hj.2.1) (mt Fin.ext hj.2.2.1) (mt Fin.ext hj.2.2.2.1)
      (mt Fin.ext hj.2.2.2.2)]
  simp [Fin.ext_iff, show a.1 ≠ b.1 by omega, show a.1 ≠ c.1 by omega, show a.1 ≠ d.1 by omega,
    show a.1 ≠ e.1 by omega, show b.1 ≠ c.1 by omega, show b.1 ≠ d.1 by omega,
    show b.1 ≠ e.1 by omega, show c.1 ≠ d.1 by omega, show c.1 ≠ e.1 by omega,
    show d.1 ≠ e.1 by omega]; ring

private lemma clampedFreeMat_row_zero {n : ℕ} (hn : 0 < n) (j : Fin n) :
    clampedFreeMat n ⟨0, hn⟩ j =
      if j.1 = 0 then 7 else if j.1 = 1 then -4 else if j.1 = 2 then 1 else 0 := by
  rw [clampedFreeMat_apply]; rfl

private lemma clampedFreeMat_row_one {n : ℕ} (hn : 1 < n) (j : Fin n) :
    clampedFreeMat n ⟨1, hn⟩ j =
      if j.1 = 0 then -4 else if j.1 = 1 then 6 else if j.1 = 2 then -4 else if j.1 = 3 then 1
      else 0 := by
  rw [clampedFreeMat_apply]; rfl

private lemma clampedFreeMat_row_interior {n : ℕ} {i : Fin n} (hi_lo : 2 ≤ i.1)
    (hi_hi : i.1 + 2 < n) (j : Fin n) :
    clampedFreeMat n i j =
      if j.1 + 2 = i.1 then 1 else if j.1 + 1 = i.1 then -4 else if j.1 = i.1 then 6
      else if j.1 = i.1 + 1 then -4 else if j.1 = i.1 + 2 then 1 else 0 := by
  rw [clampedFreeMat_apply]
  simp only [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, hi_hi, ↓reduceIte]

private lemma clampedFreeMat_row_penult {n : ℕ} (hn : 5 ≤ n) (j : Fin n) :
    clampedFreeMat n ⟨n - 2, by omega⟩ j =
      if j.1 + 2 = n - 2 then 1 else if j.1 + 1 = n - 2 then -4 else if j.1 = n - 2 then 5
      else if j.1 = n - 1 then -2 else 0 := by
  rw [clampedFreeMat_apply]
  have h1 : (⟨n - 2, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
  have h2 : (⟨n - 2, by omega⟩ : Fin n).1 ≠ 1 := by dsimp; omega
  have h3 : ¬((⟨n - 2, by omega⟩ : Fin n).1 + 2 < n) := by dsimp; omega
  have h4 : (⟨n - 2, by omega⟩ : Fin n).1 + 2 = n := by dsimp; omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
  dsimp only
  rw [show (n - 2) + 1 = n - 1 by omega]

private lemma clampedFreeMat_row_last {n : ℕ} (hn : 5 ≤ n) (j : Fin n) :
    clampedFreeMat n ⟨n - 1, by omega⟩ j =
      if j.1 + 2 = n - 1 then 2 else if j.1 + 1 = n - 1 then -4 else if j.1 = n - 1 then 2
      else 0 := by
  rw [clampedFreeMat_apply]
  have h1 : (⟨n - 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
  have h2 : (⟨n - 1, by omega⟩ : Fin n).1 ≠ 1 := by dsimp; omega
  have h3 : ¬((⟨n - 1, by omega⟩ : Fin n).1 + 2 < n) := by dsimp; omega
  have h4 : (⟨n - 1, by omega⟩ : Fin n).1 + 2 ≠ n := by dsimp; omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- Row $0$ evaluation of `clampedFreeMat n *ᵥ u` for $n \ge 5$. -/
theorem clampedFreeMat_mulVec_zero {n : ℕ} (hn : 5 ≤ n) (u : Fin n → ℝ) :
    (clampedFreeMat n *ᵥ u) ⟨0, by omega⟩ =
      7 * u ⟨0, by omega⟩ - 4 * u ⟨1, by omega⟩ + u ⟨2, by omega⟩ := by
  change (∑ j : Fin n, clampedFreeMat n ⟨0, by omega⟩ j * u j) = _
  rw [sum_fin_3 _ (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩) (by dsimp; omega)
    (by dsimp; omega) fun j h0 h1 h2 ↦ by
      dsimp at h0 h1 h2
      rw [clampedFreeMat_row_zero (by omega) j, ite_eq_right h0, ite_eq_right h1,
        ite_eq_right h2, zero_mul]]
  rw [clampedFreeMat_row_zero, clampedFreeMat_row_zero, clampedFreeMat_row_zero]
  norm_num; ring

/-- Row $1$ evaluation of `clampedFreeMat n *ᵥ u` for $n \ge 5$. -/
theorem clampedFreeMat_mulVec_one {n : ℕ} (hn : 5 ≤ n) (u : Fin n → ℝ) :
    (clampedFreeMat n *ᵥ u) ⟨1, by omega⟩ =
      -4 * u ⟨0, by omega⟩ + 6 * u ⟨1, by omega⟩ - 4 * u ⟨2, by omega⟩ + u ⟨3, by omega⟩ := by
  change (∑ j : Fin n, clampedFreeMat n ⟨1, by omega⟩ j * u j) = _
  rw [sum_fin_4 _ (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩)
    (d := ⟨3, by omega⟩) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    fun j h0 h1 h2 h3 ↦ by
      dsimp at h0 h1 h2 h3
      rw [clampedFreeMat_row_one (by omega) j, ite_eq_right h0, ite_eq_right h1,
        ite_eq_right h2, ite_eq_right h3, zero_mul]]
  rw [clampedFreeMat_row_one, clampedFreeMat_row_one, clampedFreeMat_row_one,
    clampedFreeMat_row_one]
  norm_num; ring

/-- Interior row evaluation ($2 \le i$ and $i + 2 < n$) of `clampedFreeMat n *ᵥ u`. -/
theorem clampedFreeMat_mulVec_interior {n : ℕ} {i : Fin n} (hi_lo : 2 ≤ i.1) (hi_hi : i.1 + 2 < n)
    (u : Fin n → ℝ) : (clampedFreeMat n *ᵥ u) i = u ⟨i.1 - 2, by omega⟩ -
      4 * u ⟨i.1 - 1, by omega⟩ + 6 * u i - 4 * u ⟨i.1 + 1, by omega⟩ + u ⟨i.1 + 2, by omega⟩ := by
  change (∑ j : Fin n, clampedFreeMat n i j * u j) = _
  rw [sum_fin_5 _ (a := ⟨i.1 - 2, by omega⟩) (b := ⟨i.1 - 1, by omega⟩) (c := i)
    (d := ⟨i.1 + 1, by omega⟩) (e := ⟨i.1 + 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) fun j h1 h2 h3 h4 h5 ↦ by
      dsimp at h1 h2 h3 h4 h5
      rw [clampedFreeMat_row_interior hi_lo hi_hi j, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right h3, ite_eq_right h4,
        ite_eq_right h5, zero_mul]]
  rw [clampedFreeMat_row_interior hi_lo hi_hi, clampedFreeMat_row_interior hi_lo hi_hi,
    clampedFreeMat_row_interior hi_lo hi_hi, clampedFreeMat_row_interior hi_lo hi_hi,
    clampedFreeMat_row_interior hi_lo hi_hi]
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  ring

/-- Penultimate row ($i = n - 2$) evaluation of `clampedFreeMat n *ᵥ u` for $n \ge 5$. -/
theorem clampedFreeMat_mulVec_penult {n : ℕ} (hn : 5 ≤ n) (u : Fin n → ℝ) :
    (clampedFreeMat n *ᵥ u) ⟨n - 2, by omega⟩ = u ⟨n - 4, by omega⟩ - 4 * u ⟨n - 3, by omega⟩ +
      5 * u ⟨n - 2, by omega⟩ - 2 * u ⟨n - 1, by omega⟩ := by
  change (∑ j : Fin n, clampedFreeMat n ⟨n - 2, by omega⟩ j * u j) = _
  rw [sum_fin_4 _ (a := ⟨n - 4, by omega⟩) (b := ⟨n - 3, by omega⟩) (c := ⟨n - 2, by omega⟩)
    (d := ⟨n - 1, by omega⟩) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    fun j h1 h2 h3 h4 ↦ by
      dsimp at h1 h2 h3 h4
      rw [clampedFreeMat_row_penult hn j, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right h3, ite_eq_right h4,
        zero_mul]]
  rw [clampedFreeMat_row_penult hn, clampedFreeMat_row_penult hn, clampedFreeMat_row_penult hn,
    clampedFreeMat_row_penult hn]
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  ring

/-- Last row ($i = n - 1$) evaluation of `clampedFreeMat n *ᵥ u` for $n \ge 5$. -/
theorem clampedFreeMat_mulVec_last {n : ℕ} (hn : 5 ≤ n) (u : Fin n → ℝ) :
    (clampedFreeMat n *ᵥ u) ⟨n - 1, by omega⟩ =
      2 * u ⟨n - 3, by omega⟩ - 4 * u ⟨n - 2, by omega⟩ + 2 * u ⟨n - 1, by omega⟩ := by
  change (∑ j : Fin n, clampedFreeMat n ⟨n - 1, by omega⟩ j * u j) = _
  rw [sum_fin_3 _ (a := ⟨n - 3, by omega⟩) (b := ⟨n - 2, by omega⟩) (c := ⟨n - 1, by omega⟩)
    (by dsimp; omega) (by dsimp; omega) fun j h1 h2 h3 ↦ by
      dsimp at h1 h2 h3
      rw [clampedFreeMat_row_last hn j, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right h3, zero_mul]]
  rw [clampedFreeMat_row_last hn, clampedFreeMat_row_last hn, clampedFreeMat_row_last hn]
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  ring

/-- Pentadiagonal sparsity of `clampedFreeMat`: all entries with $|i - j| > 2$ vanish. -/
theorem clampedFreeMat_apply_eq_zero_of_dist_gt_two {n : ℕ} {i j : Fin n}
    (h : i.1 + 2 < j.1 ∨ j.1 + 2 < i.1) : clampedFreeMat n i j = 0 := by
  rw [clampedFreeMat_apply]
  by_cases hi0 : i.1 = 0
  · rw [ite_eq_left hi0, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hi0]
    by_cases hi1 : i.1 = 1
    · rw [ite_eq_left hi1, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · rw [ite_eq_right hi1]
      by_cases hilt : i.1 + 2 < n
      · rw [ite_eq_left hilt, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hilt]
        by_cases hieq : i.1 + 2 = n
        · rw [ite_eq_left hieq, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
        · rw [ite_eq_right hieq, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For $n \ge 5$, the clamped-free matrix `clampedFreeMat n` is not symmetric. -/
theorem not_isSymm_clampedFreeMat {n : ℕ} (hn : 5 ≤ n) : ¬ (clampedFreeMat n).IsSymm := by
  intro hsymm; have h := hsymm.apply ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩
  rw [clampedFreeMat_row_penult hn, clampedFreeMat_row_last hn] at h
  dsimp only at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl,
    ite_eq_right (by omega), ite_eq_left (by omega)] at h
  linarith

/-- For $n \ge 5$, the clamped-free matrix `clampedFreeMat n` is not row diagonally dominant. -/
theorem not_isRowDiagDominant_clampedFreeMat {n : ℕ} (hn : 5 ≤ n) :
    ¬ (clampedFreeMat n).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]; intro hdom
  let i₀ : Fin n := ⟨n - 1, by omega⟩; let j₀ : Fin n := ⟨n - 2, by omega⟩
  have hi₀ := hdom i₀; rw [Matrix.offDiagRowSum_def] at hi₀
  have hle : ‖clampedFreeMat n i₀ j₀‖ ≤ ∑ j ∈ Finset.univ.erase i₀, ‖clampedFreeMat n i₀ j‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [i₀, j₀]; omega), Finset.mem_univ _⟩)
  have h1 : ‖clampedFreeMat n i₀ j₀‖ = 4 := by
    dsimp only [i₀, j₀]; rw [clampedFreeMat_row_last hn]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
  have h2 : ‖clampedFreeMat n i₀ i₀‖ = 2 := by
    dsimp only [i₀]; rw [clampedFreeMat_row_last hn]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]; norm_num
  linarith

/-- For $n \ge 5$, the clamped-free matrix `clampedFreeMat n` is not column diagonally dominant. -/
theorem not_isColDiagDominant_clampedFreeMat {n : ℕ} (hn : 5 ≤ n) :
    ¬ (clampedFreeMat n).IsColDiagDominant := by
  rw [Matrix.isColDiagDominant_iff]; intro hdom
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  let i₁ : Fin n := ⟨n - 3, by omega⟩; let i₂ : Fin n := ⟨n - 2, by omega⟩
  have hj₀ := hdom j₀; rw [Matrix.offDiagColSum_def] at hj₀
  have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ (Finset.univ : Finset (Fin n)).erase j₀ := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;>
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [j₀, i₁, i₂]; omega),
        Finset.mem_univ _⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
    norm_nonneg (clampedFreeMat n i j₀)
  rw [Finset.sum_pair (Fin.ne_of_val_ne (by dsimp [i₁, i₂]; omega))] at hle
  have h1 : ‖clampedFreeMat n i₁ j₀‖ = 1 := by
    dsimp only [i₁, j₀]
    rw [clampedFreeMat_row_interior (i := ⟨n - 3, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]; norm_num
  have h2 : ‖clampedFreeMat n i₂ j₀‖ = 2 := by
    dsimp only [i₂, j₀]; rw [clampedFreeMat_row_penult hn]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]; norm_num
  have hd : ‖clampedFreeMat n j₀ j₀‖ = 2 := by
    dsimp only [j₀]; rw [clampedFreeMat_row_last hn]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]; norm_num
  linarith

/-! ### Explicit inverse of the clamped-free pentadiagonal matrix -/

/-- Lower-triangular clause of `clampedFreeInvMat`: for $j \le i$ and $j + 1 < n$,
$b_{i,j} = (3 I J^2 + J - J^3) / 6$ where $I = i + 1$ and $J = j + 1$. -/
theorem clampedFreeInvMat_apply_le_of_lt_last {n : ℕ} {i j : Fin n} (hji : j ≤ i)
    (hj : j.1 + 1 < n) : clampedFreeInvMat n i j =
      (3 * ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) ^ 2 + ((j.1 : ℝ) + 1) - ((j.1 : ℝ) + 1) ^ 3) / 6 := by
  simp [clampedFreeInvMat_apply, show j.1 + 1 ≠ n by omega, hji]

/-- Last-column relation $b_{i, n-1} = \frac{1}{2} b_{n-1, i}$ for $i + 1 < n$. -/
theorem clampedFreeInvMat_apply_last_col {n : ℕ} {i : Fin n} (hi : i.1 + 1 < n) :
    clampedFreeInvMat n i ⟨n - 1, by omega⟩ =
      (1 / 2) * clampedFreeInvMat n ⟨n - 1, by omega⟩ i := by
  have hjlast : (n - 1) + 1 = n := by omega
  rw [clampedFreeInvMat_apply_le_of_lt_last (Fin.mk_le_mk.mpr (by omega)) hi]
  simp [clampedFreeInvMat_apply, show i.1 + 1 ≠ n by omega, hjlast,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast hjlast]

/-- Bottom-right corner entry $b_{n-1, n-1} = n(2n^2 + 1) / 12$ of `clampedFreeInvMat n`. -/
theorem clampedFreeInvMat_apply_last_last {n : ℕ} (hn : 0 < n) :
    clampedFreeInvMat n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      (n : ℝ) * (2 * (n : ℝ) ^ 2 + 1) / 12 := by
  simp [clampedFreeInvMat_apply, show (n - 1) + 1 = n by omega]

/-- Symmetry of the leading $(n - 1) \times (n - 1)$ block of `clampedFreeInvMat n`. -/
theorem clampedFreeInvMat_symm_of_lt_last {n : ℕ} {i j : Fin n} (hi : i.1 + 1 < n)
    (hj : j.1 + 1 < n) : clampedFreeInvMat n i j = clampedFreeInvMat n j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [clampedFreeInvMat_apply, show i.1 + 1 ≠ n by omega, show j.1 + 1 ≠ n by omega,
      not_le.mpr hij, hij.le]
  · rfl
  · simp [clampedFreeInvMat_apply, show i.1 + 1 ≠ n by omega, show j.1 + 1 ≠ n by omega,
      hji.le, not_le.mpr hji]

private noncomputable def cfPoly (x y : ℝ) : ℝ := (3 * x * y ^ 2 + y - y ^ 3) / 6

private lemma clampedFreeInvMat_eq_half_cfPoly_last {n : ℕ} (k : Fin n) {j : Fin n}
    (hj : j.1 + 1 = n) : clampedFreeInvMat n k j = (1 / 2) * cfPoly (n : ℝ) ((k.1 : ℝ) + 1) := by
  rw [clampedFreeInvMat_apply]; by_cases hk : k.1 + 1 = n
  · simp only [hk, hj, and_self, ↓reduceIte, cfPoly,
      show ((k.1 : ℝ) + 1) = (n : ℝ) by exact_mod_cast hk]; ring
  · simp [hk, hj, cfPoly]

private lemma clampedFreeInvMat_eq_cfPoly_left {n : ℕ} {k j : Fin n} (hj : j.1 + 1 < n)
    (hk : j.1 ≤ k.1 + 1) : clampedFreeInvMat n k j = cfPoly ((k.1 : ℝ) + 1) ((j.1 : ℝ) + 1) := by
  have hjne : j.1 + 1 ≠ n := by omega
  by_cases hjk : j ≤ k
  · simp [clampedFreeInvMat_apply, hjne, hjk, cfPoly]
  · have : k.1 < j.1 := not_le.mp hjk
    simp only [clampedFreeInvMat_apply, hjne, and_false, hjk, ↓reduceIte, cfPoly]
    rw [show ((j.1 : ℝ) + 1) = ((k.1 : ℝ) + 1) + 1 by exact_mod_cast (by omega : j.1 + 1 = _)]; ring

private lemma clampedFreeInvMat_eq_cfPoly_right {n : ℕ} {k j : Fin n} (hj : j.1 + 1 < n)
    (hk : k.1 ≤ j.1 + 1) : clampedFreeInvMat n k j = cfPoly ((j.1 : ℝ) + 1) ((k.1 : ℝ) + 1) := by
  have hjne : j.1 + 1 ≠ n := by omega
  by_cases hjk : j ≤ k
  · have hkeq : k.1 = j.1 + 1 ∨ k.1 = j.1 := by have : j.1 ≤ k.1 := hjk; omega
    simp only [clampedFreeInvMat_apply, hjne, and_false, hjk, ↓reduceIte, cfPoly]
    rcases hkeq with h1 | h2
    · rw [show ((k.1 : ℝ) + 1) = ((j.1 : ℝ) + 1) + 1 by exact_mod_cast (by omega : k.1 + 1 = _)]
      ring
    · rw [h2]
  · simp [clampedFreeInvMat_apply, hjne, hjk, cfPoly]

private lemma cast_sub_add_one {a b : ℕ} (hab : b ≤ a) :
    ((a - b : ℕ) : ℝ) + 1 = (a : ℝ) - (b : ℝ) + 1 := by
  linarith [show ((a - b : ℕ) : ℝ) + (b : ℝ) = (a : ℝ) by exact_mod_cast Nat.sub_add_cancel hab]

private lemma cf_mul_last_col {n : ℕ} (hn : 5 ≤ n) (i : Fin n) {j : Fin n} (hjlast : j.1 + 1 = n) :
    (clampedFreeMat n *ᵥ fun k ↦ clampedFreeInvMat n k j) i = (1 : Matrix _ _ ℝ) i j := by
  rw [show (fun k : Fin n ↦ clampedFreeInvMat n k j) =
      fun k : Fin n ↦ (1 / 2) * cfPoly (n : ℝ) ((k.1 : ℝ) + 1) from
      funext fun k ↦ clampedFreeInvMat_eq_half_cfPoly_last k hjlast]
  rcases eq_or_ne i.1 0 with h0 | h0
  · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)),
      show i = ⟨0, by omega⟩ from Fin.ext h0, clampedFreeMat_mulVec_zero hn]; dsimp [cfPoly]; ring
  · rcases eq_or_ne i.1 1 with h1 | h1
    · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)),
        show i = ⟨1, by omega⟩ from Fin.ext h1, clampedFreeMat_mulVec_one hn]; dsimp [cfPoly]; ring
    · by_cases hi : i.1 + 2 < n
      · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)),
          clampedFreeMat_mulVec_interior (by omega) hi]; dsimp [cfPoly]
        rw [cast_sub_add_one (by omega : 2 ≤ i.1), cast_sub_add_one (by omega : 1 ≤ i.1)]
        push_cast; ring
      · by_cases hp : i.1 + 2 = n
        · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)),
            show i = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
            clampedFreeMat_mulVec_penult hn]; dsimp [cfPoly]
          rw [cast_sub_add_one (by omega : 4 ≤ n), cast_sub_add_one (by omega : 3 ≤ n),
            cast_sub_add_one (by omega : 2 ≤ n), cast_sub_add_one (by omega : 1 ≤ n)]
          push_cast; ring
        · rw [show (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 by
              rw [show i = j from Fin.ext (by omega), Matrix.one_apply_eq],
            show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
            clampedFreeMat_mulVec_last hn]; dsimp [cfPoly]
          rw [cast_sub_add_one (by omega : 3 ≤ n), cast_sub_add_one (by omega : 2 ≤ n),
            cast_sub_add_one (by omega : 1 ≤ n)]; push_cast; ring

/-- Right-inverse identity `clampedFreeMat n * clampedFreeInvMat n = 1` for $n \ge 5$. -/
theorem clampedFreeMat_mul_clampedFreeInvMat {n : ℕ} (hn : 5 ≤ n) :
    clampedFreeMat n * clampedFreeInvMat n = 1 := by
  ext i j; change (clampedFreeMat n *ᵥ fun k ↦ clampedFreeInvMat n k j) i = (1 : Matrix _ _ ℝ) i j
  by_cases hjlast : j.1 + 1 = n
  · exact cf_mul_last_col hn i hjlast
  have hjlt : j.1 + 1 < n := by omega
  rcases eq_or_ne i.1 0 with h0 | h0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, clampedFreeMat_mulVec_zero hn]
    rcases eq_or_ne j.1 0 with hj0 | hj0
    · rw [show (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, by omega⟩ j = 1 by
          rw [show (⟨0, by omega⟩ : Fin n) = j from Fin.ext hj0.symm, Matrix.one_apply_eq]]
      (repeat rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by dsimp; omega)])
      dsimp [cfPoly]; rw [hj0]; norm_num
    · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      (repeat rw [clampedFreeInvMat_eq_cfPoly_right hjlt (by dsimp; omega)]); dsimp [cfPoly]; ring
  · rcases eq_or_ne i.1 1 with h1 | h1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, clampedFreeMat_mulVec_one hn]
      rcases eq_or_ne j.1 0 with hj0 | hj0
      · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))]
        (repeat rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by dsimp; omega)])
        dsimp [cfPoly]; rw [hj0]; norm_num
      · rcases eq_or_ne j.1 1 with hj1 | hj1
        · rw [show (1 : Matrix (Fin n) (Fin n) ℝ) ⟨1, by omega⟩ j = 1 by
              rw [show (⟨1, by omega⟩ : Fin n) = j from Fin.ext hj1.symm, Matrix.one_apply_eq],
            clampedFreeInvMat_eq_cfPoly_right hjlt (by dsimp; omega)]
          (repeat rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by dsimp; omega)])
          dsimp [cfPoly]; rw [hj1]; norm_num
        · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))]
          (repeat rw [clampedFreeInvMat_eq_cfPoly_right hjlt (by dsimp; omega)])
          dsimp [cfPoly]; ring
    · by_cases hi : i.1 + 2 < n
      · rw [clampedFreeMat_mulVec_interior (by omega) hi]
        rcases lt_trichotomy j i with hji | rfl | hij
        · have : j.1 < i.1 := hji; rw [Matrix.one_apply_ne hji.ne']
          (repeat rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by (try dsimp); omega)])
          dsimp [cfPoly]; rw [cast_sub_add_one (by omega : 2 ≤ i.1),
            cast_sub_add_one (by omega : 1 ≤ i.1)]; push_cast; ring
        · rw [Matrix.one_apply_eq, clampedFreeInvMat_eq_cfPoly_right hjlt (by dsimp; omega)]
          (repeat rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by (try dsimp); omega)])
          dsimp [cfPoly]; rw [cast_sub_add_one (by omega : 2 ≤ j.1),
            cast_sub_add_one (by omega : 1 ≤ j.1)]; push_cast; ring
        · have : i.1 < j.1 := hij; rw [Matrix.one_apply_ne hij.ne]
          (repeat rw [clampedFreeInvMat_eq_cfPoly_right hjlt (by (try dsimp); omega)])
          dsimp [cfPoly]; rw [cast_sub_add_one (by omega : 2 ≤ i.1),
            cast_sub_add_one (by omega : 1 ≤ i.1)]; push_cast; ring
      · by_cases hp : i.1 + 2 = n
        · rw [show i = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
            clampedFreeMat_mulVec_penult hn]
          rcases eq_or_ne j.1 (n - 2) with hjp | hjp
          · rw [show (1 : Matrix (Fin n) (Fin n) ℝ) ⟨n - 2, by omega⟩ j = 1 by
                rw [show (⟨n - 2, by omega⟩ : Fin n) = j from Fin.ext hjp.symm,
                  Matrix.one_apply_eq],
              clampedFreeInvMat_eq_cfPoly_right hjlt (by dsimp; omega)]
            (repeat rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by dsimp; omega)])
            dsimp [cfPoly]; rw [hjp, cast_sub_add_one (by omega : 4 ≤ n),
              cast_sub_add_one (by omega : 3 ≤ n), cast_sub_add_one (by omega : 2 ≤ n),
              cast_sub_add_one (by omega : 1 ≤ n)]; push_cast; ring
          · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))]
            (repeat rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by dsimp; omega)])
            dsimp [cfPoly]; rw [cast_sub_add_one (by omega : 4 ≤ n),
              cast_sub_add_one (by omega : 3 ≤ n), cast_sub_add_one (by omega : 2 ≤ n),
              cast_sub_add_one (by omega : 1 ≤ n)]; push_cast; ring
        · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
            Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega)),
            clampedFreeMat_mulVec_last hn]
          (repeat rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by dsimp; omega)])
          dsimp [cfPoly]; rw [cast_sub_add_one (by omega : 3 ≤ n),
            cast_sub_add_one (by omega : 2 ≤ n), cast_sub_add_one (by omega : 1 ≤ n)]
          push_cast; ring

/-- Left-inverse identity `clampedFreeInvMat n * clampedFreeMat n = 1` for $n \ge 5$. -/
theorem clampedFreeInvMat_mul_clampedFreeMat {n : ℕ} (hn : 5 ≤ n) :
    clampedFreeInvMat n * clampedFreeMat n = 1 :=
  mul_eq_one_comm.mp (clampedFreeMat_mul_clampedFreeInvMat hn)

/-- For $n \ge 5$, the clamped-free matrix `clampedFreeMat n` is nonsingular (a unit). -/
theorem isUnit_clampedFreeMat {n : ℕ} (hn : 5 ≤ n) : IsUnit (clampedFreeMat n) :=
  ⟨⟨clampedFreeMat n, clampedFreeInvMat n, clampedFreeMat_mul_clampedFreeInvMat hn,
    clampedFreeInvMat_mul_clampedFreeMat hn⟩, rfl⟩

/-- Explicit inverse theorem: for $n \ge 5$, `(clampedFreeMat n)⁻¹ = clampedFreeInvMat n`. -/
theorem clampedFreeMat_inv {n : ℕ} (hn : 5 ≤ n) : (clampedFreeMat n)⁻¹ = clampedFreeInvMat n :=
  Matrix.inv_eq_right_inv (clampedFreeMat_mul_clampedFreeInvMat hn)

/-- Any matrix $B \in \mathbb{R}^{n \times n}$ satisfying the four defining equations of Theorem 2.1
(``) coincides entrywise with `clampedFreeInvMat n`. -/
theorem clampedFreeInvMat_eq_of_spec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (h_le : ∀ i j : Fin n, j ≤ i → j.1 + 1 < n → B i j =
      (3 * ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) ^ 2 + ((j.1 : ℝ) + 1) - ((j.1 : ℝ) + 1) ^ 3) / 6)
    (h_last_col : ∀ i : Fin n, (hi : i.1 + 1 < n) →
      B i ⟨n - 1, by omega⟩ = (1 / 2) * B ⟨n - 1, by omega⟩ i)
    (h_last_last : ∀ hn : 0 < n,
      B ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
        (n : ℝ) * (2 * (n : ℝ) ^ 2 + 1) / 12)
    (h_symm : ∀ i j : Fin n, i.1 + 1 < n → j.1 + 1 < n → B i j = B j i) :
    B = clampedFreeInvMat n := by
  ext i j
  by_cases hj : j.1 + 1 = n
  · have hn : 0 < n := by omega
    have hj_eq : j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    subst hj_eq
    by_cases hi : i.1 + 1 = n
    · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      subst hi_eq
      rw [h_last_last hn, clampedFreeInvMat_apply_last_last hn]
    · have hilt : i.1 + 1 < n := by omega
      rw [h_last_col i hilt, clampedFreeInvMat_apply_last_col hilt]
      congr 1
      rw [h_le ⟨n - 1, by omega⟩ i (Fin.mk_le_mk.mpr (by omega)) hilt,
        clampedFreeInvMat_apply_le_of_lt_last (Fin.mk_le_mk.mpr (by omega)) hilt]
  · have hjlt : j.1 + 1 < n := by omega
    rcases le_or_gt j i with hji | hij
    · rw [h_le i j hji hjlt, clampedFreeInvMat_apply_le_of_lt_last hji hjlt]
    · have hilt : i.1 + 1 < n := by omega
      rw [h_symm i j hilt hjlt, clampedFreeInvMat_symm_of_lt_last hilt hjlt,
        h_le j i hij.le hilt, clampedFreeInvMat_apply_le_of_lt_last hij.le hilt]

/-- For $n \ge 5$, any matrix $B \in \mathbb{R}^{n \times n}$ satisfying the four defining equations
of Theorem 2.1 (``) equals `(clampedFreeMat n)⁻¹`. -/
theorem clampedFreeMat_inv_eq_of_spec {n : ℕ} (hn : 5 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (h_le : ∀ i j : Fin n, j ≤ i → j.1 + 1 < n → B i j =
      (3 * ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) ^ 2 + ((j.1 : ℝ) + 1) - ((j.1 : ℝ) + 1) ^ 3) / 6)
    (h_last_col : ∀ i : Fin n, (hi : i.1 + 1 < n) →
      B i ⟨n - 1, by omega⟩ = (1 / 2) * B ⟨n - 1, by omega⟩ i)
    (h_last_last : ∀ hn' : 0 < n,
      B ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn' zero_lt_one⟩ =
        (n : ℝ) * (2 * (n : ℝ) ^ 2 + 1) / 12)
    (h_symm : ∀ i j : Fin n, i.1 + 1 < n → j.1 + 1 < n → B i j = B j i) :
    B = (clampedFreeMat n)⁻¹ :=
  (clampedFreeInvMat_eq_of_spec B h_le h_last_col h_last_last h_symm).trans
    (clampedFreeMat_inv hn).symm

/-! ### Entrywise positivity and monotonicity of the inverse -/

private lemma cfPoly_pos {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) : 0 < cfPoly x y := by
  dsimp [cfPoly]
  rw [show 3 * x * y ^ 2 + y - y ^ 3 = 3 * (x - y) * y ^ 2 + 2 * y ^ 3 + y by ring]
  have : 0 ≤ x - y := sub_nonneg.mpr hyx; positivity

private lemma cfPoly_strictMono_left {x₁ x₂ y : ℝ} (hy : 0 < y) (hx : x₁ < x₂) :
    cfPoly x₁ y < cfPoly x₂ y := by
  have : cfPoly x₂ y - cfPoly x₁ y = (x₂ - x₁) * y ^ 2 / 2 := by dsimp [cfPoly]; ring
  have : 0 < (x₂ - x₁) * y ^ 2 / 2 := by have : 0 < x₂ - x₁ := sub_pos.mpr hx; positivity
  linarith

private lemma cfPoly_strictMono_right {z y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) (hy₂ : y₂ ≤ z) :
    cfPoly z y₁ < cfPoly z y₂ := by
  have hid : cfPoly z y₂ - cfPoly z y₁ = (y₂ - y₁) *
      (3 * (z - y₂) * (y₂ + y₁) + (y₂ - y₁) * (y₂ + y₁) + y₂ ^ 2 + 2 * y₂ * y₁ + 1) / 6 := by
    dsimp [cfPoly]; ring
  have : 0 < y₂ - y₁ := sub_pos.mpr hy; have : 0 ≤ z - y₂ := sub_nonneg.mpr hy₂
  have : 0 < y₂ := hy₁.trans_lt hy
  have : 0 < cfPoly z y₂ - cfPoly z y₁ := by rw [hid]; positivity
  linarith

/-- Every entry of `clampedFreeInvMat n` is strictly positive. -/
theorem clampedFreeInvMat_pos (n : ℕ) (i j : Fin n) : 0 < clampedFreeInvMat n i j := by
  by_cases hj : j.1 + 1 = n
  · rw [clampedFreeInvMat_eq_half_cfPoly_last i hj]
    exact mul_pos (by norm_num) (cfPoly_pos (by positivity) (by exact_mod_cast i.2))
  · have hjlt : j.1 + 1 < n := by omega
    rcases le_or_gt j i with hji | hij
    · have : j.1 ≤ i.1 := hji; rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by omega)]
      exact cfPoly_pos (by positivity) (by exact_mod_cast Nat.add_le_add_right this 1)
    · have : i.1 < j.1 := hij; rw [clampedFreeInvMat_eq_cfPoly_right hjlt (by omega)]
      exact cfPoly_pos (by positivity) (by exact_mod_cast Nat.add_le_add_right this.le 1)

/-- For $n \ge 5$, the inverse `(clampedFreeMat n)⁻¹` is entrywise strictly positive. -/
theorem clampedFreeMat_inv_pos {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    0 < (clampedFreeMat n)⁻¹ i j := by rw [clampedFreeMat_inv hn]; exact clampedFreeInvMat_pos n i j

/-- For every fixed column $j$, `i ↦ clampedFreeInvMat n i j` is strictly increasing on `Fin n`. -/
theorem strictMono_clampedFreeInvMat_row (n : ℕ) (j : Fin n) :
    StrictMono (fun i : Fin n ↦ clampedFreeInvMat n i j) := by
  intro i₁ i₂ hi; dsimp only; have hi_nat : i₁.1 < i₂.1 := hi
  have hI_lt : (i₁.1 : ℝ) + 1 < (i₂.1 : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hi_nat 1
  by_cases hj : j.1 + 1 = n
  · rw [clampedFreeInvMat_eq_half_cfPoly_last i₁ hj, clampedFreeInvMat_eq_half_cfPoly_last i₂ hj]
    exact mul_lt_mul_of_pos_left
      (cfPoly_strictMono_right (by positivity) hI_lt (by exact_mod_cast i₂.2)) (by norm_num)
  · have hjlt : j.1 + 1 < n := by omega
    by_cases hi₂j : i₂ ≤ j
    · have : i₂.1 ≤ j.1 := hi₂j
      rw [clampedFreeInvMat_eq_cfPoly_right hjlt (by omega),
        clampedFreeInvMat_eq_cfPoly_right hjlt (by omega)]
      exact cfPoly_strictMono_right (by positivity) hI_lt
        (by exact_mod_cast Nat.add_le_add_right this 1)
    · by_cases hji₁ : j ≤ i₁
      · have : j.1 ≤ i₁.1 := hji₁
        rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by omega),
          clampedFreeInvMat_eq_cfPoly_left hjlt (by omega)]
        exact cfPoly_strictMono_left (by positivity) hI_lt
      · have hlt₁ : i₁.1 < j.1 := not_le.mp hji₁; have hlt₂ : j.1 < i₂.1 := not_le.mp hi₂j
        refine lt_trans ?_ (b := clampedFreeInvMat n j j) ?_
        · rw [clampedFreeInvMat_eq_cfPoly_right hjlt (by omega),
            clampedFreeInvMat_eq_cfPoly_right hjlt (by omega)]
          exact cfPoly_strictMono_right (by positivity)
            (by exact_mod_cast Nat.add_lt_add_right hlt₁ 1) le_rfl
        · rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by omega),
            clampedFreeInvMat_eq_cfPoly_left hjlt (by omega)]
          exact cfPoly_strictMono_left (by positivity)
            (by exact_mod_cast Nat.add_lt_add_right hlt₂ 1)

/-- For fixed row $i$, `clampedFreeInvMat n i` is strictly increasing on $\{j : j + 1 < n\}$. -/
theorem strictMonoOn_clampedFreeInvMat_col (n : ℕ) (i : Fin n) :
    StrictMonoOn (clampedFreeInvMat n i) {j : Fin n | j.1 + 1 < n} := by
  intro j₁ hj₁ j₂ hj₂ hj; change j₁.1 + 1 < n at hj₁; change j₂.1 + 1 < n at hj₂
  have hj_nat : j₁.1 < j₂.1 := hj
  by_cases hi : i.1 + 1 < n
  · rw [clampedFreeInvMat_symm_of_lt_last hi hj₁, clampedFreeInvMat_symm_of_lt_last hi hj₂]
    exact strictMono_clampedFreeInvMat_row n i hj
  · rw [clampedFreeInvMat_eq_cfPoly_left hj₁ (by omega),
      clampedFreeInvMat_eq_cfPoly_left hj₂ (by omega)]
    exact cfPoly_strictMono_right (by positivity) (by exact_mod_cast Nat.add_lt_add_right hj_nat 1)
      (by exact_mod_cast (by omega : j₂.1 + 1 ≤ i.1 + 1))

/-- Strict row monotonicity of `(clampedFreeMat n)⁻¹` below the main diagonal ($n \ge 5$,
$j < i_2 < i_1$). -/
theorem clampedFreeMat_inv_strictMono_row {n : ℕ} (hn : 5 ≤ n) {i₁ i₂ j : Fin n}
    (hj : j < i₂) (hi : i₂ < i₁) : (clampedFreeMat n)⁻¹ i₂ j < (clampedFreeMat n)⁻¹ i₁ j := by
  have hj_nat : j.1 < i₂.1 := hj; have hi_nat : i₂.1 < i₁.1 := hi
  have hj_last : j.1 + 1 < n := by omega
  rw [clampedFreeMat_inv hn, clampedFreeInvMat_apply_le_of_lt_last hj.le hj_last,
    clampedFreeInvMat_apply_le_of_lt_last (hj.trans hi).le hj_last]
  exact cfPoly_strictMono_left (by positivity) (by exact_mod_cast Nat.add_lt_add_right hi_nat 1)

/-- Strict column monotonicity of `(clampedFreeMat n)⁻¹` above the main diagonal in the leading
$(n - 1) \times (n - 1)$ symmetric block ($n \ge 5$, $i < j_1 < j_2$, $j_2 + 1 < n$). -/
theorem strictMono_clampedFreeMat_inv_col {n : ℕ} (hn : 5 ≤ n) {i j₁ j₂ : Fin n}
    (hi : i < j₁) (hj : j₁ < j₂) (hj₂ : j₂.1 + 1 < n) :
    (clampedFreeMat n)⁻¹ i j₁ < (clampedFreeMat n)⁻¹ i j₂ := by
  have hi_nat : i.1 < j₁.1 := hi; have hj_nat : j₁.1 < j₂.1 := hj
  have hrow := clampedFreeMat_inv_strictMono_row hn hi hj
  rwa [clampedFreeMat_inv hn, clampedFreeInvMat_symm_of_lt_last (by omega) (by omega),
    clampedFreeInvMat_symm_of_lt_last (by omega) hj₂, ← clampedFreeMat_inv hn]

/-! ### Exact induced $\ell^1$ and $\ell^\infty$ operator norms and $\ell^2$ spectral bound -/

private lemma sum_cfPoly_fin (n : ℕ) (c : ℝ) :
    (∑ i : Fin n, cfPoly c ((i.1 : ℝ) + 1)) =
      (c / 2) * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6) +
        (1 / 6) * ((n : ℝ) * ((n : ℝ) + 1) / 2) - (1 / 6) * ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  have hexpand : (fun i : Fin n ↦ cfPoly c ((i.1 : ℝ) + 1)) = fun i : Fin n ↦
      (c / 2) * ((i.1 : ℝ) + 1) ^ 2 + (1 / 6) * ((i.1 : ℝ) + 1) - (1 / 6) * ((i.1 : ℝ) + 1) ^ 3 :=
    funext fun i ↦ by dsimp [cfPoly]; ring
  rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_fin_one_based_pow_two, sum_fin_one_based_pow_one,
    sum_fin_one_based_pow_three]

/-- Exact penultimate column sum ($j = n - 2$) of `clampedFreeInvMat n` for $n \ge 5$:
$\sum_i |b_{i, n-2}| = (n^4 - n^2) / 8$. -/
theorem colSum_clampedFreeInvMat_penult {n : ℕ} (hn : 5 ≤ n) :
    (∑ i : Fin n, |clampedFreeInvMat n i ⟨n - 2, by omega⟩|) = ((n : ℝ) ^ 4 - (n : ℝ) ^ 2) / 8 := by
  have hcast : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [cast_sub_add_one (by omega : 2 ≤ n)]; push_cast; ring
  have hcongr : (∑ i : Fin n, |clampedFreeInvMat n i ⟨n - 2, by omega⟩|) =
      ∑ i : Fin n, cfPoly ((n : ℝ) - 1) ((i.1 : ℝ) + 1) := Finset.sum_congr rfl fun i _ ↦ by
    rw [abs_of_pos (clampedFreeInvMat_pos n i _),
      clampedFreeInvMat_eq_cfPoly_right (by dsimp; omega) (by dsimp; omega)]
    dsimp only; rw [hcast]
  rw [hcongr, sum_cfPoly_fin]; ring

/-- Exact last column sum ($j = n - 1$) of `clampedFreeInvMat n` for $n \ge 1$:
$\sum_i |b_{i, n-1}| = (3n^4 + 4n^3 + 3n^2 + 2n) / 48$. -/
theorem colSum_clampedFreeInvMat_last {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, |clampedFreeInvMat n i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩|) =
      (3 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / 48 := by
  have hcongr : (∑ i : Fin n, |clampedFreeInvMat n i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩|) =
      ∑ i : Fin n, (1 / 2) * cfPoly (n : ℝ) ((i.1 : ℝ) + 1) := Finset.sum_congr rfl fun i _ ↦ by
    rw [abs_of_pos (clampedFreeInvMat_pos n i _),
      clampedFreeInvMat_eq_half_cfPoly_last i (by dsimp; omega)]
  rw [hcongr, ← Finset.mul_sum, sum_cfPoly_fin]; ring

/-- For $n \ge 5$, the penultimate column sum of `clampedFreeInvMat n` strictly exceeds the last
column sum by $(3n^4 - 4n^3 - 9n^2 - 2n) / 48 > 0$. -/
theorem colSum_clampedFreeInvMat_last_lt_penult {n : ℕ} (hn : 5 ≤ n) :
    (∑ i : Fin n, |clampedFreeInvMat n i ⟨n - 1, by omega⟩|) <
      ∑ i : Fin n, |clampedFreeInvMat n i ⟨n - 2, by omega⟩| := by
  rw [colSum_clampedFreeInvMat_last (by omega), colSum_clampedFreeInvMat_penult hn]
  have hx : 0 ≤ (n : ℝ) - 5 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hpos : 0 < ((n : ℝ) ^ 4 - (n : ℝ) ^ 2) / 8 -
      (3 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / 48 := by
    rw [show ((n : ℝ) ^ 4 - (n : ℝ) ^ 2) / 8 -
        (3 * (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / 48 =
        (3 * ((n : ℝ) - 5) ^ 4 + 56 * ((n : ℝ) - 5) ^ 3 + 381 * ((n : ℝ) - 5) ^ 2 +
          1108 * ((n : ℝ) - 5) + 1140) / 48 by ring]; positivity
  linarith

/-- Exact last row sum ($i = n - 1$) of `clampedFreeInvMat n` for $n \ge 1$:
$\sum_j |b_{n-1, j}| = (n^4 + n^2) / 8$. -/
theorem rowSum_clampedFreeInvMat_last {n : ℕ} (hn : 0 < n) :
    (∑ j : Fin n, |clampedFreeInvMat n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j|) =
      ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) / 8 := by
  let jLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : (n - 1) + 1 = n)
  have hcongr : (∑ j : Fin n, |clampedFreeInvMat n jLast j|) =
      ∑ j : Fin n, (cfPoly (n : ℝ) ((j.1 : ℝ) + 1) -
        if j = jLast then (n : ℝ) * (2 * (n : ℝ) ^ 2 + 1) / 12 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_of_pos (clampedFreeInvMat_pos n jLast j)]
      rcases eq_or_ne j jLast with rfl | hj
      · simp only [↓reduceIte]; change clampedFreeInvMat n ⟨n - 1, _⟩ ⟨n - 1, _⟩ =
          cfPoly (n : ℝ) (((n - 1 : ℕ) : ℝ) + 1) - _
        rw [clampedFreeInvMat_apply_last_last hn, hcast]; dsimp [cfPoly]; ring
      · have hjlt : j.1 + 1 < n := by have : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h); omega
        simp only [hj, ↓reduceIte, sub_zero]
        rw [clampedFreeInvMat_eq_cfPoly_left hjlt (by dsimp [jLast]; omega)]
        dsimp only [jLast]; rw [hcast]
  rw [hcongr, Finset.sum_sub_distrib, sum_cfPoly_fin, Finset.sum_ite_eq' Finset.univ jLast]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- Exact induced $\ell^1$ operator norm of `(clampedFreeMat n)⁻¹` for $n \ge 5$:
$\|A^{-1}\|_1 = (n^4 - n^2) / 8$. -/
theorem lpOpNorm_one_clampedFreeMat_inv {n : ℕ} (hn : 5 ≤ n) :
    Matrix.lpOpNorm 1 (clampedFreeMat n)⁻¹ = ((n : ℝ) ^ 4 - (n : ℝ) ^ 2) / 8 := by
  rw [clampedFreeMat_inv hn]
  refine lpOpNorm_one_eq_of_colSum_le (clampedFreeInvMat n) ⟨n - 2, by omega⟩
    (colSum_clampedFreeInvMat_penult hn) fun j ↦ ?_
  by_cases hjlast : j.1 + 1 = n
  · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
      ← colSum_clampedFreeInvMat_penult hn]
    exact (colSum_clampedFreeInvMat_last_lt_penult hn).le
  · rw [← colSum_clampedFreeInvMat_penult hn]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_of_pos (clampedFreeInvMat_pos n i j), abs_of_pos (clampedFreeInvMat_pos n i _)]
    rcases eq_or_lt_of_le (show j ≤ (⟨n - 2, by omega⟩ : Fin n) from
        Fin.mk_le_mk.mpr (by omega)) with rfl | hlt
    · rfl
    · exact (strictMonoOn_clampedFreeInvMat_col n i (by change j.1 + 1 < n; omega)
        (by change (n - 2) + 1 < n; omega) hlt).le

/-- Exact induced $\ell^\infty$ operator norm of `(clampedFreeMat n)⁻¹` for $n \ge 5$:
$\|A^{-1}\|_\infty = (n^4 + n^2) / 8$. -/
theorem lpOpNorm_top_clampedFreeMat_inv {n : ℕ} (hn : 5 ≤ n) :
    Matrix.lpOpNorm ⊤ (clampedFreeMat n)⁻¹ = ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) / 8 := by
  rw [clampedFreeMat_inv hn]
  refine lpOpNorm_top_eq_of_rowSum_le (clampedFreeInvMat n) ⟨n - 1, by omega⟩
    (rowSum_clampedFreeInvMat_last (by omega)) fun i ↦ ?_
  rw [← rowSum_clampedFreeInvMat_last (by omega)]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_of_pos (clampedFreeInvMat_pos n i j), abs_of_pos (clampedFreeInvMat_pos n _ j)]
  rcases eq_or_lt_of_le (show i ≤ (⟨n - 1, by omega⟩ : Fin n) from
      Fin.mk_le_mk.mpr (by omega)) with rfl | hlt
  · rfl
  · exact (strictMono_clampedFreeInvMat_row n j hlt).le

/-- Unified exact formula for $\|A^{-1}\|_p$ across $p \in \{1, \infty\}$ for $n \ge 5$. -/
theorem lpOpNorm_clampedFreeMat_inv_one_or_top {n : ℕ} (hn : 5 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = ⊤) : Matrix.lpOpNorm p (clampedFreeMat n)⁻¹ =
      if p = 1 then ((n : ℝ) ^ 4 - (n : ℝ) ^ 2) / 8 else ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) / 8 := by
  rcases hp with rfl | rfl
  · simp [lpOpNorm_one_clampedFreeMat_inv hn]
  · simp [lpOpNorm_top_clampedFreeMat_inv hn]

/-- Hölder/Schur spectral norm bound $\|A^{-1}\|_2 \le \sqrt{n^8 - n^4} / 8$ for $n \ge 5$. -/
theorem lpOpNorm_two_clampedFreeMat_inv_le_sqrt {n : ℕ} (hn : 5 ≤ n) :
    Matrix.lpOpNorm 2 (clampedFreeMat n)⁻¹ ≤ Real.sqrt ((n : ℝ) ^ 8 - (n : ℝ) ^ 4) / 8 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsub_nn : 0 ≤ (n : ℝ) ^ 8 - (n : ℝ) ^ 4 := sub_nonneg.mpr (pow_le_pow_right₀ hn1 (by omega))
  calc Matrix.lpOpNorm 2 (clampedFreeMat n)⁻¹
      ≤ Real.sqrt (Matrix.lpOpNorm 1 (clampedFreeMat n)⁻¹ *
          Matrix.lpOpNorm ⊤ (clampedFreeMat n)⁻¹) := lpOpNorm_two_le_sqrt_one_mul_top _
    _ = Real.sqrt ((((n : ℝ) ^ 4 - (n : ℝ) ^ 2) / 8) * (((n : ℝ) ^ 4 + (n : ℝ) ^ 2) / 8)) := by
        rw [lpOpNorm_one_clampedFreeMat_inv hn, lpOpNorm_top_clampedFreeMat_inv hn]
    _ = Real.sqrt (((n : ℝ) ^ 8 - (n : ℝ) ^ 4) / 8 ^ 2) := by ring_nf
    _ = Real.sqrt ((n : ℝ) ^ 8 - (n : ℝ) ^ 4) / 8 := by
        rw [Real.sqrt_div hsub_nn, Real.sqrt_sq (by norm_num)]

private lemma lpOpNorm_two_clampedFreeMat_inv_lt {n : ℕ} (hn : 5 ≤ n) :
    Matrix.lpOpNorm 2 (clampedFreeMat n)⁻¹ < (n : ℝ) ^ 4 / 8 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsub_nn : 0 ≤ (n : ℝ) ^ 8 - (n : ℝ) ^ 4 := sub_nonneg.mpr (pow_le_pow_right₀ hn1 (by omega))
  have hlt_sq : (n : ℝ) ^ 8 - (n : ℝ) ^ 4 < ((n : ℝ) ^ 4) ^ 2 := by
    have : 0 < (n : ℝ) ^ 4 := by positivity
    linarith [show ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ 8 by ring]
  have hsqrt_lt : Real.sqrt ((n : ℝ) ^ 8 - (n : ℝ) ^ 4) < (n : ℝ) ^ 4 :=
    (Real.sqrt_lt_sqrt hsub_nn hlt_sq).trans_eq (Real.sqrt_sq (by positivity))
  exact (lpOpNorm_two_clampedFreeMat_inv_le_sqrt hn).trans_lt (by linarith)

/-- Simplified spectral norm bound $\|A^{-1}\|_2 \le n^4 / 8$ for $n \ge 5$. -/
theorem lpOpNorm_two_clampedFreeMat_inv_le {n : ℕ} (hn : 5 ≤ n) :
    Matrix.lpOpNorm 2 (clampedFreeMat n)⁻¹ ≤ (n : ℝ) ^ 4 / 8 :=
  (lpOpNorm_two_clampedFreeMat_inv_lt hn).le

/-! ### Discrete convexity, strict monotonicity, and positivity of clamped-free solutions -/

/-- Last-row difference inequality for `clampedFreeMat n *ᵥ u > 0`:
$u_{n-2} - u_{n-3} < u_{n-1} - u_{n-2}$ (0-based). -/
theorem clampedFree_last_row_diff {n : ℕ} (hn : 5 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < (clampedFreeMat n *ᵥ u) i) :
    u ⟨n - 2, by omega⟩ - u ⟨n - 3, by omega⟩ < u ⟨n - 1, by omega⟩ - u ⟨n - 2, by omega⟩ := by
  have hlast := hu ⟨n - 1, by omega⟩; rw [clampedFreeMat_mulVec_last hn] at hlast; linarith

/-- Penultimate-row difference inequalities for `clampedFreeMat n *ᵥ u > 0`:
$u_{n-3} - u_{n-4} < u_{n-2} - u_{n-3}$ and $u_{n-1} - u_{n-4} < 3(u_{n-2} - u_{n-3})$. -/
theorem clampedFree_penult_row_diff {n : ℕ} (hn : 5 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < (clampedFreeMat n *ᵥ u) i) :
    u ⟨n - 3, by omega⟩ - u ⟨n - 4, by omega⟩ < u ⟨n - 2, by omega⟩ - u ⟨n - 3, by omega⟩ ∧
      u ⟨n - 1, by omega⟩ - u ⟨n - 4, by omega⟩ <
        3 * (u ⟨n - 2, by omega⟩ - u ⟨n - 3, by omega⟩) := by
  have hlast := hu ⟨n - 1, by omega⟩; have hpen := hu ⟨n - 2, by omega⟩
  rw [clampedFreeMat_mulVec_last hn] at hlast; rw [clampedFreeMat_mulVec_penult hn] at hpen
  exact ⟨by linarith, by linarith⟩

/-- Downward-induction difference bounds for `clampedFreeMat n *ᵥ u > 0`: for every $0 \le j$ with
$j + 3 < n$, $u_{j+1} - u_j < u_{j+2} - u_{j+1}$ and $u_{j+3} - u_j < 3(u_{j+2} - u_{j+1})$. -/
theorem clampedFree_diff_bounds_of_mulVec_pos {n : ℕ} (hn : 5 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < (clampedFreeMat n *ᵥ u) i) {j : ℕ} (hj : j + 3 < n) :
    u ⟨j + 1, by omega⟩ - u ⟨j, by omega⟩ < u ⟨j + 2, by omega⟩ - u ⟨j + 1, by omega⟩ ∧
      u ⟨j + 3, by omega⟩ - u ⟨j, by omega⟩ < 3 * (u ⟨j + 2, by omega⟩ - u ⟨j + 1, by omega⟩) := by
  suffices haux : ∀ d j : ℕ, (hjd : j + d = n - 4) →
      u ⟨j + 1, by omega⟩ - u ⟨j, by omega⟩ < u ⟨j + 2, by omega⟩ - u ⟨j + 1, by omega⟩ ∧
        u ⟨j + 3, by omega⟩ - u ⟨j, by omega⟩ <
          3 * (u ⟨j + 2, by omega⟩ - u ⟨j + 1, by omega⟩) from haux ((n - 4) - j) j (by omega)
  intro d; induction d with
  | zero =>
    intro j hjd; have hj_eq : j = n - 4 := by omega
    subst hj_eq
    simpa [show (n - 4) + 1 = n - 3 by omega, show (n - 4) + 2 = n - 2 by omega,
      show (n - 4) + 3 = n - 1 by omega] using clampedFree_penult_row_diff hn hu
  | succ d ih =>
    intro j hjd; obtain ⟨ih1, ih2⟩ := ih (j + 1) (by omega)
    have hrow := hu ⟨j + 2, by omega⟩
    rw [clampedFreeMat_mulVec_interior (by dsimp; omega) (by dsimp; omega)] at hrow
    dsimp only at hrow
    simp only [show (j + 2) - 2 = j by omega, show (j + 2) - 1 = j + 1 by omega,
      show (j + 2) + 1 = j + 3 by omega, show (j + 2) + 2 = j + 4 by omega] at hrow
    simp only [show (j + 1) + 1 = j + 2 by omega, show (j + 1) + 2 = j + 3 by omega,
      show (j + 1) + 3 = j + 4 by omega] at ih1 ih2
    exact ⟨by linarith, by linarith⟩

/-- Difference bounds indexed by 1-based row $i \in \{3, \dots, n - 1\}$ of `clampedFreeMat n`
(corresponding to 1-based $j = i - 2$): for `clampedFreeMat n *ᵥ u > 0`,
$u_{i-2} - u_{i-3} < u_{i-1} - u_{i-2}$ and $u_i - u_{i-3} < 3(u_{i-1} - u_{i-2})$ in 0-based
vector indices. -/
theorem clampedFree_row_diff_bounds {n : ℕ} (hn : 5 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ k, 0 < (clampedFreeMat n *ᵥ u) k) (i : ℕ) (hi_lo : 3 ≤ i) (hi_hi : i ≤ n - 1) :
    u ⟨i - 2, by omega⟩ - u ⟨i - 3, by omega⟩ < u ⟨i - 1, by omega⟩ - u ⟨i - 2, by omega⟩ ∧
      u ⟨i, by omega⟩ - u ⟨i - 3, by omega⟩ < 3 * (u ⟨i - 1, by omega⟩ - u ⟨i - 2, by omega⟩) := by
  simpa [show (i - 3) + 1 = i - 2 by omega, show (i - 3) + 2 = i - 1 by omega,
    show (i - 3) + 3 = i by omega] using
    clampedFree_diff_bounds_of_mulVec_pos hn hu (j := i - 3) (by omega)

/-- Discrete strict convexity of consecutive differences across the entire grid for
`clampedFreeMat n *ᵥ u > 0`: for every $k + 2 < n$,
$u_{k+1} - u_k < u_{k+2} - u_{k+1}$. -/
theorem clampedFree_strictConvex_of_mulVec_pos {n : ℕ} (hn : 5 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < (clampedFreeMat n *ᵥ u) i) {k : ℕ} (hk : k + 2 < n) :
    u ⟨k + 1, by omega⟩ - u ⟨k, by omega⟩ < u ⟨k + 2, hk⟩ - u ⟨k + 1, by omega⟩ := by
  by_cases hk3 : k + 3 < n
  · exact (clampedFree_diff_bounds_of_mulVec_pos hn hu hk3).1
  · have hlast := clampedFree_last_row_diff hn hu
    rwa [show (⟨k, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨k + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨k + 2, hk⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]

private lemma clampedFree_first_diff_pos {n : ℕ} (hn : 5 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < (clampedFreeMat n *ᵥ u) i) :
    0 < u ⟨0, by omega⟩ ∧ ∀ k : ℕ, (hk : k + 1 < n) → 0 < u ⟨k + 1, hk⟩ - u ⟨k, by omega⟩ := by
  obtain ⟨h0_1, h0_2⟩ := clampedFree_diff_bounds_of_mulVec_pos hn hu (j := 0) (by omega)
  simp only [zero_add] at h0_1 h0_2
  have hrow1 := hu ⟨1, by omega⟩; rw [clampedFreeMat_mulVec_one hn] at hrow1
  have hrow0 := hu ⟨0, by omega⟩; rw [clampedFreeMat_mulVec_zero hn] at hrow0
  refine ⟨by linarith, fun k ↦ ?_⟩
  induction k with
  | zero => intro _; linarith
  | succ k ih =>
    intro hk; have ihk := ih (by omega)
    by_cases hk3 : k + 3 < n
    · obtain ⟨hstep, _⟩ := clampedFree_diff_bounds_of_mulVec_pos hn hu hk3; linarith
    · rw [show (⟨k, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨k + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega)] at ihk
      rw [show (⟨k + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨k + 1 + 1, hk⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact ihk.trans (clampedFree_last_row_diff hn hu)

/-- Every vector $u \in \mathbb{R}^n$ ($n \ge 5$) satisfying `clampedFreeMat n *ᵥ u > 0` is
entrywise strictly positive and strictly increasing. -/
theorem clampedFree_pos_and_strictMono_of_mulVec_pos {n : ℕ} (hn : 5 ≤ n) {u : Fin n → ℝ}
    (hu : ∀ i, 0 < (clampedFreeMat n *ᵥ u) i) : (∀ i, 0 < u i) ∧ StrictMono u := by
  obtain ⟨hu0, hdiff⟩ := clampedFree_first_diff_pos hn hu
  have hlt_nat : ∀ d a : ℕ, (h : a + d + 1 < n) → u ⟨a, by omega⟩ < u ⟨a + d + 1, h⟩ := by
    intro d; induction d with
    | zero => intro a h; simpa using sub_pos.mp (hdiff a h)
    | succ d ih =>
      intro a h; have h2 := sub_pos.mp (hdiff (a + d + 1) (by omega))
      rw [show (⟨(a + d + 1) + 1, by omega⟩ : Fin n) = ⟨a + (d + 1) + 1, h⟩ from
        Fin.ext (by dsimp; omega)] at h2
      exact (ih a (by omega)).trans h2
  have hmono : StrictMono u := fun i j hij ↦ by
    have : i.1 < j.1 := hij
    rw [show j = ⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hlt_nat (j.1 - i.1 - 1) i.1 (by omega)
  refine ⟨fun i ↦ ?_, hmono⟩
  rcases eq_or_lt_of_le (Nat.zero_le i.1) with hi0 | hi_pos
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0.symm]; exact hu0
  · exact hu0.trans (hmono (Fin.mk_lt_mk.mpr hi_pos))

/-- Every discrete clamped-free beam solution $u \in \mathbb{R}^n$ ($n \ge 5$, $h > 0$, $K > 0$) of
`clampedFreeMat n *ᵥ u = (h ^ 4 * K) • vecExpNeg u` is nonnegative, strictly positive, and strictly
increasing across the grid. -/
theorem clampedFree_solution_nonneg_and_strictMono {n : ℕ} (hn : 5 ≤ n) {h K : ℝ} (hh : 0 < h)
    (hK : 0 < K) {u : Fin n → ℝ} (hu : IsDiscreteBeamSolution (clampedFreeMat n) h K u) :
    (∀ i, 0 ≤ u i) ∧ (∀ i, 0 < u i) ∧ StrictMono u := by
  rw [isDiscreteBeamSolution_iff] at hu
  obtain ⟨hpos, hmono⟩ := clampedFree_pos_and_strictMono_of_mulVec_pos hn (u := u) fun i ↦ by
    rw [hu, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (mul_pos (pow_pos hh 4) hK) (vecExpNeg_pos u i)
  exact ⟨fun i ↦ (hpos i).le, hpos, hmono⟩

/-! ### Clamped-free fixed-point convergence at grid spacing $h = 1 / n$ and $n = 5$ witness -/

/-- Exact $\ell^1$ contraction factor for `clampedFreeMat n` at $h = 1 / n$ ($n \ge 5$):
$L_1 = K (n^2 - 1) / (8 n^2)$. -/
theorem contractionFactor_one_clampedFreeMat {n : ℕ} (hn : 5 ≤ n) (K : ℝ) :
    contractionFactor 1 (clampedFreeMat n) (1 / (n : ℝ)) K =
      K * ((n : ℝ) ^ 2 - 1) / (8 * (n : ℝ) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [contractionFactor_def, lpOpNorm_one_clampedFreeMat_inv hn]; field_simp

/-- Exact $\ell^\infty$ contraction factor for `clampedFreeMat n` at $h = 1 / n$ ($n \ge 5$):
$L_\infty = K (n^2 + 1) / (8 n^2)$. -/
theorem contractionFactor_top_clampedFreeMat {n : ℕ} (hn : 5 ≤ n) (K : ℝ) :
    contractionFactor ⊤ (clampedFreeMat n) (1 / (n : ℝ)) K =
      K * ((n : ℝ) ^ 2 + 1) / (8 * (n : ℝ) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [contractionFactor_def, lpOpNorm_top_clampedFreeMat_inv hn]; field_simp

/-- Induced $\ell^2$ contraction-factor bound $L_2 \le K / 8$ for `clampedFreeMat n` at $h = 1 / n$
($n \ge 5$, $K \ge 0$). -/
theorem contractionFactor_two_clampedFreeMat_le {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    contractionFactor 2 (clampedFreeMat n) (1 / (n : ℝ)) K ≤ K / 8 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [contractionFactor_def]
  calc (1 / (n : ℝ)) ^ 4 * K * Matrix.lpOpNorm 2 (clampedFreeMat n)⁻¹
      ≤ (1 / (n : ℝ)) ^ 4 * K * ((n : ℝ) ^ 4 / 8) :=
        mul_le_mul_of_nonneg_left (lpOpNorm_two_clampedFreeMat_inv_le hn) (by positivity)
    _ = K / 8 := by field_simp

private lemma cf_L1_lt {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK : 0 < K) (hK_le : K ≤ 8) :
    contractionFactor 1 (clampedFreeMat n) (1 / (n : ℝ)) K < 1 := by
  rw [contractionFactor_one_clampedFreeMat hn, div_lt_one (by positivity)]; nlinarith

private lemma cf_L2_lt {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK : 0 < K) (hK_le : K ≤ 8) :
    contractionFactor 2 (clampedFreeMat n) (1 / (n : ℝ)) K < 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [contractionFactor_def]
  calc (1 / (n : ℝ)) ^ 4 * K * Matrix.lpOpNorm 2 (clampedFreeMat n)⁻¹
      < (1 / (n : ℝ)) ^ 4 * K * ((n : ℝ) ^ 4 / 8) :=
        mul_lt_mul_of_pos_left (lpOpNorm_two_clampedFreeMat_inv_lt hn) (by positivity)
    _ = K / 8 := by field_simp
    _ ≤ 1 := by linarith

private lemma cf_Ltop_lt {n : ℕ} (hn : 5 ≤ n) {K : ℝ}
    (hK_lt : K < 8 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) :
    contractionFactor ⊤ (clampedFreeMat n) (1 / (n : ℝ)) K < 1 := by
  rw [contractionFactor_top_clampedFreeMat hn, div_lt_one (by positivity)]
  exact (lt_div_iff₀ (by positivity)).mp hK_lt

/-- Unified contraction-factor bound $L_p < 1$ across $p \in \{1, 2, \infty\}$ for
`clampedFreeMat n` at $h = 1 / n$ ($n \ge 5$, $0 \le K < 8 n^2 / (n^2 + 1)$). -/
theorem contractionFactor_clampedFreeMat_lt_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK_lt : K < 8 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) :
    contractionFactor p (clampedFreeMat n) (1 / (n : ℝ)) K < 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hK_lt8 : K < 8 := by
    refine hK_lt.trans ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  rcases hp with rfl | rfl | rfl
  · rw [contractionFactor_one_clampedFreeMat hn, div_lt_one (by positivity)]
    calc K * ((n : ℝ) ^ 2 - 1)
        ≤ 8 * ((n : ℝ) ^ 2 - 1) := mul_le_mul_of_nonneg_right hK_lt8.le (sub_nonneg.mpr hn1)
      _ < 8 * (n : ℝ) ^ 2 := by linarith
  · exact (contractionFactor_two_clampedFreeMat_le hn hK_nn).trans_lt (by linarith)
  · exact cf_Ltop_lt hn hK_lt

private lemma clampedFree_fixedPoint_converges_of_lt_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (hn : 5 ≤ n) {K : ℝ} (hK_pos : 0 < K)
    (hL : contractionFactor p (clampedFreeMat n) (1 / (n : ℝ)) K < 1) :
    ∃ uStar : Fin n → ℝ, IsDiscreteBeamSolution (clampedFreeMat n) (1 / (n : ℝ)) K uStar ∧
      (∀ v, IsDiscreteBeamSolution (clampedFreeMat n) (1 / (n : ℝ)) K v → v = uStar) ∧
      (∀ i, 0 < uStar i) ∧ StrictMono uStar ∧ ∀ u₀, (∀ i, 0 ≤ u₀ i) →
        Filter.Tendsto (fixedPointIter (clampedFreeMat n) (1 / (n : ℝ)) K u₀)
          Filter.atTop (nhds uStar) ∧
        ∀ ℓ, ‖WithLp.toLp p (fixedPointIter (clampedFreeMat n) (1 / (n : ℝ)) K u₀ ℓ - uStar)‖ ≤
          (contractionFactor p (clampedFreeMat n) (1 / (n : ℝ)) K) ^ ℓ *
            ‖WithLp.toLp p (u₀ - uStar)‖ := by
  have hh : 0 < (1 / (n : ℝ)) := by positivity
  obtain ⟨uStar, hsol, hunique, hpos, hconv⟩ :=
    fixedPointIter_converges_of_contractionFactor_lt_one p (isUnit_clampedFreeMat hn)
      (clampedFreeMat_inv_pos hn) hh hK_pos hL
  exact ⟨uStar, hsol, hunique, hpos,
    (clampedFree_solution_nonneg_and_strictMono hn hh hK_pos hsol).2.2, hconv⟩

/-- $\ell^1$ fixed-point convergence for the discrete clamped-free beam equation ($n \ge 5$,
$h = 1 / n$, $0 < K \le 8$). -/
theorem clampedFree_fixedPoint_converges_l1 {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK_pos : 0 < K)
    (hK_le : K ≤ 8) :
    ∃ uStar : Fin n → ℝ, IsDiscreteBeamSolution (clampedFreeMat n) (1 / (n : ℝ)) K uStar ∧
      (∀ v, IsDiscreteBeamSolution (clampedFreeMat n) (1 / (n : ℝ)) K v → v = uStar) ∧
      (∀ i, 0 < uStar i) ∧ StrictMono uStar ∧ ∀ u₀, (∀ i, 0 ≤ u₀ i) →
        Filter.Tendsto (fixedPointIter (clampedFreeMat n) (1 / (n : ℝ)) K u₀)
          Filter.atTop (nhds uStar) ∧
        ∀ ℓ, ‖WithLp.toLp 1 (fixedPointIter (clampedFreeMat n) (1 / (n : ℝ)) K u₀ ℓ - uStar)‖ ≤
          (contractionFactor 1 (clampedFreeMat n) (1 / (n : ℝ)) K) ^ ℓ *
            ‖WithLp.toLp 1 (u₀ - uStar)‖ :=
  clampedFree_fixedPoint_converges_of_lt_one 1 hn hK_pos (cf_L1_lt hn hK_pos hK_le)

/-- $\ell^2$ fixed-point convergence for the discrete clamped-free beam equation ($n \ge 5$,
$h = 1 / n$, $0 < K \le 8$). -/
theorem clampedFree_fixedPoint_converges_l2 {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK_pos : 0 < K)
    (hK_le : K ≤ 8) :
    ∃ uStar : Fin n → ℝ, IsDiscreteBeamSolution (clampedFreeMat n) (1 / (n : ℝ)) K uStar ∧
      (∀ v, IsDiscreteBeamSolution (clampedFreeMat n) (1 / (n : ℝ)) K v → v = uStar) ∧
      (∀ i, 0 < uStar i) ∧ StrictMono uStar ∧ ∀ u₀, (∀ i, 0 ≤ u₀ i) →
        Filter.Tendsto (fixedPointIter (clampedFreeMat n) (1 / (n : ℝ)) K u₀)
          Filter.atTop (nhds uStar) ∧
        ∀ ℓ, ‖WithLp.toLp 2 (fixedPointIter (clampedFreeMat n) (1 / (n : ℝ)) K u₀ ℓ - uStar)‖ ≤
          (contractionFactor 2 (clampedFreeMat n) (1 / (n : ℝ)) K) ^ ℓ *
            ‖WithLp.toLp 2 (u₀ - uStar)‖ :=
  clampedFree_fixedPoint_converges_of_lt_one 2 hn hK_pos (cf_L2_lt hn hK_pos hK_le)

/-- $\ell^\infty$ fixed-point convergence for the discrete clamped-free beam equation ($n \ge 5$,
$h = 1 / n$, $0 < K < 8 n^2 / (n^2 + 1)$). -/
theorem clampedFree_fixedPoint_converges_linf {n : ℕ} (hn : 5 ≤ n) {K : ℝ} (hK_pos : 0 < K)
    (hK_lt : K < 8 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1)) :
    ∃ uStar : Fin n → ℝ, IsDiscreteBeamSolution (clampedFreeMat n) (1 / (n : ℝ)) K uStar ∧
      (∀ v, IsDiscreteBeamSolution (clampedFreeMat n) (1 / (n : ℝ)) K v → v = uStar) ∧
      (∀ i, 0 < uStar i) ∧ StrictMono uStar ∧ ∀ u₀, (∀ i, 0 ≤ u₀ i) →
        Filter.Tendsto (fixedPointIter (clampedFreeMat n) (1 / (n : ℝ)) K u₀)
          Filter.atTop (nhds uStar) ∧
        ∀ ℓ, ‖WithLp.toLp ⊤ (fixedPointIter (clampedFreeMat n) (1 / (n : ℝ)) K u₀ ℓ - uStar)‖ ≤
          (contractionFactor ⊤ (clampedFreeMat n) (1 / (n : ℝ)) K) ^ ℓ *
            ‖WithLp.toLp ⊤ (u₀ - uStar)‖ :=
  clampedFree_fixedPoint_converges_of_lt_one ⊤ hn hK_pos (cf_Ltop_lt hn hK_lt)

/-- Concrete non-degenerate intended-domain witness at $n = 5$, $h = 1 / 5$, $K = 1$, and constant
positive initial vector $u_0 = (1, 1, 1, 1, 1)^T$, exhibiting existence, uniqueness, strict
positivity, strict monotonicity, and geometric convergence for $p \in \{1, 2, \infty\}$. -/
theorem clampedFree_intended_domain_witness_n5 :
    let u₀ : Fin 5 → ℝ := fun _ ↦ 1
    ∃ uStar : Fin 5 → ℝ, IsDiscreteBeamSolution (clampedFreeMat 5) (1 / 5) 1 uStar ∧
      (∀ v, IsDiscreteBeamSolution (clampedFreeMat 5) (1 / 5) 1 v → v = uStar) ∧
      (∀ i, 0 < uStar i) ∧ StrictMono uStar ∧
      (∀ ℓ i, 0 < fixedPointIter (clampedFreeMat 5) (1 / 5) 1 u₀ ℓ i) ∧
      Filter.Tendsto (fixedPointIter (clampedFreeMat 5) (1 / 5) 1 u₀) Filter.atTop (nhds uStar) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ∈ ({1, 2, ⊤} : Set ℝ≥0∞) →
        contractionFactor p (clampedFreeMat 5) (1 / 5) 1 < 1 ∧
        ∀ ℓ, ‖WithLp.toLp p (fixedPointIter (clampedFreeMat 5) (1 / 5) 1 u₀ ℓ - uStar)‖ ≤
          (contractionFactor p (clampedFreeMat 5) (1 / 5) 1) ^ ℓ *
            ‖WithLp.toLp p (u₀ - uStar)‖ := by
  dsimp only; let u₀ : Fin 5 → ℝ := fun _ ↦ 1; have hn5 : 5 ≤ 5 := le_rfl
  have hu₀ : ∀ i, 0 ≤ u₀ i := fun _ ↦ by norm_num [u₀]
  have hcast5 : (1 / (5 : ℕ) : ℝ) = (1 / 5 : ℝ) := by norm_num
  obtain ⟨uStar, hsol, hunique, hpos, hmono, hconv1⟩ :=
    clampedFree_fixedPoint_converges_l1 hn5 (K := 1) (by norm_num) (by norm_num)
  rw [hcast5] at hsol hunique hconv1; obtain ⟨htendsto, hgeom1⟩ := hconv1 u₀ hu₀
  refine ⟨uStar, hsol, hunique, hpos, hmono, fixedPointIter_pos (clampedFreeMat_inv_pos hn5)
    (by norm_num) (by norm_num) (fun _ ↦ by norm_num [u₀]), htendsto, fun p _ hp ↦ ?_⟩
  rcases hp with rfl | rfl | rfl
  · exact ⟨by simpa [hcast5] using cf_L1_lt hn5 (K := 1) (by norm_num) (by norm_num), hgeom1⟩
  · obtain ⟨u₂, hsol₂, _, _, _, hconv₂⟩ :=
      clampedFree_fixedPoint_converges_l2 hn5 (K := 1) (by norm_num) (by norm_num)
    rw [hcast5] at hsol₂ hconv₂; cases hunique u₂ hsol₂
    exact ⟨by simpa [hcast5] using cf_L2_lt hn5 (K := 1) (by norm_num) (by norm_num),
      (hconv₂ u₀ hu₀).2⟩
  · obtain ⟨u₃, hsol₃, _, _, _, hconv₃⟩ :=
      clampedFree_fixedPoint_converges_linf hn5 (K := 1) (by norm_num) (by norm_num)
    rw [hcast5] at hsol₃ hconv₃; cases hunique u₃ hsol₃
    exact ⟨by simpa [hcast5] using cf_Ltop_lt hn5 (K := 1) (by norm_num), (hconv₃ u₀ hu₀).2⟩

end Papers.arxiv_2104_02280
