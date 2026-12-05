module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Witter, Conor Houghton, "A note on the
   unbiased estimation of mutual information", arXiv:2105.08682 (v1),
   https://arxiv.org/abs/2105.08682. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2105_08682.Defs

/-!
# Concrete Examples and Errata Counterexample

Concrete realizations illustrating the discrete-metric Kozachenko–Leonenko mutual information
estimator and verifying the counterexample to the literal printed Eq. (9) in Jake Witter and
Conor Houghton, *A note on the unbiased estimation of mutual information* (`arXiv:2105.08682v1`).

## Main declarations

- `Papers.arxiv_2105_08682.fig1Points` and `Papers.arxiv_2105_08682.fig1Labels`: 20-point
  planar realization of Figure 1 (`fig:dots`, `region.eps`) on `EuclideanSpace ℝ (Fin 2)` with
  $n = 20$, $n_x = 2$, $h = 7$, and $h_y(0) = 4$ (`fig1_sameLabelBallCount_zero`).
- `Papers.arxiv_2105_08682.tiePoints` and `Papers.arxiv_2105_08682.tieLabels`: 4-point
  boundary-tie example ($c = 2, b = 2, h = 3$) yielding boundary weight $1/2$ and
  $h_y(0) = 3/2$ (`tie_sameLabelBallCount_zero`).
- `Papers.arxiv_2105_08682.errataLabels` and `Papers.arxiv_2105_08682.errataPoints`: 6-point
  tie-free counterexample (`errata_printedEq9BiasEstimate_ne`) showing that literal Eq. (9)
  (`printedEq9BiasEstimate`) yields $2/5 + \log_2(3/2) \ne 2/5 = I_b$.

## Source correspondence

- Figure 1 (`WitterHoughtonNote2021.tex`, `fig:dots`, lines 92–103): `fig1Points`, `fig1Labels`,
  `fig1_kthRadius_zero`, `fig1_boundaryCount_zero`, `fig1_sameLabelBallCount_zero`, and
  `fig1_isTieFreeAt`.
- Fractional boundary-tie weight (`WitterHoughtonNote2021.tex`, lines 161–174): `tiePoints`,
  `tieLabels`, `tie_strictInnerCount_zero`, `tie_boundaryCount_zero`, `tie_ballWeight_two`,
  `tie_ballWeight_three`, and `tie_sameLabelBallCount_zero`.
- Literal Eq. (9) discrepancy (`WitterHoughtonNote2021.tex`, Eq. (9), line 154): `errataLabels`,
  `errataPoints`, `errata_isTieFreeAt`, `errata_biasEstimate`, `errata_printedEq9BiasEstimate`,
  and `errata_printedEq9BiasEstimate_ne`.
-/

public section

namespace Papers.arxiv_2105_08682

section RadiusCharacterization

variable {n : ℕ} {𝒴 : Type*} [PseudoMetricSpace 𝒴]

private lemma card_lt_add_card_eq_card_le (y : Fin n → 𝒴) (i : Fin n) (r : ℝ) :
    (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < r).card +
      (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) = r).card =
    (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ r).card := by
  classical
  have h1 :
      (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < r) =
        (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ r).filter
          (fun j : Fin n ↦ dist (y i) (y j) < r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 ↦ ⟨le_of_lt h1, h1⟩, fun h2 ↦ h2.2⟩
  have h2 :
      (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) = r) =
        (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ r).filter
          (fun j : Fin n ↦ ¬ dist (y i) (y j) < r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 ↦ ⟨le_of_eq h1, not_lt_of_ge (le_of_eq h1.symm)⟩,
      fun h2 ↦ le_antisymm h2.1 (not_lt.mp h2.2)⟩
  rw [h1, h2]
  exact Finset.card_filter_add_card_filter_not _

private lemma kthRadius_eq_of_counts
    (y : Fin n → 𝒴) (h : ℕ) (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) {r : ℝ}
    (hlt : (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < r).card < h)
    (hle : h ≤ (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ r).card) :
    kthRadius y h i = r := by
  have hR := strictInnerCount_lt_and_le_add_boundaryCount y hh1 hhn i
  have hR_lt : (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i).card < h :=
    hR.1
  have hR_le :
      h ≤ (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ kthRadius y h i).card := by
    have hsum := card_lt_add_card_eq_card_le y i (kthRadius y h i)
    have hR2 :
        (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i).card +
          (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) = kthRadius y h i).card =
        strictInnerCount y h i + boundaryCount y h i := rfl
    omega
  rcases lt_trichotomy (kthRadius y h i) r with hltR | rfl | hgtR
  · have hsub :
        (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ kthRadius y h i) ⊆
          (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < r) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt hj hltR
    have hcard := Finset.card_le_card hsub
    omega
  · rfl
  · have hsub :
        (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) ≤ r) ⊆
          (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < kthRadius y h i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt hj hgtR
    have hcard := Finset.card_le_card hsub
    omega

private lemma kthRadius_and_boundaryCount_one_of_counts
    (y : Fin n → 𝒴) (h : ℕ) (hh1 : 1 ≤ h) (hhn : h ≤ n) (i : Fin n) {r : ℝ}
    (hlt : (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) < r).card = h - 1)
    (heq : (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) = r).card = 1) :
    kthRadius y h i = r ∧ boundaryCount y h i = 1 := by
  have hle_eq := card_lt_add_card_eq_card_le y i r
  have hrad : kthRadius y h i = r :=
    kthRadius_eq_of_counts y h hh1 hhn i (by omega) (by omega)
  refine ⟨hrad, ?_⟩
  change (Finset.univ.filter fun j : Fin n ↦ dist (y i) (y j) = kthRadius y h i).card = 1
  simp only [hrad, heq]

end RadiusCharacterization

section Figure1Example

private def fig1Coords : Fin 20 → ℤ × ℤ :=
  ![(0, 0), (-1, -1), (0, 1), (2, -2), (-2, -3), (-1, 3), (0, 4), (-3, -6), (6, 1), (7, 0),
    (3, -5), (5, -4), (-4, -2), (7, -1), (4, 5), (1, 6), (-7, -7), (-3, 5), (-9, -4), (9, -8)]

private def fig1BoundaryIdx : Fin 20 → Fin 20 :=
  ![6, 5, 4, 4, 2, 1, 14, 18, 2, 10, 0, 19, 18, 14, 9, 0, 0, 1, 0, 8]

private def sqDist2D (p q : ℤ × ℤ) : ℕ :=
  (p.1 - q.1).natAbs ^ 2 + (p.2 - q.2).natAbs ^ 2

private noncomputable def toEucl2 (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℝ), (p.2 : ℝ)]

private lemma dist_toEucl2 (p q : ℤ × ℤ) :
    dist (toEucl2 p) (toEucl2 q) = Real.sqrt (sqDist2D p q : ℝ) := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  congr 1
  simp only [Fin.sum_univ_two, toEucl2, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sqDist2D, Nat.cast_add, Nat.cast_pow,
    Nat.cast_natAbs, Int.cast_abs, sq_abs]
  push_cast
  ring

private lemma dist_toEucl2_lt_iff (p q₁ q₂ : ℤ × ℤ) :
    dist (toEucl2 p) (toEucl2 q₁) < dist (toEucl2 p) (toEucl2 q₂) ↔
      sqDist2D p q₁ < sqDist2D p q₂ := by
  rw [dist_toEucl2, dist_toEucl2, Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg _)]
  exact Nat.cast_lt

private lemma dist_toEucl2_eq_iff (p q₁ q₂ : ℤ × ℤ) :
    dist (toEucl2 p) (toEucl2 q₁) = dist (toEucl2 p) (toEucl2 q₂) ↔
      sqDist2D p q₁ = sqDist2D p q₂ := by
  rw [dist_toEucl2, dist_toEucl2, Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact Nat.cast_inj

/-- Planar 20-point dataset modeling Figure 1 (`WitterHoughtonNote2021.tex`, `fig:dots`,
`region.eps`) on `EuclideanSpace ℝ (Fin 2)` around seed `0` at `(0, 0)`. -/
noncomputable def fig1Points (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  toEucl2 (fig1Coords i)

/-- Binary labels (`true` for red, `false` for blue) for `fig1Points`, with seed `0` labeled
`true`, three closer `true` points, three closer `false` points, and thirteen outer points. -/
def fig1Labels : Fin 20 → Bool :=
  ![true, true, true, false, false, false, true, true, true, false,
    false, false, true, false, false, true, true, true, false, true]

private lemma fig1_counts_at (i : Fin 20) :
    (Finset.univ.filter fun j : Fin 20 ↦
        dist (fig1Points i) (fig1Points j) <
          dist (fig1Points i) (fig1Points (fig1BoundaryIdx i))).card = 6 ∧
      (Finset.univ.filter fun j : Fin 20 ↦
        dist (fig1Points i) (fig1Points j) =
          dist (fig1Points i) (fig1Points (fig1BoundaryIdx i))).card = 1 := by
  simp only [fig1Points, dist_toEucl2_lt_iff, dist_toEucl2_eq_iff]
  revert i
  decide

/-- The 7-nearest-neighbor radius around seed `0` in `fig1Points` is `4`. -/
theorem fig1_kthRadius_zero : kthRadius fig1Points 7 0 = 4 := by
  have h0 := fig1_counts_at 0
  have hrad :=
    (kthRadius_and_boundaryCount_one_of_counts fig1Points 7 (by decide) (by decide) 0 h0.1 h0.2).1
  have hb0 : fig1BoundaryIdx 0 = 6 := rfl
  rw [hb0] at hrad
  have hdist : dist (fig1Points 0) (fig1Points 6) = 4 := by
    rw [fig1Points, fig1Points, dist_toEucl2]
    have hsq : sqDist2D (fig1Coords 0) (fig1Coords 6) = 16 := by decide
    have hcast : ((16 : ℕ) : ℝ) = 4 ^ 2 := by norm_num
    rw [hsq, hcast]
    exact Real.sqrt_sq (by norm_num)
  exact hrad.trans hdist

/-- Seed `0` in `fig1Points` has a unique boundary neighbor at $h = 7$. -/
theorem fig1_boundaryCount_zero : boundaryCount fig1Points 7 0 = 1 :=
  (kthRadius_and_boundaryCount_one_of_counts fig1Points 7 (by decide) (by decide) 0
    (fig1_counts_at 0).1 (fig1_counts_at 0).2).2

/-- The 20-point Figure 1 configuration is tie-free at $h = 7$ (`IsTieFreeAt fig1Points 7`). -/
theorem fig1_isTieFreeAt : IsTieFreeAt fig1Points 7 := by
  intro i
  exact (kthRadius_and_boundaryCount_one_of_counts fig1Points 7 (by decide) (by decide) i
    (fig1_counts_at i).1 (fig1_counts_at i).2).2

/-- In the Figure 1 realization (`n = 20`, `n_x = 2`, `h = 7`), seed `0` has `h_y(0) = 4`
same-label points inside its 7-nearest-neighbor ball. -/
theorem fig1_sameLabelBallCount_zero : sameLabelBallCount fig1Labels fig1Points 7 0 = 4 := by
  rw [sameLabelBallCount_eq_card_of_isTieFreeAt fig1Labels fig1Points (by decide) (by decide)
    fig1_isTieFreeAt 0]
  have hfilt :
      ((nnBall fig1Points 7 0).filter fun j : Fin 20 ↦ fig1Labels j = fig1Labels 0) =
        Finset.univ.filter fun j : Fin 20 ↦
          sqDist2D (fig1Coords 0) (fig1Coords j) ≤ 16 ∧ fig1Labels j = fig1Labels 0 := by
    ext j
    simp only [Finset.mem_filter, mem_nnBall, Finset.mem_univ, true_and, fig1_kthRadius_zero,
      fig1Points, dist_toEucl2]
    have h16 : (4 : ℝ) = Real.sqrt ((16 : ℕ) : ℝ) := by
      have hcast : ((16 : ℕ) : ℝ) = 4 ^ 2 := by norm_num
      rw [hcast]
      exact (Real.sqrt_sq (by norm_num)).symm
    constructor
    · rintro ⟨hle, hlab⟩
      rw [h16, Real.sqrt_le_sqrt_iff (by norm_num)] at hle
      exact ⟨Nat.cast_le.mp hle, hlab⟩
    · rintro ⟨hle, hlab⟩
      refine ⟨?_, hlab⟩
      rw [h16, Real.sqrt_le_sqrt_iff (by norm_num)]
      exact Nat.cast_le.mpr hle
  rw [hfilt]
  norm_cast

end Figure1Example

section BoundaryTieExample

/-- Four-point 1D configuration `![0, 1, 2, 2]` with a two-way boundary tie at $h = 3$
(`WitterHoughtonNote2021.tex`, lines 161–174). -/
def tiePoints : Fin 4 → ℝ := ![0, 1, 2, 2]

/-- Binary labels `![true, false, true, false]` paired with `tiePoints`. -/
def tieLabels : Fin 4 → Bool := ![true, false, true, false]

private lemma tie_kthRadius_zero : kthRadius tiePoints 3 0 = 2 := by
  refine kthRadius_eq_of_counts tiePoints 3 (by decide) (by decide) 0 ?_ ?_
  · have hfilt :
        (Finset.univ.filter fun j : Fin 4 ↦ dist (tiePoints 0) (tiePoints j) < 2) = {0, 1} := by
      ext j
      fin_cases j <;> simp [tiePoints, Real.dist_eq]
    rw [hfilt]
    decide
  · have hfilt :
        (Finset.univ.filter fun j : Fin 4 ↦ dist (tiePoints 0) (tiePoints j) ≤ 2) =
          Finset.univ := by
      ext j
      fin_cases j <;> simp [tiePoints, Real.dist_eq]
    rw [hfilt]
    decide

/-- Around seed `0` in `tiePoints` at $h = 3$, there are $c = 2$ strictly closer points. -/
theorem tie_strictInnerCount_zero : strictInnerCount tiePoints 3 0 = 2 := by
  change (Finset.univ.filter fun j : Fin 4 ↦
    dist (tiePoints 0) (tiePoints j) < kthRadius tiePoints 3 0).card = 2
  rw [tie_kthRadius_zero]
  have hfilt :
      (Finset.univ.filter fun j : Fin 4 ↦ dist (tiePoints 0) (tiePoints j) < 2) = {0, 1} := by
    ext j
    fin_cases j <;> simp [tiePoints, Real.dist_eq]
  rw [hfilt]
  decide

/-- Around seed `0` in `tiePoints` at $h = 3$, there are $b = 2$ equidistant boundary points. -/
theorem tie_boundaryCount_zero : boundaryCount tiePoints 3 0 = 2 := by
  change (Finset.univ.filter fun j : Fin 4 ↦
    dist (tiePoints 0) (tiePoints j) = kthRadius tiePoints 3 0).card = 2
  rw [tie_kthRadius_zero]
  have hfilt :
      (Finset.univ.filter fun j : Fin 4 ↦ dist (tiePoints 0) (tiePoints j) = 2) = {2, 3} := by
    ext j
    fin_cases j <;> simp [tiePoints, Real.dist_eq]
  rw [hfilt]
  decide

/-- The first tied boundary point `j = 2` receives fractional weight `(3 - 2) / 2 = 1 / 2`. -/
theorem tie_ballWeight_two : ballWeight tiePoints 3 0 2 = 1 / 2 := by
  rw [ballWeight_def, tie_kthRadius_zero, tie_strictInnerCount_zero, tie_boundaryCount_zero]
  have hd : dist (tiePoints 0) (tiePoints 2) = 2 := by
    simp [tiePoints, Real.dist_eq]
  rw [hd]
  norm_num

/-- The second tied boundary point `j = 3` receives fractional weight `(3 - 2) / 2 = 1 / 2`. -/
theorem tie_ballWeight_three : ballWeight tiePoints 3 0 3 = 1 / 2 := by
  rw [ballWeight_def, tie_kthRadius_zero, tie_strictInnerCount_zero, tie_boundaryCount_zero]
  have hd : dist (tiePoints 0) (tiePoints 3) = 2 := by
    simp [tiePoints, Real.dist_eq]
  rw [hd]
  norm_num

/-- Seed `0` in `(tieLabels, tiePoints)` at $h = 3$ has fractional same-label count
$h_y(0) = 1 + 1/2 = 3/2$. -/
theorem tie_sameLabelBallCount_zero : sameLabelBallCount tieLabels tiePoints 3 0 = 3 / 2 := by
  rw [sameLabelBallCount_def]
  have hfilt :
      (Finset.univ.filter fun j : Fin 4 ↦ tieLabels j = tieLabels 0) = {0, 2} := by
    decide
  rw [hfilt, Finset.sum_pair (by decide), tie_ballWeight_two]
  have hw0 : ballWeight tiePoints 3 0 0 = 1 := by
    rw [ballWeight_def, tie_kthRadius_zero, dist_self]
    norm_num
  rw [hw0]
  norm_num

end BoundaryTieExample

section ErrataCounterexample

/-- Balanced binary labels `![true, true, true, false, false, false]` (`n = 6`, `n_x = 2`)
exhibiting the discrepancy in literal Eq. (9) (`WitterHoughtonNote2021.tex`, line 154). -/
def errataLabels : Fin 6 → Bool := ![true, true, true, false, false, false]

private def errataCoords : Fin 6 → ℤ := ![0, 1, 3, 7, 15, 31]

/-- Six tie-free sample locations `![0, 1, 3, 7, 15, 31]` in `ℝ` for the Eq. (9)
counterexample. -/
def errataPoints (i : Fin 6) : ℝ := (errataCoords i : ℝ)

private def errataBoundaryIdx : Fin 6 → Fin 6 := ![1, 0, 1, 2, 3, 4]

private lemma dist_errataPoints (i j : Fin 6) :
    dist (errataPoints i) (errataPoints j) =
      ((errataCoords i - errataCoords j).natAbs : ℝ) := by
  rw [Real.dist_eq, errataPoints, errataPoints, ← Int.cast_sub, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast]

private lemma dist_errataPoints_lt_iff (i j k : Fin 6) :
    dist (errataPoints i) (errataPoints j) < dist (errataPoints i) (errataPoints k) ↔
      (errataCoords i - errataCoords j).natAbs < (errataCoords i - errataCoords k).natAbs := by
  rw [dist_errataPoints, dist_errataPoints]
  exact Nat.cast_lt

private lemma dist_errataPoints_eq_iff (i j k : Fin 6) :
    dist (errataPoints i) (errataPoints j) = dist (errataPoints i) (errataPoints k) ↔
      (errataCoords i - errataCoords j).natAbs = (errataCoords i - errataCoords k).natAbs := by
  rw [dist_errataPoints, dist_errataPoints]
  exact Nat.cast_inj

private lemma errata_counts_at (i : Fin 6) :
    (Finset.univ.filter fun j : Fin 6 ↦
        dist (errataPoints i) (errataPoints j) <
          dist (errataPoints i) (errataPoints (errataBoundaryIdx i))).card = 1 ∧
      (Finset.univ.filter fun j : Fin 6 ↦
        dist (errataPoints i) (errataPoints j) =
          dist (errataPoints i) (errataPoints (errataBoundaryIdx i))).card = 1 := by
  simp only [dist_errataPoints_lt_iff, dist_errataPoints_eq_iff]
  revert i
  decide

/-- The 6-point dataset `errataPoints` is tie-free at $h = 2$ (`IsTieFreeAt errataPoints 2`). -/
theorem errata_isTieFreeAt : IsTieFreeAt errataPoints 2 := by
  intro i
  exact (kthRadius_and_boundaryCount_one_of_counts errataPoints 2 (by decide) (by decide) i
    (errata_counts_at i).1 (errata_counts_at i).2).2

private lemma errata_labelCount_true : labelCount errataLabels true = 3 := by
  decide

private lemma errata_labelCount_false : labelCount errataLabels false = 3 := by
  decide

private lemma errata_condNullProb_one (b : Bool) :
    condNullProb 6 (labelCount errataLabels b) 2 1 = 3 / 5 := by
  cases b
  · rw [errata_labelCount_false, condNullProb_def (by decide) (by decide)]
    norm_num
  · rw [errata_labelCount_true, condNullProb_def (by decide) (by decide)]
    norm_num

private lemma errata_condNullProb_two (b : Bool) :
    condNullProb 6 (labelCount errataLabels b) 2 2 = 2 / 5 := by
  cases b
  · rw [errata_labelCount_false, condNullProb_def (by decide) (by decide)]
    norm_num
  · rw [errata_labelCount_true, condNullProb_def (by decide) (by decide)]
    norm_num

/-- For `errataLabels` ($n = 6$, $n_x = 2$, $n_{\mathrm{true}} = n_{\mathrm{false}} = 3$) and
$h = 2$, the exact independence bias `biasEstimate` equals $2/5$. -/
theorem errata_biasEstimate : biasEstimate errataLabels 2 = 2 / 5 := by
  rw [biasEstimate_def]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp only [marginalNullProb_def, Fintype.sum_bool, Fintype.card_bool, errata_labelCount_true,
    errata_labelCount_false, errata_condNullProb_one, errata_condNullProb_two]
  norm_num [Real.logb_one, Real.logb_self_eq_one]

/-- On the same dataset, the literal printed Eq. (9) expression `printedEq9BiasEstimate`
evaluates to $2/5 + \log_2(3/2)$. -/
theorem errata_printedEq9BiasEstimate :
    printedEq9BiasEstimate errataLabels 2 = 2 / 5 + Real.logb 2 (3 / 2) := by
  change
    (∑ r ∈ Finset.Icc 1 2, ∑ c : Bool,
      ((labelCount errataLabels c : ℝ) / (6 : ℕ)) *
        condNullProb 6 (labelCount errataLabels c) 2 r *
        Real.logb 2 ((labelCount errataLabels c : ℝ) * (r : ℝ) / (2 : ℕ))) =
    2 / 5 + Real.logb 2 (3 / 2)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp only [Fintype.sum_bool, errata_labelCount_true, errata_labelCount_false,
    errata_condNullProb_one, errata_condNullProb_two]
  push_cast
  have h3 : Real.logb 2 (3 * 2 / 2) = 1 + Real.logb 2 (3 / 2) := by
    have hmul : (3 * 2 / 2 : ℝ) = 2 * (3 / 2 : ℝ) := by norm_num
    rw [hmul, Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have h32 : (3 * 1 / 2 : ℝ) = 3 / 2 := by norm_num
  rw [h3, h32]
  ring

/-- Counterexample showing that literal Eq. (9) (`printedEq9BiasEstimate`) differs from the true
independence bias `biasEstimate`. -/
theorem errata_printedEq9BiasEstimate_ne :
    printedEq9BiasEstimate errataLabels 2 ≠ biasEstimate errataLabels 2 := by
  rw [errata_printedEq9BiasEstimate, errata_biasEstimate]
  have hpos : 0 < Real.logb 2 (3 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  linarith

end ErrataCounterexample

end Papers.arxiv_2105_08682
