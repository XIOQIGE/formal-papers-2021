module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Ovenhouse, "$q$-Rationals and
   Finite Schubert Varieties", arXiv:2111.07912, https://arxiv.org/abs/2111.07912, DOI:
   https://doi.org/10.5802/crmath.446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2111_07912.GaussianGenerating
public import Papers.arxiv_2111_07912.QRational
public import Papers.arxiv_2111_07912.SchubertCells
public import Papers.arxiv_2111_07912.SnakeGraph
public import Papers.arxiv_2111_07912.SnakeSkewShape
public import Papers.arxiv_2111_07912.SnakeYoungInterval

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerators of $q$-Rationals and Finite Schubert Varieties

This module formalizes the Introduction main theorem (`thm*`, `qrats.tex` lines 122–127) and
Subsection 3.2 (`qrats.tex` lines 974–1070) of Nicholas Ovenhouse, *"$q$-Rationals and Finite
Schubert Varieties"* (`arXiv:2111.07912`, `qrats.tex`), proving under
standard Lean axioms that for every rational $r/s = [a_1, \dots, a_{2m}] > 1$, with $n = \sum a_i$
and $k = \sum a_{2i}$, the numerator $\mathcal{R}(q)$ of $[r/s]_q$ satisfies
$$q^{|\mu|} \cdot \mathcal{R}(q) = \left| \bigcup_{\mu \le \nu \le \lambda} \Omega^\circ_\nu
\right|$$
in $\mathrm{Gr}_k(\mathbb{F}_q^n)$, together with the projective-space specialization (Example
3.2.1) and the explicit $\mathrm{Gr}_3(5)$ verification for $7/3 = [2, 3]$ (Example 3.2.2).

## Main declarations

- `Papers.arxiv_2111_07912.EvenCF.boxIntervalFinset`,
  `Papers.arxiv_2111_07912.ratBoxIntervalFinset`: intervals $[\mu, \lambda]$ viewed inside
  `YoungDiagram.BoxDiagram k (n - k)`.
- `Papers.arxiv_2111_07912.EvenCF.pow_card_mu_mul_eval_numPoly_eq_ncard_schubertUnion`,
  `Papers.arxiv_2111_07912.pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_schubertUnion`,
  `Papers.arxiv_2111_07912.pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_biUnion`,
  `Papers.arxiv_2111_07912.eval_qRationalNum_eq_div_sum_ncard_openSchubertCell`: main theorem
  (Theorem 3.2.1 / Intro `thm*`).
- `Papers.arxiv_2111_07912.projCell`, `Papers.arxiv_2111_07912.iUnion_projCell_eq_univ`,
  `Papers.arxiv_2111_07912.ncard_schubertUnion_nat_div_one`,
  `Papers.arxiv_2111_07912.ncard_schubertUnion_succ_div_self`: projective-space specialization
  and cell decomposition (Example 3.2.1), plus counterexamples to the off-by-one boundary indices
  in `qrats.tex` lines 1008–1012.
- `Papers.arxiv_2111_07912.ratYoungIntervalFinset_seven_thirds`,
  `Papers.arxiv_2111_07912.ncard_schubertUnion_seven_thirds`,
  `Papers.arxiv_2111_07912.ncard_schubertUnion_seven_thirds_zmod2`,
  `Papers.arxiv_2111_07912.ncard_schubertUnion_seven_thirds_zmod3`: Example 3.2.2 ($7/3 = [2, 3]$
  in $\mathrm{Gr}_3(5)$) and concrete non-vacuity checks over $\mathbb{F}_2$ and $\mathbb{F}_3$.

## Source correspondence

- `qrats.tex`, Introduction (`thm*`, lines 122–127) and
  Subsection 3.2 (lines 974–1070):
  - `\label{thm:main}` (Theorem 3.2.1, lines 985–1003):
    `EvenCF.pow_card_mu_mul_eval_numPoly_eq_ncard_schubertUnion`,
    `pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_schubertUnion`,
    `pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_biUnion`,
    `eval_qRationalNum_eq_div_sum_ncard_openSchubertCell`.
  - Example 3.2.1 (lines 1007–1015): `evenCF_nat_div_one`, `ratMu_nat_div_one`,
    `ratLambda_nat_div_one`, `qRationalNum_nat_div_one`, `ncard_schubertUnion_nat_div_one`,
    `evenCF_succ_div_self`, `ratMu_succ_div_self`, `ratLambda_succ_div_self`,
    `qRationalNum_succ_div_self`, `ncard_schubertUnion_succ_div_self`, `projCell`,
    `mem_projCell_iff_mem_openSchubertCell`, `projCell_pairwiseDisjoint`, `iUnion_projCell_eq_univ`,
    `ncard_projCell`.
  - Example 3.2.2 (lines 1019–1070): `ratLambda_seven_thirds`, `ratMu_seven_thirds`,
    `ratYoungIntervalFinset_seven_thirds`, `card_ratYoungIntervalFinset_seven_thirds`,
    `isRrefOfShape_seven_thirds_cells`, `ncard_schubertUnion_seven_thirds`,
    `ncard_schubertUnion_seven_thirds_zmod2`, `ncard_schubertUnion_seven_thirds_zmod3`.

## Formalization notes

- Formalization notes on Example 3.2.1 (`qrats.tex` lines 1008–1012):
  1. Line 1012 indexes the projective-space Schubert union from $k = 1$ to $n - 1$, omitting the
     open dense cell $X_0 = \{[1 : \ast : \cdots : \ast]\}$. Counterexamples:
     `notMem_iUnion_pos_projCell_finTwo` and `ncard_iUnion_pos_projCell_lt_projectivization`.
  2. Lines 1008–1011 state that $\lambda$ for $n/1$ or $(n+1)/n$ is a $n \times 1$ or $1 \times n$
     rectangle and reduces to $|\mathbb{P}^{n - 1}| = [n]_q$. For $n \ge 2$,
     $\lambda(n/1) = (n - 1)$ is $1 \times (n - 1)$ (`ratLambda_four_ones_rowLen_ne_four`),
     while for $(n + 1)/n = [1, n]$ the partition $\lambda((n+1)/n) = (1^n)$ lies in
     $\mathrm{Gr}_n(n + 1) \simeq \mathbb{P}^n$ with numerator $[n + 1]_q$
     (`eval_qRationalNum_three_halves_ne_natCard_proj_one`).
-/

public section

namespace Papers.arxiv_2111_07912

open scoped Polynomial

/-! ### Part 1: Main theorem (`thm:main` and Intro `thm*`) -/

/-- For any `cf : EvenCF`, $\lambda(G(\mathrm{cf}))$ fits inside the rectangle
$\mathrm{evenSum} \times (\mathrm{totalSum} - \mathrm{evenSum})$. -/
theorem EvenCF.lambda_fitsInBox (cf : EvenCF) :
    cf.snakeGraph.lambda.FitsInBox cf.evenSum (cf.totalSum - cf.evenSum) := by
  have h := cf.snakeGraph.lambda_fitsInBox
  rwa [height_snakeGraph, width_snakeGraph, ← cf.totalSum_sub_evenSum] at h

/-- For any `cf : EvenCF`, $\mu(G(\mathrm{cf}))$ fits inside the rectangle
$\mathrm{evenSum} \times (\mathrm{totalSum} - \mathrm{evenSum})$. -/
theorem EvenCF.mu_fitsInBox (cf : EvenCF) :
    cf.snakeGraph.mu.FitsInBox cf.evenSum (cf.totalSum - cf.evenSum) :=
  fitsInBox_of_le cf.snakeGraph.mu_le_lambda cf.lambda_fitsInBox

/-- For any $x > 1$, $\lambda(x)$ fits inside the Grassmannian rectangle $k \times (n - k)$ with
$k = \mathrm{evenSum}$ and $n = \mathrm{totalSum}$. -/
theorem ratLambda_fitsInBox_totalSum {x : ℚ} (hx : 1 < x) :
    (ratLambda x hx).FitsInBox (EvenCF.ofRat x hx).evenSum
      ((EvenCF.ofRat x hx).totalSum - (EvenCF.ofRat x hx).evenSum) := by
  rw [ratLambda_def, ratSnakeGraph_def]
  exact (EvenCF.ofRat x hx).lambda_fitsInBox

/-- For any $x > 1$, $\mu(x)$ fits inside the Grassmannian rectangle $k \times (n - k)$ with
$k = \mathrm{evenSum}$ and $n = \mathrm{totalSum}$. -/
theorem ratMu_fitsInBox_totalSum {x : ℚ} (hx : 1 < x) :
    (ratMu x hx).FitsInBox (EvenCF.ofRat x hx).evenSum
      ((EvenCF.ofRat x hx).totalSum - (EvenCF.ofRat x hx).evenSum) :=
  fitsInBox_of_le (ratMu_le_ratLambda hx) (ratLambda_fitsInBox_totalSum hx)

/-- Finite interval $[\mu, \lambda]$ as a `Finset (YoungDiagram.BoxDiagram k (n - k))`. -/
noncomputable def EvenCF.boxIntervalFinset (cf : EvenCF) :
    Finset (YoungDiagram.BoxDiagram cf.evenSum (cf.totalSum - cf.evenSum)) :=
  by classical exact Finset.univ.filter fun ν ↦ cf.snakeGraph.mu ≤ ν.1 ∧ ν.1 ≤ cf.snakeGraph.lambda

@[simp] theorem EvenCF.mem_boxIntervalFinset_iff (cf : EvenCF)
    {ν : YoungDiagram.BoxDiagram cf.evenSum (cf.totalSum - cf.evenSum)} :
    ν ∈ cf.boxIntervalFinset ↔ cf.snakeGraph.mu ≤ ν.1 ∧ ν.1 ≤ cf.snakeGraph.lambda := by
  classical
  change ν ∈ Finset.univ.filter (fun ν ↦ cf.snakeGraph.mu ≤ ν.1 ∧ ν.1 ≤ cf.snakeGraph.lambda) ↔ _
  simp

/-- Coercing `cf.boxIntervalFinset` to `YoungDiagram` gives `cf.snakeGraph.youngIntervalFinset`.
-/
theorem EvenCF.image_val_boxIntervalFinset (cf : EvenCF) :
    cf.boxIntervalFinset.image Subtype.val = cf.snakeGraph.youngIntervalFinset := by
  ext ν
  simp only [Finset.mem_image, EvenCF.mem_boxIntervalFinset_iff,
    SnakeGraph.mem_youngIntervalFinset_iff]
  refine ⟨?_, fun hν ↦ ?_⟩
  · rintro ⟨⟨ν, _⟩, hmem, rfl⟩; exact hmem
  · exact ⟨⟨ν, fitsInBox_of_le hν.2 cf.lambda_fitsInBox⟩, hν, rfl⟩

/-- Finite interval $[\mu(x), \lambda(x)]$ inside `YoungDiagram.BoxDiagram k (n - k)` for
$x > 1$. -/
noncomputable def ratBoxIntervalFinset (x : ℚ) (hx : 1 < x) :
    Finset (YoungDiagram.BoxDiagram (EvenCF.ofRat x hx).evenSum
      ((EvenCF.ofRat x hx).totalSum - (EvenCF.ofRat x hx).evenSum)) :=
  (EvenCF.ofRat x hx).boxIntervalFinset

theorem ratBoxIntervalFinset_def (x : ℚ) (hx : 1 < x) :
    ratBoxIntervalFinset x hx = (EvenCF.ofRat x hx).boxIntervalFinset := by rfl

@[simp] theorem mem_ratBoxIntervalFinset_iff {x : ℚ} (hx : 1 < x)
    {ν : YoungDiagram.BoxDiagram (EvenCF.ofRat x hx).evenSum
      ((EvenCF.ofRat x hx).totalSum - (EvenCF.ofRat x hx).evenSum)} :
    ν ∈ ratBoxIntervalFinset x hx ↔ ratMu x hx ≤ ν.1 ∧ ν.1 ≤ ratLambda x hx := by
  rw [ratBoxIntervalFinset_def, EvenCF.mem_boxIntervalFinset_iff, ratMu_def, ratLambda_def,
    ratSnakeGraph_def]

/-- The finite interval `ratBoxIntervalFinset x hx` is always nonempty. -/
theorem nonempty_ratBoxIntervalFinset {x : ℚ} (hx : 1 < x) :
    (ratBoxIntervalFinset x hx).Nonempty :=
  ⟨⟨ratLambda x hx, ratLambda_fitsInBox_totalSum hx⟩,
    (mem_ratBoxIntervalFinset_iff hx).mpr ⟨ratMu_le_ratLambda hx, le_rfl⟩⟩

private lemma eval_X_pow_mul_numPoly_eq_sum_boxInterval (cf : EvenCF) (q : ℤ) :
    q ^ cf.snakeGraph.mu.card * cf.numPoly.eval q =
      ∑ ν ∈ cf.boxIntervalFinset, q ^ ν.1.card := by
  have heval := congrArg (Polynomial.eval q) (X_pow_mul_numPoly_eq_sum_youngInterval cf)
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    ← Polynomial.coe_evalRingHom q, map_sum] at heval
  simp only [Polynomial.coe_evalRingHom, map_pow, Polynomial.eval_X] at heval
  rw [heval, ← cf.image_val_boxIntervalFinset,
    Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]

/-- For any even continued fraction `cf` and finite field $K = \mathbb{F}_q$,
$$q^{|\mu|} \cdot \mathcal{R}(q) = \left| \bigcup_{\nu \in [\mu, \lambda]} \Omega^\circ_\nu
\right|$$
inside $\mathrm{Gr}_k(K^n)$, where $k = \sum_{i=1}^m a_{2i}$ and $n = \sum_{i=1}^{2m} a_i$. -/
theorem EvenCF.pow_card_mu_mul_eval_numPoly_eq_ncard_schubertUnion (cf : EvenCF) (K : Type*)
    [Field K] [Finite K] :
    (Nat.card K : ℤ) ^ cf.snakeGraph.mu.card * cf.numPoly.eval (Nat.card K : ℤ) =
      ((⋃ ν ∈ cf.boxIntervalFinset,
        openSchubertCell K cf.evenSum_le_totalSum ν.2).ncard : ℤ) := by
  rw [eval_X_pow_mul_numPoly_eq_sum_boxInterval,
    ncard_biUnion_openSchubertCell K cf.evenSum_le_totalSum cf.boxIntervalFinset]
  push_cast; rfl

/-- For any rational $x = r/s > 1$ and finite field $K = \mathbb{F}_q$,
$$q^{|\mu(x)|} \cdot \mathcal{R}_x(q) = \left| \bigcup_{\nu \in [\mu(x), \lambda(x)]}
\Omega^\circ_\nu \right|$$
in $\mathrm{Gr}_k(K^n)$ with $k = \mathrm{evenSum}$ and $n = \mathrm{totalSum}$. -/
theorem pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_schubertUnion {x : ℚ} (hx : 1 < x)
    (K : Type*) [Field K] [Finite K] :
    (Nat.card K : ℤ) ^ (ratMu x hx).card * (qRationalNum x hx).eval (Nat.card K : ℤ) =
      ((⋃ ν ∈ ratBoxIntervalFinset x hx,
        openSchubertCell K (EvenCF.ofRat x hx).evenSum_le_totalSum ν.2).ncard : ℤ) := by
  rw [qRationalNum_def, ratMu_def, ratSnakeGraph_def, ratBoxIntervalFinset_def]
  exact (EvenCF.ofRat x hx).pow_card_mu_mul_eval_numPoly_eq_ncard_schubertUnion K

/-- Indexed-union Schubert counting identity for $x = r/s > 1$ over $K = \mathbb{F}_q$:
$q^{|\mu|} \mathcal{R}(q) = \left|\bigcup_{\mu \le \nu \le \lambda} \Omega^\circ_\nu\right|$. -/
theorem pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_biUnion {x : ℚ} (hx : 1 < x)
    (K : Type*) [Field K] [Finite K] :
    (Nat.card K : ℤ) ^ (ratMu x hx).card * (qRationalNum x hx).eval (Nat.card K : ℤ) =
      ((⋃ (ν : YoungDiagram) (hν : ratMu x hx ≤ ν ∧ ν ≤ ratLambda x hx),
        openSchubertCell K (EvenCF.ofRat x hx).evenSum_le_totalSum
          (fitsInBox_of_le hν.2 (ratLambda_fitsInBox_totalSum hx))).ncard : ℤ) := by
  have hunion :
      (⋃ ν ∈ ratBoxIntervalFinset x hx,
        openSchubertCell K (EvenCF.ofRat x hx).evenSum_le_totalSum ν.2) =
      ⋃ (ν : YoungDiagram) (hν : ratMu x hx ≤ ν ∧ ν ≤ ratLambda x hx),
        openSchubertCell K (EvenCF.ofRat x hx).evenSum_le_totalSum
          (fitsInBox_of_le hν.2 (ratLambda_fitsInBox_totalSum hx)) := by
    ext W
    simp only [Set.mem_iUnion, exists_prop, mem_ratBoxIntervalFinset_iff]
    refine ⟨fun ⟨ν, hmem, hW⟩ ↦ ⟨ν.1, hmem, hW⟩, fun ⟨ν, hmem, hW⟩ ↦
      ⟨⟨ν, fitsInBox_of_le hmem.2 (ratLambda_fitsInBox_totalSum hx)⟩, hmem, hW⟩⟩
  rw [← hunion]
  exact pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_schubertUnion hx K

/-- Divided-sum formulation of the Schubert cell count for $x > 1$ over $K = \mathbb{F}_q$:
$\mathcal{R}(q) = q^{-|\mu|} \sum_{\mu \le \nu \le \lambda} |\Omega^\circ_\nu|$. -/
theorem eval_qRationalNum_eq_div_sum_ncard_openSchubertCell {x : ℚ} (hx : 1 < x)
    (K : Type*) [Field K] [Finite K] :
    (((qRationalNum x hx).eval (Nat.card K : ℤ) : ℤ) : ℚ) =
      (∑ ν ∈ ratBoxIntervalFinset x hx,
        ((openSchubertCell K (EvenCF.ofRat x hx).evenSum_le_totalSum ν.2).ncard : ℚ)) /
        (Nat.card K : ℚ) ^ (ratMu x hx).card := by
  have hpos : (0 : ℚ) < (Nat.card K : ℚ) := by exact_mod_cast (Nat.card_pos (α := K))
  have h := pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_schubertUnion hx K
  rw [ncard_biUnion_openSchubertCell K (EvenCF.ofRat x hx).evenSum_le_totalSum
    (ratBoxIntervalFinset x hx)] at h
  have hsum : ∀ ν ∈ ratBoxIntervalFinset x hx,
      Nat.card K ^ ν.1.card =
        (openSchubertCell K (EvenCF.ofRat x hx).evenSum_le_totalSum ν.2).ncard := fun ν _ ↦
    (ncard_openSchubertCell K (EvenCF.ofRat x hx).evenSum_le_totalSum ν.2).symm
  rw [Finset.sum_congr rfl hsum] at h
  have hq := congrArg (Int.cast (R := ℚ)) h
  push_cast at hq
  exact (eq_div_iff (pow_ne_zero _ hpos.ne')).mpr (by rw [mul_comm, ← hq])

/-! ### Part 2: Projective-space specialization (Example 3.2.1) and source discrepancies -/

private lemma ofRat_eq_of_toRat_eq {x : ℚ} (hx : 1 < x) {cf : EvenCF} (h : cf.toRat = x) :
    EvenCF.ofRat x hx = cf := by
  have hcongr : ∀ (w : ℚ) (hw : 1 < w), w = cf.toRat → EvenCF.ofRat w hw = cf := by
    rintro _ _ rfl; exact cf.ofRat_toRat
  exact hcongr x hx h.symm

private lemma rowLen_ofRowLens_eq {w : List ℕ} (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = if h : i < w.length then w[i] else 0 := by
  split_ifs with hi
  · exact YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩
  · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp fun hcol ↦ by
      obtain ⟨h', -⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol)
      exact hi h')

private lemma card_bot_yd : (⊥ : YoungDiagram).card = 0 := by
  rw [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty]

/-- For integer $n \ge 2$, the even continued fraction of $n/1$ is $[n - 1, 1]$. -/
theorem evenCF_nat_div_one (n : ℕ) (hn : 2 ≤ n) :
    EvenCF.ofRat (n : ℚ) (Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hn)) =
      EvenCF.single (n - 1) 1 (by omega) Nat.one_pos := by
  refine ofRat_eq_of_toRat_eq _ ?_
  rw [EvenCF.toRat_single, Nat.cast_sub (by omega)]
  norm_num

/-- For $n \ge 2$, $\mu(n/1) = \varnothing$. -/
theorem ratMu_nat_div_one (n : ℕ) (hn : 2 ≤ n) :
    ratMu (n : ℚ) (Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hn)) = ⊥ := by
  rw [ratMu_def, ratSnakeGraph_def, evenCF_nat_div_one n hn, mu_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq]
  simp [EvenCF.muRowLens_single]

/-- For $n \ge 2$, $\lambda(n/1)$ is the full $1 \times (n - 1)$ rectangle. -/
theorem ratLambda_nat_div_one (n : ℕ) (hn : 2 ≤ n) :
    ratLambda (n : ℚ) (Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hn)) =
      (YoungDiagram.BoxDiagram.boxTop 1 (n - 1)).1 := by
  rw [ratLambda_def, ratSnakeGraph_def, evenCF_nat_div_one n hn, lambda_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [YoungDiagram.BoxDiagram.rowLen_boxTop, rowLen_ofRowLens_eq]
  by_cases hi : i < 1 <;> simp [hi, EvenCF.lambdaRowLens_single]

/-- For $n \ge 2$, the $q$-rational numerator of $n/1$ is $[n]_X$. -/
theorem qRationalNum_nat_div_one (n : ℕ) (hn : 2 ≤ n) :
    qRationalNum (n : ℚ) (Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hn)) =
      QAnalogue.polyQInt ℤ n := by
  rw [qRationalNum_def, evenCF_nat_div_one n hn, EvenCF.numPoly_single]
  have hsub : (n - 1) + 1 - 1 = n - 1 := by omega
  rw [hsub, QAnalogue.polyQInt_one, mul_one, add_comm, ← QAnalogue.polyQInt_succ,
    Nat.sub_add_cancel (by omega)]

/-- For $n \ge 2$, the Schubert union for $n/1$ fills $\mathrm{Gr}_1(K^n) \simeq \mathbb{P}^{n - 1}$
and has size $[n]_q$. -/
theorem ncard_schubertUnion_nat_div_one (n : ℕ) (hn : 2 ≤ n) (K : Type*) [Field K] [Finite K] :
    (⋃ ν ∈ ratBoxIntervalFinset (n : ℚ)
        (Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hn)),
        openSchubertCell K (EvenCF.ofRat (n : ℚ)
          (Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hn))).evenSum_le_totalSum
          ν.2).ncard = QAnalogue.qInt (Nat.card K) n ∧
      QAnalogue.qInt (Nat.card K) n = Nat.card (Projectivization K (Fin n → K)) := by
  have h := pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_schubertUnion
    (Nat.one_lt_cast.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hn)) K
  rw [ratMu_nat_div_one n hn, card_bot_yd, pow_zero, one_mul,
    qRationalNum_nat_div_one n hn, QAnalogue.eval_polyQInt] at h
  have hq : ((QAnalogue.qInt (Nat.card K) n : ℕ) : ℤ) = QAnalogue.qInt (Nat.card K : ℤ) n := by
    simp only [QAnalogue.qInt_def, Nat.cast_sum, Nat.cast_pow]
  exact ⟨Nat.cast_inj.mp (hq.trans h).symm, (natCard_projectivization_eq_qInt K n).symm⟩

/-- For $n \ge 1$, $1 < (n + 1)/n$ in $\mathbb{Q}$. -/
theorem one_lt_succ_div_self {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℚ) < ((n + 1 : ℕ) : ℚ) / n := by
  have hn0 : (0 : ℚ) < n := by exact_mod_cast hn
  rw [one_lt_div hn0]; exact_mod_cast Nat.lt_succ_self n

/-- For $n \ge 1$, the even continued fraction of $(n + 1)/n$ is $[1, n]$. -/
theorem evenCF_succ_div_self (n : ℕ) (hn : 1 ≤ n) :
    EvenCF.ofRat (((n + 1 : ℕ) : ℚ) / n) (one_lt_succ_div_self hn) =
      EvenCF.single 1 n Nat.one_pos hn := by
  refine ofRat_eq_of_toRat_eq _ ?_
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [EvenCF.toRat_single]; push_cast; field_simp

/-- For $n \ge 1$, $\mu((n + 1)/n) = \varnothing$. -/
theorem ratMu_succ_div_self (n : ℕ) (hn : 1 ≤ n) :
    ratMu (((n + 1 : ℕ) : ℚ) / n) (one_lt_succ_div_self hn) = ⊥ := by
  rw [ratMu_def, ratSnakeGraph_def, evenCF_succ_div_self n hn, mu_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq]
  simp [EvenCF.muRowLens_single]

/-- For $n \ge 1$, $\lambda((n + 1)/n)$ is the full $n \times 1$ rectangle. -/
theorem ratLambda_succ_div_self (n : ℕ) (hn : 1 ≤ n) :
    ratLambda (((n + 1 : ℕ) : ℚ) / n) (one_lt_succ_div_self hn) =
      (YoungDiagram.BoxDiagram.boxTop n 1).1 := by
  rw [ratLambda_def, ratSnakeGraph_def, evenCF_succ_div_self n hn, lambda_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [YoungDiagram.BoxDiagram.rowLen_boxTop, rowLen_ofRowLens_eq]
  by_cases hi : i < n <;> simp [hi, EvenCF.lambdaRowLens_single]

/-- For $n \ge 1$, the $q$-rational numerator of $(n + 1)/n$ is $[n + 1]_X$. -/
theorem qRationalNum_succ_div_self (n : ℕ) (hn : 1 ≤ n) :
    qRationalNum (((n + 1 : ℕ) : ℚ) / n) (one_lt_succ_div_self hn) =
      QAnalogue.polyQInt ℤ (n + 1) := by
  rw [qRationalNum_def, evenCF_succ_div_self n hn, EvenCF.numPoly_single]
  have hsub : 1 + n - 1 = n := by omega
  rw [hsub, QAnalogue.polyQInt_one, one_mul, add_comm, ← QAnalogue.polyQInt_succ]

/-- For $n \ge 1$, the Schubert union for $(n + 1)/n$ lives in
$\mathrm{Gr}_n(K^{n + 1}) \simeq \mathbb{P}^n$ and has cardinality $[n + 1]_q$. -/
theorem ncard_schubertUnion_succ_div_self (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] [Finite K] :
    (⋃ ν ∈ ratBoxIntervalFinset (((n + 1 : ℕ) : ℚ) / n) (one_lt_succ_div_self hn),
        openSchubertCell K (EvenCF.ofRat (((n + 1 : ℕ) : ℚ) / n)
          (one_lt_succ_div_self hn)).evenSum_le_totalSum ν.2).ncard =
        QAnalogue.qInt (Nat.card K) (n + 1) ∧
      QAnalogue.qInt (Nat.card K) (n + 1) = Nat.card (Projectivization K (Fin (n + 1) → K)) := by
  have h := pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_schubertUnion
    (one_lt_succ_div_self hn) K
  rw [ratMu_succ_div_self n hn, card_bot_yd, pow_zero, one_mul,
    qRationalNum_succ_div_self n hn, QAnalogue.eval_polyQInt] at h
  have hq : ((QAnalogue.qInt (Nat.card K) (n + 1) : ℕ) : ℤ) =
      QAnalogue.qInt (Nat.card K : ℤ) (n + 1) := by
    simp only [QAnalogue.qInt_def, Nat.cast_sum, Nat.cast_pow]
  exact ⟨Nat.cast_inj.mp (hq.trans h).symm, (natCard_projectivization_eq_qInt K (n + 1)).symm⟩

/-- Projective Schubert cell $X_k \subseteq \mathbb{P}^{n - 1}$ consisting of points with
homogeneous coordinates $[0 : \cdots : 0 : 1 : \ast : \cdots : \ast]$ where $x_k = 1$ and $x_i = 0$
for $i < k$. -/
def projCell (K : Type*) [Field K] {n : ℕ} (k : Fin n) :
    Set (Projectivization K (Fin n → K)) :=
  {p | ∃ v : Fin n → K, v k = 1 ∧ (∀ i : Fin n, i < k → v i = 0) ∧
    ∃ hv : v ≠ 0, Projectivization.mk K v hv = p}

theorem projCell_def (K : Type*) [Field K] {n : ℕ} (k : Fin n) :
    projCell K k = {p | ∃ v : Fin n → K, v k = 1 ∧ (∀ i : Fin n, i < k → v i = 0) ∧
      ∃ hv : v ≠ 0, Projectivization.mk K v hv = p} := by rfl

/-- Single-row Young diagram $(n - 1 - k)$ associated with projective cell $X_k$. -/
def rowDiagram {n : ℕ} (k : Fin n) : YoungDiagram :=
  YoungDiagram.ofRowLens [n - 1 - k.val]
    (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _))

/-- The single-row diagram `rowDiagram k` fits inside the $1 \times (n - 1)$ rectangle. -/
theorem rowDiagram_fitsInBox {n : ℕ} (k : Fin n) :
    (rowDiagram k).FitsInBox 1 (n - 1) := by
  rw [YoungDiagram.fitsInBox_iff]
  refine ⟨not_lt.mp fun hcol ↦ ?_, ?_⟩
  · obtain ⟨hlen, -⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol)
    simp at hlen
  · have hrow : (rowDiagram k).rowLen 0 = n - 1 - k.val := by
      simpa [rowDiagram] using YoungDiagram.rowLen_ofRowLens (w := [n - 1 - k.val])
        (hw := List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _)) ⟨0, by simp⟩
    rw [hrow]; exact Nat.sub_le _ _

private lemma pivotOrderEmb_rowDiagram {n : ℕ} (k : Fin n) :
    pivotOrderEmb (Nat.succ_le_of_lt k.pos) ⟨rowDiagram k, rowDiagram_fitsInBox k⟩ 0 = k := by
  apply Fin.ext
  have hrow : (rowDiagram k).rowLen 0 = n - 1 - k.val := by
    simpa [rowDiagram] using YoungDiagram.rowLen_ofRowLens (w := [n - 1 - k.val])
      (hw := List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _)) ⟨0, by simp⟩
  rw [coe_pivotOrderEmb_apply, Fin.val_zero, add_zero, hrow]
  have := k.isLt; omega

/-- Under `Grassmannian.equivProjectivization`, `projCell K k` corresponds to the open Schubert cell
$\Omega^\circ_{(n - 1 - k)} \subseteq \mathrm{Gr}_1(K^n)$. -/
theorem mem_projCell_iff_mem_openSchubertCell (K : Type*) [Field K] {n : ℕ} (k : Fin n)
    (W : Grassmannian K 1 (Fin n → K)) :
    Grassmannian.equivProjectivization K (Fin n → K) W ∈ projCell K k ↔
      W ∈ openSchubertCell K (Nat.succ_le_of_lt k.pos) (rowDiagram_fitsInBox k) := by
  have hpiv := pivotOrderEmb_rowDiagram k
  rw [projCell_def, Set.mem_ofPred_eq, mem_openSchubertCell_iff]
  constructor
  · rintro ⟨v, hvk, hvlt, hv0, hmk⟩
    let M : Matrix (Fin 1) (Fin n) K := Matrix.of ![v]
    refine ⟨M, (isRrefOfShape_iff _ _ _).mpr ⟨fun i r ↦ ?_, fun i j hj ↦ ?_⟩, ?_⟩
    · fin_cases i; fin_cases r; simp [M, hpiv, hvk]
    · fin_cases i; exact hvlt j (by simpa [hpiv] using hj)
    · have hsub : (Grassmannian.equivProjectivization K (Fin n → K) W).submodule =
          Submodule.span K {v} := by
        rw [← hmk, Projectivization.submodule_mk]
      rw [Grassmannian.submodule_equivProjectivization] at hsub
      rw [hsub]
      congr 1; ext w
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
  · rintro ⟨M, hM, hspan⟩
    rw [isRrefOfShape_iff] at hM
    have hv0 : M 0 ≠ 0 := fun h ↦ by
      have h1 := hM.1 0 0; rw [hpiv, h] at h1; simp at h1
    refine ⟨M 0, ?_, fun j hj ↦ ?_, hv0, ?_⟩
    · simpa [hpiv] using hM.1 0 0
    · exact hM.2 0 j (by rwa [hpiv])
    · apply (Projectivization.equivSubmodule K (Fin n → K)).injective
      apply Subtype.ext
      change Projectivization.submodule (Projectivization.mk K (M 0) hv0) =
        (Grassmannian.equivProjectivization K (Fin n → K) W).submodule
      rw [Projectivization.submodule_mk, Grassmannian.submodule_equivProjectivization, ← hspan]
      congr 1; ext w
      exact ⟨fun h ↦ ⟨0, h.symm⟩, fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm⟩

/-- Distinct projective Schubert cells $X_j$ and $X_k$ ($j \ne k$) are disjoint. -/
theorem projCell_pairwiseDisjoint (K : Type*) [Field K] (n : ℕ) :
    Pairwise fun j k : Fin n ↦ Disjoint (projCell K j) (projCell K k) := by
  intro j k hjk
  rw [Set.disjoint_left]
  rintro p ⟨u, huk, hult, hu0, rfl⟩ ⟨v, hvk, hvlt, hv0, hmk⟩
  obtain ⟨c, hcv⟩ := (Projectivization.mk_eq_mk_iff K v u hv0 hu0).mp hmk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have h1 := congrFun hcv j
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, huk, mul_one, hvlt j hlt] at h1
    exact c.ne_zero h1
  · exact hjk rfl
  · have h1 := congrFun hcv k
    simp only [Pi.smul_apply, hult k hgt, smul_zero, hvk] at h1
    exact zero_ne_one h1

/-- Projective space $\mathbb{P}^{n - 1}$ is the union $\bigcup_{k = 0}^{n - 1} X_k$. -/
theorem iUnion_projCell_eq_univ (K : Type*) [Field K] (n : ℕ) :
    (⋃ k : Fin n, projCell K k) = Set.univ := by
  classical
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  induction p using Projectivization.ind with | _ v hv =>
  have hne : (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    apply hv; ext i
    by_contra hi
    exact Finset.notMem_empty i (hem ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  let k : Fin n := (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).min' hne
  have hk_ne : v k ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hk_min : ∀ i : Fin n, i < k → v i = 0 := fun i hi ↦ by
    by_contra hi0
    exact (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩)).not_gt hi
  let w : Fin n → K := (v k)⁻¹ • v
  have hw0 : w ≠ 0 := smul_ne_zero (inv_ne_zero hk_ne) hv
  refine ⟨k, w, ?_, fun i hi ↦ ?_, hw0, ?_⟩
  · simp [w, inv_mul_cancel₀ hk_ne]
  · simp [w, hk_min i hi]
  · exact (Projectivization.mk_eq_mk_iff K w v hw0 hv).mpr
      ⟨Units.mk0 (v k)⁻¹ (inv_ne_zero hk_ne), rfl⟩

/-- Over $K = \mathbb{F}_q$, $|X_k| = q^{n - 1 - k}$. -/
theorem ncard_projCell (K : Type*) [Field K] [Finite K] {n : ℕ} (k : Fin n) :
    (projCell K k).ncard = Nat.card K ^ (n - 1 - k.val) := by
  let e := Grassmannian.equivProjectivization K (Fin n → K)
  have himg : e ⁻¹' projCell K k =
      openSchubertCell K (Nat.succ_le_of_lt k.pos) (rowDiagram_fitsInBox k) := by
    ext W; exact mem_projCell_iff_mem_openSchubertCell K k W
  have hpre : e '' openSchubertCell K (Nat.succ_le_of_lt k.pos) (rowDiagram_fitsInBox k) =
      projCell K k := by
    rw [← himg, Set.image_preimage_eq _ e.surjective]
  rw [← hpre, Set.ncard_image_of_injective _ e.injective, ncard_openSchubertCell]
  have hcard : (rowDiagram k).card = n - 1 - k.val := by
    rw [YoungDiagram.card_eq_sum_range_rowLen _ (YoungDiagram.fitsInBox_iff.mp
      (rowDiagram_fitsInBox k)).1, Finset.sum_range_one]
    simpa [rowDiagram] using YoungDiagram.rowLen_ofRowLens (w := [n - 1 - k.val])
      (hw := List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _)) ⟨0, by simp⟩
  rw [hcard]

/-- Counterexample showing that omitting $k = 0$ from $\bigcup_{k = 1}^{n - 1} X_k$ misses
$[1 : 0] \in \mathbb{P}^1(K)$ and fails to cover $\mathbb{P}^1(K)$. -/
theorem notMem_iUnion_pos_projCell_finTwo (K : Type*) [Field K] :
    let v : Fin 2 → K := ![1, 0]
    have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0 : (1 : K) = 0)
    Projectivization.mk K v hv ∈ projCell K (0 : Fin 2) ∧
      Projectivization.mk K v hv ∉
        ⋃ (k : Fin 2) (_ : 0 < k.val), projCell K k := by
  intro v hv
  refine ⟨⟨v, rfl, fun i hi ↦ absurd hi (Fin.not_lt_zero i), hv, rfl⟩, ?_⟩
  simp only [Set.mem_iUnion, exists_prop]
  rintro ⟨k, hk, w, -, hwlt, hw0, hmk⟩
  obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff K w v hw0 hv).mp hmk
  have h0 := hwlt 0 (Fin.lt_def.mpr hk)
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, v, Matrix.cons_val_zero, mul_one] at h0
  exact c.ne_zero h0

/-- Cardinality gap for the shifted projective-cell union: over any finite field $K = \mathbb{F}_q$,
$|\bigcup_{k = 1}^1 X_k| = 1 < 1 + q = |\mathbb{P}^1(\mathbb{F}_q)|$. -/
theorem ncard_iUnion_pos_projCell_lt_projectivization (K : Type*) [Field K] [Finite K] :
    (⋃ (k : Fin 2) (_ : 0 < k.val), projCell K k).ncard = 1 ∧
      1 < Nat.card (Projectivization K (Fin 2 → K)) := by
  have hunion : (⋃ (k : Fin 2) (_ : 0 < k.val), projCell K k) = projCell K (1 : Fin 2) := by
    ext p
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨k, hk, hp⟩ ↦ ?_, fun hp ↦ ⟨1, Nat.one_pos, hp⟩⟩
    have hk1 : k = 1 := Fin.ext (by have := k.isLt; omega)
    exact hk1 ▸ hp
  have hq2 : QAnalogue.qInt (Nat.card K) 2 = 1 + Nat.card K := by
    rw [QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hunion, ncard_projCell, natCard_projectivization_eq_qInt, hq2]
  have hsub : 2 - 1 - ((1 : Fin 2) : ℕ) = 0 := rfl
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [hsub, pow_zero]
  exact ⟨rfl, by omega⟩

/-- Witness that $\lambda(4/1) = (3)$ has first row length $3 \ne 4$. -/
theorem ratLambda_four_ones_rowLen_ne_four :
    (ratLambda (4 / 1) (by norm_num)).rowLen 0 = 3 := by
  rw [ratLambda_four_ones]
  exact YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩

/-- Witness for $n = 2$ that $(n + 1)/n = 3/2$ has $q$-numerator $[3]_q$ ($7$ at $q = 2$),
whereas $|\mathbb{P}^1(\mathbb{F}_2)| = [2]_2 = 3$. -/
theorem eval_qRationalNum_three_halves_ne_natCard_proj_one :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (qRationalNum (((2 + 1 : ℕ) : ℚ) / 2) (one_lt_succ_div_self (by decide))).eval
        (Nat.card (ZMod 2) : ℤ) = 7 ∧
      Nat.card (Projectivization (ZMod 2) (Fin 2 → ZMod 2)) = 3 := by
  intro _
  have hq : qRationalNum (((2 + 1 : ℕ) : ℚ) / 2) (one_lt_succ_div_self (by decide)) =
      QAnalogue.polyQInt ℤ 3 := by
    convert qRationalNum_succ_div_self 2 (by decide)
  rw [hq, natCard_projectivization_eq_qInt]
  simp [QAnalogue.eval_polyQInt, QAnalogue.qInt_def, Finset.sum_range_succ]

/-! ### Part 3: Example 3.2.2 ($7/3 = [2, 3]$ in $\mathrm{Gr}_3(5)$) and non-vacuity -/

/-- Auxiliary inequality $1 < 7/3$ in $\mathbb{Q}$. -/
theorem one_lt_seven_thirds : (1 : ℚ) < 7 / 3 := by norm_num

/-- Upper bounding partition $\lambda(7/3) = (2, 2, 2)$ in $\mathrm{Gr}_3(5)$. -/
theorem ratLambda_seven_thirds :
    ratLambda (7 / 3) one_lt_seven_thirds = YoungDiagram.ofRowLens [2, 2, 2] (by decide) := by
  rw [ratLambda_def, ratSnakeGraph_def, evenCF_seven_thirds, lambda_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq, rowLen_ofRowLens_eq, EvenCF.lambdaRowLens_single]
  rfl

/-- Lower bounding partition $\mu(7/3) = (1, 1)$ in $\mathrm{Gr}_3(5)$. -/
theorem ratMu_seven_thirds :
    ratMu (7 / 3) one_lt_seven_thirds = YoungDiagram.ofRowLens [1, 1] (by decide) := by
  rw [ratMu_def, ratSnakeGraph_def, evenCF_seven_thirds, mu_snakeGraph_eq_ofRowLens]
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_ofRowLens_eq, rowLen_ofRowLens_eq, EvenCF.muRowLens_single]
  rfl

/-- The explicit 7-element Young interval $[\mu(7/3), \lambda(7/3)]$. -/
theorem ratYoungIntervalFinset_seven_thirds :
    ratYoungIntervalFinset (7 / 3) one_lt_seven_thirds =
      ({YoungDiagram.ofRowLens [2, 2, 2] (by decide),
        YoungDiagram.ofRowLens [2, 2, 1] (by decide),
        YoungDiagram.ofRowLens [2, 2] (by decide),
        YoungDiagram.ofRowLens [2, 1, 1] (by decide),
        YoungDiagram.ofRowLens [1, 1, 1] (by decide),
        YoungDiagram.ofRowLens [2, 1] (by decide),
        YoungDiagram.ofRowLens [1, 1] (by decide)} : Finset YoungDiagram) := by
  have hbox : ∀ ν : YoungDiagram,
      (ratMu (7 / 3) one_lt_seven_thirds ≤ ν ∧ ν ≤ ratLambda (7 / 3) one_lt_seven_thirds) ↔
        (1 ≤ ν.rowLen 0 ∧ ν.rowLen 0 ≤ 2 ∧ 1 ≤ ν.rowLen 1 ∧ ν.rowLen 1 ≤ 2 ∧
          ν.rowLen 2 ≤ 2 ∧ ν.colLen 0 ≤ 3) := by
    intro ν
    rw [ratMu_seven_thirds, ratLambda_seven_thirds]
    constructor
    · rintro ⟨hmu, hlam⟩
      have hr0 : 1 ≤ ν.rowLen 0 := by
        simpa [rowLen_ofRowLens_eq] using YoungDiagram.rowLen_le_of_le hmu 0
      have hr1 : 1 ≤ ν.rowLen 1 := by
        simpa [rowLen_ofRowLens_eq] using YoungDiagram.rowLen_le_of_le hmu 1
      have hs0 : ν.rowLen 0 ≤ 2 := by
        simpa [rowLen_ofRowLens_eq] using YoungDiagram.rowLen_le_of_le hlam 0
      have hs1 : ν.rowLen 1 ≤ 2 := by
        simpa [rowLen_ofRowLens_eq] using YoungDiagram.rowLen_le_of_le hlam 1
      have hs2 : ν.rowLen 2 ≤ 2 := by
        simpa [rowLen_ofRowLens_eq] using YoungDiagram.rowLen_le_of_le hlam 2
      have hc : ν.colLen 0 ≤ 3 := not_lt.mp fun hc ↦ by
        obtain ⟨hlen, -⟩ := YoungDiagram.mem_ofRowLens.mp
          (hlam (YoungDiagram.mem_iff_lt_colLen.mpr hc))
        simp at hlen
      omega
    · rintro ⟨ha1, ha2, hb1, hb2, hc2, hcol⟩
      refine ⟨YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_,
        YoungDiagram.le_of_forall_rowLen_le fun i ↦ ?_⟩
      · rw [rowLen_ofRowLens_eq]
        split_ifs with hi
        · rcases i with _ | _ | i
          · exact ha1
          · exact hb1
          · simp at hi
        · exact Nat.zero_le _
      · rw [rowLen_ofRowLens_eq]
        rcases i with _ | _ | _ | i
        · split_ifs with hi
          · exact ha2
          · exact False.elim (hi (by decide))
        · split_ifs with hi
          · exact hb2
          · exact False.elim (hi (by decide))
        · split_ifs with hi
          · exact hc2
          · exact False.elim (hi (by decide))
        · split_ifs with hi
          · simp only [List.length_cons, List.length_nil] at hi; omega
          · exact (ν.rowLen_eq_zero_of_colLen_le (hcol.trans (Nat.le_add_left 3 i))).le
  ext ν
  simp only [mem_ratYoungIntervalFinset_iff, hbox, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ha1, ha2, hb1, hb2, hc2, hcol⟩
    have hanti1 : ν.rowLen 1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 1 (by omega)
    have hanti2 : ν.rowLen 2 ≤ ν.rowLen 1 := ν.rowLen_anti 1 2 (by omega)
    have hvan : ∀ i, 3 ≤ i → ν.rowLen i = 0 := fun i hi ↦
      ν.rowLen_eq_zero_of_colLen_le (hcol.trans hi)
    have hid : ∀ (w : List ℕ) (hw : w.SortedGE) (_ : w.length ≤ 3)
        (h0 : ν.rowLen 0 = w.getD 0 0) (h1 : ν.rowLen 1 = w.getD 1 0)
        (h2 : ν.rowLen 2 = w.getD 2 0),
        ν = YoungDiagram.ofRowLens w hw := fun w hw hwlen h0 h1 h2 ↦ by
      apply YoungDiagram.rowLen_injective; ext i
      rw [rowLen_ofRowLens_eq]
      rcases i with _ | _ | _ | i
      · rw [h0]; by_cases hi : 0 < w.length
        · simp [hi]
        · simp [hi]
      · rw [h1]; by_cases hi : 1 < w.length
        · simp [hi]
        · simp [hi]
      · rw [h2]; by_cases hi : 2 < w.length
        · simp [hi]
        · simp [hi]
      · split_ifs with hi
        · exfalso; omega
        · exact hvan (i + 3) (by omega)
    rcases (by omega : ν.rowLen 0 = 1 ∨ ν.rowLen 0 = 2) with h0 | h0 <;>
    rcases (by omega : ν.rowLen 1 = 1 ∨ ν.rowLen 1 = 2) with h1 | h1 <;>
    rcases (by omega : ν.rowLen 2 = 0 ∨ ν.rowLen 2 = 1 ∨ ν.rowLen 2 = 2) with h2 | h2 | h2
    all_goals try omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hid [1, 1] _ (by decide) h0 h1 h2))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hid [1, 1, 1] _ (by decide) h0 h1 h2)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (hid [2, 1] _ (by decide) h0 h1 h2))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (hid [2, 1, 1] _ (by decide) h0 h1 h2))))
    · exact Or.inr (Or.inr (Or.inl
        (hid [2, 2] _ (by decide) h0 h1 h2)))
    · exact Or.inr (Or.inl
        (hid [2, 2, 1] _ (by decide) h0 h1 h2))
    · exact Or.inl
        (hid [2, 2, 2] _ (by decide) h0 h1 h2)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (exact not_lt.mp fun hc ↦ by
          obtain ⟨hl, -⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hc)
          simp at hl)
      | (simp [rowLen_ofRowLens_eq])

/-- Card count of the 7-element Young interval $[\mu(7/3), \lambda(7/3)]$. -/
theorem card_ratYoungIntervalFinset_seven_thirds :
    (ratYoungIntervalFinset (7 / 3) one_lt_seven_thirds).card = 7 := by
  rw [ratYoungIntervalFinset_seven_thirds]
  have hne : ∀ (w₁ w₂ : List ℕ) (hw₁ : w₁.SortedGE) (hw₂ : w₂.SortedGE),
      (w₁.getD 0 0 ≠ w₂.getD 0 0 ∨ w₁.getD 1 0 ≠ w₂.getD 1 0 ∨ w₁.getD 2 0 ≠ w₂.getD 2 0) →
      YoungDiagram.ofRowLens w₁ hw₁ ≠ YoungDiagram.ofRowLens w₂ hw₂ := by
    intro w₁ w₂ hw₁ hw₂ hdiff heq
    have hg : ∀ (w : List ℕ) (hw : w.SortedGE) (k : ℕ),
        (YoungDiagram.ofRowLens w hw).rowLen k = w.getD k 0 := fun w hw k ↦ by
      rw [rowLen_ofRowLens_eq]
      by_cases hk : k < w.length
      · simp [hk]
      · simp [hk]
    rcases hdiff with h | h | h
    · exact h (by simpa [hg] using congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) heq)
    · exact h (by simpa [hg] using congrArg (fun ν : YoungDiagram ↦ ν.rowLen 1) heq)
    · exact h (by simpa [hg] using congrArg (fun ν : YoungDiagram ↦ ν.rowLen 2) heq)
  let f : Fin 7 → YoungDiagram :=
    ![YoungDiagram.ofRowLens [2, 2, 2] (by decide),
      YoungDiagram.ofRowLens [2, 2, 1] (by decide),
      YoungDiagram.ofRowLens [2, 2] (by decide),
      YoungDiagram.ofRowLens [2, 1, 1] (by decide),
      YoungDiagram.ofRowLens [1, 1, 1] (by decide),
      YoungDiagram.ofRowLens [2, 1] (by decide),
      YoungDiagram.ofRowLens [1, 1] (by decide)]
  have hinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      (dsimp [f] at hab; first | rfl | exact absurd hab (hne _ _ _ _ (by decide)))
  have himg : Finset.univ.image f =
      ({YoungDiagram.ofRowLens [2, 2, 2] (by decide),
        YoungDiagram.ofRowLens [2, 2, 1] (by decide),
        YoungDiagram.ofRowLens [2, 2] (by decide),
        YoungDiagram.ofRowLens [2, 1, 1] (by decide),
        YoungDiagram.ofRowLens [1, 1, 1] (by decide),
        YoungDiagram.ofRowLens [2, 1] (by decide),
        YoungDiagram.ofRowLens [1, 1] (by decide)} : Finset YoungDiagram) := by
    ext ν; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_iff,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [f]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- A Young diagram of at most 3 rows of length at most 2 fits in the $3 \times (5 - 3)$ box. -/
theorem fitsInBox_three_two {w : List ℕ} (hw : w.SortedGE) (hlen : w.length ≤ 3)
    (h0 : ∀ h : 0 < w.length, w[0] ≤ 2) :
    (YoungDiagram.ofRowLens w hw).FitsInBox 3 (5 - 3) := by
  rw [YoungDiagram.fitsInBox_iff]
  refine ⟨not_lt.mp fun hc ↦ ?_, ?_⟩
  · obtain ⟨hl, -⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hc)
    omega
  · rw [rowLen_ofRowLens_eq]
    by_cases hw0 : 0 < w.length
    · simp [hw0, h0 hw0]
    · simp [hw0]

private lemma isRrefOfShape_three_two_of {K : Type*} [Zero K] [One K]
    (hk : 3 ≤ 5) {ν : YoungDiagram.BoxDiagram 3 (5 - 3)}
    {M : Matrix (Fin 3) (Fin 5) K} (p₀ p₁ p₂ : Fin 5)
    (hp0 : pivotOrderEmb hk ν 0 = p₀)
    (hp1 : pivotOrderEmb hk ν 1 = p₁)
    (hp2 : pivotOrderEmb hk ν 2 = p₂)
    (h1 : ∀ i r : Fin 3, M i (![p₀, p₁, p₂] r) = if i = r then 1 else 0)
    (h2 : ∀ (i : Fin 3) (j : Fin 5), j < ![p₀, p₁, p₂] i → M i j = 0) :
    IsRrefOfShape hk ν M := by
  rw [isRrefOfShape_iff]
  refine ⟨fun i r ↦ ?_, fun i j hj ↦ ?_⟩
  · fin_cases r
    · change M i (pivotOrderEmb hk ν 0) = if i = 0 then 1 else 0
      rw [hp0]; exact h1 i 0
    · change M i (pivotOrderEmb hk ν 1) = if i = 1 then 1 else 0
      rw [hp1]; exact h1 i 1
    · change M i (pivotOrderEmb hk ν 2) = if i = 2 then 1 else 0
      rw [hp2]; exact h1 i 2
  · fin_cases i
    · change j < pivotOrderEmb hk ν 0 at hj
      rw [hp0] at hj; exact h2 0 j hj
    · change j < pivotOrderEmb hk ν 1 at hj
      rw [hp1] at hj; exact h2 1 j hj
    · change j < pivotOrderEmb hk ν 2 at hj
      rw [hp2] at hj; exact h2 2 j hj

/-- Explicit RREF shape verification for all seven open Schubert cells in
$[\mu(7/3), \lambda(7/3)] \subseteq \mathrm{Gr}_3(5)$. -/
theorem isRrefOfShape_seven_thirds_cells {K : Type*} [Zero K] [One K]
    (a b c d e f : K) :
    let hk : 3 ≤ 5 := by decide
    IsRrefOfShape hk ⟨_, fitsInBox_three_two (w := [2, 2, 2]) (by decide) (by decide) (by decide)⟩
        (Matrix.of ![![1, 0, 0, a, b], ![0, 1, 0, c, d], ![0, 0, 1, e, f]]) ∧
      IsRrefOfShape hk ⟨_, fitsInBox_three_two (w := [2, 2, 1]) (by decide) (by decide) (by decide)⟩
        (Matrix.of ![![1, 0, a, 0, b], ![0, 1, c, 0, d], ![0, 0, 0, 1, e]]) ∧
      IsRrefOfShape hk ⟨_, fitsInBox_three_two (w := [2, 2]) (by decide) (by decide) (by decide)⟩
        (Matrix.of ![![1, 0, a, b, 0], ![0, 1, c, d, 0], ![0, 0, 0, 0, 1]]) ∧
      IsRrefOfShape hk ⟨_, fitsInBox_three_two (w := [2, 1, 1]) (by decide) (by decide) (by decide)⟩
        (Matrix.of ![![1, a, 0, 0, b], ![0, 0, 1, 0, c], ![0, 0, 0, 1, d]]) ∧
      IsRrefOfShape hk ⟨_, fitsInBox_three_two (w := [1, 1, 1]) (by decide) (by decide) (by decide)⟩
        (Matrix.of ![![0, 1, 0, 0, a], ![0, 0, 1, 0, b], ![0, 0, 0, 1, c]]) ∧
      IsRrefOfShape hk ⟨_, fitsInBox_three_two (w := [2, 1]) (by decide) (by decide) (by decide)⟩
        (Matrix.of ![![1, a, 0, b, 0], ![0, 0, 1, c, 0], ![0, 0, 0, 0, 1]]) ∧
      IsRrefOfShape hk ⟨_, fitsInBox_three_two (w := [1, 1]) (by decide) (by decide) (by decide)⟩
        (Matrix.of ![![0, 1, 0, a, 0], ![0, 0, 1, b, 0], ![0, 0, 0, 0, 1]]) := by
  intro hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isRrefOfShape_three_two_of hk 0 1 2 ?_ ?_ ?_ ?_ ?_
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · intro i r; fin_cases i <;> fin_cases r <;> simp
    · intro i j hj; fin_cases i <;> fin_cases j <;> simp_all
  · refine isRrefOfShape_three_two_of hk 0 1 3 ?_ ?_ ?_ ?_ ?_
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · intro i r; fin_cases i <;> fin_cases r <;> simp
    · intro i j hj; fin_cases i <;> fin_cases j <;> simp_all
  · refine isRrefOfShape_three_two_of hk 0 1 4 ?_ ?_ ?_ ?_ ?_
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · intro i r; fin_cases i <;> fin_cases r <;> simp
    · intro i j hj; fin_cases i <;> fin_cases j <;> simp_all
  · refine isRrefOfShape_three_two_of hk 0 2 3 ?_ ?_ ?_ ?_ ?_
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · intro i r; fin_cases i <;> fin_cases r <;> simp
    · intro i j hj; fin_cases i <;> fin_cases j <;> simp_all
  · refine isRrefOfShape_three_two_of hk 1 2 3 ?_ ?_ ?_ ?_ ?_
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · intro i r; fin_cases i <;> fin_cases r <;> simp
    · intro i j hj; fin_cases i <;> fin_cases j <;> simp_all
  · refine isRrefOfShape_three_two_of hk 0 2 4 ?_ ?_ ?_ ?_ ?_
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · intro i r; fin_cases i <;> fin_cases r <;> simp
    · intro i j hj; fin_cases i <;> fin_cases j <;> simp_all
  · refine isRrefOfShape_three_two_of hk 1 2 4 ?_ ?_ ?_ ?_ ?_
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · exact Fin.ext (by simp [coe_pivotOrderEmb_apply, rowLen_ofRowLens_eq])
    · intro i r; fin_cases i <;> fin_cases r <;> simp
    · intro i j hj; fin_cases i <;> fin_cases j <;> simp_all

/-- The Schubert union for $7/3 = [2, 3]$ in $\mathrm{Gr}_3(5)$ over $\mathbb{F}_q$ has size
$q^2 \mathcal{R}_{7/3}(q) = q^2 (1 + 2q + 2q^2 + q^3 + q^4)$. -/
theorem ncard_schubertUnion_seven_thirds (K : Type*) [Field K] [Finite K] :
    ((⋃ ν ∈ ratBoxIntervalFinset (7 / 3) one_lt_seven_thirds,
        openSchubertCell K (EvenCF.ofRat (7 / 3) one_lt_seven_thirds).evenSum_le_totalSum
          ν.2).ncard : ℤ) =
      (Nat.card K : ℤ) ^ 2 *
        (1 + 2 * (Nat.card K : ℤ) + 2 * (Nat.card K : ℤ) ^ 2 + (Nat.card K : ℤ) ^ 3 +
          (Nat.card K : ℤ) ^ 4) := by
  have h := pow_card_ratMu_mul_eval_qRationalNum_eq_ncard_schubertUnion one_lt_seven_thirds K
  have hmu : (ratMu (7 / 3) one_lt_seven_thirds).card = 2 := by
    rw [ratMu_seven_thirds, YoungDiagram.card_eq_sum_range_rowLen _ (N := 2) (not_lt.mp fun hc ↦ by
      obtain ⟨hl, -⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hc)
      simp at hl)]
    simp [Finset.sum_range_succ, rowLen_ofRowLens_eq]
  rw [hmu, qRationalNum_seven_thirds] at h
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_pow] at h
  exact h.symm

/-- Non-vacuity check on `ZMod 2`: the Schubert union for $7/3$ in
$\mathrm{Gr}_3(\mathbb{F}_2^5)$ has cardinality `148`. -/
theorem ncard_schubertUnion_seven_thirds_zmod2 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (⋃ ν ∈ ratBoxIntervalFinset (7 / 3) one_lt_seven_thirds,
      openSchubertCell (ZMod 2)
        (EvenCF.ofRat (7 / 3) one_lt_seven_thirds).evenSum_le_totalSum ν.2).ncard = 148 := by
  intro _
  have h := ncard_schubertUnion_seven_thirds (ZMod 2)
  rw [Nat.card_zmod 2] at h; omega

/-- Non-vacuity check on `ZMod 3`: the Schubert union for $7/3$ in
$\mathrm{Gr}_3(\mathbb{F}_3^5)$ has cardinality `1197`. -/
theorem ncard_schubertUnion_seven_thirds_zmod3 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (⋃ ν ∈ ratBoxIntervalFinset (7 / 3) one_lt_seven_thirds,
      openSchubertCell (ZMod 3)
        (EvenCF.ofRat (7 / 3) one_lt_seven_thirds).evenSum_le_totalSum ν.2).ncard = 1197 := by
  intro _
  have h := ncard_schubertUnion_seven_thirds (ZMod 3)
  rw [Nat.card_zmod 3] at h; omega

end Papers.arxiv_2111_07912
