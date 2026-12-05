module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Jen Cheng, Louis Kao, Chih-Wen Weng,
   "Sharp bounds of the $A_\alpha$-spectral radii of mixed trees", arXiv:2112.01721,
   https://arxiv.org/abs/2112.01721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2112_01721.CharPoly

import PaperLib.LinearAlgebra.Matrix.NonnegEquitable
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sharp Upper Bound on the $A_\alpha$-Spectral Radius of Mixed Trees

This module formalizes the quadratic spectral-radius formula for mixed stars, the sharp upper
bound on $\rho_\alpha(T)$ for mixed trees, attainment by mixed stars of maximum out-degree
$n - 1$, explicit construction of extremal mixed stars for every valid $(n, m)$ with $n \ge 2$,
and the $n = 1$ boundary counterexample from Yen-Jen Cheng, Louis Kao, and Chih-Wen Weng,
*Sharp bounds of the $A_\alpha$-spectral radii of mixed trees* (`arXiv:2112.01721`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Quadratic polynomial and upper-bound formula:
  `mixedStarQuadPoly`, `mixedStarQuadPoly_def`, `mixedTreeUpperBound`, `mixedTreeUpperBound_def`.
* Mixed-star spectral radius:
  `proposition_p3_3_isGreatest_root`, `proposition_p3_3_eq_max_root`.
* Main upper bound, attainment, and explicit extremal family:
  `theorem_upr_upper_bound`, `theorem_upr_attainment`, `extremalMixedStar`,
  `extremalMixedStar_attains_upper_bound`.
* Boundary counterexample witness:
  `erratum_n_eq_one_counterexample`.

## Source correspondence

Corresponds to Theorem `\label{upr}` (Section `\label{s1}`) and Proposition `\label{p3.3}`
together with the proof of Theorem `\label{upr}` (Section `\label{s3}`) of
`2021_12_3_mixed_tree_spectral-radius.tex` (`arXiv:2112.01721`).

## Formalization notes

* For $n = 1$ ($m = 0$, $k = 0$) and $\alpha \in (0, 1]$, the unique $1$-vertex mixed star $S$
  has $\rho_\alpha(S) = 0$, whereas the maximal root of
  $(\lambda - \alpha)(\lambda - \alpha(m - n + k + 1)) - (1 - \alpha)^2(m - n + 1)$ and the
  right-hand side of Theorem `\label{upr}` both equal $\alpha > 0$. Thus Proposition `\label{p3.3}`
  and the attainment clause of Theorem `\label{upr}` require $n \ge 2$ (or $\alpha = 0$), while
  the upper-bound inequality holds for all $n \ge 1$. See `erratum_n_eq_one_counterexample` and
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2112_01721

open scoped Matrix BigOperators Polynomial
open Finset

/-! ### 1. Quadratic polynomial and sharp upper-bound formula -/

section QuadraticFormula

/-- The quadratic polynomial
$(\lambda - \alpha)(\lambda - \alpha(m - n + k + 1)) - (1 - \alpha)^2 (m - n + 1)$
whose largest real root gives the $A_\alpha$-spectral radius of a mixed star of order $n \ge 2$,
size $m$, and maximum out-degree $m - n + k + 1$. -/
noncomputable def mixedStarQuadPoly (n m k : ℕ) (α : ℝ) : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C α) *
    (Polynomial.X - Polynomial.C (α * ((m : ℝ) - (n : ℝ) + (k : ℝ) + 1))) -
    Polynomial.C ((1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1))

/-- Definitional expansion of `mixedStarQuadPoly`. -/
theorem mixedStarQuadPoly_def (n m k : ℕ) (α : ℝ) :
    mixedStarQuadPoly n m k α =
      (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C (α * ((m : ℝ) - (n : ℝ) + (k : ℝ) + 1))) -
        Polynomial.C ((1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1)) := by
  rfl

/-- The sharp upper bound
$\frac{1}{2}\left(\alpha n + \sqrt{\alpha^2 n^2 - 4\alpha^2(n - 1) +
4(1 - \alpha)^2(m - n + 1)}\right)$
for the $A_\alpha$-spectral radius of a mixed tree of order $n$ and size $m$. -/
noncomputable def mixedTreeUpperBound (n m : ℕ) (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (α * (n : ℝ) +
    Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 - 4 * α ^ 2 * ((n : ℝ) - 1) +
      4 * (1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1)))

/-- Definitional expansion of `mixedTreeUpperBound`. -/
theorem mixedTreeUpperBound_def (n m : ℕ) (α : ℝ) :
    mixedTreeUpperBound n m α =
      (1 / 2 : ℝ) * (α * (n : ℝ) +
        Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 - 4 * α ^ 2 * ((n : ℝ) - 1) +
          4 * (1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1))) := by
  rfl

private theorem quad_factor_roots (a b c : ℝ) (hc : 0 ≤ c) :
    let Δ := (a - b) ^ 2 + 4 * c
    let r₁ := (a + b - Real.sqrt Δ) / 2
    let r₂ := (a + b + Real.sqrt Δ) / 2
    let p : Polynomial ℝ :=
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) - Polynomial.C c
    r₁ ≤ r₂ ∧ a ≤ r₂ ∧ b ≤ r₂ ∧
      (∀ x : ℝ, p.eval x = (x - r₁) * (x - r₂)) ∧
      IsGreatest {r : ℝ | p.IsRoot r} r₂ := by
  intro Δ r₁ r₂ p
  have hΔ : 0 ≤ Δ := by positivity
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  have hsqrt_nn : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
  have hfac : ∀ x : ℝ, p.eval x = (x - r₁) * (x - r₂) := fun x ↦ by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      r₁, r₂]
    have hdiff :
        (x - (a + b - Real.sqrt Δ) / 2) * (x - (a + b + Real.sqrt Δ) / 2) =
          (x - (a + b) / 2) ^ 2 - (Real.sqrt Δ) ^ 2 / 4 := by ring
    rw [hdiff, hsq]
    dsimp only [Δ]
    ring
  have hrle : r₁ ≤ r₂ := by dsimp only [r₁, r₂]; linarith
  have h_le_of_nonpos : ∀ y : ℝ, p.eval y ≤ 0 → y ≤ r₂ := fun y hy ↦ by
    rw [hfac y] at hy
    by_contra hgt
    push Not at hgt
    have h1 : 0 < y - r₁ := by linarith
    have h2 : 0 < y - r₂ := by linarith
    nlinarith
  refine ⟨hrle, h_le_of_nonpos a (by simp [p]; linarith),
    h_le_of_nonpos b (by simp [p]; linarith), hfac, ?_, fun r hr ↦ h_le_of_nonpos r (le_of_eq hr)⟩
  change p.IsRoot r₂
  rw [Polynomial.IsRoot.def, hfac r₂]
  ring

private theorem quad_greatest_root_mono {a b₁ b₂ c r₁ r₂ : ℝ}
    (hc : 0 ≤ c) (hb : b₁ ≤ b₂)
    (hr₁ : IsGreatest
      {r : ℝ | ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b₁) -
        Polynomial.C c).IsRoot r} r₁)
    (hr₂ : IsGreatest
      {r : ℝ | ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b₂) -
        Polynomial.C c).IsRoot r} r₂) :
    r₁ ≤ r₂ := by
  obtain ⟨_, ha₁, _, _, hgr₁⟩ := quad_factor_roots a b₁ c hc
  obtain ⟨hr2_lo, _, _, hfac₂, hgr₂⟩ := quad_factor_roots a b₂ c hc
  have heq₁ : r₁ = (a + b₁ + Real.sqrt ((a - b₁) ^ 2 + 4 * c)) / 2 := hr₁.unique hgr₁
  have heq₂ : r₂ = (a + b₂ + Real.sqrt ((a - b₂) ^ 2 + 4 * c)) / 2 := hr₂.unique hgr₂
  have har₁ : a ≤ r₁ := heq₁ ▸ ha₁
  have hp₁ : (r₁ - a) * (r₁ - b₁) - c = 0 := by simpa [Polynomial.IsRoot.def] using hr₁.1
  have hp₂ :
      (((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b₂) -
        Polynomial.C c).eval r₁) ≤ 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    nlinarith
  rw [hfac₂ r₁] at hp₂
  rw [heq₂]
  by_contra hgt
  push Not at hgt
  have hpos1 : 0 < r₁ - (a + b₂ - Real.sqrt ((a - b₂) ^ 2 + 4 * c)) / 2 := by linarith
  have hpos2 : 0 < r₁ - (a + b₂ + Real.sqrt ((a - b₂) ^ 2 + 4 * c)) / 2 := by linarith
  nlinarith

private theorem isGreatest_root_mixedStarQuadPoly_top {n m : ℕ}
    (hm_lo : n - 1 ≤ m) (hm_hi : m ≤ 2 * n - 2) (hn : 1 ≤ n) (α : ℝ) :
    IsGreatest
      {r : ℝ | (mixedStarQuadPoly n m (2 * n - m - 2) α).IsRoot r}
      (mixedTreeUpperBound n m α) := by
  have hm_ge : (0 : ℝ) ≤ (m : ℝ) - (n : ℝ) + 1 := by
    have h1 : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ m + 1)
    linarith
  have hk_cast : ((2 * n - m - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - (m : ℝ) - 2 := by
    have hle1 : m ≤ 2 * n := by omega
    have hle2 : 2 ≤ 2 * n - m := by omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_ofNat]
  have hpoly : mixedStarQuadPoly n m (2 * n - m - 2) α =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (α * ((n : ℝ) - 1))) -
        Polynomial.C ((1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1)) := by
    rw [mixedStarQuadPoly_def, hk_cast]
    congr 2; congr 1; congr 1; ring
  have hc : 0 ≤ (1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1) := by positivity
  obtain ⟨_, _, _, _, hgr⟩ :=
    quad_factor_roots α (α * ((n : ℝ) - 1)) ((1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1)) hc
  rw [hpoly]
  have hrad_eq :
      (α + α * ((n : ℝ) - 1) +
        Real.sqrt ((α - α * ((n : ℝ) - 1)) ^ 2 +
          4 * ((1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1)))) / 2 =
        mixedTreeUpperBound n m α := by
    rw [mixedTreeUpperBound_def]
    have hdisc :
        (α - α * ((n : ℝ) - 1)) ^ 2 + 4 * ((1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1)) =
          α ^ 2 * (n : ℝ) ^ 2 - 4 * α ^ 2 * ((n : ℝ) - 1) +
            4 * (1 - α) ^ 2 * ((m : ℝ) - (n : ℝ) + 1) := by ring
    rw [hdisc]; ring
  rwa [hrad_eq] at hgr

end QuadraticFormula

/-! ### 2. Mixed-star equitable partition and spectral-radius quadratic -/

section MixedStarSpectralRadius

variable {V : Type*}

private def starPart [DecidableEq V] (S : MixedGraph V)
    [DecidableRel S.digon.Adj] [DecidableRel S.arc] (c v : V) : Fin 4 :=
  if v = c then 0
  else if S.digon.Adj c v then 1
  else if S.arc c v then 2
  else 3

private def starQuotientMatrix (u₀ k : ℕ) (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => α * ((u₀ : ℝ) + (k : ℝ))
    | 0, 1 => (1 - α) * (u₀ : ℝ)
    | 0, 2 => (1 - α) * (k : ℝ)
    | 1, 0 => 1 - α
    | 1, 1 => α
    | 3, 0 => 1 - α
    | 3, 3 => α
    | _, _ => 0

private theorem starQuotientMatrix_nonneg (u₀ k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (i j : Fin 4) :
    0 ≤ starQuotientMatrix u₀ k α i j := by
  have h1α : 0 ≤ 1 - α := by linarith
  fin_cases i <;> fin_cases j <;> simp only [starQuotientMatrix, Matrix.of_apply] <;> positivity

private theorem charpoly_submatrix_equiv_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (M.submatrix e e).charpoly = M.charpoly := by
  have hre : M.submatrix e e = M.reindex e.symm e.symm := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hre, Matrix.charpoly_reindex]

private theorem charpoly_split_upper_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P]
    (hzero : ∀ i j : ι, ¬ P i → P j → M i j = 0) :
    M.charpoly =
      (M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val).charpoly *
        (M.submatrix (Subtype.val : {x // ¬ P x} → ι) Subtype.val).charpoly := by
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ ι := Equiv.sumCompl P
  rw [← charpoly_submatrix_equiv_aux M e]
  have hblk : M.submatrix e e =
      Matrix.fromBlocks
        (M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val)
        (M.submatrix (Subtype.val : {x // P x} → ι) (Subtype.val : {x // ¬ P x} → ι))
        0
        (M.submatrix (Subtype.val : {x // ¬ P x} → ι) Subtype.val) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · rfl
    · rfl
    · simp [e, hzero x.1 y.1 x.2 y.2]
    · rfl
  rw [hblk, charpoly_fromBlocks_upper]

private theorem charpoly_split_lower_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P]
    (hzero : ∀ i j : ι, P i → ¬ P j → M i j = 0) :
    M.charpoly =
      (M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val).charpoly *
        (M.submatrix (Subtype.val : {x // ¬ P x} → ι) Subtype.val).charpoly := by
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ ι := Equiv.sumCompl P
  rw [← charpoly_submatrix_equiv_aux M e]
  have hblk : M.submatrix e e =
      Matrix.fromBlocks
        (M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val)
        0
        (M.submatrix (Subtype.val : {x // ¬ P x} → ι) (Subtype.val : {x // P x} → ι))
        (M.submatrix (Subtype.val : {x // ¬ P x} → ι) Subtype.val) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · rfl
    · simp [e, hzero x.1 y.1 x.2 y.2]
    · rfl
    · rfl
  rw [hblk, charpoly_fromBlocks_lower]

private theorem charpoly_isEmpty_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (M : Matrix ι ι ℝ) :
    M.charpoly = 1 := by
  rw [Matrix.charpoly, Matrix.det_isEmpty]

private theorem charpoly_unique_eq_X_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a : ι) (huniq : ∀ x : ι, x = a) :
    M.charpoly = Polynomial.X - Polynomial.C (M a a) := by
  let e : Fin 1 ≃ ι :=
    { toFun := fun _ ↦ a
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun x ↦ (huniq x).symm }
  rw [← charpoly_submatrix_equiv_aux M e, Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix, e]

private theorem starQuotient_submatrix_charpoly (u₀ k : ℕ) (α : ℝ)
    (I : Set (Fin 4)) [Fintype ↥I] [DecidablePred (· ∈ I)]
    (h0 : (0 : Fin 4) ∈ I) (h1 : (1 : Fin 4) ∈ I) :
    let Q := (starQuotientMatrix u₀ k α).submatrix (Subtype.val : ↥I → Fin 4) Subtype.val
    let quad : Polynomial ℝ :=
      (Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C (α * ((u₀ : ℝ) + (k : ℝ)))) -
        Polynomial.C ((1 - α) ^ 2 * (u₀ : ℝ))
    Q.charpoly =
      quad * (if (3 : Fin 4) ∈ I then Polynomial.X - Polynomial.C α else 1) *
        (if (2 : Fin 4) ∈ I then Polynomial.X else 1) := by
  classical
  intro Q quad
  have hzero2 : ∀ i j : ↥I, ¬ (i.1 ≠ (2 : Fin 4)) → j.1 ≠ (2 : Fin 4) → Q i j = 0 := by
    intro i ⟨j, _⟩ hi _
    have hi2 : i.1 = 2 := by simpa using hi
    change starQuotientMatrix u₀ k α i.1 j = 0
    rw [hi2]
    fin_cases j <;> rfl
  rw [charpoly_split_upper_pred Q (fun i : ↥I ↦ i.1 ≠ 2) hzero2]
  have h2fac :
      (Q.submatrix (Subtype.val : {i : ↥I // ¬ i.1 ≠ 2} → ↥I) Subtype.val).charpoly =
        if (2 : Fin 4) ∈ I then Polynomial.X else 1 := by
    by_cases h2 : (2 : Fin 4) ∈ I
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
      let a2 : {i : ↥I // ¬ i.1 ≠ 2} := ⟨⟨2, h2⟩, by simp⟩
      have huniq : ∀ x : {i : ↥I // ¬ i.1 ≠ 2}, x = a2 := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; simpa [a2] using x.2
      rw [charpoly_unique_eq_X_sub _ a2 huniq]
      have hval : starQuotientMatrix u₀ k α 2 2 = 0 := rfl
      change Polynomial.X - Polynomial.C (starQuotientMatrix u₀ k α 2 2) = Polynomial.X
      rw [hval, map_zero, sub_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
      have : IsEmpty {i : ↥I // ¬ i.1 ≠ 2} := ⟨fun x ↦ by
        have hx2 : x.1.1 = 2 := by simpa using x.2
        exact h2 (hx2 ▸ x.1.2)⟩
      exact charpoly_isEmpty_eq_one _
  rw [h2fac]
  congr 1
  let Q1 := Q.submatrix (Subtype.val : {i : ↥I // i.1 ≠ 2} → ↥I)
    (Subtype.val : {i : ↥I // i.1 ≠ 2} → ↥I)
  have hzero3 :
      ∀ i j : {i : ↥I // i.1 ≠ 2}, i.1.1 ≠ 3 → ¬ (j.1.1 ≠ 3) → Q1 i j = 0 := by
    intro i j hi hj
    have hj3 : j.1.1 = 3 := by simpa using hj
    change starQuotientMatrix u₀ k α i.1.1 j.1.1 = 0
    rw [hj3]
    have hi_cases : i.1.1 = 0 ∨ i.1.1 = 1 ∨ i.1.1 = 2 := by omega
    rcases hi_cases with h | h | h <;> rw [h] <;> rfl
  change Q1.charpoly = _
  rw [charpoly_split_lower_pred Q1 (fun i : {i : ↥I // i.1 ≠ 2} ↦ i.1.1 ≠ 3) hzero3]
  have h3fac :
      (Q1.submatrix (Subtype.val : {i : {i : ↥I // i.1 ≠ 2} // ¬ i.1.1 ≠ 3} → _)
        Subtype.val).charpoly =
        if (3 : Fin 4) ∈ I then Polynomial.X - Polynomial.C α else 1 := by
    by_cases h3 : (3 : Fin 4) ∈ I
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h3).elim]
      let a3 : {i : {i : ↥I // i.1 ≠ 2} // ¬ i.1.1 ≠ 3} :=
        ⟨⟨⟨3, h3⟩, show (3 : Fin 4) ≠ 2 by decide⟩, by simp⟩
      have huniq : ∀ x : {i : {i : ↥I // i.1 ≠ 2} // ¬ i.1.1 ≠ 3}, x = a3 := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simpa [a3] using x.2
      rw [charpoly_unique_eq_X_sub _ a3 huniq]
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
      have : IsEmpty {i : {i : ↥I // i.1 ≠ 2} // ¬ i.1.1 ≠ 3} := ⟨fun x ↦ by
        have hx3 : x.1.1.1 = 3 := by simpa using x.2
        exact h3 (hx3 ▸ x.1.1.2)⟩
      exact charpoly_isEmpty_eq_one _
  rw [h3fac]
  congr 1
  let e01 : Fin 2 ≃ {i : {i : ↥I // i.1 ≠ 2} // i.1.1 ≠ 3} :=
    { toFun := fun t ↦
        if t = 0 then
          ⟨⟨⟨0, h0⟩, show (0 : Fin 4) ≠ 2 by decide⟩, show (0 : Fin 4) ≠ 3 by decide⟩
        else
          ⟨⟨⟨1, h1⟩, show (1 : Fin 4) ≠ 2 by decide⟩, show (1 : Fin 4) ≠ 3 by decide⟩
      invFun := fun x ↦ if x.1.1.1 = 0 then 0 else 1
      left_inv := fun t ↦ by fin_cases t <;> rfl
      right_inv := fun x ↦ by
        have hx01 : x.1.1.1 = 0 ∨ x.1.1.1 = 1 := by
          have hne2 := x.1.2
          have hne3 := x.2
          omega
        rcases hx01 with hx | hx <;>
          (apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp [hx]) }
  rw [← charpoly_submatrix_equiv_aux _ e01, Matrix.charpoly, Matrix.det_fin_two]
  have h00 :
      ((Q1.submatrix Subtype.val Subtype.val).submatrix e01 e01) 0 0 =
        α * ((u₀ : ℝ) + (k : ℝ)) := rfl
  have h01 :
      ((Q1.submatrix Subtype.val Subtype.val).submatrix e01 e01) 0 1 = (1 - α) * (u₀ : ℝ) := rfl
  have h10 :
      ((Q1.submatrix Subtype.val Subtype.val).submatrix e01 e01) 1 0 = 1 - α := rfl
  have h11 :
      ((Q1.submatrix Subtype.val Subtype.val).submatrix e01 e01) 1 1 = α := rfl
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), h00, h01, h10, h11]
  simp only [quad, map_mul, map_pow]
  ring

private theorem mixedStar_digonCount_eq_center [Fintype V]
    {S : MixedGraph V} [DecidableRel S.digon.Adj]
    {c : V} (hc : ∀ u v : V, S.underlyingGraph.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) :
    S.digonCount = S.digonDegree c := by
  classical
  have hdeg_other : ∀ v : V, v ≠ c →
      S.digon.degree v = if S.digon.Adj c v then 1 else 0 := by
    intro v hvc
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hcv : S.digon.Adj c v
    · simp only [hcv, ↓reduceIte]
      have hset : S.digon.neighborFinset v = {c} := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hvw
          rcases (hc v w).mp (Or.inl hvw) with ⟨hvc', _⟩ | ⟨hwc, _⟩
          · exact (hvc hvc').elim
          · exact hwc
        · rintro rfl; exact hcv.symm
      rw [hset, Finset.card_singleton]
    · simp only [hcv, ↓reduceIte]
      have hset : S.digon.neighborFinset v = ∅ := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        intro hvw
        rcases (hc v w).mp (Or.inl hvw) with ⟨hvc', _⟩ | ⟨rfl, _⟩
        · exact hvc hvc'
        · exact hcv hvw.symm
      rw [hset, Finset.card_empty]
  have hsum : ∑ v : V, S.digon.degree v = 2 * S.digonCount := by
    rw [MixedGraph.digonCount_def, MixedGraph.digonFinset_def]
    exact SimpleGraph.sum_degrees_eq_twice_card_edges S.digon
  have hsplit : ∑ v : V, S.digon.degree v =
      S.digon.degree c + ∑ v ∈ Finset.univ.erase c, S.digon.degree v :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ S.digon.degree v) (Finset.mem_univ c)).symm
  have herase : ∑ v ∈ Finset.univ.erase c, S.digon.degree v = S.digon.degree c := by
    have hcongr : ∑ v ∈ Finset.univ.erase c, S.digon.degree v =
        ∑ v ∈ Finset.univ.erase c, (if S.digon.Adj c v then 1 else 0) :=
      Finset.sum_congr rfl fun v hv ↦ hdeg_other v (Finset.mem_erase.mp hv).1
    rw [hcongr, ← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne.symm, h⟩⟩
  rw [MixedGraph.digonDegree_def]
  omega

private theorem mixedStar_outDeg_leaf [Fintype V]
    {S : MixedGraph V} [DecidableRel S.digon.Adj] [DecidableRel S.arc]
    {c : V} (hc : ∀ u v : V, S.underlyingGraph.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c))
    {v : V} (hvc : v ≠ c) :
    outDeg S v = if S.toDigraph.Adj v c then 1 else 0 := by
  classical
  rw [outDeg_def]
  have hsub : ∀ w : V, w ∈ outNeighbors S v → w = c := by
    intro w hw
    have hadj : S.toDigraph.Adj v w := (mem_outNeighbors S v w).mp hw
    have hu : S.underlyingGraph.Adj v w :=
      ((MixedGraph.toDigraph_adj S v w).mp hadj).elim Or.inl (Or.inr ∘ Or.inl)
    rcases (hc v w).mp hu with ⟨hvc', _⟩ | ⟨hwc, _⟩
    · exact (hvc hvc').elim
    · exact hwc
  by_cases hvc_adj : S.toDigraph.Adj v c
  · simp only [hvc_adj, ↓reduceIte]
    have hset : outNeighbors S v = {c} := by
      ext w
      simp only [Finset.mem_singleton]
      exact ⟨hsub w, fun h ↦ h ▸ (mem_outNeighbors S v c).mpr hvc_adj⟩
    rw [hset, Finset.card_singleton]
  · simp only [hvc_adj, ↓reduceIte]
    have hset : outNeighbors S v = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      have hwc := hsub w hw
      subst hwc
      exact hvc_adj ((mem_outNeighbors S v w).mp hw)
    rw [hset, Finset.card_empty]

private theorem star_leaf_sum_eq_zero [Fintype V] [DecidableEq V]
    {S : MixedGraph V} [DecidableRel S.digon.Adj] [DecidableRel S.arc]
    {c : V} (hc : ∀ u v : V, S.underlyingGraph.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c))
    (α : ℝ) {i : V} (hic : i ≠ c) {s : Finset V}
    (hs : ∀ j ∈ s, j ≠ c ∧ j ≠ i) :
    ∑ j ∈ s, aAlphaMatrix S α i j = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  obtain ⟨hjc, hji⟩ := hs j hj
  rw [aAlphaMatrix_apply_ne S α hji.symm]
  refine ite_eq_right_iff.mpr fun hdir ↦ ?_
  have hu : S.underlyingGraph.Adj i j :=
    ((MixedGraph.toDigraph_adj S i j).mp hdir).elim Or.inl (Or.inr ∘ Or.inl)
  rcases (hc i j).mp hu with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact (hic h1).elim
  · exact (hjc h2).elim

private theorem mixedStar_isEquitablePartition [Fintype V] [DecidableEq V]
    {S : MixedGraph V} [DecidableRel S.digon.Adj] [DecidableRel S.arc]
    {c : V} (hc : ∀ u v : V, S.underlyingGraph.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c))
    (α : ℝ) :
    let I := Set.range (starPart S c)
    let π : V → ↥I := fun v ↦ ⟨starPart S c v, v, rfl⟩
    let Q := (starQuotientMatrix (S.digonDegree c) (S.outArcDegree c) α).submatrix
      (Subtype.val : ↥I → Fin 4) Subtype.val
    Matrix.IsEquitablePartition π Q (aAlphaMatrix S α) := by
  classical
  intro I π Q
  rw [Matrix.isEquitablePartition_iff]
  intro i b
  have hfilt : Finset.univ.filter (fun j : V ↦ π j = b) =
      Finset.univ.filter (fun j : V ↦ starPart S c j = b.1) := by
    ext j; simp [π, Subtype.ext_iff]
  rw [hfilt]
  change ∑ j ∈ Finset.univ.filter (fun j : V ↦ starPart S c j = b.1), aAlphaMatrix S α i j =
    starQuotientMatrix (S.digonDegree c) (S.outArcDegree c) α (starPart S c i) b.1
  have hfib0 : Finset.univ.filter (fun j : V ↦ starPart S c j = 0) = {c} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, starPart]
    by_cases h1 : j = c
    · simp [h1]
    · by_cases h2 : S.digon.Adj c j
      · simp [h1, h2]
      · by_cases h3 : S.arc c j <;> simp [h1, h2, h3]
  have hfib1 : Finset.univ.filter (fun j : V ↦ starPart S c j = 1) = S.digon.neighborFinset c := by
    ext j
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_univ, true_and, starPart]
    by_cases h1 : j = c
    · subst h1; simp
    · by_cases h2 : S.digon.Adj c j
      · simp [h1, h2]
      · by_cases h3 : S.arc c j <;> simp [h1, h2, h3]
  have hfib2 : Finset.univ.filter (fun j : V ↦ starPart S c j = 2) =
      Finset.univ.filter (S.arc c) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, starPart]
    by_cases h1 : j = c
    · subst h1; simp
    · by_cases h2 : S.digon.Adj c j
      · simp [h1, h2, fun ha ↦ S.disjoint_digon_arc h2 ha]
      · by_cases h3 : S.arc c j <;> simp [h1, h2, h3]
  have hfib3_mem : ∀ j : V, starPart S c j = 3 ↔ S.arc j c := fun j ↦ by
    simp only [starPart]
    by_cases h1 : j = c
    · subst h1; simp
    · by_cases h2 : S.digon.Adj c j
      · simp [h1, h2, fun ha ↦ S.disjoint_digon_arc h2.symm ha]
      · by_cases h3 : S.arc c j
        · simp [h1, h2, h3, S.arc_asymm h3]
        · have hu : S.underlyingGraph.Adj c j := (hc c j).mpr (Or.inl ⟨rfl, h1⟩)
          rcases (MixedGraph.underlyingGraph_adj S c j).mp hu with hd | ha1 | ha2
          · exact (h2 hd).elim
          · exact (h3 ha1).elim
          · simp [h1, h2, h3, ha2]
  have hbi : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := by omega
  by_cases hic : i = c
  · subst hic
    have hpi : starPart S i i = 0 := by simp [starPart]
    rw [hpi]
    rcases hbi with hb | hb | hb | hb <;> rw [hb]
    · rw [hfib0, Finset.sum_singleton, aAlphaMatrix_apply_self,
        outDeg_eq_digonDegree_add_outArcDegree]
      push_cast; rfl
    · rw [hfib1]
      have hterm : ∀ j ∈ S.digon.neighborFinset i, aAlphaMatrix S α i j = 1 - α := fun j hj ↦ by
        have hdig : S.digon.Adj i j := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
        rw [aAlphaMatrix_apply_ne S α hdig.ne]
        simp [MixedGraph.toDigraph_adj, hdig]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        SimpleGraph.card_neighborFinset_eq_degree, ← MixedGraph.digonDegree_def]
      change (S.digonDegree i : ℝ) * (1 - α) = (1 - α) * (S.digonDegree i : ℝ)
      ring
    · rw [hfib2]
      have hterm : ∀ j ∈ Finset.univ.filter (S.arc i), aAlphaMatrix S α i j = 1 - α :=
        fun j hj ↦ by
          have harc : S.arc i j := (Finset.mem_filter.mp hj).2
          have hij : i ≠ j := fun h ↦ S.arc_irrefl i (h ▸ harc)
          rw [aAlphaMatrix_apply_ne S α hij]
          simp [MixedGraph.toDigraph_adj, harc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← MixedGraph.outArcDegree_def]
      change (S.outArcDegree i : ℝ) * (1 - α) = (1 - α) * (S.outArcDegree i : ℝ)
      ring
    · refine (Finset.sum_eq_zero fun j hj ↦ ?_).trans rfl
      have harc : S.arc j i := (hfib3_mem j).mp (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := fun h ↦ S.arc_irrefl i (h ▸ harc)
      rw [aAlphaMatrix_apply_ne S α hij]
      refine ite_eq_right_iff.mpr fun hdir ↦ ?_
      rcases (MixedGraph.toDigraph_adj S i j).mp hdir with hd | ha
      · exact (S.disjoint_digon_arc hd.symm harc).elim
      · exact (S.arc_asymm harc ha).elim
  · by_cases hidig : S.digon.Adj c i
    · have hpi : starPart S c i = 1 := by simp [starPart, hic, hidig]
      rw [hpi]
      have hout_i : outDeg S i = 1 := by
        rw [mixedStar_outDeg_leaf hc hic]
        simp [MixedGraph.toDigraph_adj, hidig.symm]
      rcases hbi with hb | hb | hb | hb <;> rw [hb]
      · rw [hfib0, Finset.sum_singleton, aAlphaMatrix_apply_ne S α hic]
        simp [MixedGraph.toDigraph_adj, hidig.symm, starQuotientMatrix]
      · rw [hfib1]
        have hi_mem : i ∈ S.digon.neighborFinset c :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hidig
        rw [← Finset.add_sum_erase _ _ hi_mem, aAlphaMatrix_apply_self, hout_i, Nat.cast_one,
          mul_one, star_leaf_sum_eq_zero hc α hic fun j hj ↦
            ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hj).2).ne.symm,
             (Finset.mem_erase.mp hj).1⟩, add_zero]
        rfl
      · rw [hfib2]
        exact (star_leaf_sum_eq_zero hc α hic fun j hj ↦
          let harc : S.arc c j := (Finset.mem_filter.mp hj).2
          ⟨fun h ↦ S.arc_irrefl c (h ▸ harc),
           fun h ↦ S.disjoint_digon_arc hidig (h ▸ harc)⟩).trans rfl
      · exact (star_leaf_sum_eq_zero hc α hic fun j hj ↦
          let harc : S.arc j c := (hfib3_mem j).mp (Finset.mem_filter.mp hj).2
          ⟨fun h ↦ S.arc_irrefl c (h ▸ harc),
           fun h ↦ S.disjoint_digon_arc hidig.symm (h ▸ harc)⟩).trans rfl
    · by_cases hiarc : S.arc c i
      · have hpi : starPart S c i = 2 := by simp [starPart, hic, hidig, hiarc]
        rw [hpi]
        have hno_ic : ¬ S.toDigraph.Adj i c := fun hdir ↦
          ((MixedGraph.toDigraph_adj S i c).mp hdir).elim
            (fun hd ↦ hidig hd.symm) (fun ha ↦ S.arc_asymm hiarc ha)
        have hout_i : outDeg S i = 0 := by
          rw [mixedStar_outDeg_leaf hc hic, ite_eq_right_iff.mpr fun h ↦ (hno_ic h).elim]
        have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : V ↦ starPart S c j = b.1),
            aAlphaMatrix S α i j = 0 := Finset.sum_eq_zero fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; rw [aAlphaMatrix_apply_self, hout_i, Nat.cast_zero, mul_zero]
          · rw [aAlphaMatrix_apply_ne S α hij]
            refine ite_eq_right_iff.mpr fun hdir ↦ ?_
            by_cases hjc : j = c
            · exact (hno_ic (hjc ▸ hdir)).elim
            · have hu : S.underlyingGraph.Adj i j :=
                ((MixedGraph.toDigraph_adj S i j).mp hdir).elim Or.inl (Or.inr ∘ Or.inl)
              rcases (hc i j).mp hu with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact (hic h1).elim
              · exact (hjc h2).elim
        rw [hsum0]
        rcases hbi with hb | hb | hb | hb <;> rw [hb] <;> rfl
      · have hpi : starPart S c i = 3 := by simp [starPart, hic, hidig, hiarc]
        have hi_in : S.arc i c := (hfib3_mem i).mp hpi
        rw [hpi]
        have hout_i : outDeg S i = 1 := by
          rw [mixedStar_outDeg_leaf hc hic]
          simp [MixedGraph.toDigraph_adj, hi_in]
        rcases hbi with hb | hb | hb | hb <;> rw [hb]
        · rw [hfib0, Finset.sum_singleton, aAlphaMatrix_apply_ne S α hic]
          simp [MixedGraph.toDigraph_adj, hi_in, starQuotientMatrix]
        · rw [hfib1]
          exact (star_leaf_sum_eq_zero hc α hic fun j hj ↦
            let hdig : S.digon.Adj c j := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
            ⟨hdig.ne.symm, fun h ↦ hidig (h ▸ hdig)⟩).trans rfl
        · rw [hfib2]
          exact (star_leaf_sum_eq_zero hc α hic fun j hj ↦
            let harc : S.arc c j := (Finset.mem_filter.mp hj).2
            ⟨fun h ↦ S.arc_irrefl c (h ▸ harc), fun h ↦ hiarc (h ▸ harc)⟩).trans rfl
        · have hi_mem : i ∈ Finset.univ.filter (fun j : V ↦ starPart S c j = 3) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩
          rw [← Finset.add_sum_erase _ _ hi_mem, aAlphaMatrix_apply_self, hout_i, Nat.cast_one,
            mul_one, star_leaf_sum_eq_zero hc α hic fun j hj ↦
              let harc : S.arc j c :=
                (hfib3_mem j).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
              ⟨fun h ↦ S.arc_irrefl c (h ▸ harc), (Finset.mem_erase.mp hj).1⟩, add_zero]
          rfl

/-- For a mixed star $S$ of order $n \ge 2$, size $m$, and maximum out-degree $m - n + k + 1$
and $\alpha \in [0, 1]$, the $A_\alpha$-spectral radius $\rho_\alpha(S)$ is the greatest real
root of the quadratic polynomial
$(\lambda - \alpha)(\lambda - \alpha(m - n + k + 1)) - (1 - \alpha)^2(m - n + 1)$.
(Note that $k \le 2n - m - 2$ holds automatically since every vertex has out-degree at most
$n - 1$.) -/
theorem proposition_p3_3_isGreatest_root [Fintype V] [DecidableEq V]
    {S : MixedGraph V} [DecidableRel S.digon.Adj] [DecidableRel S.arc]
    (hS : IsMixedStar S) (hn : 2 ≤ Fintype.card V)
    {k : ℕ} (hmax : maxOutDeg S + Fintype.card V = mixedSize S + k + 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsGreatest
      {r : ℝ | (mixedStarQuadPoly (Fintype.card V) (mixedSize S) k α).IsRoot r}
      (aAlphaRadius S α) := by
  classical
  have hT : IsMixedTree S := ((isMixedStar_iff S).mp hS).1
  have hid := hT.size_identities
  have hcast_u0 : ((S.digonCount : ℕ) : ℝ) = (mixedSize S : ℝ) - (Fintype.card V : ℝ) + 1 := by
    have h1' : (S.digonCount : ℝ) + (Fintype.card V : ℝ) = (mixedSize S : ℝ) + 1 := by
      exact_mod_cast (by omega : S.digonCount + Fintype.card V = mixedSize S + 1)
    linarith
  have hcast_max :
      (maxOutDeg S : ℝ) = (mixedSize S : ℝ) - (Fintype.card V : ℝ) + (k : ℝ) + 1 := by
    have h1' : (maxOutDeg S : ℝ) + (Fintype.card V : ℝ) = (mixedSize S : ℝ) + (k : ℝ) + 1 := by
      exact_mod_cast hmax
    linarith
  by_cases hdig0 : S.digonCount = 0
  · have hm_eq : mixedSize S = Fintype.card V - 1 := by omega
    have hrad := (aAlphaRadius_of_mixedSize_eq_pred hT hm_eq hα0 hα1).1
    have hmax_pos : 1 ≤ maxOutDeg S := by
      have hsum : ∑ u : V, outDeg S u = mixedSize S := sum_outDeg_eq_mixedSize S
      by_contra h0
      have hall0 : ∀ u : V, outDeg S u = 0 := fun u ↦ by
        have := outDeg_le_maxOutDeg S u; omega
      have hsum0 : ∑ u : V, outDeg S u = 0 := Finset.sum_eq_zero fun u _ ↦ hall0 u
      omega
    have hpoly : mixedStarQuadPoly (Fintype.card V) (mixedSize S) k α =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (α * (maxOutDeg S : ℝ))) :=
      by
      rw [mixedStarQuadPoly_def, ← hcast_max, ← hcast_u0, hdig0, Nat.cast_zero, mul_zero,
        map_zero, sub_zero]
    rw [hpoly, hrad]
    refine ⟨?_, ?_⟩
    · change ((Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C (α * (maxOutDeg S : ℝ)))).IsRoot (α * (maxOutDeg S : ℝ))
      simp [Polynomial.IsRoot.def]
    · intro r hr
      change ((Polynomial.X - Polynomial.C α) *
        (Polynomial.X - Polynomial.C (α * (maxOutDeg S : ℝ)))).IsRoot r at hr
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
      rcases hr with rfl | rfl
      · have h1 : (1 : ℝ) ≤ (maxOutDeg S : ℝ) := by exact_mod_cast hmax_pos
        nlinarith
      · exact le_rfl
  · have hdig_pos : 1 ≤ S.digonCount := Nat.pos_of_ne_zero hdig0
    obtain ⟨_, c, hc⟩ := isMixedStar_iff_exists_center.mp hS
    have hdig_c : S.digonDegree c = S.digonCount := (mixedStar_digonCount_eq_center hc).symm
    have hout_c_eq_max : outDeg S c = maxOutDeg S := by
      refine le_antisymm (outDeg_le_maxOutDeg S c) ?_
      rw [maxOutDeg_le_iff]
      intro v
      by_cases hvc : v = c
      · subst hvc; exact le_rfl
      · rw [mixedStar_outDeg_leaf hc hvc, outDeg_eq_digonDegree_add_outArcDegree, hdig_c]
        split_ifs <;> omega
    have hout_arc : S.outArcDegree c = k := by
      have h1 := outDeg_eq_digonDegree_add_outArcDegree S c; omega
    let I := Set.range (starPart S c)
    let π : V → ↥I := fun v ↦ ⟨starPart S c v, v, rfl⟩
    have hπ_surj : Function.Surjective π := fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩
    let Q := (starQuotientMatrix (S.digonDegree c) (S.outArcDegree c) α).submatrix
      (Subtype.val : ↥I → Fin 4) (Subtype.val : ↥I → Fin 4)
    have heq_part : Matrix.IsEquitablePartition π Q (aAlphaMatrix S α) :=
      mixedStar_isEquitablePartition hc α
    have hrad_eq : aAlphaRadius S α = Q.perronRoot := by
      rw [aAlphaRadius_def]
      exact equitableQuotient_perronRoot_eq hπ_surj heq_part (aAlphaMatrix_nonneg S hα0 hα1)
    have h0I : (0 : Fin 4) ∈ I := ⟨c, by simp [starPart]⟩
    have h1I : (1 : Fin 4) ∈ I := by
      have hne : (S.digon.neighborFinset c).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h0 : S.digonDegree c = 0 := by
          rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree, hemp,
            Finset.card_empty]
        omega
      obtain ⟨w, hw⟩ := hne
      have hcw : S.digon.Adj c w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      exact ⟨w, by simp [starPart, hcw.ne.symm, hcw]⟩
    have hI_ne : Nonempty ↥I := ⟨⟨0, h0I⟩⟩
    have hQ_nn : ∀ i j : ↥I, 0 ≤ Q i j := fun i j ↦
      starQuotientMatrix_nonneg (S.digonDegree c) (S.outArcDegree c) hα0 hα1 i.1 j.1
    have hQ_gr : IsGreatest {r : ℝ | Q.charpoly.IsRoot r} Q.perronRoot :=
      Matrix.isGreatest_isRoot_charpoly_perronRoot hQ_nn
    have hQ_char := starQuotient_submatrix_charpoly (S.digonDegree c) (S.outArcDegree c) α I
      h0I h1I
    have hquad_eq :
        (Polynomial.X - Polynomial.C α) *
          (Polynomial.X - Polynomial.C (α * ((S.digonDegree c : ℝ) + (S.outArcDegree c : ℝ)))) -
          Polynomial.C ((1 - α) ^ 2 * (S.digonDegree c : ℝ)) =
          mixedStarQuadPoly (Fintype.card V) (mixedSize S) k α := by
      rw [mixedStarQuadPoly_def, hdig_c, hout_arc, hcast_u0]
      congr 2
      congr 1; congr 1; ring
    have hc_nn : 0 ≤ (1 - α) ^ 2 * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + 1) := by
      rw [← hcast_u0]; positivity
    obtain ⟨_, hα_le_r, _, _, hgr_quad⟩ := quad_factor_roots α
      (α * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + (k : ℝ) + 1))
      ((1 - α) ^ 2 * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + 1)) hc_nn
    let rStar := (α + α * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + (k : ℝ) + 1) +
      Real.sqrt ((α - α * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + (k : ℝ) + 1)) ^ 2 +
        4 * ((1 - α) ^ 2 * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + 1)))) / 2
    have hgr_Q2 : IsGreatest {r : ℝ | Q.charpoly.IsRoot r} rStar := by
      refine ⟨?_, ?_⟩
      · change Q.charpoly.IsRoot rStar
        rw [hQ_char, hquad_eq, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_mul]
        have hr0 : (mixedStarQuadPoly (Fintype.card V) (mixedSize S) k α).eval rStar = 0 :=
          hgr_quad.1
        rw [hr0, zero_mul, zero_mul]
      · intro r hr
        change Q.charpoly.IsRoot r at hr
        rw [hQ_char, hquad_eq, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_mul,
          mul_eq_zero, mul_eq_zero] at hr
        rcases hr with (hq | h3) | h2
        · exact hgr_quad.2 hq
        · split_ifs at h3
          · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              sub_eq_zero] at h3
            exact h3 ▸ hα_le_r
          · simp at h3
        · split_ifs at h2
          · simp only [Polynomial.eval_X] at h2
            rw [h2]; exact hα0.trans hα_le_r
          · simp at h2
    rw [hrad_eq, hQ_gr.unique hgr_Q2]
    exact hgr_quad

/-- Closed-form quadratic root expression for the $A_\alpha$-spectral radius of a mixed star of
order $n \ge 2$, size $m$, and maximum out-degree $m - n + k + 1$. -/
theorem proposition_p3_3_eq_max_root [Fintype V] [DecidableEq V]
    {S : MixedGraph V} [DecidableRel S.digon.Adj] [DecidableRel S.arc]
    (hS : IsMixedStar S) (hn : 2 ≤ Fintype.card V)
    {k : ℕ} (hmax : maxOutDeg S + Fintype.card V = mixedSize S + k + 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius S α =
      (α + α * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + (k : ℝ) + 1) +
        Real.sqrt ((α - α * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + (k : ℝ) + 1)) ^ 2 +
          4 * ((1 - α) ^ 2 * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + 1)))) / 2 := by
  have hid := ((isMixedStar_iff S).mp hS).1.size_identities
  have hc_nn : 0 ≤ (1 - α) ^ 2 * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + 1) := by
    have h1' : (Fintype.card V : ℝ) ≤ (mixedSize S : ℝ) + 1 := by
      exact_mod_cast (by omega : Fintype.card V ≤ mixedSize S + 1)
    have h2 : (0 : ℝ) ≤ (mixedSize S : ℝ) - (Fintype.card V : ℝ) + 1 := by linarith
    positivity
  obtain ⟨_, _, _, _, hgr_f⟩ := quad_factor_roots α
    (α * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + (k : ℝ) + 1))
    ((1 - α) ^ 2 * ((mixedSize S : ℝ) - (Fintype.card V : ℝ) + 1)) hc_nn
  exact (proposition_p3_3_isGreatest_root hS hn hmax hα0 hα1).unique hgr_f

end MixedStarSpectralRadius

/-! ### 3. Main upper bound, attainment, extremal family, and $n = 1$ counterexample -/

section MainUpperBound

variable {V : Type*}

private theorem maxOutDeg_le_card_sub_one [Fintype V]
    (G : MixedGraph V) [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    maxOutDeg G ≤ Fintype.card V - 1 := by
  classical
  rw [maxOutDeg_le_iff]
  intro u
  rw [outDeg_def]
  have hsub : outNeighbors G u ⊆ Finset.univ.erase u := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    rintro rfl
    have hadj := (mem_outNeighbors G v v).mp hv
    simp [MixedGraph.toDigraph_adj] at hadj
  calc
    (outNeighbors G u).card ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem]

private theorem mixedStar_digonCount_le_maxOutDeg [Fintype V]
    {S : MixedGraph V} [DecidableRel S.digon.Adj] [DecidableRel S.arc]
    (hS : IsMixedStar S) :
    S.digonCount ≤ maxOutDeg S := by
  obtain ⟨_, c, hc⟩ := isMixedStar_iff_exists_center.mp hS
  rw [mixedStar_digonCount_eq_center hc]
  have h1 : S.digonDegree c ≤ outDeg S c := by
    rw [outDeg_eq_digonDegree_add_outArcDegree]; omega
  exact h1.trans (outDeg_le_maxOutDeg S c)

private theorem alpha_mul_pred_le_upperBound {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    α * ((n : ℝ) - 1) ≤ mixedTreeUpperBound n (n - 1) α := by
  rw [mixedTreeUpperBound_def]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast]
  have hdisc :
      α ^ 2 * (n : ℝ) ^ 2 - 4 * α ^ 2 * ((n : ℝ) - 1) +
        4 * (1 - α) ^ 2 * (((n : ℝ) - 1) - (n : ℝ) + 1) = (α * ((n : ℝ) - 2)) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq_eq_abs]
  have habs : α * ((n : ℝ) - 2) ≤ |α * ((n : ℝ) - 2)| := le_abs_self _
  linarith

/-- Sharp upper bound on the $A_\alpha$-spectral radius of a finite mixed tree:
for any $\alpha \in [0, 1]$ and any finite mixed tree $T$ of order $n$ and size $m$,
$\rho_\alpha(T) \le \frac{1}{2}\left(\alpha n + \sqrt{\alpha^2 n^2 - 4\alpha^2(n - 1) +
4(1 - \alpha)^2(m - n + 1)}\right)$. -/
theorem theorem_upr_upper_bound [Fintype V] [DecidableEq V]
    (T : MixedGraph V) [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (hT : IsMixedTree T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius T α ≤ mixedTreeUpperBound (Fintype.card V) (mixedSize T) α := by
  classical
  have hne : Nonempty V := ((isMixedTree_iff T).mp hT).connected.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨T', hle, hmax⟩ := exists_treeKelmansLe_maximal hT
  have hT' : IsMixedTree T' := hle.isMixedTree_right
  have hrad_le : aAlphaRadius T α ≤ aAlphaRadius T' α :=
    aAlphaRadius_le_of_treeKelmansLe hle hα0 hα1
  have hm_eq : mixedSize T' = mixedSize T := by
    have h1 := hle.mixedSize_eq
    have h2 : @mixedSize V _ T (Classical.decRel _) (Classical.decRel _) = mixedSize T :=
      (@mixedSize_eq_of_iso V _ V _ T T _ _ (Classical.decRel _) (Classical.decRel _)
        (MixedGraph.Iso.refl T))
    omega
  refine hrad_le.trans ?_
  rw [← hm_eq]
  rcases (isMaximalMixedTree_iff hT').mp hmax with hstar | ⟨hnodig, _⟩
  · by_cases hn2 : 2 ≤ Fintype.card V
    · have hid := hT'.size_identities
      have hdig_le : T'.digonCount ≤ maxOutDeg T' := mixedStar_digonCount_le_maxOutDeg hstar
      have hmax_le : maxOutDeg T' ≤ Fintype.card V - 1 := maxOutDeg_le_card_sub_one T'
      let k : ℕ := maxOutDeg T' - T'.digonCount
      have hk_le : k ≤ 2 * Fintype.card V - mixedSize T' - 2 := by omega
      have hmax_eq : maxOutDeg T' + Fintype.card V = mixedSize T' + k + 1 := by omega
      have hgr₁ := proposition_p3_3_isGreatest_root hstar hn2 hmax_eq hα0 hα1
      have hgr₂ := isGreatest_root_mixedStarQuadPoly_top hid.2.1 hid.2.2.1 hn1 α
      have hc_nn : 0 ≤ (1 - α) ^ 2 * ((mixedSize T' : ℝ) - (Fintype.card V : ℝ) + 1) := by
        have h1' : (Fintype.card V : ℝ) ≤ (mixedSize T' : ℝ) + 1 := by
          exact_mod_cast (by omega : Fintype.card V ≤ mixedSize T' + 1)
        have h2 : (0 : ℝ) ≤ (mixedSize T' : ℝ) - (Fintype.card V : ℝ) + 1 := by linarith
        positivity
      have hb_le :
          α * ((mixedSize T' : ℝ) - (Fintype.card V : ℝ) + (k : ℝ) + 1) ≤
            α * ((mixedSize T' : ℝ) - (Fintype.card V : ℝ) +
              ((2 * Fintype.card V - mixedSize T' - 2 : ℕ) : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hα0
        have hk_real : (k : ℝ) ≤ ((2 * Fintype.card V - mixedSize T' - 2 : ℕ) : ℝ) := by
          exact_mod_cast hk_le
        linarith
      exact quad_greatest_root_mono hc_nn hb_le hgr₁ hgr₂
    · have hid := hT'.size_identities
      have hm0 : mixedSize T' = Fintype.card V - 1 := by omega
      have hrad0 := (aAlphaRadius_of_mixedSize_eq_pred hT' hm0 hα0 hα1).2
      rw [hm0]
      exact hrad0.trans (alpha_mul_pred_le_upperBound hn1 α)
  · have hm_eq' : mixedSize T' = Fintype.card V - 1 :=
      (no_digons_iff_mixedSize_eq_pred hT').mp hnodig
    have hrad0 := (aAlphaRadius_of_mixedSize_eq_pred hT' hm_eq' hα0 hα1).2
    rw [hm_eq']
    exact hrad0.trans (alpha_mul_pred_le_upperBound hn1 α)

/-- Attainment of the upper bound: every mixed star $S$ of order $n \ge 2$, size $m$, and
maximum out-degree $n - 1$ attains `mixedTreeUpperBound n m α` for all $\alpha \in [0, 1]$. -/
theorem theorem_upr_attainment [Fintype V] [DecidableEq V]
    {S : MixedGraph V} [DecidableRel S.digon.Adj] [DecidableRel S.arc]
    (hS : IsMixedStar S) (hn : 2 ≤ Fintype.card V)
    (hmax : maxOutDeg S = Fintype.card V - 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius S α = mixedTreeUpperBound (Fintype.card V) (mixedSize S) α := by
  have hid := ((isMixedStar_iff S).mp hS).1.size_identities
  have hn1 : 1 ≤ Fintype.card V := by omega
  have hmax_eq :
      maxOutDeg S + Fintype.card V = mixedSize S + (2 * Fintype.card V - mixedSize S - 2) + 1 := by
    omega
  have hgr₁ := proposition_p3_3_isGreatest_root hS hn hmax_eq hα0 hα1
  have hgr₂ := isGreatest_root_mixedStarQuadPoly_top hid.2.1 hid.2.2.1 hn1 α
  exact hgr₁.unique hgr₂

/-- Concrete mixed star on `Fin n` with center `0`, `u` undirected digons to vertices
`1, ..., u`, and outgoing arcs from `0` to vertices `u + 1, ..., n - 1`. -/
def extremalMixedStar (n u : ℕ) : MixedGraph (Fin n) where
  digon :=
    { Adj := fun i j ↦ (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ u) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ by omega⟩ }
  arc := fun i j ↦ i.1 = 0 ∧ u + 1 ≤ j.1
  arc_asymm := fun _ _ h1 h2 ↦ by omega
  disjoint_digon_arc := fun _ _ h1 h2 ↦ by omega

/-- Definitional expansion of digon adjacency in `extremalMixedStar`. -/
@[simp]
theorem extremalMixedStar_digon_adj (n u : ℕ) (i j : Fin n) :
    (extremalMixedStar n u).digon.Adj i j ↔
      (i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ u) ∨ (j.1 = 0 ∧ 1 ≤ i.1 ∧ i.1 ≤ u) := by
  rfl

/-- Definitional expansion of oriented arcs in `extremalMixedStar`. -/
@[simp]
theorem extremalMixedStar_arc (n u : ℕ) (i j : Fin n) :
    (extremalMixedStar n u).arc i j ↔ i.1 = 0 ∧ u + 1 ≤ j.1 := by
  rfl

/-- Decidability of digon adjacency in `extremalMixedStar`. -/
scoped instance instDecidableRelExtremalMixedStarDigonAdj (n u : ℕ) :
    DecidableRel (extremalMixedStar n u).digon.Adj := fun i j ↦
  decidable_of_iff _ (extremalMixedStar_digon_adj n u i j).symm

/-- Decidability of oriented arcs in `extremalMixedStar`. -/
scoped instance instDecidableRelExtremalMixedStarArc (n u : ℕ) :
    DecidableRel (extremalMixedStar n u).arc := fun i j ↦
  decidable_of_iff _ (extremalMixedStar_arc n u i j).symm

/-- Non-vacuity and sharpness of the upper bound: for every $n \ge 2$ and every valid size
$n - 1 \le m \le 2n - 2$, `extremalMixedStar n (m + 1 - n)` is a mixed star of order $n$,
size $m$, and maximum out-degree $n - 1$, attaining `mixedTreeUpperBound n m α` for all
$\alpha \in [0, 1]$. -/
theorem extremalMixedStar_attains_upper_bound {n m : ℕ} (hn : 2 ≤ n)
    (hm_lo : n - 1 ≤ m) (hm_hi : m ≤ 2 * n - 2) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let S := extremalMixedStar n (m + 1 - n)
    IsMixedStar S ∧ mixedSize S = m ∧ maxOutDeg S = n - 1 ∧
      aAlphaRadius S α = mixedTreeUpperBound n m α := by
  intro S
  set u := m + 1 - n
  have hu_le : u ≤ n - 1 := by omega
  let c : Fin n := ⟨0, by omega⟩
  have hc0 : c.1 = 0 := rfl
  have hstar_adj : ∀ i j : Fin n,
      S.underlyingGraph.Adj i j ↔ (i = c ∧ j ≠ c) ∨ (j = c ∧ i ≠ c) := by
    intro i j
    simp only [MixedGraph.underlyingGraph_adj, S, extremalMixedStar_digon_adj,
      extremalMixedStar_arc, Fin.ext_iff, hc0]
    constructor
    · rintro ((⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · by_cases hj : j.1 ≤ u
        · exact Or.inl (Or.inl ⟨h1, by omega, hj⟩)
        · exact Or.inr (Or.inl ⟨h1, by omega⟩)
      · by_cases hi : i.1 ≤ u
        · exact Or.inl (Or.inr ⟨h1, by omega, hi⟩)
        · exact Or.inr (Or.inr ⟨h1, by omega⟩)
  have htree : IsMixedTree S := by
    rw [isMixedTree_iff]
    have : Nonempty (Fin n) := ⟨c⟩
    refine ⟨SimpleGraph.Connected.mk fun i j ↦ ?_, fun v p hp ↦ ?_⟩
    · have hci : ∀ x : Fin n, S.underlyingGraph.Reachable c x := fun x ↦ by
        by_cases hxc : x = c
        · subst hxc; exact SimpleGraph.Reachable.refl c
        · exact ((hstar_adj c x).mpr (Or.inl ⟨rfl, hxc⟩)).reachable
      exact (hci i).symm.trans (hci j)
    · have hlen := hp.three_le_length
      cases p with
      | nil => simp at hlen
      | @cons _ b _ hvb p1 =>
        cases p1 with
        | nil => simp at hlen
        | @cons _ d _ hbd p2 =>
          cases p2 with
          | nil => simp at hlen
          | @cons _ e _ hde p3 =>
            have hnodup := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
              List.mem_cons] at hnodup
            have h1 := (hstar_adj v b).mp hvb
            have h2 := (hstar_adj b d).mp hbd
            have h3 := (hstar_adj d e).mp hde
            rcases h1 with ⟨rfl, hbc⟩ | ⟨rfl, hvc⟩
            · rcases h2 with ⟨hb, _⟩ | ⟨rfl, _⟩
              · exact hbc hb
              · exact hnodup.2.1 (SimpleGraph.Walk.end_mem_support p3)
            · rcases h2 with ⟨_, hdc⟩ | ⟨hbc, _⟩
              · rcases h3 with ⟨hd, _⟩ | ⟨rfl, _⟩
                · exact hdc hd
                · exact hnodup.1 (Or.inr (SimpleGraph.Walk.start_mem_support p3))
              · exact hbd.ne hbc.symm
  have hstar : IsMixedStar S := isMixedStar_iff_exists_center.mpr ⟨htree, c, hstar_adj⟩
  have hdig_c : S.digonDegree c = u := by
    rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : S.digon.neighborFinset c =
        Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 ≤ u) := by
      ext j
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, S, extremalMixedStar_digon_adj, hc0]
      omega
    rw [hset]
    have hbij :
        Finset.card (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 ≤ u)) =
          Finset.card (Finset.Icc 1 u) := by
      refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro x hx
        have hx' := Finset.mem_Icc.mp hx
        exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
    rw [hbij, Nat.card_Icc]
    omega
  have hsize : mixedSize S = m := by
    have hid := htree.size_identities
    have hdig : S.digonCount = u := (mixedStar_digonCount_eq_center hstar_adj).trans hdig_c
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    omega
  have hmax_eq : maxOutDeg S = n - 1 := by
    refine le_antisymm ?_ ?_
    · have hle := maxOutDeg_le_card_sub_one S
      rwa [Fintype.card_fin] at hle
    · have hc_out : outDeg S c = n - 1 := by
        rw [outDeg_def]
        have hset : outNeighbors S c = Finset.univ.erase c := by
          ext j
          rw [mem_outNeighbors, MixedGraph.toDigraph_adj, Finset.mem_erase]
          simp only [Finset.mem_univ, and_true, true_and, S, extremalMixedStar_digon_adj,
            extremalMixedStar_arc, hc0, ne_eq, Fin.ext_iff]
          constructor
          · rintro ((⟨h1, _⟩ | ⟨_, h1, _⟩) | h1) <;> omega
          · intro hj
            by_cases hju : j.1 ≤ u
            · exact Or.inl (Or.inl ⟨by omega, hju⟩)
            · exact Or.inr (by omega)
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]
      exact hc_out ▸ outDeg_le_maxOutDeg S c
  have hatt := theorem_upr_attainment hstar (by simpa using hn) (by simpa using hmax_eq) hα0 hα1
  rw [Fintype.card_fin, hsize] at hatt
  exact ⟨hstar, hsize, hmax_eq, hatt⟩

/-- Counterexample at $n = 1$ ($m = 0$, $k = 0$, $\alpha = 1/2$): the unique $1$-vertex mixed star
$S$ satisfies `IsMixedStar S`, `mixedSize S = 0`, `maxOutDeg S = 0 = 1 - 1`, and
`aAlphaRadius S (1/2) = 0`, whereas both the greatest root of `mixedStarQuadPoly 1 0 0 (1/2)`
and `mixedTreeUpperBound 1 0 (1/2)` equal `1/2`. -/
theorem erratum_n_eq_one_counterexample :
    let S : MixedGraph (Fin 1) := MixedGraph.ofSimpleGraph ⊥
    let α : ℝ := 1 / 2
    0 ≤ α ∧ α ≤ 1 ∧ IsMixedStar S ∧ mixedSize S = 0 ∧ maxOutDeg S = 0 ∧
      aAlphaRadius S α = 0 ∧
      mixedTreeUpperBound 1 0 α = 1 / 2 ∧
      aAlphaRadius S α ≠ mixedTreeUpperBound 1 0 α ∧
      ¬ IsGreatest {r : ℝ | (mixedStarQuadPoly 1 0 0 α).IsRoot r} (aAlphaRadius S α) := by
  intro S α
  have htree : IsMixedTree S := by
    rw [isMixedTree_iff]
    refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, fun v p hp ↦ ?_⟩
    · rw [Subsingleton.elim u v]
    · have hlen := hp.three_le_length
      cases p with
      | nil => simp at hlen
      | @cons _ b _ hvb _ => exact (hvb.ne (Subsingleton.elim v b)).elim
  have hstar : IsMixedStar S := by
    rw [isMixedStar_iff_exists_center]
    refine ⟨htree, 0, fun u v ↦ ?_⟩
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
    simp
  have hsize : mixedSize S = 0 := by
    have hid := htree.size_identities
    have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    omega
  have hmax : maxOutDeg S = 0 := by
    have hle := maxOutDeg_le_card_sub_one S
    rw [Fintype.card_fin] at hle
    omega
  have hrad : aAlphaRadius S α = 0 := by
    have h1 := (aAlphaRadius_of_mixedSize_eq_pred htree (by simp [hsize]) (α := α)
      (by norm_num [α]) (by norm_num [α])).1
    rw [hmax, Nat.cast_zero, mul_zero] at h1
    exact h1
  have hub : mixedTreeUpperBound 1 0 α = 1 / 2 := by
    rw [mixedTreeUpperBound_def]
    have harg : α ^ 2 * (1 : ℝ) ^ 2 - 4 * α ^ 2 * ((1 : ℝ) - 1) +
        4 * (1 - α) ^ 2 * ((0 : ℝ) - (1 : ℝ) + 1) = (1 / 2 : ℝ) ^ 2 := by norm_num [α]
    rw [Nat.cast_one, Nat.cast_zero, harg, Real.sqrt_sq (by norm_num)]
    norm_num [α]
  have hnot_gr :
      ¬ IsGreatest {r : ℝ | (mixedStarQuadPoly 1 0 0 α).IsRoot r} (aAlphaRadius S α) := by
    intro hgr
    have hmem : (1 / 2 : ℝ) ∈ {r : ℝ | (mixedStarQuadPoly 1 0 0 α).IsRoot r} := by
      change (mixedStarQuadPoly 1 0 0 α).IsRoot (1 / 2)
      rw [mixedStarQuadPoly_def, Polynomial.IsRoot.def]
      norm_num [α]
    have hle := hgr.2 hmem
    rw [hrad] at hle
    norm_num at hle
  exact ⟨by norm_num [α], by norm_num [α], hstar, hsize, hmax, hrad, hub,
    by rw [hrad, hub]; norm_num, hnot_gr⟩

end MainUpperBound

end Papers.arxiv_2112_01721
