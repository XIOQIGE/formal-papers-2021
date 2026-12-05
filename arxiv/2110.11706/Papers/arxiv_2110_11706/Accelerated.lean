module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11706.Convergence

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Accelerated Fixed-Point Iteration (AFPI) and R-Superlinear Convergence

Formalizes Section 4.1 (`Definition \ref{def1}`, `\eqref{DF}`, `\eqref{aa5}`, `\eqref{type1b}`,
`Algorithm \ref{aa3}`, and `Theorem \ref{lem:conv}`, lines 990–1134) from
`CDARE_by_Chiang_1009_revise.tex` (`arXiv:2110.11706v1`,
2021-10-22) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Semigroup property & discrete flow (`\ref{def1}`, `\eqref{DF}`)**: `HasSemigroupPropOn`,
  `semigroupIter`, `semigroupIter_mem`, `discreteFlow_eq`, `semigroupIter_succ_left`.
* **DARE semigroup action (`\eqref{type1b}`, `\eqref{aa5}`)**: `dareCone`, `dareAction`,
  `dareAction_mem_dareCone`, `dareOp_dareOp_eq_dareAction`, `dareAction_assoc`,
  `hasSemigroupPropOn_dareAction`, `dareOp_iterate_eq_dareActionIter`,
  `dareAction_iter_H_eq_dareIter`.
* **AFPI algorithm (`Algorithm \ref{aa3}`)**: `afpiInner`, `afpiTriple`, `afpiSeq`,
  `afpiTriple_two_step` (`r = 2` reduction to SDA), `afpiTriple_eq_semigroupIter_pow_sub_one`,
  `afpiSeq_eq_dareIter_pow_sub_one`, `afpiSeq_succ_eq_dareIter_pow`.
* **R-superlinear convergence (`Theorem \ref{lem:conv}`)**:
  `afpiSeq_converges_minimalSol_rSuperlinear`.

## Source correspondence & formalization notes

* Section 4.1 (lines 990–1134): `\ref{def1}` / `\eqref{DF}` (`HasSemigroupPropOn`,
  `semigroupIter`, `discreteFlow_eq`), `\eqref{aa5}` / `\eqref{type1b}` (`dareCone`, `dareAction`,
  `dareAction_assoc`, `dareAction_iter_H_eq_dareIter`), `Algorithm \ref{aa3}` (`afpiInner`,
  `afpiTriple`, `afpiSeq`, `afpiTriple_two_step`, `afpiSeq_eq_dareIter_pow_sub_one`), and
  `Theorem \ref{lem:conv}` (`afpiSeq_converges_minimalSol_rSuperlinear`).
* Line 1055 prints `\Delta_{G_k, H_1} = I + G_k H_1` (missing inverse); `\eqref{type1b}` on
  line 1068 defines `\Delta_{Y_2, Z_3} = (I + Y_2 Z_3)^{-1}`, used throughout.
* In 1-indexed `Algorithm \ref{aa3}` (`\widehat{\mathbb{X}}_1 = \mathbb{X}_1`, line 1078),
  `\widehat{H}_k = X_{r^{k-1}}` for `k ≥ 1` (not `X_{r^k}` as printed on line 1130). Hence the
  `r^{k-1}`-th root (equivalently the `r^k`-th root of `\widehat{H}_{k+1}`) has `limsup` at most
  `stableSpecMaxSq (T_{X_⋆}) < 1`, while the unshifted `r^k`-th root of `\widehat{H}_k` has
  `limsup` at most `(stableSpecMaxSq (T_{X_⋆}))^(1/r) < 1`; both bounds are proved.
-/

public section

open Filter Matrix
open scoped Topology MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

/-! ### 1. Abstract Semigroup Property and Discrete Flow (`\ref{def1}`, `\eqref{DF}`) -/

section DiscreteFlow

/-- A binary operator `F : α → α → α` has the semigroup property on `D : Set α` if `D` is closed
under `F` and `F` is associative on `D`. -/
def HasSemigroupPropOn {α : Type*} (D : Set α) (F : α → α → α) : Prop :=
  Set.MapsTo (fun p : α × α ↦ F p.1 p.2) (D ×ˢ D) D ∧
    ∀ Y ∈ D, ∀ Z ∈ D, ∀ W ∈ D, F (F Y Z) W = F Y (F Z W)

/-- Definitional formula for `HasSemigroupPropOn`. -/
theorem hasSemigroupPropOn_def {α : Type*} (D : Set α) (F : α → α → α) :
    HasSemigroupPropOn D F =
      (Set.MapsTo (fun p : α × α ↦ F p.1 p.2) (D ×ˢ D) D ∧
        ∀ Y ∈ D, ∀ Z ∈ D, ∀ W ∈ D, F (F Y Z) W = F Y (F Z W)) := by rfl

/-- Characterization of `HasSemigroupPropOn`. -/
@[simp, grind =]
lemma hasSemigroupPropOn_iff {α : Type*} {D : Set α} {F : α → α → α} :
    HasSemigroupPropOn D F ↔
      Set.MapsTo (fun p : α × α ↦ F p.1 p.2) (D ×ˢ D) D ∧
        ∀ Y ∈ D, ∀ Z ∈ D, ∀ W ∈ D, F (F Y Z) W = F Y (F Z W) := by rfl

/-- 1-indexed semigroup fixed-point iteration `\mathbb{X}_1 = X₁`,
`\mathbb{X}_{k+1} = F(\mathbb{X}_k, X₁)` for `k ≥ 1` (`0 ↦ X₁`). -/
def semigroupIter {α : Type*} (F : α → α → α) (X₁ : α) : ℕ → α
  | 0 => X₁
  | 1 => X₁
  | k + 2 => F (semigroupIter F X₁ (k + 1)) X₁

/-- Definitional formula for `semigroupIter`. -/
theorem semigroupIter_def {α : Type*} (F : α → α → α) (X₁ : α) (k : ℕ) :
    semigroupIter F X₁ k =
      match k with
      | 0 => X₁
      | 1 => X₁
      | m + 2 => F (semigroupIter F X₁ (m + 1)) X₁ := by
  cases k with | zero => rfl | succ m => cases m <;> rfl

/-- Zero-index value `semigroupIter F X₁ 0 = X₁`. -/
@[simp]
theorem semigroupIter_zero {α : Type*} (F : α → α → α) (X₁ : α) :
    semigroupIter F X₁ 0 = X₁ := by rfl

/-- Initial value `semigroupIter F X₁ 1 = X₁`. -/
@[simp]
theorem semigroupIter_one {α : Type*} (F : α → α → α) (X₁ : α) :
    semigroupIter F X₁ 1 = X₁ := by rfl

/-- Recurrence step `semigroupIter F X₁ (k + 1) = F (semigroupIter F X₁ k) X₁` for `1 ≤ k`. -/
theorem semigroupIter_succ {α : Type*} (F : α → α → α) (X₁ : α) {k : ℕ} (hk : 1 ≤ k) :
    semigroupIter F X₁ (k + 1) = F (semigroupIter F X₁ k) X₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, add_assoc]; rfl

/-- `semigroupIter` stays inside `D` whenever `F` maps `D ×ˢ D` to `D` and `X₁ ∈ D`. -/
theorem semigroupIter_mem {α : Type*} {D : Set α} {F : α → α → α}
    (hF : HasSemigroupPropOn D F) {X₁ : α} (hX₁ : X₁ ∈ D) (k : ℕ) :
    semigroupIter F X₁ k ∈ D := by
  cases k with
  | zero => exact hX₁
  | succ m =>
    induction m with
    | zero => exact hX₁
    | succ m ih => exact hF.1 (Set.mk_mem_prod ih hX₁)

/-- **Discrete flow property (`\eqref{DF}`)**: for `1 ≤ k` and `1 ≤ l`,
`semigroupIter F X₁ (k + l) = F (semigroupIter F X₁ k) (semigroupIter F X₁ l)`. -/
theorem discreteFlow_eq {α : Type*} {D : Set α} {F : α → α → α}
    (hF : HasSemigroupPropOn D F) {X₁ : α} (hX₁ : X₁ ∈ D) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    semigroupIter F X₁ (k + l) = F (semigroupIter F X₁ k) (semigroupIter F X₁ l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction m with
  | zero => rw [Nat.add_zero, semigroupIter_one, semigroupIter_succ F X₁ hk]
  | succ m ih =>
    have hkm : 1 ≤ k + (1 + m) := by omega
    have hm1 : 1 ≤ 1 + m := by omega
    rw [show k + (1 + (m + 1)) = (k + (1 + m)) + 1 by ring,
      semigroupIter_succ F X₁ hkm, ih hm1,
      hF.2 _ (semigroupIter_mem hF hX₁ k) _ (semigroupIter_mem hF hX₁ (1 + m)) _ hX₁,
      ← semigroupIter_succ F X₁ hm1, add_assoc]

/-- Left-action recurrence `semigroupIter F X₁ (k + 1) = F X₁ (semigroupIter F X₁ k)` for
`1 ≤ k`. -/
theorem semigroupIter_succ_left {α : Type*} {D : Set α} {F : α → α → α}
    (hF : HasSemigroupPropOn D F) {X₁ : α} (hX₁ : X₁ ∈ D) {k : ℕ} (hk : 1 ≤ k) :
    semigroupIter F X₁ (k + 1) = F X₁ (semigroupIter F X₁ k) := by
  rw [Nat.add_comm k 1, discreteFlow_eq hF hX₁ le_rfl hk, semigroupIter_one]

end DiscreteFlow

/-! ### 2. DARE Semigroup Binary Action (`\eqref{type1b}`, `\eqref{aa5}`) -/

section DareSemigroup

variable {n : ℕ}

/-- The invariant cone `\mathbb{K}_n = \mathbb{C}^{n \times n} \times \mathbb{N}_n \times
\mathbb{N}_n` of coefficient triples `(A, G, H)` with `G ≥ 0` and `H ≥ 0`. -/
def dareCone (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
  {Y | Y.2.1.PosSemidef ∧ Y.2.2.PosSemidef}

/-- Definitional formula for `dareCone`. -/
theorem dareCone_def (n : ℕ) :
    dareCone n =
      {Y : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ |
        Y.2.1.PosSemidef ∧ Y.2.2.PosSemidef} := by rfl

/-- Membership characterization for `dareCone`. -/
@[simp, grind =]
lemma mem_dareCone_iff
    {Y : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ} :
    Y ∈ dareCone n ↔ Y.2.1.PosSemidef ∧ Y.2.2.PosSemidef := by rfl

/-- The DARE semigroup binary action `F(Y, Z)` from `\eqref{type1b}`. -/
noncomputable def dareAction {n : ℕ}
    (Y Z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  let Δ := (1 + Y.2.1 * Z.2.2)⁻¹
  (Z.1 * Δ * Y.1, Z.2.1 + Z.1 * Δ * Y.2.1 * Z.1ᴴ, Y.2.2 + Y.1ᴴ * Z.2.2 * Δ * Y.1)

/-- Definitional formula for `dareAction`. -/
theorem dareAction_def
    (Y Z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    dareAction Y Z =
      let Δ := (1 + Y.2.1 * Z.2.2)⁻¹
      (Z.1 * Δ * Y.1, Z.2.1 + Z.1 * Δ * Y.2.1 * Z.1ᴴ, Y.2.2 + Y.1ᴴ * Z.2.2 * Δ * Y.1) := by
  rfl

/-- First coordinate of `dareAction Y Z`. -/
@[simp, grind =]
theorem dareAction_fst
    (Y Z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    (dareAction Y Z).1 = Z.1 * (1 + Y.2.1 * Z.2.2)⁻¹ * Y.1 := by rfl

/-- Second coordinate (`G`) of `dareAction Y Z`. -/
@[simp, grind =]
theorem dareAction_snd_fst
    (Y Z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    (dareAction Y Z).2.1 = Z.2.1 + Z.1 * (1 + Y.2.1 * Z.2.2)⁻¹ * Y.2.1 * Z.1ᴴ := by rfl

/-- Third coordinate (`H`) of `dareAction Y Z`. -/
@[simp, grind =]
theorem dareAction_snd_snd
    (Y Z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    (dareAction Y Z).2.2 = Y.2.2 + Y.1ᴴ * Z.2.2 * (1 + Y.2.1 * Z.2.2)⁻¹ * Y.1 := by rfl

/-- `dareCone n` is closed under `dareAction`. -/
theorem dareAction_mem_dareCone
    {Y Z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ}
    (hY : Y ∈ dareCone n) (hZ : Z ∈ dareCone n) : dareAction Y Z ∈ dareCone n := by
  rw [mem_dareCone_iff] at hY hZ ⊢
  refine ⟨?_, ?_⟩
  · rw [dareAction_snd_fst]
    have hmid : ((1 + Y.2.1 * Z.2.2)⁻¹ * Y.2.1).PosSemidef := by
      rw [← mul_one_add_mul_inv_eq (one_add_mul_posSemidef_isUnit hZ.2 hY.1)]
      exact posSemidef_mul_one_add_mul_inv hZ.2 hY.1
    rw [Matrix.mul_assoc Z.1 (1 + Y.2.1 * Z.2.2)⁻¹ Y.2.1]
    exact hZ.1.add (hmid.mul_mul_conjTranspose_same Z.1)
  · rw [dareAction_snd_snd, Matrix.mul_assoc Y.1ᴴ Z.2.2 (1 + Y.2.1 * Z.2.2)⁻¹]
    exact hY.2.add ((posSemidef_mul_one_add_mul_inv hY.1 hZ.2).conjTranspose_mul_mul_same Y.1)

/-- Composition of two DARE operators equals the DARE operator of `dareAction Y Z`. -/
theorem dareOp_dareOp_eq_dareAction
    {Y Z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ dareCone n) (hZ : Z ∈ dareCone n)
    (hX : X.PosSemidef) :
    dareOp Y.1 Y.2.1 Y.2.2 (dareOp Z.1 Z.2.1 Z.2.2 X) =
      dareOp (dareAction Y Z).1 (dareAction Y Z).2.1 (dareAction Y Z).2.2 X := by
  have hYZ := mem_dareCone_iff.mp (dareAction_mem_dareCone hY hZ)
  rw [mem_dareCone_iff] at hY hZ
  let Δ := (1 + Y.2.1 * Z.2.2)⁻¹
  let S := X * (1 + Z.2.1 * X)⁻¹
  let M := Z.1 * Δ * Y.2.1 * Z.1ᴴ
  let K := 1 + Δ * Y.2.1 * Z.1ᴴ * S * Z.1
  have hU_GH' := one_add_mul_posSemidef_isUnit hY.1 hZ.2
  have hU_H'G := one_add_mul_posSemidef_isUnit hZ.2 hY.1
  have hU_G'X := one_add_mul_posSemidef_isUnit hZ.1 hX
  have hU_GR := one_add_mul_posSemidef_isUnit hY.1 (posSemidef_dareOp (A := Z.1) hZ.1 hZ.2 hX)
  have hU_GMX : IsUnit (1 + (Z.2.1 + M) * X) := by
    simpa only [M, dareAction_snd_fst] using one_add_mul_posSemidef_isUnit hYZ.1 hX
  have hΔ_mul : (1 + Y.2.1 * Z.2.2) * Δ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_GH')
  have hmul_Δ : Δ * (1 + Y.2.1 * Z.2.2) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_GH')
  have hfac_GR : 1 + Y.2.1 * dareOp Z.1 Z.2.1 Z.2.2 X = (1 + Y.2.1 * Z.2.2) * K := by
    rw [dareOp_def]
    calc 1 + Y.2.1 * (Z.2.2 + Z.1ᴴ * X * (1 + Z.2.1 * X)⁻¹ * Z.1)
        = (1 + Y.2.1 * Z.2.2) + ((1 + Y.2.1 * Z.2.2) * Δ) * Y.2.1 * Z.1ᴴ * S * Z.1 := by
          rw [hΔ_mul, Matrix.one_mul, Matrix.mul_add]; simp only [S, Matrix.mul_assoc, add_assoc]
      _ = (1 + Y.2.1 * Z.2.2) * K := by
          simp only [K, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hU_K : IsUnit K := by
    rw [show K = Δ * (1 + Y.2.1 * dareOp Z.1 Z.2.1 Z.2.2 X) by
      rw [hfac_GR, ← Matrix.mul_assoc, hmul_Δ, Matrix.one_mul]]
    exact (Matrix.isUnit_nonsing_inv_iff.mpr hU_GH').mul hU_GR
  have hinv_GR : (1 + Y.2.1 * dareOp Z.1 Z.2.1 Z.2.2 X)⁻¹ = K⁻¹ * Δ := Matrix.inv_eq_right_inv <|
    by rw [hfac_GR, Matrix.mul_assoc, ← Matrix.mul_assoc K K⁻¹ Δ,
      Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hU_K), Matrix.one_mul, hΔ_mul]
  have hfac_GMX : 1 + (Z.2.1 + M) * X = (1 + M * S) * (1 + Z.2.1 * X) := by
    calc 1 + (Z.2.1 + M) * X
        = (1 + Z.2.1 * X) + M * S * (1 + Z.2.1 * X) := by
          rw [Matrix.mul_assoc M S (1 + Z.2.1 * X)]
          dsimp only [S]
          rw [Matrix.mul_assoc X _ (1 + Z.2.1 * X),
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_G'X),
            Matrix.mul_one, Matrix.add_mul]; abel
      _ = (1 + M * S) * (1 + Z.2.1 * X) := by rw [Matrix.add_mul, Matrix.one_mul]
  have hU_MS : IsUnit (1 + M * S) := by
    rw [show 1 + M * S = (1 + (Z.2.1 + M) * X) * (1 + Z.2.1 * X)⁻¹ by
      rw [hfac_GMX, Matrix.mul_assoc (1 + M * S),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_G'X), Matrix.mul_one]]
    exact hU_GMX.mul (Matrix.isUnit_nonsing_inv_iff.mpr hU_G'X)
  have hinv_GMX : (1 + (Z.2.1 + M) * X)⁻¹ = (1 + Z.2.1 * X)⁻¹ * (1 + M * S)⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      rw [hfac_GMX, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + Z.2.1 * X),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_G'X), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_MS)]
  have hpush_Z1 : Z.1 * K⁻¹ = (1 + M * S)⁻¹ * Z.1 := by
    simpa only [K, M, Matrix.mul_assoc] using
      mul_one_add_mul_inv_eq (show IsUnit (1 + (Δ * Y.2.1 * Z.1ᴴ * S) * Z.1) by
        simpa only [K, Matrix.mul_assoc] using hU_K)
  have hS_step : S * Z.1 * K⁻¹ = X * (1 + (Z.2.1 + M) * X)⁻¹ * Z.1 := by
    rw [Matrix.mul_assoc S Z.1 K⁻¹, hpush_Z1, hinv_GMX]; simp only [S, Matrix.mul_assoc]
  have hΔ_herm : Δᴴ = (1 + Z.2.2 * Y.2.1)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_one,
      conjTranspose_mul, hZ.2.isHermitian.eq, hY.1.isHermitian.eq]
  have hΔ_diff : 1 - Z.2.2 * Δ * Y.2.1 = Δᴴ := by
    rw [hΔ_herm, Matrix.mul_assoc Z.2.2 Δ Y.2.1,
      show Δ * Y.2.1 = Y.2.1 * (1 + Z.2.2 * Y.2.1)⁻¹ from (mul_one_add_mul_inv_eq hU_H'G).symm,
      ← Matrix.mul_assoc]
    calc 1 - Z.2.2 * Y.2.1 * (1 + Z.2.2 * Y.2.1)⁻¹
        = ((1 + Z.2.2 * Y.2.1) - Z.2.2 * Y.2.1) * (1 + Z.2.2 * Y.2.1)⁻¹ := by
          rw [Matrix.sub_mul,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_H'G)]
      _ = (1 + Z.2.2 * Y.2.1)⁻¹ := by rw [add_sub_cancel_right, Matrix.one_mul]
  have hmid : (Z.2.2 + Z.1ᴴ * S * Z.1) * K⁻¹ =
      Z.2.2 + Δᴴ * Z.1ᴴ * X * (1 + (Z.2.1 + M) * X)⁻¹ * Z.1 := by
    calc (Z.2.2 + Z.1ᴴ * S * Z.1) * K⁻¹
        = (Z.2.2 * K + (1 - Z.2.2 * Δ * Y.2.1) * (Z.1ᴴ * S * Z.1)) * K⁻¹ := by
          congr 1; simp only [K, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_assoc]; abel
      _ = Z.2.2 * (K * K⁻¹) + Δᴴ * Z.1ᴴ * (S * Z.1 * K⁻¹) := by
          rw [Matrix.add_mul, hΔ_diff]; simp only [Matrix.mul_assoc]
      _ = Z.2.2 + Δᴴ * Z.1ᴴ * X * (1 + (Z.2.1 + M) * X)⁻¹ * Z.1 := by
          rw [Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hU_K), Matrix.mul_one,
            hS_step]; simp only [Matrix.mul_assoc]
  calc dareOp Y.1 Y.2.1 Y.2.2 (dareOp Z.1 Z.2.1 Z.2.2 X)
      = Y.2.2 + Y.1ᴴ * ((Z.2.2 + Z.1ᴴ * S * Z.1) * K⁻¹) * Δ * Y.1 := by
        rw [dareOp_def, hinv_GR, dareOp_def]; simp only [S, Matrix.mul_assoc]
    _ = Y.2.2 + Y.1ᴴ * (Z.2.2 + Δᴴ * Z.1ᴴ * X * (1 + (Z.2.1 + M) * X)⁻¹ * Z.1) * Δ * Y.1 := by
        rw [hmid]
    _ = dareOp (dareAction Y Z).1 (dareAction Y Z).2.1 (dareAction Y Z).2.2 X := by
        rw [dareOp_def, dareAction_fst, dareAction_snd_fst, dareAction_snd_snd,
          conjTranspose_mul, conjTranspose_mul]
        simp only [Δ, M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]

private def tripleDagger {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  (Y.1ᴴ, Y.2.2, Y.2.1)

private lemma tripleDagger_mem_dareCone {n : ℕ}
    {Y : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ}
    (hY : Y ∈ dareCone n) : tripleDagger Y ∈ dareCone n :=
  mem_dareCone_iff.mpr ⟨(mem_dareCone_iff.mp hY).2, (mem_dareCone_iff.mp hY).1⟩

private lemma tripleDagger_dareAction {n : ℕ}
    {Y Z : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ}
    (hY : Y ∈ dareCone n) (hZ : Z ∈ dareCone n) :
    tripleDagger (dareAction Y Z) = dareAction (tripleDagger Z) (tripleDagger Y) := by
  rw [mem_dareCone_iff] at hY hZ
  have hΔ : ((1 + Y.2.1 * Z.2.2)⁻¹)ᴴ = (1 + Z.2.2 * Y.2.1)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_one,
      conjTranspose_mul, hZ.2.isHermitian.eq, hY.1.isHermitian.eq]
  have hpush₁ := mul_one_add_mul_inv_eq (one_add_mul_posSemidef_isUnit hY.1 hZ.2)
  have hpush₂ := (mul_one_add_mul_inv_eq (one_add_mul_posSemidef_isUnit hZ.2 hY.1)).symm
  ext i j <;> simp only [tripleDagger, dareAction_fst, dareAction_snd_fst, dareAction_snd_snd,
    conjTranspose_mul, conjTranspose_conjTranspose, hΔ]
  · simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc Y.1ᴴ Z.2.2 _, hpush₁, ← Matrix.mul_assoc]
  · rw [Matrix.mul_assoc Z.1 _ Y.2.1, hpush₂]; simp only [Matrix.mul_assoc]

private lemma dareAction_assoc_snd_snd {n : ℕ}
    {Y Z W : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ}
    (hY : Y ∈ dareCone n) (hZ : Z ∈ dareCone n) (hW : W ∈ dareCone n) :
    (dareAction (dareAction Y Z) W).2.2 = (dareAction Y (dareAction Z W)).2.2 := by
  have heq : ∀ P Q : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ×
      Matrix (Fin n) (Fin n) ℂ, (dareAction P Q).2.2 = dareOp P.1 P.2.1 P.2.2 Q.2.2 :=
    fun P Q ↦ by rw [dareAction_snd_snd, dareOp_def]
  rw [heq (dareAction Y Z) W, ← dareOp_dareOp_eq_dareAction hY hZ (mem_dareCone_iff.mp hW).2,
    ← heq Z W, ← heq Y (dareAction Z W)]

/-- Associativity of `dareAction` on `dareCone n`. -/
theorem dareAction_assoc {n : ℕ}
    {Y Z W : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ}
    (hY : Y ∈ dareCone n) (hZ : Z ∈ dareCone n) (hW : W ∈ dareCone n) :
    dareAction (dareAction Y Z) W = dareAction Y (dareAction Z W) := by
  have hYZ := dareAction_mem_dareCone hY hZ
  have hZW := dareAction_mem_dareCone hZ hW
  have h1 : (dareAction (dareAction Y Z) W).1 = (dareAction Y (dareAction Z W)).1 := by
    let Δ₁₂ := (1 + Y.2.1 * Z.2.2)⁻¹
    let Δ₂₃ := (1 + Z.2.1 * W.2.2)⁻¹
    let L := 1 + (dareAction Y Z).2.1 * W.2.2
    let R := 1 + Y.2.1 * (dareAction Z W).2.2
    have hU_L := one_add_mul_posSemidef_isUnit
      (mem_dareCone_iff.mp hYZ).1 (mem_dareCone_iff.mp hW).2
    have hU_R := one_add_mul_posSemidef_isUnit
      (mem_dareCone_iff.mp hY).1 (mem_dareCone_iff.mp hZW).2
    have hΔ₁₂_mul : Δ₁₂ * (1 + Y.2.1 * Z.2.2) = 1 := Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (one_add_mul_posSemidef_isUnit (mem_dareCone_iff.mp hY).1 (mem_dareCone_iff.mp hZ).2))
    have hmul_Δ₂₃ : (1 + Z.2.1 * W.2.2) * Δ₂₃ = 1 := Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (one_add_mul_posSemidef_isUnit (mem_dareCone_iff.mp hZ).1 (mem_dareCone_iff.mp hW).2))
    have hmid : L * (Δ₂₃ * Z.1) = (Z.1 * Δ₁₂) * R := by
      have hL : L * (Δ₂₃ * Z.1) = Z.1 + Z.1 * Δ₁₂ * Y.2.1 * Z.1ᴴ * W.2.2 * Δ₂₃ * Z.1 := by
        calc L * (Δ₂₃ * Z.1)
            = ((1 + Z.2.1 * W.2.2) * Δ₂₃ + Z.1 * Δ₁₂ * Y.2.1 * Z.1ᴴ * W.2.2 * Δ₂₃) * Z.1 := by
              dsimp only [L, Δ₁₂]
              simp only [dareAction_snd_fst, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
          _ = Z.1 + Z.1 * Δ₁₂ * Y.2.1 * Z.1ᴴ * W.2.2 * Δ₂₃ * Z.1 := by
              rw [hmul_Δ₂₃, Matrix.add_mul, Matrix.one_mul]
      have hR : (Z.1 * Δ₁₂) * R = Z.1 + Z.1 * Δ₁₂ * Y.2.1 * Z.1ᴴ * W.2.2 * Δ₂₃ * Z.1 := by
        calc (Z.1 * Δ₁₂) * R
            = Z.1 * (Δ₁₂ * (1 + Y.2.1 * Z.2.2) + Δ₁₂ * Y.2.1 * Z.1ᴴ * W.2.2 * Δ₂₃ * Z.1) := by
              dsimp only [R, Δ₂₃]
              simp only [dareAction_snd_snd, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
          _ = Z.1 + Z.1 * Δ₁₂ * Y.2.1 * Z.1ᴴ * W.2.2 * Δ₂₃ * Z.1 := by
              rw [hΔ₁₂_mul, Matrix.mul_add, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hL, hR]
    have hcore : L⁻¹ * Z.1 * Δ₁₂ = Δ₂₃ * Z.1 * R⁻¹ := by
      calc L⁻¹ * Z.1 * Δ₁₂
          = L⁻¹ * (((Z.1 * Δ₁₂) * R) * R⁻¹) := by
            rw [Matrix.mul_assoc (Z.1 * Δ₁₂) R R⁻¹,
              Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hU_R),
              Matrix.mul_one, Matrix.mul_assoc]
        _ = (L⁻¹ * L) * (Δ₂₃ * Z.1 * R⁻¹) := by rw [← hmid]; simp only [Matrix.mul_assoc]
        _ = Δ₂₃ * Z.1 * R⁻¹ := by
            rw [Matrix.nonsing_inv_mul L ((Matrix.isUnit_iff_isUnit_det L).mp hU_L),
              Matrix.one_mul]
    simp only [dareAction_fst]
    calc W.1 * L⁻¹ * (Z.1 * Δ₁₂ * Y.1)
        = W.1 * (L⁻¹ * Z.1 * Δ₁₂) * Y.1 := by simp only [Matrix.mul_assoc]
      _ = W.1 * Δ₂₃ * Z.1 * R⁻¹ * Y.1 := by rw [hcore]; simp only [Matrix.mul_assoc]
  have h2 : (dareAction (dareAction Y Z) W).2.1 = (dareAction Y (dareAction Z W)).2.1 := by
    change (tripleDagger (dareAction (dareAction Y Z) W)).2.2 =
      (tripleDagger (dareAction Y (dareAction Z W))).2.2
    rw [tripleDagger_dareAction hYZ hW, tripleDagger_dareAction hY hZW,
      tripleDagger_dareAction hY hZ, tripleDagger_dareAction hZ hW,
      dareAction_assoc_snd_snd (tripleDagger_mem_dareCone hW) (tripleDagger_mem_dareCone hZ)
        (tripleDagger_mem_dareCone hY)]
  exact Prod.ext h1 (Prod.ext h2 (dareAction_assoc_snd_snd hY hZ hW))

/-- `dareAction` has the semigroup property on `dareCone n`. -/
theorem hasSemigroupPropOn_dareAction (n : ℕ) :
    HasSemigroupPropOn (dareCone n) dareAction :=
  ⟨fun _ hp ↦ dareAction_mem_dareCone hp.1 hp.2, fun _ hY _ hZ _ hW ↦ dareAction_assoc hY hZ hW⟩

/-- `k`-fold iterate of `dareOp A G H` equals `dareOp` at `semigroupIter dareAction (A, G, H) k`
for `1 ≤ k`. -/
theorem dareOp_iterate_eq_dareActionIter {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    (dareOp A G H)^[k] X =
      dareOp (semigroupIter dareAction (A, G, H) k).1
        (semigroupIter dareAction (A, G, H) k).2.1
        (semigroupIter dareAction (A, G, H) k).2.2 X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => rw [Nat.add_zero, Function.iterate_one, semigroupIter_one]
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := by omega
    have hcone : (A, G, H) ∈ dareCone n := mem_dareCone_iff.mpr ⟨hG, hH⟩
    rw [← add_assoc, Function.iterate_succ_apply', ih hm1]
    change dareOp (A, G, H).1 (A, G, H).2.1 (A, G, H).2.2
        (dareOp (semigroupIter dareAction (A, G, H) (1 + m)).1
          (semigroupIter dareAction (A, G, H) (1 + m)).2.1
          (semigroupIter dareAction (A, G, H) (1 + m)).2.2 X) = _
    rw [dareOp_dareOp_eq_dareAction hcone
        (semigroupIter_mem (hasSemigroupPropOn_dareAction n) hcone (1 + m)) hX,
      semigroupIter_succ_left (hasSemigroupPropOn_dareAction n) hcone hm1]

/-- For `1 ≤ k`, the third coordinate of `semigroupIter dareAction (A, G, H) k` coincides with
the DARE fixed-point sequence `dareIter A G H H k` (`H_k = X_k`). -/
theorem dareAction_iter_H_eq_dareIter {A G H : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    (semigroupIter dareAction (A, G, H) k).2.2 = dareIter A G H H k := by
  rw [dareIter_eq_iterate_zero A G H hk,
    dareOp_iterate_eq_dareActionIter hG hH PosSemidef.zero hk, dareOp_zero]

end DareSemigroup

/-! ### 3. Accelerated Fixed-Point Iteration (`Algorithm \ref{aa3}`) -/

section AFPI

/-- Inner loop `\mathbb{X}_k^{(\ell)}` of `Algorithm \ref{aa3}` (`1 ↦ Xhat`,
`l + 1 ↦ F Xhat (afpiInner F Xhat l)` for `1 ≤ l`, `0 ↦ Xhat`). -/
def afpiInner {α : Type*} (F : α → α → α) (Xhat : α) : ℕ → α
  | 0 => Xhat
  | 1 => Xhat
  | l + 2 => F Xhat (afpiInner F Xhat (l + 1))

/-- Definitional formula for `afpiInner`. -/
theorem afpiInner_def {α : Type*} (F : α → α → α) (Xhat : α) (l : ℕ) :
    afpiInner F Xhat l =
      match l with
      | 0 => Xhat
      | 1 => Xhat
      | m + 2 => F Xhat (afpiInner F Xhat (m + 1)) := by
  cases l with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Zero-index value `afpiInner F Xhat 0 = Xhat`. -/
@[simp]
theorem afpiInner_zero {α : Type*} (F : α → α → α) (Xhat : α) :
    afpiInner F Xhat 0 = Xhat := by rfl

/-- Base value `afpiInner F Xhat 1 = Xhat`. -/
@[simp]
theorem afpiInner_one {α : Type*} (F : α → α → α) (Xhat : α) :
    afpiInner F Xhat 1 = Xhat := by rfl

/-- Recurrence step `afpiInner F Xhat (l + 1) = F Xhat (afpiInner F Xhat l)` for `1 ≤ l`. -/
theorem afpiInner_succ {α : Type*} (F : α → α → α) (Xhat : α) {l : ℕ} (hl : 1 ≤ l) :
    afpiInner F Xhat (l + 1) = F Xhat (afpiInner F Xhat l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm 1 m, add_assoc]; rfl

/-- Outer triple iteration `\widehat{\mathbb{X}}_k` of `Algorithm \ref{aa3}` (`1 ↦ X₁`,
`k + 1 ↦ F (afpiTriple F r X₁ k) (afpiInner F (afpiTriple F r X₁ k) (r - 1))` for `1 ≤ k`). -/
def afpiTriple {α : Type*} (F : α → α → α) (r : ℕ) (X₁ : α) : ℕ → α
  | 0 => X₁
  | 1 => X₁
  | k + 2 => F (afpiTriple F r X₁ (k + 1)) (afpiInner F (afpiTriple F r X₁ (k + 1)) (r - 1))

/-- Definitional formula for `afpiTriple`. -/
theorem afpiTriple_def {α : Type*} (F : α → α → α) (r : ℕ) (X₁ : α) (k : ℕ) :
    afpiTriple F r X₁ k =
      match k with
      | 0 => X₁
      | 1 => X₁
      | m + 2 =>
          F (afpiTriple F r X₁ (m + 1)) (afpiInner F (afpiTriple F r X₁ (m + 1)) (r - 1)) := by
  cases k with | zero => rfl | succ m => cases m <;> rfl

/-- Zero-index value `afpiTriple F r X₁ 0 = X₁`. -/
@[simp]
theorem afpiTriple_zero {α : Type*} (F : α → α → α) (r : ℕ) (X₁ : α) :
    afpiTriple F r X₁ 0 = X₁ := by rfl

/-- Initial value `afpiTriple F r X₁ 1 = X₁`. -/
@[simp]
theorem afpiTriple_one {α : Type*} (F : α → α → α) (r : ℕ) (X₁ : α) :
    afpiTriple F r X₁ 1 = X₁ := by rfl

/-- Outer step of `afpiTriple` for `1 ≤ k`. -/
theorem afpiTriple_succ {α : Type*} (F : α → α → α) (r : ℕ) (X₁ : α) {k : ℕ} (hk : 1 ≤ k) :
    afpiTriple F r X₁ (k + 1) =
      F (afpiTriple F r X₁ k) (afpiInner F (afpiTriple F r X₁ k) (r - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, add_assoc]; rfl

/-- For `r = 2`, `afpiTriple` reduces to the doubling step
`afpiTriple F 2 X₁ (k + 1) = F (afpiTriple F 2 X₁ k) (afpiTriple F 2 X₁ k)` for `1 ≤ k`. -/
theorem afpiTriple_two_step {α : Type*} (F : α → α → α) (X₁ : α) {k : ℕ} (hk : 1 ≤ k) :
    afpiTriple F 2 X₁ (k + 1) = F (afpiTriple F 2 X₁ k) (afpiTriple F 2 X₁ k) := by
  rw [afpiTriple_succ F 2 X₁ hk, show (2 - 1 : ℕ) = 1 by rfl, afpiInner_one]

private lemma afpiInner_semigroupIter_eq {α : Type*} {D : Set α} {F : α → α → α}
    (hF : HasSemigroupPropOn D F) {X₁ : α} (hX₁ : X₁ ∈ D) {m l : ℕ}
    (hm : 1 ≤ m) (hl : 1 ≤ l) :
    afpiInner F (semigroupIter F X₁ m) l = semigroupIter F X₁ (l * m) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction q with
  | zero => simp
  | succ q ih =>
    have hq1 : 1 ≤ 1 + q := by omega
    have hqm : 1 ≤ (1 + q) * m := Nat.mul_pos hq1 hm
    rw [← add_assoc, afpiInner_succ F _ hq1, ih hq1,
      ← discreteFlow_eq hF hX₁ hm hqm,
      show m + (1 + q) * m = (1 + q + 1) * m by ring]

/-- For `HasSemigroupPropOn D F`, `X₁ ∈ D`, `1 < r`, and `1 ≤ k`,
`afpiTriple F r X₁ k = semigroupIter F X₁ (r ^ (k - 1))`. -/
theorem afpiTriple_eq_semigroupIter_pow_sub_one {α : Type*} {D : Set α} {F : α → α → α}
    (hF : HasSemigroupPropOn D F) {X₁ : α} (hX₁ : X₁ ∈ D) {r k : ℕ}
    (hr : 1 < r) (hk : 1 ≤ k) :
    afpiTriple F r X₁ k = semigroupIter F X₁ (r ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := by omega
    have hr1 : 1 ≤ r - 1 := by omega
    have hpow : 1 ≤ r ^ m := Nat.one_le_pow m r (by omega)
    have hrm : 1 ≤ (r - 1) * r ^ m := Nat.mul_pos hr1 hpow
    rw [← add_assoc, afpiTriple_succ F r X₁ hm1, ih hm1, Nat.add_sub_cancel_left,
      afpiInner_semigroupIter_eq hF hX₁ hpow hr1, ← discreteFlow_eq hF hX₁ hpow hrm,
      show r ^ m + (r - 1) * r ^ m = r ^ (m + 1) by
        calc r ^ m + (r - 1) * r ^ m = (1 + (r - 1)) * r ^ m := by ring
          _ = r * r ^ m := by rw [Nat.add_sub_cancel' hr.le]
          _ = r ^ (m + 1) := (pow_succ' r m).symm,
      add_assoc, Nat.add_sub_cancel_left]

/-- The AFPI iterate sequence `\widehat{H}_k` generated by `Algorithm \ref{aa3}`. -/
noncomputable def afpiSeq {n : ℕ} (A G H : Matrix (Fin n) (Fin n) ℂ) (r k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (afpiTriple dareAction r (A, G, H) k).2.2

/-- Definitional formula for `afpiSeq`. -/
theorem afpiSeq_def {n : ℕ} (A G H : Matrix (Fin n) (Fin n) ℂ) (r k : ℕ) :
    afpiSeq A G H r k = (afpiTriple dareAction r (A, G, H) k).2.2 := by rfl

/-- Zero-index value `afpiSeq A G H r 0 = H`. -/
@[simp]
theorem afpiSeq_zero {n : ℕ} (A G H : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) :
    afpiSeq A G H r 0 = H := by rfl

/-- Initial value `afpiSeq A G H r 1 = H`. -/
@[simp]
theorem afpiSeq_one {n : ℕ} (A G H : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) :
    afpiSeq A G H r 1 = H := by rfl

/-- For `1 < r` and `1 ≤ k`, `afpiSeq A G H r k = dareIter A G H H (r ^ (k - 1))`. -/
theorem afpiSeq_eq_dareIter_pow_sub_one {n : ℕ} {A G H : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) {r k : ℕ} (hr : 1 < r) (hk : 1 ≤ k) :
    afpiSeq A G H r k = dareIter A G H H (r ^ (k - 1)) := by
  rw [afpiSeq_def, afpiTriple_eq_semigroupIter_pow_sub_one (hasSemigroupPropOn_dareAction n)
      (mem_dareCone_iff.mpr ⟨hG, hH⟩) hr hk,
    dareAction_iter_H_eq_dareIter hG hH (Nat.one_le_pow (k - 1) r (by omega))]

/-- Shifted identity `afpiSeq A G H r (k + 1) = dareIter A G H H (r ^ k)` for all `k`. -/
theorem afpiSeq_succ_eq_dareIter_pow {n : ℕ} {A G H : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) {r : ℕ} (hr : 1 < r) (k : ℕ) :
    afpiSeq A G H r (k + 1) = dareIter A G H H (r ^ k) := by
  rw [afpiSeq_eq_dareIter_pow_sub_one hG hH hr (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]

end AFPI

/-! ### 4. R-Superlinear Convergence (`Theorem \ref{lem:conv}`) -/

section RSuperlinearConvergence

private lemma map_add_one_atTop :
    Filter.map (fun k : ℕ ↦ k + 1) Filter.atTop = Filter.atTop := by
  refine le_antisymm (Filter.tendsto_add_atTop_nat 1) fun S hS ↦ ?_
  rw [Filter.mem_map] at hS
  rw [Filter.mem_atTop_sets] at hS ⊢
  obtain ⟨N, hN⟩ := hS
  refine ⟨N + 1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
  rw [Nat.add_comm 1 m]; exact hN m (by omega)

private lemma isBoundedUnder_shift_iff (f : ℕ → ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ f (k + 1)) ↔
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := by
  simp only [Filter.IsBoundedUnder, Filter.IsBounded, Filter.eventually_map]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hB
    refine ⟨B, Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    rw [Nat.add_comm 1 m]; exact hN m (by omega)
  · rintro ⟨B, hB⟩
    exact ⟨B, (Filter.tendsto_add_atTop_nat 1).eventually hB⟩

private lemma limsup_shift_eq (f : ℕ → ℝ) :
    Filter.limsup (fun k ↦ f (k + 1)) Filter.atTop = Filter.limsup f Filter.atTop := by
  change Filter.limsup f (Filter.map (fun k : ℕ ↦ k + 1) Filter.atTop) =
    Filter.limsup f Filter.atTop
  rw [map_add_one_atTop]

private lemma limsup_comp_le_of_tendsto {u : ℕ → ℝ} {φ : ℕ → ℕ} {σ : ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hu_lim : Filter.limsup u Filter.atTop ≤ σ)
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ u (φ k)) ∧
      Filter.limsup (fun k ↦ u (φ k)) Filter.atTop ≤ σ := by
  have ⟨B, hB⟩ := hu_bdd
  have hcomp_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ u (φ k)) :=
    ⟨B, Filter.eventually_map.2 (hφ.eventually (Filter.eventually_map.1 hB))⟩
  have hcomp_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k ↦ u (φ k)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun k ↦ hu_nn (φ k))
  refine ⟨hcomp_bdd, (Filter.limsup_le_iff hcomp_cobdd hcomp_bdd).2 fun y hy ↦ ?_⟩
  exact hφ.eventually (Filter.eventually_lt_of_limsup_lt (hu_lim.trans_lt hy) hu_bdd)

private lemma limsup_rpow_const_le {u : ℕ → ℝ} {p σ : ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hu_lim : Filter.limsup u Filter.atTop ≤ σ) (hp : 0 < p) (hσ : 0 ≤ σ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (u k) ^ p) ∧
      Filter.limsup (fun k ↦ (u k) ^ p) Filter.atTop ≤ σ ^ p := by
  have ⟨B, hB⟩ := hu_bdd
  have hpow_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (u k) ^ p) :=
    ⟨(max B 0) ^ p, Filter.eventually_map.2 <| (Filter.eventually_map.1 hB).mono fun k hk ↦
      Real.rpow_le_rpow (hu_nn k) (hk.trans (le_max_left B 0)) hp.le⟩
  have hpow_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k ↦ (u k) ^ p) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun k ↦ Real.rpow_nonneg (hu_nn k) p)
  refine ⟨hpow_bdd, (Filter.limsup_le_iff hpow_cobdd hpow_bdd).2 fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := (Real.rpow_nonneg hσ p).trans_lt hy
  have hy_root_pow : (y ^ p⁻¹) ^ p = y := by
    rw [← Real.rpow_mul hy_pos.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hσ_lt : σ < y ^ p⁻¹ :=
    (Real.rpow_lt_rpow_iff hσ (Real.rpow_nonneg hy_pos.le _) hp).mp (hy_root_pow.symm ▸ hy)
  let t : ℝ := (σ + y ^ p⁻¹) / 2
  have hev := Filter.eventually_lt_of_limsup_lt
    (hu_lim.trans_lt (by dsimp [t]; linarith : σ < t)) hu_bdd
  filter_upwards [hev] with k hk
  exact (Real.rpow_le_rpow (hu_nn k) hk.le hp.le).trans_lt
    ((Real.rpow_lt_rpow (by dsimp [t]; linarith : 0 ≤ t)
      (by dsimp [t]; linarith : t < y ^ p⁻¹) hp).trans_eq hy_root_pow)

open scoped Matrix.Norms.L2Operator in
/-- **Theorem `\ref{lem:conv}` (with index shift)**: under `G ≥ 0`, `H ≥ 0`,
`(dareSuperSet A G H).Nonempty`, `H ≠ 0`, and `1 < r`, the AFPI sequence `afpiSeq A G H r`
converges R-superlinearly of order `r` to `X_⋆ = minimalDareSol A G H`, with
`limsup_{k → ∞} (inducedMatrixNorm e (afpiSeq A G H r k - X_⋆))^(1 / r^(k - 1)) ≤
stableSpecMaxSq (closedLoop A G X_⋆) < 1` (equivalently for `(k + 1)` with exponent `1 / r^k`),
and `limsup_{k → ∞} (inducedMatrixNorm e (afpiSeq A G H r k - X_⋆))^(1 / r^k) ≤
(stableSpecMaxSq (closedLoop A G X_⋆))^(1 / r) < 1`. -/
theorem afpiSeq_converges_minimalSol_rSuperlinear {n : ℕ}
    {A G H : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) (hH : H.PosSemidef)
    (hne : (dareSuperSet A G H).Nonempty) (hH_ne : H ≠ 0) {r : ℕ} (hr : 1 < r) :
    let Xstar := minimalDareSol A G H
    Tendsto (afpiSeq A G H r) atTop (𝓝 Xstar) ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V),
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^
            (((r : ℝ) ^ (k - 1))⁻¹)) ∧
        Filter.limsup
          (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^
            (((r : ℝ) ^ (k - 1))⁻¹)) Filter.atTop ≤
          stableSpecMaxSq (closedLoop A G Xstar) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
          (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r (k + 1) - Xstar)) ^
            (((r : ℝ) ^ k)⁻¹)) ∧
        Filter.limsup
          (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r (k + 1) - Xstar)) ^
            (((r : ℝ) ^ k)⁻¹)) Filter.atTop ≤
          stableSpecMaxSq (closedLoop A G Xstar) ∧
        Filter.limsup
          (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^
            (((r : ℝ) ^ k)⁻¹)) Filter.atTop ≤
          (stableSpecMaxSq (closedLoop A G Xstar)) ^ ((r : ℝ)⁻¹) ∧
        (stableSpecMaxSq (closedLoop A G Xstar)) ^ ((r : ℝ)⁻¹) < 1 ∧
        IsRSuperlinearConvergent e r (afpiSeq A G H r) Xstar := by
  intro Xstar
  have hrlin := dareIter_converges_minimalSol_rLinear hG hH hne hH_ne
  have hσ_lt : stableSpecMaxSq (closedLoop A G Xstar) < 1 := hrlin.2.2.2.1
  have hσ_nonneg := stableSpecMaxSq_nonneg (closedLoop A G Xstar)
  have hinv_r_pos : (0 : ℝ) < (r : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast (by omega : 0 < r))
  have hσ_rpow_lt : (stableSpecMaxSq (closedLoop A G Xstar)) ^ ((r : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one hσ_nonneg hσ_lt hinv_r_pos
  have hpow_sub_tendsto : Tendsto (fun k : ℕ ↦ r ^ (k - 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦
      (by omega : N ≤ k - 1).trans (Nat.lt_pow_self hr).le⟩
  have hpow_tendsto : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (Nat.lt_pow_self hr).le⟩
  have hlim_afpi : Tendsto (afpiSeq A G H r) atTop (𝓝 Xstar) :=
    (hrlin.2.1.comp hpow_sub_tendsto).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ (afpiSeq_eq_dareIter_pow_sub_one hG hH hr hk).symm)
  have h_l2 := hrlin.2.2.2.2 (LinearEquiv.refl ℂ (Fin n → ℂ))
  have h_l2_rate : Filter.limsup
      (fun k : ℕ ↦ ‖dareIter A G H H k - Xstar‖ ^ ((k : ℝ)⁻¹)) Filter.atTop ≤
      stableSpecMaxSq (closedLoop A G Xstar) := by
    rw [← limsup_inducedMatrixNorm_rpow_inv_eq_l2 (LinearEquiv.refl ℂ (Fin n → ℂ))]
    exact h_l2.1
  have h_l2_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ ‖dareIter A G H H k - Xstar‖ ^ ((k : ℝ)⁻¹)) :=
    (isRLinearConvergent_iff_l2 (LinearEquiv.refl ℂ (Fin n → ℂ)) (dareIter A G H H) Xstar).mp
      h_l2.2 |>.1
  have h_sub_l2 := limsup_comp_le_of_tendsto
    (fun k ↦ Real.rpow_nonneg (norm_nonneg (dareIter A G H H k - Xstar)) ((k : ℝ)⁻¹))
    h_l2_bdd h_l2_rate hpow_tendsto
  have h_succ_l2_eq :
      (fun k : ℕ ↦ ‖afpiSeq A G H r (k + 1) - Xstar‖ ^ (((r : ℝ) ^ k)⁻¹)) =
        (fun k : ℕ ↦ ‖dareIter A G H H (r ^ k) - Xstar‖ ^ ((↑(r ^ k) : ℝ)⁻¹)) := by
    ext k; rw [afpiSeq_succ_eq_dareIter_pow hG hH hr k, Nat.cast_pow]
  refine ⟨hlim_afpi, fun e ↦ ?_⟩
  have hsucc_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r (k + 1) - Xstar)) ^
        (((r : ℝ) ^ k)⁻¹)) :=
    (isBoundedUnder_inducedMatrixNorm_rpow_pow_inv_iff_l2 e hr
      (fun k ↦ afpiSeq A G H r (k + 1)) Xstar).mpr (h_succ_l2_eq ▸ h_sub_l2.1)
  have hsucc_rate : Filter.limsup
      (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r (k + 1) - Xstar)) ^
        (((r : ℝ) ^ k)⁻¹)) Filter.atTop ≤
      stableSpecMaxSq (closedLoop A G Xstar) := by
    rw [limsup_inducedMatrixNorm_rpow_pow_inv_eq_l2 e hr, h_succ_l2_eq]; exact h_sub_l2.2
  have hshift_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^
        (((r : ℝ) ^ (k - 1))⁻¹)) := by
    rw [← isBoundedUnder_shift_iff]; simpa only [Nat.add_sub_cancel] using hsucc_bdd
  have hshift_rate : Filter.limsup
      (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^
        (((r : ℝ) ^ (k - 1))⁻¹)) Filter.atTop ≤
      stableSpecMaxSq (closedLoop A G Xstar) := by
    rw [← limsup_shift_eq]; simpa only [Nat.add_sub_cancel] using hsucc_rate
  have hrpow_rel := limsup_rpow_const_le
    (fun k ↦ Real.rpow_nonneg (inducedMatrixNorm_nonneg e (afpiSeq A G H r k - Xstar))
      (((r : ℝ) ^ (k - 1))⁻¹)) hshift_bdd hshift_rate hinv_r_pos hσ_nonneg
  have hev_eq : (fun k : ℕ ↦
      ((inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^ (((r : ℝ) ^ (k - 1))⁻¹)) ^
        ((r : ℝ)⁻¹)) =ᶠ[Filter.atTop]
      (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [← Real.rpow_mul (inducedMatrixNorm_nonneg e _), ← mul_inv,
      show (r : ℝ) ^ (k - 1) * (r : ℝ) = (r : ℝ) ^ k by
        conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]]
  have h_unshifted_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹)) := by
    obtain ⟨B, hB⟩ := hrpow_rel.1
    exact ⟨B, Filter.eventually_map.2 ((Filter.eventually_map.1 hB).mp
      (hev_eq.mono fun k hkeq hkB ↦ by dsimp at hkeq; rwa [← hkeq]))⟩
  have h_unshifted_rate : Filter.limsup
      (fun k : ℕ ↦ (inducedMatrixNorm e (afpiSeq A G H r k - Xstar)) ^ (((r : ℝ) ^ k)⁻¹))
      Filter.atTop ≤ (stableSpecMaxSq (closedLoop A G Xstar)) ^ ((r : ℝ)⁻¹) := by
    rw [← Filter.limsup_congr hev_eq]; exact hrpow_rel.2
  refine ⟨hshift_bdd, hshift_rate, hsucc_bdd, hsucc_rate, h_unshifted_rate, hσ_rpow_lt, ?_⟩
  rw [isRSuperlinearConvergent_iff]
  refine ⟨hr, h_unshifted_bdd, ((stableSpecMaxSq (closedLoop A G Xstar)) ^ ((r : ℝ)⁻¹) + 1) / 2,
    ⟨by linarith [Real.rpow_nonneg hσ_nonneg ((r : ℝ)⁻¹)], by linarith⟩,
    h_unshifted_rate.trans (by linarith)⟩

end RSuperlinearConvergence

end Papers.arxiv_2110_11706
