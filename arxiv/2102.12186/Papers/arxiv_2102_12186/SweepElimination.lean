module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Serkh, Vladimir Rokhlin, "A Provably
   Componentwise Backward Stable $O(n^2)$ QR Algorithm for the Diagonalization of Colleague
   Matrices", arXiv:2102.12186 (v1), https://arxiv.org/abs/2102.12186. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12186.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
/-!
# Superdiagonal Elimination Sweep (Algorithm 1 and Lemma 4.1)

Floating-point and exact-arithmetic formalization of Algorithm 1 (`\label{alg:elim}`), reducing
$A + p q^*$ from lower-Hessenberg to lower-triangular form via $n - 1$ descending $\mathrm{SU}(2)$
plane rotations while tracking generators of $U A$ and $U p$ (`arXiv:2102.12186v1`,
`manuscript.tex`, lines 1232–1366 and 1670–2394; errata: None).
-/

public section
namespace Papers.arxiv_2102_12186
open Matrix
open scoped Matrix Matrix.Norms.Frobenius
/-! ### 1. Off-diagonal conjugate symmetry (`IsOffDiagHermitian`) -/
/-- Off-diagonal conjugate symmetry. -/ def IsOffDiagHermitian {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j : Fin n, i ≠ j → A i j = star (A j i)
theorem isOffDiagHermitian_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : IsOffDiagHermitian A ↔ ∀ i
  j : Fin n, i ≠ j → A i j = star (A j i) := by rfl
@[simp, grind =] theorem isOffDiagHermitian_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
  IsOffDiagHermitian A ↔ ∀ i j : Fin n, i ≠ j → A i j = star (A j i) := by rfl
/-- Hermitian implies `IsOffDiagHermitian`. -/ theorem IsHermitian.isOffDiagHermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : IsOffDiagHermitian A := fun i j _ ↦ by
  simpa only [conjTranspose_apply] using congr_fun (congr_fun hA.symm i) j
/-- Scalar shifts preserve `IsOffDiagHermitian`. -/ theorem IsOffDiagHermitian.sub_smul_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsOffDiagHermitian A) (μ : ℂ) : IsOffDiagHermitian
    (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) := fun i j hij ↦ by simp [hij, hij.symm, hA i j hij]
/-- Generator form. -/ theorem eq_hermitianFromGenerators_of_isOffDiagHermitian {n : ℕ} {A :
  Matrix (Fin n) (Fin n) ℂ} (hA : IsOffDiagHermitian A) {p q : Fin n → ℂ} (hH : (A + rankOne p
  q).IsLowerHessenberg) : A = hermitianFromGenerators A.diag (superdiag A) p q := by
  have hup {u v : Fin n} (huv : (u : ℕ) ≤ (v : ℕ)) : A u v = hermitianFromGenerators A.diag
    (superdiag A) p q u v :=
    if h1 : (u : ℕ) + 1 < (v : ℕ) then (by
      have h0 := isLowerHessenberg_fin_iff.mp hH u v h1; rw [Matrix.add_apply, rankOne_apply] at h0
      rw [hermitianFromGenerators_apply_of_gt_succ _ _ _ _ h1]; linear_combination h0)
    else if h2 : (u : ℕ) + 1 = (v : ℕ) then (by
      rw [hermitianFromGenerators_apply_of_eq_succ _ _ _ _ h2, superdiag_apply]
      exact congrArg _ (Fin.ext h2.symm))
    else (by obtain rfl : u = v := Fin.ext (by omega); simp)
  ext i j; exact if hij : (i : ℕ) ≤ (j : ℕ) then hup hij else (by
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega); rw [hA i j hne, hup (by omega),
      hermitianFromGenerators_apply_eq_star_of_ne _ _ _ _ hne.symm, star_star])
/-! ### 2. Floating-point guard helper and rounding records for Algorithm 1 -/
/-- Rounding record for `|x0|² + |x1|²`. -/ @[ext] structure SqNorm2Round where
  /-- Rounding errors of `x0.re²`, `x0.im²`, `x1.re²`, `x1.im²`, `|x0|²`, `|x1|²`, and sum. -/
  (sq0Re sq0Im sq1Re sq1Im add0 add1 addSum : ℝ)
/-- Error bound predicate. -/ def SqNorm2Round.BoundedBy (ρ : SqNorm2Round) (u : ℝ) : Prop :=
  |ρ.sq0Re| ≤ u ∧ |ρ.sq0Im| ≤ u ∧ |ρ.sq1Re| ≤ u ∧ |ρ.sq1Im| ≤ u ∧ |ρ.add0| ≤ u ∧ |ρ.add1| ≤ u ∧
  |ρ.addSum| ≤ u
/-- Zero record. -/ def SqNorm2Round.zero : SqNorm2Round := ⟨0, 0, 0, 0, 0, 0, 0⟩
/-- Uniform record. -/ def SqNorm2Round.uniform (δ : ℝ) : SqNorm2Round := ⟨δ, δ, δ, δ, δ, δ, δ⟩
@[simp] theorem SqNorm2Round.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) : SqNorm2Round.zero.BoundedBy u :=
  by simp [BoundedBy, zero, hu]
theorem SqNorm2Round.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) : (SqNorm2Round.uniform
  δ).BoundedBy u := ⟨hδ, hδ, hδ, hδ, hδ, hδ, hδ⟩
/-- Computed `|x0|² + |x1|²`. -/ def flSqNorm2 (x0 x1 : ℂ) (ρ : SqNorm2Round) : ℝ :=
  FloatingPoint.flAdd (FloatingPoint.flAdd (FloatingPoint.flMul x0.re x0.re ρ.sq0Re)
  (FloatingPoint.flMul x0.im x0.im ρ.sq0Im) ρ.add0) (FloatingPoint.flAdd (FloatingPoint.flMul x1.re
  x1.re ρ.sq1Re) (FloatingPoint.flMul x1.im x1.im ρ.sq1Im) ρ.add1) ρ.addSum
@[simp] theorem flSqNorm2_zero (x0 x1 : ℂ) : flSqNorm2 x0 x1 SqNorm2Round.zero = ‖x0‖ ^ 2 + ‖x1‖ ^
  2 := by simp [flSqNorm2, SqNorm2Round.zero, Complex.sq_norm, Complex.normSq_apply]
private lemma flSq1_bounds {z : ℂ} {d1 d2 e u : ℝ} (hu : u ≤ 1 / 16) (h1 : |d1| ≤ u)
    (h2 : |d2| ≤ u) (h3 : |e| ≤ u) :
    let v := FloatingPoint.flAdd (FloatingPoint.flMul z.re z.re d1)
      (FloatingPoint.flMul z.im z.im d2) e
    (3 / 4) * ‖z‖ ^ 2 ≤ v ∧ v ≤ (5 / 4) * ‖z‖ ^ 2 := by
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1; obtain ⟨h2l, h2u⟩ := abs_le.mp h2; obtain ⟨h3l, h3u⟩ :=
    abs_le.mp h3; have hz : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 :=
    (by rw [Complex.sq_norm, Complex.normSq_apply]); set s := z.re * z.re * (1 + d1) + z.im * z.im *
    (1 + d2); have hs : (7 / 8) * ‖z‖ ^ 2 ≤ s ∧ s ≤ (9 / 8) * ‖z‖ ^ 2 :=
    ⟨by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im],
     by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]⟩
  simp only [FloatingPoint.flAdd_def, FloatingPoint.flMul_def]
  exact ⟨by nlinarith [sq_nonneg ‖z‖], by nlinarith [sq_nonneg ‖z‖]⟩
/-- Relative `(1/2, 2)` bounds. -/ theorem flSqNorm2_bounds {u : ℝ} (hu16 : u ≤ 1 / 16) {ρ :
  SqNorm2Round} (hρ : ρ.BoundedBy u) (x0 x1 : ℂ) : (1 / 2) * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) ≤ flSqNorm2 x0
  x1 ρ ∧ flSqNorm2 x0 x1 ρ ≤ 2 * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
  rcases hρ with ⟨h0r, h0i, h1r, h1i, ha0, ha1, has⟩; obtain ⟨hl, hu⟩ := abs_le.mp has; have hb0 :=
    flSq1_bounds hu16 h0r h0i ha0 (z := x0); have hb1 := flSq1_bounds hu16 h1r h1i ha1 (z := x1);
    dsimp only at hb0 hb1; simp only [flSqNorm2, FloatingPoint.flAdd_def] at hb0 hb1 ⊢; exact
    ⟨by nlinarith [sq_nonneg ‖x0‖, sq_nonneg ‖x1‖], by nlinarith [sq_nonneg ‖x0‖, sq_nonneg ‖x1‖]⟩
/-- Step rounding record for Algorithm 1. -/ @[ext] structure ElimStepRound where
  /-- Complex multiplication errors for `pq0` and `pq1`. -/ (mulPQ0 mulPQ1 : ComplexMulRound)
  /-- Complex addition errors for `v0` and `v1`. -/ (addV0 addV1 : ComplexAddRound)
  /-- Error of `flElimRot2` (Line 4). -/ rotQ : ElimRotRound
  /-- Error of `qtil k₁ * star (p k_{-1})` (Line 6). -/ mulSubSub : ComplexMulRound
  /-- Rotation matvec errors (Lines 6, 8–10). -/ (mvSubSub mvDiagSub mvSupDiag mvP : MatVec2Round)
  /-- Guard squared-norm errors (Line 11). -/ (normPQ normBD : SqNorm2Round)
  /-- Error of `β_new k / star (q k₁)` (Line 12). -/ divCorr : ComplexDivRound
  /-- Error of `qtil` rotation (Line 14). -/ mvQtil : MatVec2Round
/-- Error bound predicate. -/ def ElimStepRound.BoundedBy (ρ : ElimStepRound) (u : ℝ) : Prop :=
  ρ.mulPQ0.BoundedBy u ∧ ρ.mulPQ1.BoundedBy u ∧ ρ.addV0.BoundedBy u ∧ ρ.addV1.BoundedBy u ∧
  ρ.rotQ.BoundedBy u ∧ ρ.mulSubSub.BoundedBy u ∧ ρ.mvSubSub.BoundedBy u ∧ ρ.mvDiagSub.BoundedBy u ∧
  ρ.mvSupDiag.BoundedBy u ∧ ρ.mvP.BoundedBy u ∧ ρ.normPQ.BoundedBy u ∧ ρ.normBD.BoundedBy u ∧
  ρ.divCorr.BoundedBy u ∧ ρ.mvQtil.BoundedBy u
/-- Zero record. -/ def ElimStepRound.zero : ElimStepRound := ⟨.zero, .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩
/-- Uniform record. -/ def ElimStepRound.uniform (δ : ℝ) : ElimStepRound := ⟨.uniform δ, .uniform
  δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ, .uniform
  δ, .uniform δ, .uniform δ, .uniform δ, .uniform δ⟩
@[simp] theorem ElimStepRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) : ElimStepRound.zero.BoundedBy u
  := by simp [BoundedBy, zero, hu]
theorem ElimStepRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (ElimStepRound.uniform δ).BoundedBy u :=
  let c := ComplexMulRound.boundedBy_uniform hδ; let a := ComplexAddRound.boundedBy_uniform hδ
  let m := MatVec2Round.boundedBy_uniform hδ; let s := SqNorm2Round.boundedBy_uniform hδ
  ⟨c, c, a, a, ElimRotRound.boundedBy_uniform hδ, c, m, m, m, m, s, s,
    ComplexDivRound.boundedBy_uniform hδ, m⟩
/-- Sweep rounding schedule. -/ abbrev ElimSweepRound (n : ℕ) := Fin (n - 1) → ElimStepRound
/-- Sweep error bound. -/ def ElimSweepRound.BoundedBy {n : ℕ} (ρ : ElimSweepRound n) (u : ℝ) :
  Prop := ∀ k : Fin (n - 1), (ρ k).BoundedBy u
/-- Zero schedule. -/ def ElimSweepRound.zero {n : ℕ} : ElimSweepRound n := fun _ ↦ .zero
/-- Uniform. -/ def ElimSweepRound.uniform {n : ℕ} (δ : ℝ) : ElimSweepRound n := fun _ ↦ .uniform δ
@[simp] theorem ElimSweepRound.boundedBy_zero {n : ℕ} {u : ℝ} (hu : 0 ≤ u) : (ElimSweepRound.zero
  (n := n)).BoundedBy u := fun _ ↦ ElimStepRound.boundedBy_zero hu
theorem ElimSweepRound.boundedBy_uniform {n : ℕ} {δ u : ℝ} (hδ : |δ| ≤ u) : (ElimSweepRound.uniform
  (n := n) δ).BoundedBy u := fun _ ↦ ElimStepRound.boundedBy_uniform hδ
/-! ### 3. Algorithm 1 (`algElim`) and associated exact rotations -/
/-- Loop state `(d, β, γ, p, qtil)` of Algorithm 1. -/ @[ext] structure ElimState (n : ℕ) where
  /-- Current diagonal vector `d`. -/ d : Fin n → ℂ
  /-- Current superdiagonal and subdiagonal vectors `β`, `γ`. -/ (β γ : Fin (n - 1) → ℂ)
  /-- Current generator `p` and rotated auxiliary copy `qtil`. -/ (p qtil : Fin n → ℂ)
/-- Output `(d, γ, p, Qhat, Q)` of Algorithm 1. -/ @[ext] structure ElimOutput (n : ℕ) where
  /-- Computed diagonal `\underline{\hat d}`. -/ d : Fin n → ℂ
  /-- Computed subdiagonal `\underline{\hat \gamma}`. -/ γ : Fin (n - 1) → ℂ
  /-- Computed generator `\underline{\hat p}`. -/ p : Fin n → ℂ
  /-- Computed/exact $2 \times 2$ rotations. -/ (Qhat Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
private abbrev i0 {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k.1, by omega⟩
private abbrev i1 {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k.1 + 1, by omega⟩
private abbrev km1 {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k.1 - 1, by omega⟩
private abbrev km1s {n : ℕ} (k : Fin (n - 1)) : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
private lemma i0_ne_i1 {n} (k : Fin (n - 1)) : i0 k ≠ i1 k := Fin.ne_of_val_ne k.1.ne_add_one
/-- Eliminated 2-vector in Line 4 of Algorithm 1. -/ def elimStepVec {n : ℕ} (k : Fin (n - 1))
  (q : Fin n → ℂ) (stepρ : ElimStepRound) (st : ElimState n) : Fin 2 → ℂ := ![flCAdd (st.β k)
  (flCMul (st.p (i0 k)) (star (q (i1 k))) stepρ.mulPQ0) stepρ.addV0, flCAdd (st.d (i1 k))
  (flCMul (st.p (i1 k)) (star (q (i1 k))) stepρ.mulPQ1) stepρ.addV1]
private noncomputable def corrP0 (β0 d1 pq0 pq1 sup0 pRot0 q1 : ℂ) (ρ : ElimStepRound) : ℂ := if
  flSqNorm2 β0 d1 ρ.normBD < flSqNorm2 pq0 pq1 ρ.normPQ then -flCDiv sup0 (star q1) ρ.divCorr else
  pRot0
/-- Loop step (Lines 4–14) of Algorithm 1. -/ noncomputable def elimStep {n : ℕ} (k : Fin (n - 1))
    (q : Fin n → ℂ) (stepρ : ElimStepRound) (st : ElimState n) : ElimState n :=
  let pq0 := flCMul (st.p (i0 k)) (star (q (i1 k))) stepρ.mulPQ0
  let pq1 := flCMul (st.p (i1 k)) (star (q (i1 k))) stepρ.mulPQ1
  let Qhat := flElimRot2 (elimStepVec k q stepρ st) stepρ.rotQ
  let diagSub := flMatVec2 Qhat ![st.d (i0 k), st.γ k] stepρ.mvDiagSub
  let supDiag := flMatVec2 Qhat ![st.β k, st.d (i1 k)] stepρ.mvSupDiag
  let pRot := flMatVec2 Qhat ![st.p (i0 k), st.p (i1 k)] stepρ.mvP
  let p0New := corrP0 (st.β k) (st.d (i1 k)) pq0 pq1 (supDiag 0) (pRot 0) (q (i1 k)) stepρ
  let qRot := flMatVec2 Qhat ![st.qtil (i0 k), st.qtil (i1 k)] stepρ.mvQtil
  { d := fun i ↦ if i = i0 k then diagSub 0 else if i = i1 k then supDiag 1 else st.d i,
    β := fun j ↦ if j = k then supDiag 0 else st.β j,
    γ := fun j ↦ if j = k then diagSub 1 else if 0 < k.1 ∧ j = km1s k then
        (flMatVec2 Qhat ![st.γ (km1s k), -flCMul (st.qtil (i1 k)) (star (st.p (km1 k)))
          stepρ.mulSubSub] stepρ.mvSubSub) 0 else st.γ j,
    p := fun i ↦ if i = i0 k then p0New else if i = i1 k then pRot 1 else st.p i,
    qtil := fun i ↦ if i = i0 k then qRot 0 else if i = i1 k then qRot 1 else st.qtil i }
/-- Suffix state. -/ noncomputable def elimStateAt {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ)
  (p q : Fin n → ℂ) (ρ : ElimSweepRound n) (s : ℕ) : ElimState n := if hs : s < n - 1 then
  elimStep ⟨s, hs⟩ q (ρ ⟨s, hs⟩) (elimStateAt d β p q ρ (s + 1)) else ⟨d, β, star β, p, q⟩
termination_by (n - 1) - s
theorem elimStateAt_of_ge {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (ρ :
  ElimSweepRound n) {s : ℕ} (hs : n - 1 ≤ s) : elimStateAt d β p q ρ s = ⟨d, β, star β, p, q⟩ :=
  by rw [elimStateAt, dite_eq_right (by omega)]
theorem elimStateAt_step {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (ρ :
  ElimSweepRound n) (k : Fin (n - 1)) : elimStateAt d β p q ρ k.1 = elimStep k q (ρ k) (elimStateAt
  d β p q ρ (k.1 + 1)) := by rw [elimStateAt, dite_eq_left k.2]
/-- Algorithm 1 (`\label{alg:elim}`). -/ noncomputable def algElim {n : ℕ} (d : Fin n → ℂ)
    (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) (ρ : ElimSweepRound n) : ElimOutput n :=
  let st0 := elimStateAt d β p q ρ 0
  let vAt (k : Fin (n - 1)) := elimStepVec k q (ρ k) (elimStateAt d β p q ρ (k.1 + 1))
  { d := st0.d, γ := st0.γ, p := st0.p, Qhat := fun k ↦ flElimRot2 (vAt k) (ρ k).rotQ,
    Q := fun k ↦ elimRot2 (vAt k) }
/-- Upper-Hessenberg matrix `\hat B` reconstructed from `algElim` outputs (`\label{bhatdef}`). -/
def elimBhat {n : ℕ} (out : ElimOutput n) (q : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  upperHessenbergFromTriGenerators out.d out.γ out.p q
/-- Every exact step rotation `Q k` associated with `algElim` belongs to `SU(2)`. -/
theorem algElim_Q_mem_specialUnitaryGroup {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin
  n → ℂ) (ρ : ElimSweepRound n) (k : Fin (n - 1)) : (algElim d β p q ρ).Q k ∈
  Matrix.specialUnitaryGroup (Fin 2) ℂ := elimRot2_mem_specialUnitaryGroup _
/-- Forward error bound `‖Qhat k - Q k‖ ≤ 8 * u` for every computed rotation in `algElim`. -/
theorem algElim_Qhat_sub_Q_le {n : ℕ} (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) {u :
  ℝ} (hu0 : 0 ≤ u) (hu16 : u ≤ 1 / 16) {ρ : ElimSweepRound n} (hρ : ElimSweepRound.BoundedBy ρ u)
  (k : Fin (n - 1)) : ‖(algElim d β p q ρ).Qhat k - (algElim d β p q ρ).Q k‖ ≤ 8 * u :=
  norm_flElimRot2_sub_le hu0 hu16 (hρ k).2.2.2.2.1 _
/-! ### 4. Stepwise invariants and forward error analysis (Lemma 4.1) -/
private abbrev lp2 {m : ℕ} (v : Fin m → ℂ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
private noncomputable abbrev uhs {m : ℕ} := @upperHessenbergSeminorm m
private abbrev SU2 := specialUnitaryGroup (Fin 2) ℂ
private abbrev pss {m : ℕ} := @planeSweepSuffix m
private abbrev vPair {m : ℕ} (v : Fin m → ℂ) (k : Fin (m - 1)) : Fin 2 → ℂ := ![v (i0 k), v (i1 k)]
private abbrev mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
private abbrev mll {b c a : ℝ} (h : b ≤ c) (ha : 0 ≤ a) := mul_le_mul_of_nonneg_left h ha
private abbrev nnn {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
private abbrev uhs_nn {m : ℕ} := @upperHessenbergSeminorm_nonneg m
private abbrev eq_hfg := @eq_hermitianFromGenerators_of_isOffDiagHermitian
private abbrev su2_u2 {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M ∈ SU2) :=
  specialUnitaryGroup_le_unitaryGroup h
private abbrev hfg_gt {m} := @hermitianFromGenerators_apply_of_gt_succ m
private abbrev hfg_eq {m} := @hermitianFromGenerators_apply_of_eq_succ m
private abbrev uhfg_lt {m} := @upperHessenbergFromTriGenerators_apply_of_lt m
private abbrev uhfg_sub {m} := @upperHessenbergFromTriGenerators_apply_of_succ_eq m
private lemma sq_lp2_pair (a b : ℂ) : ‖lp2 ![a, b]‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
private lemma lp2_pair_le (a b : ℂ) : ‖lp2 ![a, b]‖ ≤ ‖a‖ + ‖b‖ := by
  rw [← sq_le_sq₀ (nnn _) (by positivity), sq_lp2_pair]; nlinarith [nnn a, nnn b]
private lemma norm_le_lp2 {m : ℕ} (v : Fin m → ℂ) (i : Fin m) : ‖v i‖ ≤ ‖lp2 v‖ := by
  rw [← sq_le_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq]; exact Finset.single_le_sum (fun j _
    ↦ sq_nonneg ‖(lp2 v).ofLp j‖) (Finset.mem_univ i)
private abbrev su2_mv_le {M} (hM : M ∈ SU2) (v) (r) := (norm_le_lp2 _ r).trans_eq
  (norm_toLp_unitary_mulVec (su2_u2 hM) v)
private lemma sq_add_sq_bds {x y c₁ c₂ c₃ r u : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hc1 : 0 ≤ c₁) (hc2
  : 0 ≤ c₂) (hru : 0 ≤ r * u) (hc : c₁ ^ 2 + c₂ ^ 2 ≤ c₃ ^ 2) (hx : x ≤ c₁ * r * u) (hy : y ≤ c₂ *
  r * u) : x ^ 2 + y ^ 2 ≤ (c₃ * r * u) ^ 2 := by
  rw [mul_assoc c₁] at hx; rw [mul_assoc c₂] at hy; rw [mul_assoc c₃]; nlinarith [(sq_le_sq₀ hx0
    (mul_nonneg hc1 hru)).mpr hx, (sq_le_sq₀ hy0 (mul_nonneg hc2 hru)).mpr hy, mlr hc (sq_nonneg (r
    * u))]
private lemma u_bds {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hun : 4096 * ((n : ℝ) + 1) ^ 2 * u ≤ 1) : u ≤ 1
  / 16 ∧ 4096 * (n : ℝ) * u ≤ 1 := by
  have h1 := mlr (show 4096 ≤ 4096 * ((n : ℝ) + 1) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    hu0; have hn := mlr (show 4096 * (n : ℝ) ≤ 4096 * ((n : ℝ) + 1) ^ 2 by
      nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]) hu0
  exact ⟨by linarith, by linarith⟩
private lemma back_rec {e : ℕ → ℝ} {n m : ℕ} {c u b : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hb : 0 ≤ b)
  (hsmall : 2 * c * (n : ℝ) * u ≤ 1) (hge : ∀ t, n - 1 ≤ t → e t ≤ 0) (hstep : ∀ t, m ≤ t → t < n -
  1 → e t ≤ (1 + c * u) * e (t + 1) + b) : ∀ t, m ≤ t → e t ≤ 2 * (n : ℝ) * b := by
  have hrec : ∀ j t, (n - 1) - t = j → m ≤ t → e t ≤ 2 * (j : ℝ) * b := by
    intro j; induction j with
    | zero => intro t _ _; simpa using hge t (by omega)
    | succ j ih =>
      intro t _ hmt; have hjn : (j : ℝ) ≤ n := (by exact_mod_cast (show j ≤ n by omega)); have h1 :
        2 * c * (j : ℝ) * u ≤ 1 := (by nlinarith [mlr (mll hjn hc) hu]); push_cast; nlinarith [ih
        (t + 1) (by omega) (by omega), hstep t hmt (by omega), mul_nonneg hc hu]
  intro t hmt; have htn : (((n - 1) - t : ℕ) : ℝ) ≤ n :=
    (by exact_mod_cast (show (n - 1) - t ≤ n by omega)); exact (hrec ((n - 1) - t) t rfl hmt).trans
    (mlr (by linarith) hb)
private lemma subsub_calc {dq qh sub bh g err T p0 An E u nr : ℝ} (hu0 : 0 ≤ u) (hT0 : 0 ≤ T) (hp0
  : 0 ≤ p0) (hA0 : 0 ≤ An) (hn1 : 1 ≤ nr) (hnu : 4096 * nr * u ≤ 1) (hdq : dq ≤ 376 * nr * T * u)
  (hqh : qh ≤ T + dq) (hpT : p0 * T ≤ An) (hsub : sub ≤ 6 * u * qh * p0 + dq * p0) (hbh : bh ≤ An +
  sub) (hg : g ≤ An + E) (herr : err ≤ 188 * (g + bh) * u + sub) : err ≤ 952 * nr * An * u + 188 *
  E * u := by
  have hdqT : dq ≤ T :=
    (by nlinarith [mlr hnu hT0, mul_nonneg (show 0 ≤ nr * u by positivity) hT0]); have hpTn : p0 *
    T ≤ nr * An := (by nlinarith); have hb1 : 6 * u * qh * p0 ≤ 12 * nr * An * u := by
    nlinarith [mul_nonneg hu0 hp0, mlr hpTn hu0, mul_nonneg (show 0 ≤ nr * An by positivity) hu0]
  have hb2 : dq * p0 ≤ 376 * nr * An * u :=
    (by nlinarith [mlr hdq hp0, mll hpT (show 0 ≤ 376 * nr * u by positivity)]); have hsubA : sub ≤
    An := (by nlinarith [mlr hnu hA0, mul_nonneg (show 0 ≤ nr * u by positivity) hA0]); nlinarith
    [mlr (show g + bh ≤ 3 * An + E by linarith) hu0, mul_nonneg hA0 hu0]
private lemma step_final_arith {d br tot M1 An E1 u nr : ℝ} (hu0 : 0 ≤ u) (hA0 : 0 ≤ An) (hE0 : 0 ≤
  E1) (hM0 : 0 ≤ M1) (hd0 : 0 ≤ d) (hn1 : 1 ≤ nr) (hM : M1 ≤ An + E1) (hbr : br ≤ E1) (hd2 : d ^ 2
  ≤ (952 * nr * An * u + 188 * E1 * u) ^ 2 + (1225 * u) ^ 2 * M1 ^ 2) (htot : tot ≤ d + br) : tot ≤
  (1 + 1413 * u) * E1 + 2177 * nr * An * u := by
  set ek := 952 * nr * An * u + 188 * E1 * u; have hek : 0 ≤ ek := (by positivity); have hd : d ≤
    ek + 1225 * M1 * u := (sq_le_sq₀ hd0 (by positivity)).mp
    (by nlinarith [mul_nonneg hek (mul_nonneg hM0 hu0)]); dsimp [ek] at hd; nlinarith [mul_nonneg
    hA0 hu0, mlr hM hu0]
private lemma flAddMul_bds {b z q1 : ℂ} {RB Rp u : ℝ} {mρ : ComplexMulRound} {aρ : ComplexAddRound}
  (hu0 : 0 ≤ u) (hu16 : u ≤ 1 / 16) (hm : mρ.BoundedBy u) (ha : aρ.BoundedBy u) (hb : ‖b‖ ≤ RB) (hz
  : ‖z‖ ≤ Rp) : ((5 / 8) * (‖z‖ * ‖q1‖) ≤ ‖flCMul z (star q1) mρ‖ ∧ ‖flCMul z (star q1) mρ‖ ≤ (11 /
  8) * (‖z‖ * ‖q1‖)) ∧ ‖flCAdd b (flCMul z (star q1) mρ) aρ - (b + z * star q1)‖ ≤ RB * u + 8 * (Rp
  * ‖q1‖) * u := by
  set w := flCMul z (star q1) mρ; set zq := ‖z‖ * ‖q1‖; set Rq := Rp * ‖q1‖; have he : ‖w - z *
    star q1‖ ≤ 6 * (u * zq) := by
    simpa only [zq, norm_star, mul_assoc] using norm_flCMul_sub_le hu0 (by linarith) hm z (star q1)
  have h1 := norm_sub_norm_le w (z * star q1); have h2 := norm_sub_norm_le (z * star q1) w; rw
    [norm_mul, norm_star] at h1; rw [norm_sub_rev (z * star q1), norm_mul, norm_star] at h2; have
    huz := mlr hu16 (show 0 ≤ zq by positivity); have hbds : (5 / 8) * zq ≤ ‖w‖ ∧ ‖w‖ ≤ (11 / 8) *
    zq := ⟨by linarith, by linarith⟩; have hzq : zq ≤ Rq := mlr hz (nnn q1); have hsum : ‖b + w‖ ≤
    RB + 2 * Rq := (by linarith [norm_add_le b w, show 0 ≤ zq by positivity]); have hpe : 6 * (u *
    zq) ≤ 6 * Rq * u := (mll (mll hzq hu0) (by norm_num)).trans_eq (by ring); set ea := flCAdd b w
    aρ - (b + w); set em := w - z * star q1; rw [show flCAdd b w aρ - (b + z * star q1) = ea + em
    by dsimp [ea, em]; ring]
  exact ⟨hbds, by linarith [norm_add_le ea em, norm_flCAdd_sub_le hu0 ha b w, mll hsum hu0]⟩
section SweepHelpers
variable {n : ℕ} {q : Fin n → ℂ} {s : ℕ} {st : ElimState n} {i j : Fin n}
private lemma step_p_ne (k : Fin (n - 1)) (q) (ρ) (st) {i} (h0 : i ≠ i0 k) (h1 : i ≠ i1 k) :
  (elimStep k q ρ st).p i = st.p i := by simp [elimStep, h0, h1]
private lemma pss_unitary {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (hQ : ∀ j, Q j ∈ SU2)
    (s : ℕ) : pss Q s ∈ unitaryGroup (Fin n) ℂ :=
  planeSweepSuffix_mem_unitaryGroup (fun j ↦ su2_u2 (hQ j)) s
private lemma aQ_su2 {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ} {p q : Fin n → ℂ}
    {ρ : ElimSweepRound n} (k : Fin (n - 1)) : (algElim d β p q ρ).Q k ∈ SU2 :=
  algElim_Q_mem_specialUnitaryGroup d β p q ρ k
private lemma aQ_err {d : Fin n → ℂ} {β : Fin (n - 1) → ℂ} {p q : Fin n → ℂ} {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ 1 / 16) {ρ : ElimSweepRound n} (hρ : ρ.BoundedBy u) (k : Fin (n - 1)) :
    ‖(algElim d β p q ρ).Qhat k - (algElim d β p q ρ).Q k‖ ≤ 8 * u :=
  algElim_Qhat_sub_Q_le d β p q h0 h1 hρ k
private lemma pair_le_sum (k : Fin (n - 1)) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) : g (i0 k) + g (i1
  k) ≤ ∑ i : Fin n, g i := by
  simpa only [Finset.sum_pair (f := g) (i0_ne_i1 k)] using Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i0 k, i1 k} : Finset (Fin n))) (fun i _ _ ↦ hg i)
private lemma sum_pair_off (k : Fin (n - 1)) (g : Fin n → ℝ) (hoff : ∀ i : Fin n, i ≠ i0 k → i ≠ i1
  k → g i = 0) : (∑ i : Fin n, g i) = g (i0 k) + g (i1 k) := by
  rw [← Finset.sum_pair (f := g) (i0_ne_i1 k)]; refine (Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi ↦ ?_)).symm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi;
    exact hoff i hi.1 hi.2
private lemma pss_mv_congr (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ) {m t : ℕ} (hmt : m ≤ t) {u
  w : Fin n → ℂ} (huw : ∀ ℓ : Fin n, m ≤ (ℓ : ℕ) → u ℓ = w ℓ) {i : Fin n} (hi : m ≤ (i : ℕ)) : (pss
  Q t *ᵥ u) i = (pss Q t *ᵥ w) i := by
  generalize hd : (n - 1) - t = d; induction d generalizing t i with
  | zero =>
    dsimp only [pss]; rw [planeSweepSuffix_of_ge Q (by omega), one_mulVec, one_mulVec]; exact huw i
      hi
  | succ d ih =>
    let k : Fin (n - 1) := ⟨t, by omega⟩
    have ih' (j : Fin n) (hj : m ≤ (j : ℕ)) := ih (t := t + 1) (by omega) hj (by omega); have
      step_eq (x : Fin n → ℂ) : pss Q t *ᵥ x = planeEmbed k (Q k) *ᵥ (pss Q (t + 1) *ᵥ x) :=
      (by change planeSweepSuffix Q k.1 *ᵥ x = _; rw [planeSweepSuffix_step Q k, mulVec_mulVec]);
      have h0 := ih' (i0 k) (by dsimp [i0, k]; omega); have h1 := ih' (i1 k)
      (by dsimp [i1, k]; omega); rw [step_eq u, step_eq w]
    exact if hi0 : i = i0 k then (by simp only [hi0, i0, planeEmbed_mulVec_k0, h0, h1])
    else if hi1 : i = i1 k then (by simp only [hi1, i1, planeEmbed_mulVec_k1, h0, h1])
    else (by
      rw [planeEmbed_mulVec_of_ne k (Q k) _ hi0 hi1, planeEmbed_mulVec_of_ne k (Q k) _ hi0 hi1];
        exact ih' i hi)
private def vecTail (m : ℕ) (v : Fin n → ℂ) : Fin n → ℂ := fun i ↦ if m ≤ (i : ℕ) then v i else 0
private lemma sweep_vec_err {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ} (hQ : ∀ k, Q k ∈ SU2) (f :
  ℕ → Fin n → ℂ) (v0 : Fin n → ℂ) {m : ℕ} {c u : ℝ} (hc : 0 ≤ c) (hu0 : 0 ≤ u) (hsmall : 2 * c * (n
  : ℝ) * u ≤ 1) (hge : ∀ t, n - 1 ≤ t → f t = v0) (hoff : ∀ r : Fin (n - 1), m ≤ r.1 → ∀ i, i ≠ i0
  r → i ≠ i1 r → f r.1 i = f (r.1 + 1) i) (hpair : ∀ r : Fin (n - 1), m ≤ r.1 → ‖lp2 (vPair (f r.1)
  r - Q r *ᵥ vPair (f (r.1 + 1)) r)‖ ≤ c * ‖lp2 (vPair (f (r.1 + 1)) r)‖ * u) : ∀ t, m ≤ t → ‖lp2
  (f t - pss Q t *ᵥ v0)‖ ≤ 2 * c * (n : ℝ) * ‖lp2 v0‖ * u := by
  set e : ℕ → ℝ := (fun t ↦ ‖lp2 (f t - pss Q t *ᵥ v0)‖); intro t0 hmt0; refine (back_rec (e := e)
    (m := m) (c := c) (u := u) (b := c * ‖lp2 v0‖ * u) hc hu0 (by positivity) hsmall (fun t ht ↦
    by simp [e, pss, hge t ht, planeSweepSuffix_of_ge Q ht]) (fun t hmt ht ↦ ?_) t0 hmt0).trans_eq
    (by ring)
  let r : Fin (n - 1) := ⟨t, ht⟩
  set v := f (t + 1); set w := pss Q (t + 1) *ᵥ v0; set d1 : Fin n → ℂ := f t - planeEmbed r (Q r)
    *ᵥ v; set d2 : Fin n → ℂ := planeEmbed r (Q r) *ᵥ (v - w); have hsp : lp2 (f t - pss Q t *ᵥ v0)
    = lp2 d1 + lp2 d2 := by
    have hex : pss Q t *ᵥ v0 = planeEmbed r (Q r) *ᵥ w :=
      (by change planeSweepSuffix Q r.1 *ᵥ v0 = _; rw [planeSweepSuffix_step Q r, mulVec_mulVec]);
      rw [hex]; ext i; simp [d1, d2, mulVec_sub]
  have hd2 : ‖lp2 d2‖ = e (t + 1) := norm_toLp_unitary_mulVec (planeEmbed_mem_unitaryGroup r
    (su2_u2 (hQ r))) (v - w); have hd1_eq : ‖lp2 d1‖ = ‖lp2 (vPair (f t) r - Q r *ᵥ vPair v r)‖ :=
    by
    rw [← sq_eq_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, sum_pair_off r (fun i ↦ ‖d1 i‖ ^ 2) (fun i hi0 hi1 ↦ by
        have hfi : f t i = v i := hoff r hmt i hi0 hi1; simp [d1, hfi, planeEmbed_mulVec_of_ne r _
          v hi0 hi1])]
    simp [d1, vPair, i0, i1, planeEmbed_mulVec_k0, planeEmbed_mulVec_k1]
  have hpr : ‖lp2 (vPair v r)‖ ≤ ‖lp2 v‖ := (sq_le_sq₀ (nnn _) (nnn _)).mp (by
    rw [sq_lp2_pair, EuclideanSpace.norm_sq_eq]; exact pair_le_sum r (fun i ↦ ‖v i‖ ^ 2) (fun _ ↦
      sq_nonneg _))
  have hd1 : ‖lp2 d1‖ ≤ c * ‖lp2 v‖ * u := hd1_eq ▸ (hpair r hmt).trans (mlr (mll hpr hc) hu0);
    have hwn : ‖lp2 w‖ = ‖lp2 v0‖ := norm_toLp_unitary_mulVec (pss_unitary hQ _) v0; have hvn :
    ‖lp2 v‖ ≤ ‖lp2 v0‖ + e (t + 1) := by
    rw [show lp2 v = lp2 w + lp2 (v - w) by ext i; simp]; linarith [norm_add_le (lp2 w) (lp2 (v -
      w)), hwn, show ‖lp2 (v - w)‖ = e (t + 1) from rfl]
  have hmul := mlr (mll hvn hc) hu0; change ‖lp2 (f t - pss Q t *ᵥ v0)‖ ≤ (1 + c * u) * e (t + 1) +
    c * ‖lp2 v0‖ * u; rw [hsp]; linarith [norm_add_le (lp2 d1) (lp2 d2)]
private lemma step_loc_bds (k : Fin (n - 1)) (q : Fin n → ℂ) (st : ElimState n) {u : ℝ} (hu0 : 0 ≤
  u) (hu16 : u ≤ 1 / 16) {ρ : ElimStepRound} (hρ : ρ.BoundedBy u) : let st' := elimStep k q ρ st;
  let Q := elimRot2 (elimStepVec k q ρ st); ‖lp2 (vPair st'.p k - Q *ᵥ vPair st.p k)‖ ≤ 1225 * ‖lp2
  (vPair st.p k)‖ * u ∧ ‖-st'.p (i0 k) * star (q (i1 k)) - (Q *ᵥ ![st.β k, st.d (i1 k)]) 0‖ ≤ 818 *
  ‖lp2 ![st.β k, st.d (i1 k)]‖ * u ∧ ‖st'.d (i1 k) - (Q *ᵥ ![st.β k, st.d (i1 k)]) 1‖ ≤ 188 * ‖lp2
  ![st.β k, st.d (i1 k)]‖ * u := by
  intro st' Q; set vHat := elimStepVec k q ρ st; set Qhat := flElimRot2 vHat ρ.rotQ; set q1 := q
    (i1 k); have hu1 : u ≤ 1 := (by linarith); set vp := vPair st.p k; set vb := ![st.β k, st.d (i1
    k)]; set RB := ‖lp2 vb‖; set Rp := ‖lp2 vp‖; set Rq := Rp * ‖q1‖; have hRB0 : 0 ≤ RB := nnn _;
    have hRp0 : 0 ≤ Rp := nnn _; have hne10 : i1 k ≠ i0 k := (i0_ne_i1 k).symm; have hQ : Q ∈ SU2
    := elimRot2_mem_specialUnitaryGroup vHat; rcases hρ with ⟨hm0, hm1, ha0, ha1, hrot, _, _, _,
    hmSD, hmP, hnPQ, hnBD, hdiv, _⟩; have hQerr : ‖Qhat - Q‖ ≤ 8 * u := norm_flElimRot2_sub_le hu0
    hu16 hrot vHat; have hmv (v : Fin 2 → ℂ) {mρ : MatVec2Round} (hm : mρ.BoundedBy u) (r : Fin 2)
    : ‖flMatVec2 Qhat v mρ r - (Q *ᵥ v) r‖ ≤ 188 * ‖lp2 v‖ * u := (lem_rot_apply hQ (by norm_num)
    hu0 hu1 hQerr v hm r).trans_eq (by ring); set w0 := flCMul (vp 0) (star q1) ρ.mulPQ0; set w1 :=
    flCMul (vp 1) (star q1) ρ.mulPQ1; obtain ⟨hw0, hv0⟩ := flAddMul_bds (q1 := q1) hu0 hu16 hm0 ha0
    (norm_le_lp2 vb 0) (norm_le_lp2 vp 0); obtain ⟨hw1, hv1⟩ := flAddMul_bds (q1 := q1) hu0 hu16
    hm1 ha1 (norm_le_lp2 vb 1) (norm_le_lp2 vp 1); set vEx : Fin 2 → ℂ := ![st.β k + st.p (i0 k) *
    star q1, st.d (i1 k) + st.p (i1 k) * star q1]; set bd0 := (Q *ᵥ vb) 0; set pr0 := (Q *ᵥ vp) 0;
    set res := bd0 + pr0 * star q1; have hres : ‖res‖ ≤ 2 * RB * u + 16 * Rq * u := by
    have hid : res = (Q *ᵥ (vEx - vHat)) 0 := by
      dsimp only [res, bd0, pr0]; rw [mulVec_sub, Pi.sub_apply, elimRot2_mulVec_zero vHat,
        sub_zero]; simp only [vEx, vb, vp, vPair, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, cons_val_zero, cons_val_one]; ring
    have hlp : ‖lp2 (vEx - vHat)‖ ≤ ‖vHat 0 - vEx 0‖ + ‖vHat 1 - vEx 1‖ := by
      rw [show vEx - vHat = ![vEx 0 - vHat 0, vEx 1 - vHat 1] by ext j; fin_cases j <;> rfl]
      simpa only [norm_sub_rev (vEx _)] using lp2_pair_le (vEx 0 - vHat 0) (vEx 1 - vHat 1)
    change ‖vHat 0 - vEx 0‖ ≤ _ at hv0; change ‖vHat 1 - vEx 1‖ ≤ _ at hv1; rw [hid]; exact
      (su2_mv_le hQ _ 0).trans (hlp.trans (by linarith))
  set s0 := flMatVec2 Qhat vb ρ.mvSupDiag 0; set r0 := flMatVec2 Qhat vp ρ.mvP 0; have hs0 : ‖s0 -
    bd0‖ ≤ 188 * RB * u := hmv vb hmSD 0; have hr0 : ‖r0 - pr0‖ ≤ 188 * Rp * u := hmv vp hmP 0;
    have hbd0 : ‖bd0‖ ≤ RB := su2_mv_le hQ _ 0; have hcorr : ‖corrP0 (st.β k) (st.d (i1 k)) w0 w1
    s0 r0 q1 ρ - pr0‖ ≤ 1210 * Rp * u ∧ ‖-corrP0 (st.β k) (st.d (i1 k)) w0 w1 s0 r0 q1 ρ * star q1
    - bd0‖ ≤ 818 * RB * u := by
    have hcomb : (‖vp 0‖ * ‖q1‖) ^ 2 + (‖vp 1‖ * ‖q1‖) ^ 2 = Rq ^ 2 :=
      (by simp only [Rq, Rp, vp, vPair, mul_pow, sq_lp2_pair, cons_val_zero, cons_val_one]; ring);
      have hPQ_sq : (1 / 4) * Rq ^ 2 ≤ ‖w0‖ ^ 2 + ‖w1‖ ^ 2 ∧ ‖w0‖ ^ 2 + ‖w1‖ ^ 2 ≤ 2 * Rq ^ 2 :=
      ⟨by linarith [(sq_le_sq₀ (by positivity) (nnn w0)).mpr hw0.1, (sq_le_sq₀ (by positivity) (nnn
      w1)).mpr hw1.1, sq_nonneg Rq], by linarith [(sq_le_sq₀ (nnn w0) (by positivity)).mpr hw0.2,
      (sq_le_sq₀ (nnn w1) (by positivity)).mpr hw1.2, sq_nonneg Rq]⟩; have hBD_fl :=
      flSqNorm2_bounds hu16 hnBD (st.β k) (st.d (i1 k)); have hPQ_fl := flSqNorm2_bounds hu16 hnPQ
      w0 w1; rw [(sq_lp2_pair (st.β k) (st.d (i1 k))).symm] at hBD_fl; change (1 / 2) * RB ^ 2 ≤ _
      ∧ _ ≤ 2 * RB ^ 2 at hBD_fl; unfold corrP0
    exact if hgt : flSqNorm2 (st.β k) (st.d (i1 k)) ρ.normBD < flSqNorm2 w0 w1 ρ.normPQ then (by
      rw [ite_eq_left hgt, neg_neg]; set zDiv := flCDiv s0 (star q1) ρ.divCorr
      have hRB_le : RB ≤ 3 * Rq := (sq_le_sq₀ hRB0 (by positivity)).mp
        (by linarith [hBD_fl.1, hPQ_fl.2, hPQ_sq.2, sq_nonneg Rq])
      have hq1_pos : 0 < ‖q1‖ := (by
        by_contra hle; have hq0 : ‖q1‖ = 0 := le_antisymm (not_lt.mp hle) (nnn q1)
        linarith [hBD_fl.1, sq_nonneg RB, hPQ_fl.2, hPQ_sq.2,
          show Rq ^ 2 = 0 by dsimp [Rq]; rw [hq0]; ring])
      have hsnz : star q1 ≠ 0 := star_ne_zero.mpr (norm_pos_iff.mp hq1_pos)
      have hs0_n : ‖s0‖ ≤ 13 * RB := (by linarith [norm_sub_norm_le s0 bd0, mll hu16 hRB0])
      have hdiv_mul : ‖zDiv * star q1 - s0‖ ≤ 208 * RB * u := by
        have h1 := mlr (norm_flCDiv_sub_le hu0 hu16 hdiv s0 hsnz) (nnn (star q1))
        rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hsnz, norm_div, mul_assoc,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hsnz)] at h1
        exact h1.trans (by linarith [mll hs0_n hu0])
      set db := zDiv * star q1 - bd0; have hb_err : ‖db‖ ≤ 396 * RB * u :=
        (by rw [show db = (zDiv * star q1 - s0) + (s0 - bd0) by dsimp [db]; ring]; linarith
          [norm_add_le (zDiv * star q1 - s0) (s0 - bd0)])
      have hprod : ‖(-zDiv - pr0) * star q1‖ ≤ 1210 * Rp * u * ‖q1‖ := by
        rw [show (-zDiv - pr0) * star q1 = -db - res by dsimp [db, res]; ring]
        have htri := norm_sub_le (-db) res; rw [norm_neg] at htri; linarith [mlr hRB_le hu0]
      rw [norm_mul, norm_star] at hprod; exact ⟨le_of_mul_le_mul_right hprod hq1_pos,
        hb_err.trans (by linarith [mul_nonneg hRB0 hu0])⟩)
    else (by
      rw [ite_eq_right hgt]; have hRp_le : Rq ≤ 4 * RB := (sq_le_sq₀ (by positivity)
        (by positivity)).mp
        (by linarith [not_lt.mp hgt, hBD_fl.2, hPQ_fl.1, hPQ_sq.1, sq_nonneg RB]); have h1 : ‖-(r0
        - pr0) * star q1‖ ≤ 188 * Rq * u := by
        rw [norm_mul, norm_neg, norm_star]; exact (mlr hr0 (nnn q1)).trans_eq (by dsimp [Rq]; ring)
      refine ⟨hr0.trans (by linarith [mul_nonneg hRp0 hu0]), ?_⟩; rw [show -r0 * star q1 - bd0 =
        -(r0 - pr0) * star q1 - res by dsimp [res]; ring]; linarith [norm_sub_le (-(r0 - pr0) *
        star q1) res, mlr hRp_le hu0])
  have hp0_eq : st'.p (i0 k) = corrP0 (st.β k) (st.d (i1 k)) w0 w1 s0 r0 q1 ρ :=
    (by simp [st', elimStep, Qhat, vHat, q1, vb, vp, vPair, w0, w1, s0, r0]); have hp1_eq : st'.p
    (i1 k) = flMatVec2 Qhat vp ρ.mvP 1 := (by simp [st', elimStep, hne10, Qhat, vHat, vp, vPair]);
    have hd1_eq : st'.d (i1 k) = flMatVec2 Qhat vb ρ.mvSupDiag 1 :=
    (by simp [st', elimStep, hne10, Qhat, vHat, vb]); refine ⟨?_, hp0_eq ▸ hcorr.2, hd1_eq ▸ hmv vb
    hmSD 1⟩; rw [← sq_le_sq₀ (nnn _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two];
    simp only [vPair, Pi.sub_apply, cons_val_zero, cons_val_one, hp0_eq, hp1_eq]; exact
    sq_add_sq_bds (nnn _) (nnn _) (by norm_num) (by norm_num) (by positivity) (by norm_num) hcorr.1
    (hmv vp hmP 1)
private def bAt (q : Fin n → ℂ) (s : ℕ) (st : ElimState n) : Matrix (Fin n) (Fin n) ℂ := Matrix.of
  fun i j ↦ if (i : ℕ) + 1 < (j : ℕ) then -st.p i * star (q j) else if h : (i : ℕ) + 1 = (j : ℕ)
  then if s ≤ (i : ℕ) then -st.p i * star (q j) else st.β ⟨i.1, by omega⟩ else if (i : ℕ) = (j : ℕ)
  then st.d i else if h : (j : ℕ) + 1 = (i : ℕ) then st.γ ⟨j.1, by omega⟩ else 0
private lemma bAt_gt (h : (i : ℕ) + 1 < (j : ℕ)) : bAt q s st i j = -st.p i * star (q j) := by rw
  [bAt, of_apply, ite_eq_left h]
private lemma bAt_lt_ge (h : (i : ℕ) < (j : ℕ)) (hs : s ≤ (i : ℕ)) :
  bAt q s st i j = -st.p i * star (q j) := by rw [bAt, of_apply]; split_ifs <;> first | rfl | omega
private lemma bAt_eq_lt (h : (i : ℕ) + 1 = (j : ℕ)) (hs : (i : ℕ) < s) : bAt q s st i j = st.β
  ⟨i.1, by omega⟩ := by
  rw [bAt, of_apply, ite_eq_right (by omega), dite_eq_left h, ite_eq_right (by omega)]
private lemma bAt_diag (i : Fin n) : bAt q s st i i = st.d i := by simp [bAt]
private lemma bAt_sub (h : (j : ℕ) + 1 = (i : ℕ)) : bAt q s st i j = st.γ ⟨j.1, by omega⟩ := by
  rw [bAt, of_apply, ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left h]
end SweepHelpers
section MatrixSweep
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsOffDiagHermitian A) {p q : Fin n → ℂ} (hH :
  (A + rankOne p q).IsLowerHessenberg) {u : ℝ} (hu0 : 0 ≤ u) (hun : 4096 * ((n : ℝ) + 1) ^ 2 * u ≤
  1) {ρ : ElimSweepRound n} (hρ : ElimSweepRound.BoundedBy ρ u)
local notation "mQ" => ElimOutput.Q (algElim A.diag (superdiag A) p q ρ)
local notation "mQh" => ElimOutput.Qhat (algElim A.diag (superdiag A) p q ρ)
local notation "mSt" => elimStateAt A.diag (superdiag A) p q ρ
private lemma st_pref_p (s : ℕ) {i : Fin n} (hi : (i : ℕ) < s) : (mSt s).p i = p i := by
  generalize ht : (n - 1) - s = t; induction t generalizing s with
  | zero => rw [elimStateAt_of_ge _ _ _ _ _ (by omega)]
  | succ m ih =>
    let k : Fin (n - 1) := ⟨s, by omega⟩
    change (mSt k.1).p i = _; rw [elimStateAt_step _ _ _ _ _ k, step_p_ne k q (ρ k) _
      (Fin.ne_of_val_ne (by dsimp [i0, k]; omega)) (Fin.ne_of_val_ne (by dsimp [i1, k]; omega))];
      exact ih (s + 1) (by omega) (by omega)
include hu0 hun hρ in
private lemma qtil_tail_err (m : ℕ) : ‖lp2 (vecTail m (mSt m).qtil - pss mQ m *ᵥ vecTail m q)‖
  ≤ 376 * (n : ℝ) * ‖lp2 (vecTail m q)‖ * u := by
  obtain ⟨hu16, _⟩ := u_bds hu0 hun; refine (sweep_vec_err (fun k ↦ aQ_su2 k) (fun s ↦ vecTail m
    (mSt s).qtil) (vecTail m q) (c := 188) (by norm_num) hu0 (by linarith) (fun s hs ↦ by simp
    [elimStateAt_of_ge _ _ _ _ _ hs]) (fun r _ i hi0 hi1 ↦ by simp [vecTail, elimStateAt_step _ _ _
    _ _ r, elimStep, hi0, hi1]) (fun r hr ↦ ?_) m le_rfl).trans_eq (by ring); have hr0 : m ≤ (i0
    r).1 := hr; have hr1 : m ≤ (i1 r).1 := (by dsimp [i1]; omega); have hp_eq : vPair (vecTail m
    (mSt r.1).qtil) r = flMatVec2 (mQh r) (vPair (vecTail m (mSt (r.1 + 1)).qtil) r) (ρ
    r).mvQtil := by
    ext j; fin_cases j <;> simp [vPair, vecTail, hr0, hr1, elimStateAt_step _ _ _ _ _ r, elimStep,
      (i0_ne_i1 r).symm, algElim]
  rw [hp_eq]; exact (lem_rot (aQ_su2 r) (by norm_num) hu0 (by linarith) (aQ_err hu0 hu16 hρ r) _
    (hρ r).2.2.2.2.2.2.2.2.2.2.2.2.2).trans_eq (by ring)
include hA hH hu0 hun hρ in
private lemma subsub_err (k : Fin (n - 1)) (hk : 0 < k.1) {E : ℝ} (hγ : ‖(mSt (k.1 + 1)).γ (km1s
  k)‖ ≤ ‖A‖ + E) : ‖(elimStep k q (ρ k) (mSt (k.1 + 1))).γ (km1s k) - (mQ k *ᵥ ![(mSt (k.1 +
  1)).γ (km1s k), (pss mQ (k.1 + 1) * A) (i1 k) (km1 k)]) 0‖ ≤ 952 * (n : ℝ) * ‖A‖ * u + 188 *
  E * u := by
  set st := mSt (k.1 + 1); obtain ⟨hu16, hnu4096⟩ := u_bds hu0 hun; have hn1 : (1 : ℝ) ≤ (n : ℝ) :=
    (by have := k.2; exact_mod_cast (show 1 ≤ n by omega)); set V := pss mQ (k.1 + 1); set A1
    := V * A; set gk := st.γ (km1s k); set qh := st.qtil (i1 k); set qx := (V *ᵥ q) (i1 k); set pk
    := p (km1 k); have hp_eq := st_pref_p (A := A) (p := p) (q := q) (ρ := ρ) (k.1 + 1)
    (i := km1 k) (by dsimp [km1]; omega); have hqt := qtil_tail_err (A := A) (p := p) (q := q) hu0
    hun hρ (k.1 + 1); set T := ‖lp2 (vecTail (k.1 + 1) q)‖; have hpqA : ‖pk‖ * T ≤ ‖A‖ := by
    rw [← sq_le_sq₀ (by positivity) (nnn A), mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum,
      frobenius_norm_sq_eq_sum_normSq]; refine (Finset.sum_le_sum (fun ℓ _ ↦ ?_)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ (km1 k))); rw [Complex.normSq_eq_norm_sq, WithLp.ofLp_toLp]; dsimp only
      [vecTail]
    exact if hℓ : k.1 + 1 ≤ (ℓ : ℕ) then (by
      rw [ite_eq_left hℓ, eq_hfg hA hH, hfg_gt _ _ _ _ (by dsimp [km1]; omega), norm_mul, norm_neg,
        norm_star, mul_pow])
    else (by simp [hℓ])
  have hvq_eq : qx = (V *ᵥ vecTail (k.1 + 1) q) (i1 k) := pss_mv_congr mQ (m := k.1 + 1) (t :=
    k.1 + 1) le_rfl (fun _ h ↦ (ite_eq_left h).symm) (i := i1 k) le_rfl; have hqdiff : ‖qh - qx‖ ≤
    376 * (n : ℝ) * T * u := by
    rw [hvq_eq, show qh - (V *ᵥ vecTail (k.1 + 1) q) (i1 k) = (vecTail (k.1 + 1) st.qtil - V *ᵥ
      vecTail (k.1 + 1) q) (i1 k) by simp [qh, vecTail]]; exact (norm_le_lp2 _ (i1 k)).trans hqt
  have hqh : ‖qh‖ ≤ T + ‖qh - qx‖ := by
    linarith [norm_sub_norm_le qh qx, hvq_eq ▸ (norm_le_lp2 _ (i1 k)).trans_eq
      (norm_toLp_unitary_mulVec (pss_unitary (fun j ↦ aQ_su2 j) (k.1 + 1)) _)]
  set bHat := -flCMul qh (star (st.p (km1 k))) (ρ k).mulSubSub; have hsub : ‖bHat - A1 (i1 k) (km1
    k)‖ ≤ 6 * u * ‖qh‖ * ‖pk‖ + ‖qh - qx‖ * ‖pk‖ := by
    have hex : A1 (i1 k) (km1 k) = -qx * star pk := by
      have hc := pss_mv_congr mQ (m := k.1 + 1) (t := k.1 + 1) le_rfl
        (u := fun ℓ ↦ A ℓ (km1 k)) (w := fun ℓ ↦ -q ℓ * star pk) (fun ℓ _ ↦ by
          rw [eq_hfg hA hH, hermitianFromGenerators_apply_of_succ_lt _ _ _ _
            (by dsimp [km1]; omega)]) (i := i1 k) le_rfl
      simpa only [A1, V, qx, Matrix.mul_apply, mulVec, dotProduct, neg_mul, mul_neg, ← mul_assoc,
        Finset.sum_neg_distrib, ← Finset.sum_mul] using hc
    set f1 := flCMul qh (star pk) (ρ k).mulSubSub - qh * star pk; set f2 := (qh - qx) * star pk;
      have hf1 : ‖f1‖ ≤ 6 * u * ‖qh‖ * ‖pk‖ := by
      simpa only [norm_star] using norm_flCMul_sub_le hu0 (by linarith) (hρ k).2.2.2.2.2.1 qh (star
        pk)
    have hf2 : ‖f2‖ = ‖qh - qx‖ * ‖pk‖ := (by dsimp only [f2]; rw [norm_mul, norm_star]); rw [show
      bHat - A1 (i1 k) (km1 k) = -(f1 + f2) by dsimp only [bHat, f1, f2]; rw [hp_eq, hex]; ring,
      norm_neg]; linarith [norm_add_le f1 f2]
  have hbh : ‖bHat‖ ≤ ‖A‖ + ‖bHat - A1 (i1 k) (km1 k)‖ := by
    linarith [norm_sub_norm_le bHat (A1 (i1 k) (km1 k)), (norm_apply_le_frobenius_norm A1 (i1 k)
      (km1 k)).trans_eq (frobenius_norm_unitary_mul (pss_unitary (fun j ↦ aQ_su2 j) (k.1 + 1)) A)]
  have hQ : mQ k ∈ SU2 := aQ_su2 k; set e1 := (flMatVec2 (mQh k) ![gk, bHat] (ρ
    k).mvSubSub) 0 - (mQ k *ᵥ ![gk, bHat]) 0; have he1 : ‖e1‖ ≤ 188 * (‖gk‖ + ‖bHat‖) * u :=
    ((lem_rot_apply hQ (by norm_num) hu0 (by linarith) (aQ_err hu0 hu16 hρ k) ![gk, bHat] (hρ
    k).2.2.2.2.2.2.1 0).trans_eq (by ring)).trans (mlr (mll (lp2_pair_le _ _)
    (by norm_num : (0 : ℝ) ≤ 188)) hu0); set e2 := (mQ k *ᵥ ![gk, bHat]) 0 - (mQ k *ᵥ ![gk,
    A1 (i1 k) (km1 k)]) 0; have he2 : ‖e2‖ ≤ ‖bHat - A1 (i1 k) (km1 k)‖ := by
    dsimp [e2]; rw [← Pi.sub_apply, ← mulVec_sub]; exact (su2_mv_le hQ _ 0).trans_eq
      (by rw [← sq_eq_sq₀ (nnn _) (nnn _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp)
  have hγ_step : (elimStep k q (ρ k) st).γ (km1s k) = (flMatVec2 (mQh k) ![gk, bHat] (ρ
    k).mvSubSub) 0 := by
    rw [show mQh k = flElimRot2 (elimStepVec k q (ρ k) st) (ρ k).rotQ from rfl]; simp
      [elimStep, show km1s k ≠ k from Fin.ne_of_val_ne (by dsimp [km1s]; omega), hk, gk, qh, bHat]
  rw [hγ_step, show (flMatVec2 (mQh k) ![gk, bHat] (ρ k).mvSubSub) 0 - (mQ k *ᵥ ![gk, A1
    (i1 k) (km1 k)]) 0 = e1 + e2 by dsimp [e1, e2]; ring]; exact subsub_calc hu0 (nnn _) (nnn _)
    (nnn A) hn1 hnu4096 hqdiff hqh hpqA hsub hbh hγ ((norm_add_le e1 e2).trans (add_le_add he1
    he2))
include hA hH hu0 hun hρ in
private lemma bAt_step_le (k : Fin (n - 1)) :
    let E1 := uhs (bAt q (k.1 + 1) (mSt (k.1 + 1)) - pss mQ (k.1 + 1) * A)
    uhs (bAt q k.1 (mSt k.1) - pss mQ k.1 * A) ≤
      (1 + 1413 * u) * E1 + 2177 * (n : ℝ) * ‖A‖ * u := by
  intro E1; obtain ⟨hu16, _⟩ := u_bds hu0 hun; have hu1 : u ≤ 1 := (by linarith); have hn1 : (1 :
    ℝ) ≤ (n : ℝ) := (by have := k.2; exact_mod_cast (show 1 ≤ n by omega)); set st1 := mSt (k.1 +
    1); set st0 := mSt k.1; set B1 := bAt q (k.1 + 1) st1; set B0 := bAt q k.1 st0; set A1 := pss
    mQ (k.1 + 1) * A; set A0 := pss mQ k.1 * A; set Bext : Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) + 1 then B1 i j else A1 i j); set Br := planeEmbed k
    (mQ k) * Bext; have hQ : mQ k ∈ SU2 := aQ_su2 k; have hB1_le : uhs B1 ≤ ‖A‖ + E1 := by
    have htri := upperHessenbergSeminorm_add_le A1 (B1 - A1); rw [add_sub_cancel] at htri; exact
      htri.trans (add_le_add ((upperHessenbergSeminorm_le_frobenius A1).trans_eq
      (frobenius_norm_unitary_mul (pss_unitary (fun j ↦ aQ_su2 j) (k.1 + 1)) A)) le_rfl)
  have hBext_err : ‖Bext - A1‖ = E1 := by
    rw [← sq_eq_sq₀ (nnn _) (uhs_nn _), frobenius_norm_sq_eq_sum_normSq,
      sq_upperHessenbergSeminorm, Fintype.sum_prod_type]; refine Finset.sum_congr rfl (fun i _ ↦
      Finset.sum_congr rfl (fun j _ ↦ ?_)); rw [Complex.normSq_eq_norm_sq]; dsimp [Bext, B1, A1,
      st1]
    split_ifs <;> simp
  have hBr_err : uhs (Br - A0) ≤ E1 := by
    refine (upperHessenbergSeminorm_le_frobenius _).trans_eq ?_; rw [show A0 = planeEmbed k (mQ
      k) * A1 by dsimp [A0, A1, pss]; rw [planeSweepSuffix_step mQ k, mul_assoc], ← mul_sub,
      frobenius_norm_unitary_mul (planeEmbed_mem_unitaryGroup k (su2_u2 hQ)), hBext_err]
  have hst : st0 = elimStep k q (ρ k) st1 := elimStateAt_step _ _ _ _ _ k
  let d2 (i j : Fin n) : ℝ := if (i : ℕ) ≤ (j : ℕ) + 1 then ‖(B0 - Br) i j‖ ^ 2 else 0
  have hd2_off (i : Fin n) (hi0 : i ≠ i0 k) (hi1 : i ≠ i1 k) (j : Fin n) : d2 i j = 0 :=
    if hij : (i : ℕ) ≤ (j : ℕ) + 1 then (by
      have hBr : Br i j = B1 i j := by
        dsimp [Br]; rw [planeEmbed_mul_apply_of_ne k (mQ k) Bext hi0 hi1]; simp [Bext, hij]
      have hB0 : B0 i j = B1 i j := by
        have h0 := Fin.val_ne_of_ne hi0; have h1 := Fin.val_ne_of_ne hi1; dsimp only [B0, B1]; rw
          [hst]; dsimp only [bAt, of_apply, elimStep]
        split_ifs <;> first | rfl | (simp_all only [Fin.ext_iff, i0, i1, km1s]; done) |
          (simp_all only [Fin.ext_iff, i0, i1, km1s]; omega)
      simp [d2, hij, hBr, hB0])
    else (by simp [d2, hij])
  have hsum_rows : uhs (B0 - Br) ^ 2 = ∑ j : Fin n, (d2 (i0 k) j + d2 (i1 k) j) := by
    rw [sq_upperHessenbergSeminorm, Fintype.sum_prod_type]; change (∑ i : Fin n, ∑ j : Fin n, d2 i
      j) = _; rw [sum_pair_off k (fun i ↦ ∑ j : Fin n, d2 i j) (fun i hi0 hi1 ↦ by simp [hd2_off i
      hi0 hi1]), ← Finset.sum_add_distrib]
  set ek : ℝ := 952 * (n : ℝ) * ‖A‖ * u + 188 * E1 * u; have herr_nn : 0 ≤ ek :=
    (by dsimp [ek]; have := uhs_nn (B1 - A1); positivity); obtain ⟨hloc_p, hloc_b0, hloc_d1⟩ :=
    step_loc_bds k q st1 hu0 hu16 (hρ k); rw [← hst, show elimRot2 (elimStepVec k q (ρ k) st1) =
    mQ k from rfl] at hloc_p hloc_b0 hloc_d1
  let bSq (i j : Fin n) : ℝ := if (i : ℕ) ≤ (j : ℕ) + 1 then ‖B1 i j‖ ^ 2 else 0
  have hcol (j : Fin n) : d2 (i0 k) j + d2 (i1 k) j ≤ (if (j : ℕ) + 1 = k.1 then ek ^ 2 else 0) +
    (1225 * u) ^ 2 * (bSq (i0 k) j + bSq (i1 k) j) :=
    if hj_lt : (j : ℕ) + 1 < k.1 then (by
      simp [d2, bSq, show ¬ (i0 k : ℕ) ≤ (j : ℕ) + 1 by dsimp [i0]; omega, show ¬ (i1 k : ℕ) ≤ (j :
        ℕ) + 1 by dsimp [i1]; omega, show ¬ (j : ℕ) + 1 = k.1 by omega])
    else if hj_km1 : (j : ℕ) + 1 = k.1 then (by
      have hk : 0 < k.1 := (by omega); have hjeq : j = km1 k := Fin.ext (by dsimp [km1]; omega);
        have hk0 : (i0 k : ℕ) ≤ (j : ℕ) + 1 := (by dsimp [i0]; omega); have hk1 : ¬ (i1 k : ℕ) ≤ (j
        : ℕ) + 1 := (by dsimp [i1]; omega); rw [show d2 (i1 k) j = 0 by simp [d2, hk1], add_zero,
        ite_eq_left hj_km1, show bSq (i0 k) j + bSq (i1 k) j = ‖B1 (i0 k) j‖ ^ 2 by simp [bSq, hk0,
        hk1]]; have hBp : B1 (i0 k) (km1 k) = st1.γ (km1s k) := bAt_sub
        (by dsimp [km1, i0]; omega); have hBr : Br (i0 k) (km1 k) = (mQ k *ᵥ ![st1.γ (km1s k),
        A1 (i1 k) (km1 k)]) 0 := by
        dsimp only [Br]; rw [planeEmbed_mul_apply_k0]
        exact congrArg (fun v ↦ (mQ k *ᵥ v) 0) (by
          ext r; fin_cases r <;> simp [Bext, hBp, km1, show k.1 ≤ k.1 - 1 + 1 by omega,
            show ¬ k.1 + 1 ≤ k.1 - 1 + 1 by omega])
      have htot : ‖(B0 - Br) (i0 k) j‖ ≤ ek := by
        rw [Matrix.sub_apply, hjeq, hBr]; dsimp only [B0]; rw [bAt_sub (by dsimp [km1, i0]; omega),
          hst]; exact subsub_err hA hH hu0 hun hρ k hk (hBp ▸ hjeq ▸
          (norm_apply_le_upperHessenbergSeminorm B1 hk0).trans hB1_le)
      dsimp only [d2]; rw [ite_eq_left hk0]; linarith [(sq_le_sq₀ (nnn _) herr_nn).mpr htot,
        mul_nonneg (sq_nonneg (1225 * u)) (sq_nonneg ‖B1 (i0 k) j‖)])
    else (by
      have hk0 : (i0 k : ℕ) ≤ (j : ℕ) + 1 := (by dsimp [i0]; omega); have hk1 : (i1 k : ℕ) ≤ (j :
        ℕ) + 1 := (by dsimp [i1]; omega); set b0 : Fin 2 → ℂ := ![B0 (i0 k) j, B0 (i1 k) j]; set b1
        : Fin 2 → ℂ := ![B1 (i0 k) j, B1 (i1 k) j]; rw [show bSq (i0 k) j = ‖B1 (i0 k) j‖ ^ 2
        by simp [bSq, hk0], show bSq (i1 k) j = ‖B1 (i1 k) j‖ ^ 2 by simp [bSq, hk1], ite_eq_right
        hj_km1, zero_add]; dsimp only [d2]
      rw [ite_eq_left hk0, ite_eq_left hk1, show (B0 - Br) (i0 k) j = b0 0 - (mQ k *ᵥ b1) 0
        by simp [b0, b1, Br, planeEmbed_mul_apply_k0, Bext, hk0, hk1], show (B0 - Br) (i1 k) j = b0
        1 - (mQ k *ᵥ b1) 1 by simp [b0, b1, Br, planeEmbed_mul_apply_k1, Bext, hk0, hk1], ←
        sq_lp2_pair, ← sq_lp2_pair, ← mul_pow, show ![b0 0 - (mQ k *ᵥ b1) 0, b0 1 - (mQ k
        *ᵥ b1) 1] = b0 - mQ k *ᵥ b1 by ext r; fin_cases r <;> rfl]
      refine (sq_le_sq₀ (nnn _) (by positivity)).mpr ?_; rw [mul_right_comm (1225 : ℝ) u]; dsimp
        only [b0, b1, B0, B1]
      exact if hj0 : j = i0 k then (by
        subst hj0; rw [bAt_diag, bAt_diag, bAt_sub rfl, bAt_sub rfl, hst]; simp only [elimStep,
          ↓reduceIte]
        rw [show ![flMatVec2 _ _ _ 0, flMatVec2 _ _ _ 1] = flMatVec2 (mQh k)
          ![st1.d (i0 k), st1.γ k] (ρ k).mvDiagSub by ext r; fin_cases r <;> rfl]
        exact (lem_rot hQ (by norm_num : (0 : ℝ) ≤ 8) hu0 hu1 (aQ_err hu0 hu16 hρ k) ![st1.d (i0
          k), st1.γ k] (hρ k).2.2.2.2.2.2.2.1).trans (mlr (mlr
          (by norm_num : (8 + 20 * (1 + 8) : ℝ) ≤ 1225) (nnn _)) hu0))
      else if hj1 : j = i1 k then (by
        subst hj1; rw [bAt_lt_ge (st := st0) (by dsimp [i0, i1]; omega) (by dsimp [i0]; omega),
          bAt_eq_lt (st := st1) rfl (by dsimp [i0]; omega), bAt_diag, bAt_diag]; refine (sq_le_sq₀
          (nnn _) (by positivity)).mp ?_; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
          only [Pi.sub_apply]; exact sq_add_sq_bds (c₃ := 1225) (nnn _) (nnn _) (by norm_num)
          (by norm_num) (by positivity) (by norm_num) hloc_b0 hloc_d1)
      else (by
        have hj_gt : k.1 + 1 < (j : ℕ) := by
          have hne0 := Fin.val_ne_of_ne hj0; have hne1 := Fin.val_ne_of_ne hj1
          dsimp [i0, i1] at hne0 hne1; omega
        rw [bAt_gt (i := i0 k) hj_gt, bAt_gt (i := i0 k) hj_gt, bAt_lt_ge (i := i1 k) hj_gt
          (by dsimp [i1]; omega), bAt_lt_ge (i := i1 k) hj_gt (by dsimp [i1]; omega)]; have hsm (v
          : Fin n → ℂ) : ![-v (i0 k) * star (q j), -v (i1 k) * star (q j)] = (-star (q j)) • vPair
          v k := by ext r; fin_cases r <;> simp [vPair] <;> ring
        rw [hsm st0.p, hsm st1.p, mulVec_smul, ← smul_sub]
        simp only [lp2, WithLp.toLp_smul, norm_smul]
        exact (mll hloc_p (nnn _)).trans_eq (by ring)))
  have hsum_km1 : (∑ j : Fin n, if (j : ℕ) + 1 = k.1 then ek ^ 2 else 0) ≤ ek ^ 2 :=
    if hs0 : 0 < k.1 then (by
      rw [Finset.sum_eq_single (km1 k) (fun j _ hj ↦ ite_eq_right fun h ↦ hj (Fin.ext
        (by dsimp [km1]; omega))) (fun h ↦ absurd (Finset.mem_univ (km1 k)) h), ite_eq_left
        (by dsimp [km1]; omega)])
    else (by rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)]; exact sq_nonneg ek)
  have hsum_pair : (∑ j : Fin n, (bSq (i0 k) j + bSq (i1 k) j)) ≤ uhs B1 ^ 2 := by
    rw [Finset.sum_add_distrib, sq_upperHessenbergSeminorm, Fintype.sum_prod_type]
    exact pair_le_sum k (fun i ↦ ∑ j : Fin n, bSq i j) (fun i ↦ Finset.sum_nonneg fun j _ ↦
      by dsimp [bSq]; split_ifs <;> positivity)
  have hD_sq : uhs (B0 - Br) ^ 2 ≤ ek ^ 2 + (1225 * u) ^ 2 * uhs B1 ^ 2 := by
    rw [hsum_rows]; refine (Finset.sum_le_sum (fun j _ ↦ hcol j)).trans ?_; rw
      [Finset.sum_add_distrib, ← Finset.mul_sum]; exact add_le_add hsum_km1 (mll hsum_pair
      (sq_nonneg _))
  have htri := upperHessenbergSeminorm_add_le (B0 - Br) (Br - A0); rw [sub_add_sub_cancel] at htri;
    exact step_final_arith hu0 (nnn A) (uhs_nn _) (uhs_nn _) (uhs_nn _) hn1 hB1_le hBr_err hD_sq
    htri
end MatrixSweep
/-- Lemma 4.1 under `IsOffDiagHermitian`. -/ theorem lem_elim_offDiag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsOffDiagHermitian A)
    {p q : Fin n → ℂ} (hH : (A + rankOne p q).IsLowerHessenberg) {u : ℝ} (hu0 : 0 ≤ u)
    (hun : 4096 * ((n : ℝ) + 1) ^ 2 * u ≤ 1) {ρ : ElimSweepRound n}
    (hρ : ElimSweepRound.BoundedBy ρ u) :
    let out := algElim (Matrix.diag A) (superdiag A) p q ρ; let U := planeSweepProd out.Q
    (∀ k, out.Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ (∀ k, ‖out.Qhat k - out.Q k‖ ≤ 8 * u) ∧
      upperHessenbergSeminorm (elimBhat out q - U * A) ≤ 8192 * (n : ℝ) ^ 2 * ‖A‖ * u ∧
      ‖WithLp.toLp 2 (out.p - U *ᵥ p)‖ ≤ 4096 * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u := by
  intro out U; obtain ⟨hu16, hnu4096⟩ := u_bds hu0 hun
  let stAt := elimStateAt A.diag (superdiag A) p q ρ
  refine ⟨fun k ↦ aQ_su2 k, fun k ↦ aQ_err hu0 hu16 hρ k, ?_, ?_⟩
  · set E : ℕ → ℝ := (fun t ↦ uhs (bAt q t (stAt t) - pss out.Q t * A))
    have hrec := back_rec (e := E) (m := 0) (c := 1413) (u := u)
      (b := 2177 * (n : ℝ) * ‖A‖ * u) (by norm_num) hu0 (by positivity) (by linarith)
      (fun t ht ↦ by
        dsimp only [E, uhs, stAt, pss]
        rw [elimStateAt_of_ge _ _ _ _ _ ht, planeSweepSuffix_of_ge out.Q ht, one_mul,
          upperHessenbergSeminorm_congr (B := 0) (fun i j hij ↦ by
            rw [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero, congr_fun (congr_fun (eq_hfg hA
              hH) i) j]
            exact if h1 : (i : ℕ) + 1 < (j : ℕ) then (by rw [bAt_gt h1, hfg_gt _ _ _ _ h1])
            else if h2 : (i : ℕ) + 1 = (j : ℕ) then
              (by rw [bAt_eq_lt h2 (by have := j.2; omega), hfg_eq _ _ _ _ h2])
            else if h3 : (i : ℕ) = (j : ℕ) then (by obtain rfl := Fin.ext h3; simp [bAt_diag])
            else (by
              have h4 : (j : ℕ) + 1 = (i : ℕ) := (by omega); rw [bAt_sub h4,
                hermitianFromGenerators_apply_of_succ_eq _ _ _ _ h4]; rfl)),
          upperHessenbergSeminorm_zero])
      (fun t _ ht ↦ bAt_step_le hA hH hu0 hun hρ ⟨t, ht⟩) 0 (Nat.zero_le _)
    have h0 : E 0 = upperHessenbergSeminorm (elimBhat out q - U * A) := by
      dsimp [E, uhs, stAt, pss, elimBhat, out, algElim, U]; rw [planeSweepSuffix_zero]
      refine congrArg (fun M ↦ upperHessenbergSeminorm (M - _)) (Matrix.ext fun i j ↦ ?_)
      exact if h1 : (i : ℕ) < (j : ℕ) then
        (by rw [bAt_lt_ge h1 (Nat.zero_le _), uhfg_lt _ _ _ _ h1])
      else if h3 : (i : ℕ) = (j : ℕ) then (by obtain rfl := Fin.ext h3; simp [bAt_diag])
      else if h4 : (j : ℕ) + 1 = (i : ℕ) then (by rw [bAt_sub h4, uhfg_sub _ _ _ _ h4])
      else (by
        rw [bAt, of_apply, ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right h3,
          dite_eq_right h4, upperHessenbergFromTriGenerators_apply_of_succ_lt _ _ _ _ (by omega)])
    rw [← h0]; rw [show 2 * (n : ℝ) * (2177 * (n : ℝ) * ‖A‖ * u) = 4354 * ((n : ℝ) ^ 2 * ‖A‖ * u)
      by ring] at hrec; linarith [mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) (nnn A)) hu0]
  · have hp := sweep_vec_err (fun k ↦ aQ_su2 k) (fun s ↦ (stAt s).p) p (m := 0) (c := 1225)
      (by norm_num) hu0 (by linarith) (fun s hs ↦ by simp [stAt, elimStateAt_of_ge _ _ _ _ _ hs])
      (fun r _ i hi0 hi1 ↦ by
        dsimp [stAt]; rw [elimStateAt_step _ _ _ _ _ r, step_p_ne r q (ρ r) _ hi0 hi1]) (fun r _ ↦
      (elimStateAt_step A.diag (superdiag A) p q ρ r).symm ▸ (step_loc_bds r q _ hu0 hu16 (hρ
      r)).1) 0 (Nat.zero_le _); change ‖lp2 (out.p - planeSweepSuffix out.Q 0 *ᵥ p)‖ ≤ _ at hp; rw
      [planeSweepSuffix_zero, show 2 * 1225 * (n : ℝ) * ‖lp2 p‖ * u = 2450 * ((n : ℝ) * ‖lp2 p‖ *
      u) by ring] at hp; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg (nnn (lp2
      p)) hu0)]
/-- Lemma 4.1 (`\label{lem:elim}`) on Hermitian `A`. -/ theorem lem_elim {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {p q : Fin n → ℂ}
    (hH : (A + rankOne p q).IsLowerHessenberg) {u : ℝ} (hu0 : 0 ≤ u)
    (hun : 4096 * ((n : ℝ) + 1) ^ 2 * u ≤ 1) {ρ : ElimSweepRound n}
    (hρ : ElimSweepRound.BoundedBy ρ u) :
    let out := algElim (Matrix.diag A) (superdiag A) p q ρ; let U := planeSweepProd out.Q
    (∀ k, out.Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ (∀ k, ‖out.Qhat k - out.Q k‖ ≤ 8 * u) ∧
      upperHessenbergSeminorm (elimBhat out q - U * A) ≤ 8192 * (n : ℝ) ^ 2 * ‖A‖ * u ∧
      ‖WithLp.toLp 2 (out.p - U *ᵥ p)‖ ≤ 4096 * (n : ℝ) * ‖WithLp.toLp 2 p‖ * u :=
  lem_elim_offDiag (IsHermitian.isOffDiagHermitian hA) hH hu0 hun hρ
/-! ### 5. Exact-arithmetic correctness of Algorithm 1 (`ElimSweepRound.zero`) -/
/-- Exact arithmetic gives `Qhat = Q`. -/ @[simp] theorem algElim_zero_Qhat_eq_Q {n : ℕ}
  (d : Fin n → ℂ) (β : Fin (n - 1) → ℂ) (p q : Fin n → ℂ) :
  (algElim d β p q ElimSweepRound.zero).Qhat = (algElim d β p q ElimSweepRound.zero).Q := by
  ext k i j; simp [algElim, ElimSweepRound.zero, ElimStepRound.zero]
section ExactZero
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsOffDiagHermitian A) {p q : Fin n → ℂ} (hH :
  (A + rankOne p q).IsLowerHessenberg)
include hA hH
private lemma algElim_zero_bds :
    let out := algElim (Matrix.diag A) (superdiag A) p q ElimSweepRound.zero
    uhs (elimBhat out q - planeSweepProd out.Q * A) ≤ 0 ∧
      ‖lp2 (out.p - planeSweepProd out.Q *ᵥ p)‖ ≤ 0 := by
  have h := (lem_elim_offDiag hA hH le_rfl (by norm_num) (ElimSweepRound.boundedBy_zero
    le_rfl)).2.2; simpa only [mul_zero] using h
/-- Exact `elimBhat` on `i ≤ j + 1`. -/ theorem algElim_zero_elimBhat_eq {i j : Fin n}
    (hij : (i : ℕ) ≤ (j : ℕ) + 1) :
    let out := algElim (Matrix.diag A) (superdiag A) p q ElimSweepRound.zero
    elimBhat out q i j = (planeSweepProd out.Q * A) i j := sub_eq_zero.mp (norm_le_zero_iff.mp
  ((norm_apply_le_upperHessenbergSeminorm _ hij).trans (algElim_zero_bds hA hH).1))
/-- Under exact arithmetic, `out.p = planeSweepProd out.Q *ᵥ p`. -/
theorem algElim_zero_p : let out := algElim (Matrix.diag A) (superdiag A) p q ElimSweepRound.zero
    out.p = planeSweepProd out.Q *ᵥ p := sub_eq_zero.mp (congr_arg WithLp.ofLp (norm_le_zero_iff.mp
  (algElim_zero_bds hA hH).2))
/-- Under exact arithmetic, `out.d = Matrix.diag (planeSweepProd out.Q * A)`. -/
theorem algElim_zero_d : let out := algElim (Matrix.diag A) (superdiag A) p q ElimSweepRound.zero
    out.d = Matrix.diag (planeSweepProd out.Q * A) := by
  ext i; simpa [elimBhat] using algElim_zero_elimBhat_eq hA hH (i := i) (j := i) (by omega)
/-- Under exact arithmetic, `out.γ = subdiag (planeSweepProd out.Q * A)`. -/
theorem algElim_zero_γ : let out := algElim (Matrix.diag A) (superdiag A) p q ElimSweepRound.zero
    out.γ = subdiag (planeSweepProd out.Q * A) := by
  ext k; simpa [elimBhat, subdiag_apply, uhfg_sub] using algElim_zero_elimBhat_eq hA hH (i := i1 k)
    (j := i0 k) (by dsimp [i0, i1]; omega)
/-- Exact lower triangularity of `U * (A + p q*)`. -/ theorem algElim_zero_isLowerTriangular :
    let out := algElim (Matrix.diag A) (superdiag A) p q ElimSweepRound.zero
    (planeSweepProd out.Q * (A + rankOne p q)).IsLowerTriangular := by
  intro out i j hij; have hlt : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij; have hB :=
    algElim_zero_elimBhat_eq hA hH (i := i) (j := j) (by omega); dsimp [elimBhat] at hB; rw
    [uhfg_lt _ _ _ _ hlt, algElim_zero_p hA hH] at hB; rw [mul_add, mul_rankOne, Matrix.add_apply,
    ← hB, rankOne_apply]; ring
/-- Combined exact specification of Algorithm 1. -/ theorem algElim_zero_correct :
    let out := algElim (Matrix.diag A) (superdiag A) p q ElimSweepRound.zero
    let U := planeSweepProd out.Q; out.Qhat = out.Q ∧
      (∀ k, out.Q k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (U * (A + rankOne p q)).IsLowerTriangular ∧ out.p = U *ᵥ p ∧ out.d = Matrix.diag (U * A) ∧
      out.γ = subdiag (U * A) ∧ (∀ i j : Fin n, (i : ℕ) ≤ (j : ℕ) + 1 →
        elimBhat out q i j = (U * A) i j) := ⟨algElim_zero_Qhat_eq_Q _ _ _ _,
  algElim_Q_mem_specialUnitaryGroup _ _ _ _ _, algElim_zero_isLowerTriangular hA hH, algElim_zero_p
  hA hH, algElim_zero_d hA hH, algElim_zero_γ hA hH, fun _ _ hij ↦ algElim_zero_elimBhat_eq hA hH
  hij⟩
end ExactZero
end Papers.arxiv_2102_12186
