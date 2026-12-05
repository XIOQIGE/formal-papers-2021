module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
public import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Rectangular Matrix Multiplication Circuits via Schönhage's Tensor

This module constructs explicit arithmetic circuits of size `O(N^2 * (log N)^2)` multiplying an
`N × r` matrix by an `r × N` matrix over any commutative ring `R`, whenever `(4 * r)^9 ≤ N`
(equivalently `r ≤ N^(1/9) / 4`).

We lift the recursive Schönhage tensor evaluation `Full.run` from `ℤ` to an arbitrary commutative
ring `R` using `CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling` at level
`L = 10 * m` with `4^m ≥ r`, where the binomial max-term bound
`10^(10 * m) ≤ 4 * (10 * m + 1) * (bandSize (10 * m) m)^2` yields an `O((m + 1)^2 * N^2)`-gate
arithmetic circuit via `Cslib.Circuits.Synthesis`.

This supplies the `n * (log n)^O(1)` circuit-size upper bound for the recursive hitting-set
generators in Theorem `thm:small depth hsg` (item 4) and Proposition
`prop:formula recursion superpoly lb` (item 4).
-/

public section

namespace Papers.arxiv_2112_00792

open Cslib.Algorithms.MatrixMultiplication.Schonhage Cslib.Circuits
open scoped Matrix

/-! ### Recursive Schönhage evaluation over any commutative ring -/

section RingLift

variable {R : Type*} [CommRing R]

/-- Left coordinate-level linear combination over an arbitrary commutative ring `R`. -/
@[expose] def encodeStepLRing {L : ℕ} (lam : Term) (a : LeftStr (L + 1) → R) : LeftStr L → R :=
  fun u' => ∑ s : LeftVar, (phi lam s : R) * a (Fin.cons s u')

/-- Right coordinate-level linear combination over an arbitrary commutative ring `R`. -/
@[expose] def encodeStepRRing {L : ℕ} (lam : Term) (b : RightStr (L + 1) → R) : RightStr L → R :=
  fun v' => ∑ t : RightVar, (psi lam t : R) * b (Fin.cons t v')

/-- Recursive Schönhage tensor evaluation over an arbitrary commutative ring `R`. -/
@[expose] def fullResultRing : (L : ℕ) → (LeftStr L → R) → (RightStr L → R) → OutStr L → R
  | 0, a, b => fun _ => a Fin.elim0 * b Fin.elim0
  | L + 1, a, b =>
    let child : Term → OutStr L → R := fun lam =>
      fullResultRing L (encodeStepLRing lam a) (encodeStepRRing lam b)
    fun w =>
      match w 0 with
      | .z i j => child (.P i j) (Fin.tail w)
      | .z0 => ∑ lam : Term, child lam (Fin.tail w)

private theorem fullResultRing_add_left :
    ∀ (L : ℕ) (a₁ a₂ : LeftStr L → R) (b : RightStr L → R) (w : OutStr L),
      fullResultRing L (fun u => a₁ u + a₂ u) b w =
        fullResultRing L a₁ b w + fullResultRing L a₂ b w
  | 0, a₁, a₂, b, _ => by simp [fullResultRing, add_mul]
  | L + 1, a₁, a₂, b, w => by
    have henc : ∀ lam : Term, encodeStepLRing lam (fun u => a₁ u + a₂ u) =
        fun u' => encodeStepLRing lam a₁ u' + encodeStepLRing lam a₂ u' := by
      intro lam; funext u'
      simp only [encodeStepLRing, mul_add, Finset.sum_add_distrib]
    simp only [fullResultRing, henc]
    cases w 0 with
    | z i j => exact fullResultRing_add_left L _ _ _ _
    | z0 =>
      simp_rw [fullResultRing_add_left L _ _ _ _]
      rw [Finset.sum_add_distrib]

private theorem fullResultRing_add_right :
    ∀ (L : ℕ) (a : LeftStr L → R) (b₁ b₂ : RightStr L → R) (w : OutStr L),
      fullResultRing L a (fun v => b₁ v + b₂ v) w =
        fullResultRing L a b₁ w + fullResultRing L a b₂ w
  | 0, a, b₁, b₂, _ => by simp [fullResultRing, mul_add]
  | L + 1, a, b₁, b₂, w => by
    have henc : ∀ lam : Term, encodeStepRRing lam (fun v => b₁ v + b₂ v) =
        fun v' => encodeStepRRing lam b₁ v' + encodeStepRRing lam b₂ v' := by
      intro lam; funext v'
      simp only [encodeStepRRing, mul_add, Finset.sum_add_distrib]
    simp only [fullResultRing, henc]
    cases w 0 with
    | z i j => exact fullResultRing_add_right L _ _ _ _
    | z0 =>
      simp_rw [fullResultRing_add_right L _ _ _ _]
      rw [Finset.sum_add_distrib]

private theorem fullResultRing_smul_left :
    ∀ (L : ℕ) (c : R) (a : LeftStr L → R) (b : RightStr L → R) (w : OutStr L),
      fullResultRing L (fun u => c * a u) b w = c * fullResultRing L a b w
  | 0, c, a, b, _ => by simp [fullResultRing, mul_assoc]
  | L + 1, c, a, b, w => by
    have henc : ∀ lam : Term, encodeStepLRing lam (fun u => c * a u) =
        fun u' => c * encodeStepLRing lam a u' := by
      intro lam; funext u'
      simp only [encodeStepLRing, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp only [fullResultRing, henc]
    cases w 0 with
    | z i j => exact fullResultRing_smul_left L c _ _ _
    | z0 =>
      simp_rw [fullResultRing_smul_left L c _ _ _]
      rw [Finset.mul_sum]

private theorem fullResultRing_smul_right :
    ∀ (L : ℕ) (c : R) (a : LeftStr L → R) (b : RightStr L → R) (w : OutStr L),
      fullResultRing L a (fun v => c * b v) w = c * fullResultRing L a b w
  | 0, c, a, b, _ => by simp [fullResultRing]; ring
  | L + 1, c, a, b, w => by
    have henc : ∀ lam : Term, encodeStepRRing lam (fun v => c * b v) =
        fun v' => c * encodeStepRRing lam b v' := by
      intro lam; funext v'
      simp only [encodeStepRRing, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    simp only [fullResultRing, henc]
    cases w 0 with
    | z i j => exact fullResultRing_smul_right L c _ _ _
    | z0 =>
      simp_rw [fullResultRing_smul_right L c _ _ _]
      rw [Finset.mul_sum]

private theorem fullResultRing_zero_left :
    ∀ (L : ℕ) (b : RightStr L → R) (w : OutStr L), fullResultRing L (fun _ => 0) b w = 0
  | 0, b, _ => by simp [fullResultRing]
  | L + 1, b, w => by
    have henc : ∀ lam : Term, encodeStepLRing lam (fun _ : LeftStr (L + 1) => (0 : R)) =
        fun _ => 0 := by
      intro lam; funext u'; simp [encodeStepLRing]
    simp only [fullResultRing, henc]
    cases w 0 with
    | z i j => exact fullResultRing_zero_left L _ _
    | z0 => simp_rw [fullResultRing_zero_left L _ _]; simp

private theorem fullResultRing_zero_right :
    ∀ (L : ℕ) (a : LeftStr L → R) (w : OutStr L), fullResultRing L a (fun _ => 0) w = 0
  | 0, a, _ => by simp [fullResultRing]
  | L + 1, a, w => by
    have henc : ∀ lam : Term, encodeStepRRing lam (fun _ : RightStr (L + 1) => (0 : R)) =
        fun _ => 0 := by
      intro lam; funext v'; simp [encodeStepRRing]
    simp only [fullResultRing, henc]
    cases w 0 with
    | z i j => exact fullResultRing_zero_right L _ _
    | z0 => simp_rw [fullResultRing_zero_right L _ _]; simp

private theorem fullResultRing_sum_left {ι : Type*} (s : Finset ι)
    (L : ℕ) (a : ι → LeftStr L → R) (b : RightStr L → R) (w : OutStr L) :
    fullResultRing L (fun u => ∑ i ∈ s, a i u) b w =
      ∑ i ∈ s, fullResultRing L (a i) b w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fullResultRing_zero_left L b w
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [fullResultRing_add_left, ih]

private theorem fullResultRing_sum_right {ι : Type*} (s : Finset ι)
    (L : ℕ) (a : LeftStr L → R) (b : ι → RightStr L → R) (w : OutStr L) :
    fullResultRing L a (fun v => ∑ i ∈ s, b i v) w =
      ∑ i ∈ s, fullResultRing L a (b i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fullResultRing_zero_right L a w
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [fullResultRing_add_right, ih]

/-- Casting an integer evaluation `Full.result` into any commutative ring `R` agrees with
`fullResultRing`. -/
private theorem fullResultRing_intCast :
    ∀ (L : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (w : OutStr L),
      fullResultRing L (fun u => (a u : R)) (fun v => (b v : R)) w =
        ((Full.result L a b w : ℤ) : R)
  | 0, a, b, _ => by simp [fullResultRing, Full.result, Full.run]
  | L + 1, a, b, w => by
    have hencL : ∀ lam : Term, encodeStepLRing lam (fun u => (a u : R)) =
        fun u' => ((encodeStepL lam a u' : ℤ) : R) := by
      intro lam; funext u'
      simp only [encodeStepLRing, encodeStepL, sliceAt, Int.cast_sum, Int.cast_mul]
    have hencR : ∀ lam : Term, encodeStepRRing lam (fun v => (b v : R)) =
        fun v' => ((encodeStepR lam b v' : ℤ) : R) := by
      intro lam; funext v'
      simp only [encodeStepRRing, encodeStepR, sliceAt, Int.cast_sum, Int.cast_mul]
    simp only [fullResultRing, Full.result, Full.run, hencL, hencR]
    cases w 0 with
    | z i j => exact fullResultRing_intCast L _ _ _
    | z0 =>
      simp only [Int.cast_sum]
      refine Finset.sum_congr rfl fun lam _ => fullResultRing_intCast L _ _ _

/-- Ring-valued left band array associated to an `N × D m` matrix `X` and row band `β`. -/
@[expose] def bandArrayLRing {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) R)
    (β : ℕ) (u : LeftStr L) : R :=
  if h : (innerSetL u).card = m then
    ∑ gh : Fin (K0 L m) × Fin (K0 L m),
      if lay.table gh = innerSetL u then
        let I := (β * K0 L m + gh.1.1) * N0 L m + (lay.rowIdx.symm (outerPartL u h)).1
        if hI : I < N then X ⟨I, hI⟩ (lay.innerIdx.symm (innerPartL u h)) else 0
      else 0
  else 0

/-- Ring-valued right band array associated to a `D m × N` matrix `Y` and column band `β`. -/
@[expose] def bandArrayRRing {L m N : ℕ} (lay : Layout L m) (Y : Matrix (Fin (D m)) (Fin N) R)
    (β : ℕ) (v : RightStr L) : R :=
  if h : (innerSetR v).card = m then
    ∑ gh : Fin (K0 L m) × Fin (K0 L m),
      if lay.table gh = innerSetR v then
        let J := (β * K0 L m + gh.2.1) * N0 L m + (lay.colIdx.symm (outerPartR v h)).1
        if hJ : J < N then Y (lay.innerIdx.symm (innerPartR v h)) ⟨J, hJ⟩ else 0
      else 0
  else 0

private theorem bandArrayLRing_eq_intCast {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) (u : LeftStr L) :
    bandArrayLRing lay (X.map (Int.cast : ℤ → R)) β u = ((bandArrayL lay X β u : ℤ) : R) := by
  unfold bandArrayLRing bandArrayL arrayL bandFamilyL rowBlock padRows
  by_cases h : (innerSetL u).card = m
  · simp only [h, ↓reduceDIte, Matrix.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun gh _ => ?_
    by_cases h1 : lay.table gh = innerSetL u
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (β * K0 L m + gh.1.1) * N0 L m + (lay.rowIdx.symm (outerPartL u h)).1 < N
      · simp only [h2, ↓reduceDIte, Matrix.map_apply]
      · simp only [h2, ↓reduceDIte, Int.cast_zero]
    · simp only [h1, ↓reduceIte, Matrix.zero_apply, Int.cast_zero]
  · simp only [h, ↓reduceDIte, Int.cast_zero]

private theorem bandArrayRRing_eq_intCast {L m N : ℕ} (lay : Layout L m)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) (v : RightStr L) :
    bandArrayRRing lay (Y.map (Int.cast : ℤ → R)) β v = ((bandArrayR lay Y β v : ℤ) : R) := by
  unfold bandArrayRRing bandArrayR arrayR bandFamilyR colBlock padCols
  by_cases h : (innerSetR v).card = m
  · simp only [h, ↓reduceDIte, Matrix.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun gh _ => ?_
    by_cases h1 : lay.table gh = innerSetR v
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (β * K0 L m + gh.2.1) * N0 L m + (lay.colIdx.symm (outerPartR v h)).1 < N
      · simp only [h2, ↓reduceDIte, Matrix.map_apply]
      · simp only [h2, ↓reduceDIte, Int.cast_zero]
    · simp only [h1, ↓reduceIte, Matrix.zero_apply, Int.cast_zero]
  · simp only [h, ↓reduceDIte, Int.cast_zero]

private theorem bandArrayLRing_decomp {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) R) (β : ℕ) (u : LeftStr L) :
    bandArrayLRing lay X β u =
      ∑ I' : Fin N, ∑ k : Fin (D m),
        X I' k * ((bandArrayL lay (Matrix.single I' k (1 : ℤ)) β u : ℤ) : R) := by
  have h1 : ∀ (I' : Fin N) (k : Fin (D m)),
      ((bandArrayL lay (Matrix.single I' k (1 : ℤ)) β u : ℤ) : R) =
        bandArrayLRing lay ((Matrix.single I' k (1 : ℤ)).map (Int.cast : ℤ → R)) β u :=
    fun I' k => (bandArrayLRing_eq_intCast lay _ β u).symm
  simp_rw [h1]
  unfold bandArrayLRing
  by_cases h : (innerSetL u).card = m
  · simp only [h, ↓reduceDIte]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext I'
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun gh _ => ?_
    by_cases h1 : lay.table gh = innerSetL u
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (β * K0 L m + gh.1.1) * N0 L m + (lay.rowIdx.symm (outerPartL u h)).1 < N
      · simp only [h2, ↓reduceDIte, Matrix.map_apply, Matrix.single, Matrix.of_apply]
        let i0 : Fin N :=
          ⟨(β * K0 L m + gh.1.1) * N0 L m + (lay.rowIdx.symm (outerPartL u h)).1, h2⟩
        let k0 : Fin (D m) := lay.innerIdx.symm (innerPartL u h)
        symm
        rw [Finset.sum_eq_single k0]
        · rw [Finset.sum_eq_single i0]
          · simp [i0, k0]
          · intro I' _ hI'; simp [i0, hI']
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro k _ hk; refine Finset.sum_eq_zero fun I' _ => ?_; simp [k0, hk]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · simp only [h2, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
    · simp only [h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · simp only [h, ↓reduceDIte, mul_zero, Finset.sum_const_zero]

private theorem bandArrayRRing_decomp {L m N : ℕ} (lay : Layout L m)
    (Y : Matrix (Fin (D m)) (Fin N) R) (β : ℕ) (v : RightStr L) :
    bandArrayRRing lay Y β v =
      ∑ k' : Fin (D m), ∑ J' : Fin N,
        Y k' J' * ((bandArrayR lay (Matrix.single k' J' (1 : ℤ)) β v : ℤ) : R) := by
  have h1 : ∀ (k' : Fin (D m)) (J' : Fin N),
      ((bandArrayR lay (Matrix.single k' J' (1 : ℤ)) β v : ℤ) : R) =
        bandArrayRRing lay ((Matrix.single k' J' (1 : ℤ)).map (Int.cast : ℤ → R)) β v :=
    fun k' J' => (bandArrayRRing_eq_intCast lay _ β v).symm
  simp_rw [h1]
  unfold bandArrayRRing
  by_cases h : (innerSetR v).card = m
  · simp only [h, ↓reduceDIte]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext k'
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun gh _ => ?_
    by_cases h1 : lay.table gh = innerSetR v
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (β * K0 L m + gh.2.1) * N0 L m + (lay.colIdx.symm (outerPartR v h)).1 < N
      · simp only [h2, ↓reduceDIte, Matrix.map_apply, Matrix.single, Matrix.of_apply]
        let k0 : Fin (D m) := lay.innerIdx.symm (innerPartR v h)
        let j0 : Fin N :=
          ⟨(β * K0 L m + gh.2.1) * N0 L m + (lay.colIdx.symm (outerPartR v h)).1, h2⟩
        symm
        rw [Finset.sum_eq_single j0]
        · rw [Finset.sum_eq_single k0]
          · simp [k0, j0]
          · intro k' _ hk'; simp [k0, hk']
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro J' _ hJ'; refine Finset.sum_eq_zero fun k' _ => ?_; simp [j0, hJ']
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · simp only [h2, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
    · simp only [h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · simp only [h, ↓reduceDIte, mul_zero, Finset.sum_const_zero]

/-- Exact correctness of `fullResultRing` for multiplying `N × D m` by `D m × N` over ANY
commutative ring `R`. -/
theorem fullResultRing_bandArray_eq_mul {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) R) (Y : Matrix (Fin (D m)) (Fin N) R) (I J : Fin N) :
    fullResultRing L (bandArrayLRing lay X (bandOf L m I))
      (bandArrayRRing lay Y (bandOf L m J)) (outStrOfPos lay I J) = (X * Y) I J := by
  have hL : bandArrayLRing lay X (bandOf L m I) =
      fun u => ∑ I' : Fin N, ∑ k : Fin (D m),
        X I' k * ((bandArrayL lay (Matrix.single I' k (1 : ℤ)) (bandOf L m I) u : ℤ) : R) :=
    funext (bandArrayLRing_decomp lay X (bandOf L m I))
  have hR : bandArrayRRing lay Y (bandOf L m J) =
      fun v => ∑ k' : Fin (D m), ∑ J' : Fin N,
        Y k' J' * ((bandArrayR lay (Matrix.single k' J' (1 : ℤ)) (bandOf L m J) v : ℤ) : R) :=
    funext (bandArrayRRing_decomp lay Y (bandOf L m J))
  rw [hL, hR, fullResultRing_sum_left]
  simp_rw [fullResultRing_sum_left, fullResultRing_smul_left,
    fullResultRing_sum_right, fullResultRing_smul_right, fullResultRing_intCast,
    Full.bandArray_eq_mul]
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single I]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single J]
      · have h1 : (Matrix.single I k (1 : ℤ) * Matrix.single k J (1 : ℤ)) I J = 1 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp [Matrix.single]
          · intro t _ htk; simp [Matrix.single, Ne.symm htk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]; simp
      · intro J' _ hJ'
        have h0 : (Matrix.single I k (1 : ℤ) * Matrix.single k J' (1 : ℤ)) I J = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ => ?_
          simp [Matrix.single, hJ']
        rw [h0]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun J' _ => ?_
      have h0 : (Matrix.single I k (1 : ℤ) * Matrix.single k' J' (1 : ℤ)) I J = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ => ?_
        by_cases htk : t = k
        · subst htk; simp [Matrix.single, hk']
        · simp [Matrix.single, Ne.symm htk]
      rw [h0]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro I' _ hI'
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : ∀ (k' : Fin (D m)) (J' : Fin N),
        (Matrix.single I' k (1 : ℤ) * Matrix.single k' J' (1 : ℤ)) I J = 0 := by
      intro k' J'
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ => ?_
      simp [Matrix.single, hI']
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

end RingLift

/-! ### Binomial max-term parameter bounds at `L = 10 * m` -/

section ParameterBounds

/-- At `L = 10 * m`, the `j = m` term `C(10*m, m) * 9^(9*m)` is the maximum term of
`(9 + 1)^(10 * m)`, so `10^(10 * m) ≤ 4 * (10 * m + 1) * bandSize (10 * m) m ^ 2`. -/
theorem ten_pow_le_bandSize_sq (m : ℕ) :
    10 ^ (10 * m) ≤ 4 * (10 * m + 1) * bandSize (10 * m) m ^ 2 := by
  let L := 10 * m
  let T : ℕ → ℕ := fun j => L.choose j * 9 ^ (L - j)
  have hstep_up : ∀ j, j < m → T j ≤ T (j + 1) := by
    intro j hj
    dsimp only [T]
    have hpow : 9 ^ (L - j) = 9 * 9 ^ (L - (j + 1)) := by
      have : L - j = (L - (j + 1)) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    have hchoose : L.choose (j + 1) * (j + 1) = L.choose j * (L - j) := by
      have := Nat.choose_succ_right_eq L j
      linarith
    have h9 : 9 * (j + 1) ≤ L - j := by omega
    have hmul : (L.choose j * 9) * (j + 1) ≤ L.choose (j + 1) * (j + 1) := by
      rw [hchoose]
      calc (L.choose j * 9) * (j + 1) = L.choose j * (9 * (j + 1)) := by ring
        _ ≤ L.choose j * (L - j) := Nat.mul_le_mul_left _ h9
    have hle : L.choose j * 9 ≤ L.choose (j + 1) :=
      Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
    calc L.choose j * (9 * 9 ^ (L - (j + 1)))
        = (L.choose j * 9) * 9 ^ (L - (j + 1)) := by ring
      _ ≤ L.choose (j + 1) * 9 ^ (L - (j + 1)) := Nat.mul_le_mul_right _ hle
  have hstep_down : ∀ j, m ≤ j → j < L → T (j + 1) ≤ T j := by
    intro j hmj hjL
    dsimp only [T]
    have hpow : 9 ^ (L - j) = 9 * 9 ^ (L - (j + 1)) := by
      have : L - j = (L - (j + 1)) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    have hchoose : L.choose (j + 1) * (j + 1) = L.choose j * (L - j) := by
      have := Nat.choose_succ_right_eq L j
      linarith
    have h9 : L - j ≤ 9 * (j + 1) := by omega
    have hmul : L.choose (j + 1) * (j + 1) ≤ (L.choose j * 9) * (j + 1) := by
      rw [hchoose]
      calc L.choose j * (L - j) ≤ L.choose j * (9 * (j + 1)) := Nat.mul_le_mul_left _ h9
        _ = (L.choose j * 9) * (j + 1) := by ring
    have hle : L.choose (j + 1) ≤ L.choose j * 9 :=
      Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)
    calc L.choose (j + 1) * 9 ^ (L - (j + 1))
        ≤ (L.choose j * 9) * 9 ^ (L - (j + 1)) := Nat.mul_le_mul_right _ hle
      _ = L.choose j * (9 * 9 ^ (L - (j + 1))) := by ring
  have hmax : ∀ j ≤ L, T j ≤ T m := by
    intro j hjL
    rcases le_or_gt j m with hjm | hmj
    · have hup : ∀ d, j + d ≤ m → T j ≤ T (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hjd
          exact (ih (by omega)).trans (hstep_up (j + d) (by omega))
      simpa [Nat.add_sub_cancel' hjm] using hup (m - j) (by omega)
    · have hdn : ∀ d, m + d ≤ L → T (m + d) ≤ T m := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hmd
          exact (hstep_down (m + d) (by omega) (by omega)).trans (ih (by omega))
      have hmj' : m ≤ j := le_of_lt hmj
      simpa [Nat.add_sub_cancel' hmj'] using hdn (j - m) (by omega)
  have hbinom : 10 ^ L = ∑ j ∈ Finset.range (L + 1), T j := by
    have := add_pow (1 : ℕ) 9 L
    rw [show (1 : ℕ) + 9 = 10 by norm_num] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => by simp [T, mul_comm]
  have hsum_le : 10 ^ L ≤ (L + 1) * T m := by
    rw [hbinom]
    calc ∑ j ∈ Finset.range (L + 1), T j
        ≤ ∑ _j ∈ Finset.range (L + 1), T m :=
          Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      _ = (L + 1) * T m := by simp
  have hTm : T m = K L m * N0 L m ^ 2 := by
    dsimp only [T, K, N0]
    have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [h9, ← pow_mul, mul_comm 2 (L - m), pow_mul]
  have hK : K L m ≤ 4 * K0 L m ^ 2 := K_le_four_mul_K0_sq L m
  calc 10 ^ (10 * m) = 10 ^ L := rfl
    _ ≤ (L + 1) * (K L m * N0 L m ^ 2) := by rw [← hTm]; exact hsum_le
    _ ≤ (L + 1) * ((4 * K0 L m ^ 2) * N0 L m ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
    _ = 4 * (10 * m + 1) * bandSize (10 * m) m ^ 2 := by unfold bandSize; ring

/-- Upper bound `bandSize (10 * m) m ≤ (D m)^9` (using `10^5 < 4^9`). -/
theorem bandSize_le_D_pow_nine (m : ℕ) : bandSize (10 * m) m ≤ D m ^ 9 := by
  have hsq : bandSize (10 * m) m ^ 2 ≤ 10 ^ (10 * m) := by
    have hK : K0 (10 * m) m ^ 2 ≤ K (10 * m) m := K0_sq_le_K (10 * m) m
    have hterm : K (10 * m) m * N0 (10 * m) m ^ 2 ≤ 10 ^ (10 * m) := by
      have hbinom : 10 ^ (10 * m) =
          ∑ j ∈ Finset.range (10 * m + 1), (10 * m).choose j * 9 ^ (10 * m - j) := by
        have := add_pow (1 : ℕ) 9 (10 * m)
        rw [show (1 : ℕ) + 9 = 10 by norm_num] at this
        rw [this]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [hbinom]
      have hmem : m ∈ Finset.range (10 * m + 1) := Finset.mem_range.2 (by omega)
      have hle := Finset.single_le_sum (f := fun j => (10 * m).choose j * 9 ^ (10 * m - j))
        (fun _ _ => Nat.zero_le _) hmem
      have h9 : (9 : ℕ) ^ (10 * m - m) = N0 (10 * m) m ^ 2 := by
        dsimp only [N0]
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm 2 _, pow_mul]
      simpa [K, h9] using hle
    calc bandSize (10 * m) m ^ 2 = K0 (10 * m) m ^ 2 * N0 (10 * m) m ^ 2 := by
          unfold bandSize; ring
      _ ≤ K (10 * m) m * N0 (10 * m) m ^ 2 := Nat.mul_le_mul_right _ hK
      _ ≤ 10 ^ (10 * m) := hterm
  have h10 : 10 ^ (10 * m) ≤ (D m ^ 9) ^ 2 := by
    dsimp only [D]
    have hbase : (10 : ℕ) ^ 10 ≤ (4 ^ 9) ^ 2 := by norm_num
    calc 10 ^ (10 * m) = (10 ^ 10) ^ m := by rw [pow_mul]
      _ ≤ ((4 ^ 9) ^ 2) ^ m := Nat.pow_le_pow_left hbase m
      _ = ((4 ^ m) ^ 9) ^ 2 := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1; ring
  exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.zero_le _) (hsq.trans h10)

end ParameterBounds

/-! ### Arithmetic circuit synthesis for rectangular matrix multiplication -/

section CircuitSynthesis

variable {K : Type*} [CommRing K] {U : Type*} [CommRing U]

/-- Synthesizing `(c : ℤ) * f x` when `c ∈ {-1, 0, 1}` and `0, -1, f` are available costs at most
`1` gate. -/
private theorem synth_int_mul_small {n : ℕ} (const : K →+* U)
    {s : Set ((Fin n → U) → U)} {f : (Fin n → U) → U}
    (h0 : (fun _ => (0 : U)) ∈ s) (hneg1 : (fun _ => (-1 : U)) ∈ s) (hf : f ∈ s)
    (c : ℤ) (hc : |c| ≤ 1) :
    Synthesis (arithInterpretationWith K const) s {fun x => (c : U) * f x} 1 := by
  have habs := abs_le.1 hc
  have hcases : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · simpa using Synthesis.arith_mul (K := K) (constant := const) hneg1 hf
  · exact (Synthesis.of_mem (by simpa using h0)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  · exact (Synthesis.of_mem (by simpa using hf)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Synthesizing `fullResultRing L a b` from available arrays `a`, `b` and constants `0, -1` costs
at most `290 * (L + 1) * 10^L` gates. -/
theorem fullResultRing_synthesis {n : ℕ} (const : K →+* U) :
    ∀ (L : ℕ) (s : Set ((Fin n → U) → U))
      (a : LeftStr L → (Fin n → U) → U) (b : RightStr L → (Fin n → U) → U),
      (fun _ => (0 : U)) ∈ s → (fun _ => (-1 : U)) ∈ s →
      (∀ u, a u ∈ s) → (∀ v, b v ∈ s) →
      Synthesis (arithInterpretationWith K const) s
        (Set.range fun w : OutStr L =>
          fun x => fullResultRing L (fun u => a u x) (fun v => b v x) w)
        (290 * (L + 1) * 10 ^ L)
  | 0, s, a, b, _, _, ha, hb => by
    have hmul := Synthesis.arith_mul (K := K) (constant := const) (ha Fin.elim0) (hb Fin.elim0)
    have hrange : (Set.range fun w : OutStr 0 => fun x =>
        fullResultRing 0 (fun u => a u x) (fun v => b v x) w) ⊆
        {fun x => a Fin.elim0 x * b Fin.elim0 x} := by
      rintro _ ⟨w, rfl⟩; simp [fullResultRing]
    exact hmul.mono Set.Subset.rfl hrange (by omega)
  | L + 1, s, a, b, h0, hneg1, ha, hb => by
    let I := arithInterpretationWith K const
    let aStep : Term → LeftStr L → (Fin n → U) → U := fun lam u' x =>
      encodeStepLRing lam (fun u => a u x) u'
    let bStep : Term → RightStr L → (Fin n → U) → U := fun lam v' x =>
      encodeStepRRing lam (fun v => b v x) v'
    let child : Term → OutStr L → (Fin n → U) → U := fun lam w' x =>
      fullResultRing L (fun u' => aStep lam u' x) (fun v' => bStep lam v' x) w'
    have hlam : ∀ lam : Term,
        Synthesis I s (Set.range (child lam)) (28 * 7 ^ L + 290 * (L + 1) * 10 ^ L) := by
      intro lam
      have hA : Synthesis I s (Set.range (aStep lam)) (14 * 7 ^ L) := by
        have hfam := Synthesis.family (I := I) (s := s) (aStep lam) (fun _ => 14) fun u' => by
          have hsum := Synthesis.arith_sum (K := K) (constant := const) (s := s) Finset.univ
            (fun t x => (phi lam t : U) * a (Fin.cons t u') x) (fun _ => 1) h0
            (fun t _ =>
              synth_int_mul_small const h0 hneg1 (ha _) (phi lam t) (abs_phi_le_one lam t))
          have hcost : (∑ _t : LeftVar, (1 + 1)) = 14 := by simp [card_leftVar]
          rw [hcost] at hsum
          simpa [aStep, encodeStepLRing] using hsum
        have hsum_card : (∑ _u' : LeftStr L, 14) = 14 * 7 ^ L := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_leftStr, mul_comm]
        rw [hsum_card] at hfam
        exact hfam
      have hB : Synthesis I s (Set.range (bStep lam)) (14 * 7 ^ L) := by
        have hfam := Synthesis.family (I := I) (s := s) (bStep lam) (fun _ => 14) fun v' => by
          have hsum := Synthesis.arith_sum (K := K) (constant := const) (s := s) Finset.univ
            (fun t x => (psi lam t : U) * b (Fin.cons t v') x) (fun _ => 1) h0
            (fun t _ =>
              synth_int_mul_small const h0 hneg1 (hb _) (psi lam t) (abs_psi_le_one lam t))
          have hcost : (∑ _t : RightVar, (1 + 1)) = 14 := by simp [card_rightVar]
          rw [hcost] at hsum
          simpa [bStep, encodeStepRRing] using hsum
        have hsum_card : (∑ _v' : RightStr L, 14) = 14 * 7 ^ L := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_rightStr, mul_comm]
        rw [hsum_card] at hfam
        exact hfam
      have hAB := hA.union hB
      have hrec := fullResultRing_synthesis const L
        (s ∪ (Set.range (aStep lam) ∪ Set.range (bStep lam)))
        (aStep lam) (bStep lam)
        (Set.mem_union_left _ h0) (Set.mem_union_left _ hneg1)
        (fun u' => Set.mem_union_right _ (Set.mem_union_left _ ⟨u', rfl⟩))
        (fun v' => Set.mem_union_right _ (Set.mem_union_right _ ⟨v', rfl⟩))
      exact (hAB.trans hrec).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hall_children : Synthesis I s (⋃ lam : Term, Set.range (child lam))
        (10 * (28 * 7 ^ L + 290 * (L + 1) * 10 ^ L)) := by
      have hiU := Synthesis.iUnion (I := I) (s := s) (fun lam => Set.range (child lam))
        (fun _ => 28 * 7 ^ L + 290 * (L + 1) * 10 ^ L) hlam
      have hsum : (∑ _lam : Term, (28 * 7 ^ L + 290 * (L + 1) * 10 ^ L)) =
          10 * (28 * 7 ^ L + 290 * (L + 1) * 10 ^ L) := by
        simp [card_term]
      rw [hsum] at hiU
      exact hiU
    let s' := s ∪ ⋃ lam : Term, Set.range (child lam)
    have hdecode : Synthesis I s'
        (Set.range fun w : OutStr (L + 1) => fun x =>
          fullResultRing (L + 1) (fun u => a u x) (fun v => b v x) w)
        (10 * 10 ^ L) := by
      let fOut : OutStr (L + 1) → (Fin n → U) → U := fun w x =>
        fullResultRing (L + 1) (fun u => a u x) (fun v => b v x) w
      have hcard_out : Fintype.card (OutStr L) = 10 ^ L := by
        rw [Fintype.card_fun, Fintype.card_fin]
        have : Fintype.card OutVar = 10 := by decide
        rw [this]
      let fZ0 : OutStr L → (Fin n → U) → U := fun w' x => ∑ lam : Term, child lam w' x
      have hZ0 : Synthesis I s' (Set.range fZ0) (10 * 10 ^ L) := by
        have hfam := Synthesis.family (I := I) (s := s') fZ0 (fun _ => 10) fun w' => by
          have hsum := Synthesis.arith_sum (K := K) (constant := const) (s := s') Finset.univ
            (fun lam => child lam w') (fun _ => 0) (Set.mem_union_left _ h0)
            (fun lam _ => Synthesis.of_mem (Set.mem_union_right _
              (Set.mem_iUnion.2 ⟨lam, ⟨w', rfl⟩⟩)))
          have hc : (∑ _lam : Term, (0 + 1)) = 10 := by simp [card_term]
          rw [hc] at hsum
          exact hsum
        have htot : (∑ _w' : OutStr L, 10) = 10 * 10 ^ L := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_out, mul_comm]
        rw [htot] at hfam
        exact hfam
      have hsub : Set.range fOut ⊆ s' ∪ Set.range fZ0 := by
        rintro _ ⟨w, rfl⟩
        have hEq : fOut w = match w 0 with
            | .z i j => child (.P i j) (Fin.tail w)
            | .z0 => fZ0 (Fin.tail w) := by
          funext x
          simp only [fOut, fullResultRing, child, aStep, bStep, fZ0]
          cases w 0 <;> rfl
        rw [hEq]
        cases w 0 with
        | z i j =>
          exact Set.mem_union_left _ (Set.mem_union_right _
            (Set.mem_iUnion.2 ⟨.P i j, ⟨Fin.tail w, rfl⟩⟩))
        | z0 => exact Set.mem_union_right _ ⟨Fin.tail w, rfl⟩
      exact (hZ0.trans (Synthesis.of_subset hsub)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hpow7 : 7 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by omega) L
    have hbudget : 10 * (28 * 7 ^ L + 290 * (L + 1) * 10 ^ L) + 10 * 10 ^ L ≤
        290 * (L + 1 + 1) * 10 ^ (L + 1) := by
      have h1 : 10 * (28 * 7 ^ L) ≤ 10 * (28 * 10 ^ L) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow7)
      calc 10 * (28 * 7 ^ L + 290 * (L + 1) * 10 ^ L) + 10 * 10 ^ L
          = 10 * (28 * 7 ^ L) + 2900 * (L + 1) * 10 ^ L + 10 * 10 ^ L := by ring
        _ ≤ 10 * (28 * 10 ^ L) + 2900 * (L + 1) * 10 ^ L + 10 * 10 ^ L := by omega
        _ = (2900 * (L + 1) + 290) * 10 ^ L := by ring
        _ ≤ (2900 * (L + 1) + 2900) * 10 ^ L :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 290 * (L + 1 + 1) * 10 ^ (L + 1) := by rw [pow_succ]; ring
    exact (hall_children.trans hdecode).mono Set.Subset.rfl Set.Subset.rfl hbudget

/-- Input coordinate index for an `N × r` matrix `X` and an `r × N` matrix `Y`, packed into
`Fin (2 * N * r)`. -/
@[expose] def rectMatMulIdxL {N r : ℕ} (i : Fin N) (k : Fin r) : Fin (2 * N * r) :=
  ⟨i.1 * r + k.1, by
    have hi : i.1 + 1 ≤ N := i.2
    have hk : k.1 < r := k.2
    have h1 : i.1 * r + k.1 < N * r := by
      calc i.1 * r + k.1 < i.1 * r + r := Nat.add_lt_add_left hk _
        _ = (i.1 + 1) * r := by ring
        _ ≤ N * r := Nat.mul_le_mul_right r hi
    have h2 : N * r ≤ 2 * N * r := by
      calc N * r = 1 * (N * r) := (one_mul _).symm
        _ ≤ 2 * (N * r) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * N * r := by ring
    omega⟩

theorem rectMatMulIdxL_val {N r : ℕ} (i : Fin N) (k : Fin r) :
    (rectMatMulIdxL i k).1 = i.1 * r + k.1 := rfl

/-- Right-matrix input coordinate index for `Y` in `Fin (2 * N * r)`. -/
@[expose] def rectMatMulIdxR {N r : ℕ} (k : Fin r) (j : Fin N) : Fin (2 * N * r) :=
  ⟨N * r + k.1 * N + j.1, by
    have hk : k.1 + 1 ≤ r := k.2
    have hj : j.1 < N := j.2
    have h1 : k.1 * N + j.1 < r * N := by
      calc k.1 * N + j.1 < k.1 * N + N := Nat.add_lt_add_left hj _
        _ = (k.1 + 1) * N := by ring
        _ ≤ r * N := Nat.mul_le_mul_right N hk
    have h2 : N * r + r * N = 2 * N * r := by ring
    omega⟩

theorem rectMatMulIdxR_val {N r : ℕ} (k : Fin r) (j : Fin N) :
    (rectMatMulIdxR k j).1 = N * r + k.1 * N + j.1 := rfl

/-- Output coordinate index for `(X * Y) i j` in `Fin (N * N)`. -/
@[expose] def rectMatMulOutIdx {N : ℕ} (i j : Fin N) : Fin (N * N) :=
  ⟨i.1 * N + j.1, by
    have hi : i.1 + 1 ≤ N := i.2
    have hj : j.1 < N := j.2
    calc i.1 * N + j.1 < i.1 * N + N := Nat.add_lt_add_left hj _
      _ = (i.1 + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N hi⟩

theorem rectMatMulOutIdx_val {N : ℕ} (i j : Fin N) :
    (rectMatMulOutIdx i j).1 = i.1 * N + j.1 := rfl

/-- **Fast rectangular matrix multiplication arithmetic circuit** over any commutative ring `K`
(interpreted in any commutative ring `U` via `const : K →+* U`): given `N, r, m` with `r ≤ 4^m`
and `bandSize (10 * m) m ≤ N`, there is a multi-output arithmetic circuit computing all `N^2`
entries of the product of an `N × r` matrix by an `r × N` matrix using at most
`2 + 4640 * (10 * m + 1)^2 * N^2` gates. -/
theorem fastRectMatMul_circuit (const : K →+* U) {N r m : ℕ}
    (hr : r ≤ D m) (hband : bandSize (10 * m) m ≤ N) :
    ∃ c : Circuit (arithSignature K) (2 * N * r) (N * N),
      (∀ (x : Fin (2 * N * r) → U) (i j : Fin N),
        c.eval (arithInterpretationWith K const) x (rectMatMulOutIdx i j) =
          ∑ k : Fin r, x (rectMatMulIdxL i k) * x (rectMatMulIdxR k j)) ∧
      c.size ≤ 2 + 4640 * (10 * m + 1) ^ 2 * N ^ 2 := by
  let L := 10 * m
  have hmL : m ≤ L := by omega
  obtain ⟨lay⟩ := nonempty_layout hmL
  let I := arithInterpretationWith K const
  let padX : (Fin (2 * N * r) → U) → Matrix (Fin N) (Fin (D m)) U := fun x i k =>
    if hk : k.1 < r then x (rectMatMulIdxL i ⟨k.1, hk⟩) else 0
  let padY : (Fin (2 * N * r) → U) → Matrix (Fin (D m)) (Fin N) U := fun x k j =>
    if hk : k.1 < r then x (rectMatMulIdxR ⟨k.1, hk⟩ j) else 0
  have hpad_mul : ∀ (x : Fin (2 * N * r) → U) (i j : Fin N),
      (padX x * padY x) i j = ∑ k : Fin r, x (rectMatMulIdxL i k) * x (rectMatMulIdxR k j) := by
    intro x i j
    rw [Matrix.mul_apply]
    have hsplit : (∑ k : Fin (D m), padX x i k * padY x k j) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (D m) => k.1 < r),
          padX x i k * padY x k j := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin (D m) => k.1 < r) Finset.univ)]
      intro k _ hk
      have hnot : ¬ k.1 < r := by simpa using hk
      simp [padX, padY, hnot]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun (k : Fin r) _ => (⟨k.1, lt_of_lt_of_le k.2 hr⟩ : Fin (D m)))
      ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩
    · intro k₁ _ k₂ _ hEq
      exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · intro k hk
      have hkr : k.1 < r := (Finset.mem_filter.1 hk).2
      exact ⟨⟨k.1, hkr⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _; simp [padX, padY, k.2]
  have hconst0 : Synthesis I (inputs (2 * N * r)) {fun _ => (0 : U)} 1 := by
    simpa [map_zero] using Synthesis.arith_const (K := K) (constant := const)
      (s := inputs (2 * N * r)) (0 : K)
  have hconstM1 : Synthesis I (inputs (2 * N * r)) {fun _ => (-1 : U)} 1 := by
    simpa [map_neg, map_one] using Synthesis.arith_const (K := K) (constant := const)
      (s := inputs (2 * N * r)) (-1 : K)
  have hconsts := hconst0.union hconstM1
  let s0 := inputs (2 * N * r) ∪ ({fun _ => (0 : U)} ∪ {fun _ => (-1 : U)})
  have h0_mem : (fun _ => (0 : U)) ∈ s0 := Set.mem_union_right _ (Set.mem_union_left _ rfl)
  have hm1_mem : (fun _ => (-1 : U)) ∈ s0 := Set.mem_union_right _ (Set.mem_union_right _ rfl)
  have hL_mem : ∀ (β : ℕ) (u : LeftStr L),
      (fun x => bandArrayLRing lay (padX x) β u) ∈ s0 := by
    intro β u
    unfold bandArrayLRing
    split_ifs with h
    · by_cases hex : ∃ gh : Fin (K0 L m) × Fin (K0 L m), lay.table gh = innerSetL u
      · rcases hex with ⟨gh, hgh⟩
        have hfn : (fun x => ∑ gh' : Fin (K0 L m) × Fin (K0 L m),
            if lay.table gh' = innerSetL u then
              let i0 := (β * K0 L m + gh'.1.1) * N0 L m + (lay.rowIdx.symm (outerPartL u h)).1
              if hi : i0 < N then padX x ⟨i0, hi⟩ (lay.innerIdx.symm (innerPartL u h)) else 0
            else 0) =
            fun x =>
              let i0 := (β * K0 L m + gh.1.1) * N0 L m + (lay.rowIdx.symm (outerPartL u h)).1
              if hi : i0 < N then padX x ⟨i0, hi⟩ (lay.innerIdx.symm (innerPartL u h)) else 0 := by
          funext x
          rw [Finset.sum_eq_single gh]
          · simp [hgh]
          · intro gh' _ hne
            have : lay.table gh' ≠ innerSetL u := fun hEq =>
              hne (lay.table_injective (hEq.trans hgh.symm))
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hfn]
        dsimp only
        split_ifs with hi
        · dsimp only [padX]
          split_ifs with hk
          · exact Set.mem_union_left _ ⟨rectMatMulIdxL ⟨_, hi⟩ ⟨_, hk⟩, rfl⟩
          · exact h0_mem
        · exact h0_mem
      · have hfn : (fun x => ∑ gh : Fin (K0 L m) × Fin (K0 L m),
            if lay.table gh = innerSetL u then
              let i0 := (β * K0 L m + gh.1.1) * N0 L m + (lay.rowIdx.symm (outerPartL u h)).1
              if hi : i0 < N then padX x ⟨i0, hi⟩ (lay.innerIdx.symm (innerPartL u h)) else 0
            else 0) = fun _ => (0 : U) := by
          funext x
          refine Finset.sum_eq_zero fun gh _ => ?_
          have : lay.table gh ≠ innerSetL u := fun hEq => hex ⟨gh, hEq⟩
          simp [this]
        rw [hfn]; exact h0_mem
    · exact h0_mem
  have hR_mem : ∀ (β : ℕ) (v : RightStr L),
      (fun x => bandArrayRRing lay (padY x) β v) ∈ s0 := by
    intro β v
    unfold bandArrayRRing
    split_ifs with h
    · by_cases hex : ∃ gh : Fin (K0 L m) × Fin (K0 L m), lay.table gh = innerSetR v
      · rcases hex with ⟨gh, hgh⟩
        have hfn : (fun x => ∑ gh' : Fin (K0 L m) × Fin (K0 L m),
            if lay.table gh' = innerSetR v then
              let j0 := (β * K0 L m + gh'.2.1) * N0 L m + (lay.colIdx.symm (outerPartR v h)).1
              if hj : j0 < N then padY x (lay.innerIdx.symm (innerPartR v h)) ⟨j0, hj⟩ else 0
            else 0) =
            fun x =>
              let j0 := (β * K0 L m + gh.2.1) * N0 L m + (lay.colIdx.symm (outerPartR v h)).1
              if hj : j0 < N then padY x (lay.innerIdx.symm (innerPartR v h)) ⟨j0, hj⟩ else 0 := by
          funext x
          rw [Finset.sum_eq_single gh]
          · simp [hgh]
          · intro gh' _ hne
            have : lay.table gh' ≠ innerSetR v := fun hEq =>
              hne (lay.table_injective (hEq.trans hgh.symm))
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hfn]
        dsimp only
        split_ifs with hj
        · dsimp only [padY]
          split_ifs with hk
          · exact Set.mem_union_left _ ⟨rectMatMulIdxR ⟨_, hk⟩ ⟨_, hj⟩, rfl⟩
          · exact h0_mem
        · exact h0_mem
      · have hfn : (fun x => ∑ gh : Fin (K0 L m) × Fin (K0 L m),
            if lay.table gh = innerSetR v then
              let j0 := (β * K0 L m + gh.2.1) * N0 L m + (lay.colIdx.symm (outerPartR v h)).1
              if hj : j0 < N then padY x (lay.innerIdx.symm (innerPartR v h)) ⟨j0, hj⟩ else 0
            else 0) = fun _ => (0 : U) := by
          funext x
          refine Finset.sum_eq_zero fun gh _ => ?_
          have : lay.table gh ≠ innerSetR v := fun hEq => hex ⟨gh, hEq⟩
          simp [this]
        rw [hfn]; exact h0_mem
    · exact h0_mem
  let B := numBands L m N
  have htiles : Synthesis I s0
      (⋃ p : Fin B × Fin B, Set.range fun w : OutStr L => fun x =>
        fullResultRing L (bandArrayLRing lay (padX x) p.1.1)
          (bandArrayRRing lay (padY x) p.2.1) w)
      (B ^ 2 * (290 * (L + 1) * 10 ^ L)) := by
    have hiU := Synthesis.iUnion (I := I) (s := s0)
      (fun p : Fin B × Fin B => Set.range fun w : OutStr L => fun x =>
        fullResultRing L (bandArrayLRing lay (padX x) p.1.1)
          (bandArrayRRing lay (padY x) p.2.1) w)
      (fun _ => 290 * (L + 1) * 10 ^ L)
      (fun p => fullResultRing_synthesis const L s0
        (fun u x => bandArrayLRing lay (padX x) p.1.1 u)
        (fun v x => bandArrayRRing lay (padY x) p.2.1 v)
        h0_mem hm1_mem (hL_mem p.1.1) (hR_mem p.2.1))
    have hsum : (∑ _p : Fin B × Fin B, 290 * (L + 1) * 10 ^ L) =
        B ^ 2 * (290 * (L + 1) * 10 ^ L) := by
      simp [sq]
    rw [hsum] at hiU
    exact hiU
  let outFn : Fin (N * N) → (Fin (2 * N * r) → U) → U := fun idx x =>
    if hN : 0 < N then
      let i : Fin N := ⟨idx.1 / N, Nat.div_lt_of_lt_mul idx.2⟩
      let j : Fin N := ⟨idx.1 % N, Nat.mod_lt _ hN⟩
      ∑ k : Fin r, x (rectMatMulIdxL i k) * x (rectMatMulIdxR k j)
    else 0
  have hout_sub : Set.range outFn ⊆
      ⋃ p : Fin B × Fin B, Set.range fun w : OutStr L => fun x =>
        fullResultRing L (bandArrayLRing lay (padX x) p.1.1)
          (bandArrayRRing lay (padY x) p.2.1) w := by
    rintro _ ⟨idx, rfl⟩
    have hN : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0; exact Fin.elim0 idx
    let i : Fin N := ⟨idx.1 / N, Nat.div_lt_of_lt_mul idx.2⟩
    let j : Fin N := ⟨idx.1 % N, Nat.mod_lt _ hN⟩
    have hbi : bandOf L m i.1 < B := bandOf_lt_numBands hmL N i.1 i.2
    have hbj : bandOf L m j.1 < B := bandOf_lt_numBands hmL N j.1 j.2
    refine Set.mem_iUnion.2 ⟨(⟨bandOf L m i.1, hbi⟩, ⟨bandOf L m j.1, hbj⟩),
      ⟨outStrOfPos lay i.1 j.1, ?_⟩⟩
    funext x
    simp only [outFn, hN, ↓reduceDIte]
    rw [← hpad_mul x i j]
    exact fullResultRing_bandArray_eq_mul lay (padX x) (padY x) i j
  have hcost_le : 1 + 1 + B ^ 2 * (290 * (L + 1) * 10 ^ L) ≤
      2 + 4640 * (10 * m + 1) ^ 2 * N ^ 2 := by
    have hten := ten_pow_le_bandSize_sq m
    have hpad : padN L m N ≤ 2 * N := padN_le_two_mul L m N hband
    have hB_sq : B ^ 2 * bandSize L m ^ 2 = padN L m N ^ 2 := by
      dsimp only [B, padN]; ring
    have hpad_sq : padN L m N ^ 2 ≤ 4 * N ^ 2 := by
      calc padN L m N ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hpad 2
        _ = 4 * N ^ 2 := by ring
    have h1 : B ^ 2 * (290 * (L + 1) * 10 ^ L) ≤
        B ^ 2 * (290 * (L + 1) * (4 * (10 * m + 1) * bandSize L m ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hten)
    have h2 : B ^ 2 * (290 * (L + 1) * (4 * (10 * m + 1) * bandSize L m ^ 2)) =
        1160 * (10 * m + 1) ^ 2 * padN L m N ^ 2 := by
      dsimp only [L]
      calc B ^ 2 * (290 * (10 * m + 1) * (4 * (10 * m + 1) * bandSize (10 * m) m ^ 2))
          = 1160 * (10 * m + 1) ^ 2 * (B ^ 2 * bandSize (10 * m) m ^ 2) := by ring
        _ = 1160 * (10 * m + 1) ^ 2 * padN (10 * m) m N ^ 2 := by rw [hB_sq]
    have h3 : 1160 * (10 * m + 1) ^ 2 * padN L m N ^ 2 ≤
        1160 * (10 * m + 1) ^ 2 * (4 * N ^ 2) := Nat.mul_le_mul_left _ hpad_sq
    linarith
  have hsyn : Synthesis I (inputs (2 * N * r)) (Set.range outFn)
      (2 + 4640 * (10 * m + 1) ^ 2 * N ^ 2) :=
    (hconsts.trans htiles).mono Set.Subset.rfl hout_sub hcost_le
  obtain ⟨c, hc_comp, hc_size⟩ := hsyn.exists_circuit_outputs
  refine ⟨c, ?_, hc_size⟩
  intro x i j
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hcomp := congrFun (hc_comp x) (rectMatMulOutIdx i j)
  rw [hcomp]
  simp only [outFn, hN, ↓reduceDIte, rectMatMulOutIdx]
  have hdiv : (i.1 * N + j.1) / N = i.1 := by
    rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (i.1 * N + j.1) % N = j.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hi_eq : (⟨(i.1 * N + j.1) / N, Nat.div_lt_of_lt_mul (rectMatMulOutIdx i j).2⟩ : Fin N) = i :=
    Fin.ext hdiv
  have hj_eq : (⟨(i.1 * N + j.1) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := Fin.ext hmod
  simp only [hi_eq, hj_eq]

/-- Convenience wrapper for `fastRectMatMul_circuit` taking `r` and `N` directly with
`(4 * r)^9 ≤ N` (choosing `m = Nat.log 2 r / 2 + 1` so `r ≤ 4^m ≤ 4 * r`). -/
theorem fastRectMatMul_circuit_of_pow_nine (const : K →+* U) {N r : ℕ}
    (hr : 1 ≤ r) (hNr : (4 * r) ^ 9 ≤ N) :
    ∃ c : Circuit (arithSignature K) (2 * N * r) (N * N),
      (∀ (x : Fin (2 * N * r) → U) (i j : Fin N),
        c.eval (arithInterpretationWith K const) x (rectMatMulOutIdx i j) =
          ∑ k : Fin r, x (rectMatMulIdxL i k) * x (rectMatMulIdxR k j)) ∧
      c.size ≤ 2 + 4640 * (10 * (Nat.log 2 r + 1) + 1) ^ 2 * N ^ 2 := by
  let m := Nat.log 2 r / 2 + 1
  have hr_le : r ≤ D m := by
    dsimp only [D, m]
    have h2 : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) r
    have hpow : 2 ^ (Nat.log 2 r + 1) ≤ 4 ^ (Nat.log 2 r / 2 + 1) := by
      have h4 : 4 ^ (Nat.log 2 r / 2 + 1) = 2 ^ (2 * (Nat.log 2 r / 2 + 1)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hDm_le : D m ≤ 4 * r := by
    dsimp only [D, m]
    have h2 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
    have h4 : 4 ^ (Nat.log 2 r / 2) ≤ 2 ^ Nat.log 2 r := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul_left 4 (h4.trans h2)
  have hband : bandSize (10 * m) m ≤ N :=
    (bandSize_le_D_pow_nine m).trans ((Nat.pow_le_pow_left hDm_le 9).trans hNr)
  obtain ⟨c, hcomp, hsize⟩ := fastRectMatMul_circuit const hr_le hband
  refine ⟨c, hcomp, hsize.trans ?_⟩
  have hm_le : m ≤ Nat.log 2 r + 1 := by dsimp only [m]; omega
  gcongr

end CircuitSynthesis

end Papers.arxiv_2112_00792
