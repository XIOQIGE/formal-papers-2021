module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Minor-Arc Weyl Dichotomy and Major-Box Infrastructure

Auxiliary circle-method infrastructure for the supercritical $\varepsilon = 0$ Vinogradov mean
value theorem (`Papers/arxiv-2107.14536/SupercriticalVinogradov.lean`):

1. **Polynomial shift and arithmetic-progression block decomposition**: partitioning the Weyl sum
   over $[0, N)$ into congruence classes modulo $Q$ of block length $L$ and freezing higher-degree
   phase coordinates above degree $r$.
2. **Major boxes and Weyl--Dirichlet minor-arc dichotomy (`weylExponentialSum_minor_or_major`)**:
   downward cascade from degree $k$ to degree $1$ via Dirichlet approximation, polynomial Weyl
   differencing (`Polynomial.norm_sum_stdExp_le_of_natDegree_le`), and the linear geometric sum
   bound (`CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap`), showing that for every
   $\alpha \in [0, 1]^k$, either $\alpha$ lies in a primitive major box of radius $N^{1/8}$ or
   $\|W(\alpha)\| \le C N^{1 - \delta}$ for an explicit power saving $\delta > 0$.

Major-arc Euler--Maclaurin approximation and the major-box $L^{2t}$ integral bound live in
`Papers/arxiv-2107.14536/SupercriticalMajorBoxes.lean`.

## Main declarations

- `Papers.«arxiv-2107.14536».majorBox`, `Papers.«arxiv-2107.14536».majorBox_def`
- `Papers.«arxiv-2107.14536».majorBoxUnion`, `Papers.«arxiv-2107.14536».majorBoxUnion_def`
- `Papers.«arxiv-2107.14536».measurableSet_majorBox`,
  `Papers.«arxiv-2107.14536».measurableSet_majorBoxUnion`
- `Papers.«arxiv-2107.14536».weylExponentialSum_minor_or_major`

## Source correspondence

- Circle-method major/minor arc machinery for `\label{thm2.3.1}` in
  `main.tex` (`arXiv:2107.14536v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Polynomial
open scoped BigOperators

private lemma stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, CircleMethod.stdExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, CircleMethod.stdExp_add, ih, Finset.prod_insert ha]

/-! ### Part 1: Polynomial shift and arithmetic-progression block decomposition -/

private lemma weylExponentialSum_eq_sum_Ico_poly (k N : ℕ) (α : Fin k → ℝ) :
    MeasureTheory.weylExponentialSum k N α =
      ∑ x ∈ Finset.Ico (0 : ℤ) N,
        CircleMethod.stdExp
          (∑ j : Fin k, α j * ((x + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1)) := by
  rw [MeasureTheory.weylExponentialSum_def]
  refine Finset.sum_bij (fun (n : Fin N) _ ↦ (n.val : ℤ))
    (fun n _ ↦ Finset.mem_Ico.mpr ⟨Int.natCast_nonneg n.val, Int.ofNat_lt.mpr n.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Int.ofNat.inj h))
    (fun z hz ↦ by
      obtain ⟨hz0, hzN⟩ := Finset.mem_Ico.mp hz
      refine ⟨⟨z.toNat, ?_⟩, Finset.mem_univ _, Int.toNat_of_nonneg hz0⟩
      exact_mod_cast (by omega : (z.toNat : ℤ) < N))
    (fun n _ ↦ by
      rw [CircleMethod.stdExp_def]
      congr 1
      push_cast
      rw [Finset.mul_sum])

private lemma exists_rat_approx_with_coprime (ξ : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ n ∧ Nat.Coprime p.natAbs q ∧
      |ξ - (p : ℝ) / (q : ℝ)| ≤ 1 / (((n : ℝ) + 1) * (q : ℝ)) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ hn
  refine ⟨r.num, r.den, r.pos, hden, r.reduced, ?_⟩
  simpa [Rat.cast_def] using hr

private lemma natDegree_C_add_C_mul_X_le (b a : ℝ) : (C b + C a * X).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

private lemma coeff_C_add_C_mul_X_pow_self (b a : ℝ) (m : ℕ) :
    ((C b + C a * X) ^ m).coeff m = a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_eq_zero_of_natDegree_lt ?_, zero_mul, zero_add]
    · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih, pow_succ]
    · refine (Polynomial.natDegree_pow_le).trans_lt ?_
      exact (Nat.mul_le_mul_left m (natDegree_C_add_C_mul_X_le b a)).trans_lt (by omega)

private noncomputable def shiftResiduePoly {k r : ℕ} (hrk : r ≤ k) (α : Fin k → ℝ) (Q : ℕ)
    (y₀ : ℤ) (z : ℕ) : ℝ[X] :=
  ∑ j : Fin r, C (α ⟨j.val, by omega⟩) *
    (C ((Q : ℝ) * (y₀ : ℝ) + (z : ℝ) + 1) + C (Q : ℝ) * X) ^ ((j : ℕ) + 1)

private lemma natDegree_shiftResiduePoly_le {k r : ℕ} (hrk : r ≤ k) (α : Fin k → ℝ) (Q : ℕ)
    (y₀ : ℤ) (z : ℕ) :
    (shiftResiduePoly hrk α Q y₀ z).natDegree ≤ r := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le r, fun j _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hpow := (Polynomial.natDegree_pow_le (p := C ((Q : ℝ) * (y₀ : ℝ) + (z : ℝ) + 1) +
    C (Q : ℝ) * X) (n := (j : ℕ) + 1)).trans
    (Nat.mul_le_mul_left ((j : ℕ) + 1) (natDegree_C_add_C_mul_X_le _ _))
  have hj := j.isLt
  omega

private lemma eval_shiftResiduePoly {k r : ℕ} (hrk : r ≤ k) (α : Fin k → ℝ) (Q : ℕ) (y₀ : ℤ)
    (z : ℕ) (u : ℝ) :
    (shiftResiduePoly hrk α Q y₀ z).eval u =
      ∑ j : Fin r, α ⟨j.val, by omega⟩ *
        (((Q : ℝ) * (y₀ : ℝ) + (z : ℝ) + 1) + (Q : ℝ) * u) ^ ((j : ℕ) + 1) := by
  rw [shiftResiduePoly]
  change Polynomial.evalRingHom u _ = _
  rw [map_sum]
  simp

private lemma coeff_shiftResiduePoly_top {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (α : Fin k → ℝ)
    (Q : ℕ) (y₀ : ℤ) (z : ℕ) :
    (shiftResiduePoly hrk α Q y₀ z).coeff r =
      α ⟨r - 1, by omega⟩ * (Q : ℝ) ^ r := by
  rw [shiftResiduePoly]
  change (Polynomial.lcoeff ℝ r) _ = _
  rw [map_sum]
  let j₀ : Fin r := ⟨r - 1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, j₀, Nat.sub_add_cancel hr]
    rw [coeff_C_add_C_mul_X_pow_self]
  · intro j _ hij
    change (C (α ⟨j.val, by omega⟩) *
      (C ((Q : ℝ) * (y₀ : ℝ) + (z : ℝ) + 1) + C (Q : ℝ) * X) ^ ((j : ℕ) + 1)).coeff r = 0
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hj_ne : j.val ≠ r - 1 := fun h ↦ hij (Fin.ext h)
    have hpow := (Polynomial.natDegree_pow_le (p := C ((Q : ℝ) * (y₀ : ℝ) + (z : ℝ) + 1) +
      C (Q : ℝ) * X) (n := (j : ℕ) + 1)).trans
      (Nat.mul_le_mul_left ((j : ℕ) + 1) (natDegree_C_add_C_mul_X_le _ _))
    have hj := j.isLt
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (lt_of_le_of_lt hpow (by omega))
  · intro h; exact absurd (Finset.mem_univ j₀) h

private def blockResidueEquiv {Q L M : ℕ} (hQ : 1 ≤ Q) (hL : 1 ≤ L) :
    Fin Q × Fin M × Fin L ≃ Fin (Q * L * M) where
  toFun p := ⟨p.1.val + Q * (p.2.2.val + L * p.2.1.val), by
    have h1 : p.1.val < Q := p.1.isLt
    have h2 : p.2.2.val < L := p.2.2.isLt
    have h3 : p.2.1.val < M := p.2.1.isLt
    have h12 : p.1.val + Q * p.2.2.val + 1 ≤ Q * L :=
      calc p.1.val + Q * p.2.2.val + 1 ≤ Q + Q * p.2.2.val := by omega
        _ = Q * (p.2.2.val + 1) := by ring
        _ ≤ Q * L := Nat.mul_le_mul_left Q h2
    have hmul : p.1.val + Q * (p.2.2.val + L * p.2.1.val) =
        (p.1.val + Q * p.2.2.val) + (Q * L) * p.2.1.val := by ring
    rw [hmul]
    calc (p.1.val + Q * p.2.2.val) + (Q * L) * p.2.1.val
        < Q * L + (Q * L) * p.2.1.val := by omega
      _ = (Q * L) * (p.2.1.val + 1) := by ring
      _ ≤ (Q * L) * M := Nat.mul_le_mul_left (Q * L) h3⟩
  invFun x :=
    let rem := x.val % (Q * L)
    (⟨rem % Q, Nat.mod_lt _ hQ⟩,
     ⟨x.val / (Q * L), Nat.div_lt_of_lt_mul (by
        calc x.val < Q * L * M := x.isLt
          _ = (Q * L) * M := rfl)⟩,
     ⟨rem / Q, Nat.div_lt_of_lt_mul (by
        have hlt : rem < Q * L := Nat.mod_lt _ (Nat.mul_pos hQ hL)
        simpa [mul_comm Q L] using hlt)⟩)
  left_inv p := by
    rcases p with ⟨z, b, u⟩
    have hQL : 0 < Q * L := Nat.mul_pos hQ hL
    have hzu : z.val + Q * u.val < Q * L := by have hz := z.isLt; have hu := u.isLt; nlinarith
    have hrew : z.val + Q * (u.val + L * b.val) = (z.val + Q * u.val) + (Q * L) * b.val := by
      ring
    ext <;> simp only [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzu,
      Nat.mod_eq_of_lt z.isLt, Nat.add_mul_div_left _ _ hQL, Nat.div_eq_of_lt hzu, zero_add,
      Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt z.isLt]
  right_inv x := by
    apply Fin.ext
    have h1 := Nat.mod_add_div (x.val % (Q * L)) Q
    have h2 := Nat.mod_add_div x.val (Q * L)
    dsimp; nlinarith

private lemma norm_sum_Ico_stdExp_le_block_add_tail {N Q L : ℕ} (hQ : 1 ≤ Q) (hL : 1 ≤ L)
    (f : ℤ → ℝ) :
    ‖∑ x ∈ Finset.Ico (0 : ℤ) N, CircleMethod.stdExp (f x)‖ ≤
      (∑ b : Fin (N / (Q * L)), ∑ z : Fin Q,
        ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
          CircleMethod.stdExp (f ((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) +
            (Q : ℤ) * u))‖) + ((Q * L : ℕ) : ℝ) := by
  let M : ℕ := N / (Q * L)
  have hK_le : Q * L * M ≤ N := by dsimp [M]; rw [mul_comm (Q * L) _]; exact Nat.div_mul_le_self N _
  have hsplit : Finset.Ico (0 : ℤ) N =
      Finset.Ico (0 : ℤ) (Q * L * M : ℕ) ∪ Finset.Ico ((Q * L * M : ℕ) : ℤ) N := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico (0 : ℤ) (Q * L * M : ℕ))
      (Finset.Ico ((Q * L * M : ℕ) : ℤ) N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ‖∑ x ∈ Finset.Ico ((Q * L * M : ℕ) : ℤ) N, CircleMethod.stdExp (f x)‖ ≤
      ((Q * L : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [CircleMethod.norm_stdExp, Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
    have hdiv := Nat.div_add_mod N (Q * L)
    have hm := Nat.mod_lt N (Nat.mul_pos hQ hL)
    have hrem : N - Q * L * M < Q * L := by dsimp [M]; omega
    exact_mod_cast (by omega : ((N : ℤ) - ((Q * L * M : ℕ) : ℤ)).toNat ≤ Q * L)
  have hmain_eq : (∑ x ∈ Finset.Ico (0 : ℤ) (Q * L * M : ℕ), CircleMethod.stdExp (f x)) =
      ∑ b : Fin M, ∑ z : Fin Q, ∑ u ∈ Finset.Ico (0 : ℤ) L,
        CircleMethod.stdExp (f ((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) + (Q : ℤ) * u)) := by
    have hbij1 : (∑ x ∈ Finset.Ico (0 : ℤ) (Q * L * M : ℕ), CircleMethod.stdExp (f x)) =
        ∑ x : Fin (Q * L * M), CircleMethod.stdExp (f (x.val : ℤ)) := by
      symm
      refine Finset.sum_bij (fun x _ ↦ (x.val : ℤ))
        (fun x _ ↦ Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Int.ofNat.inj h))
        (fun x hx ↦ by
          rw [Finset.mem_Ico] at hx
          exact ⟨⟨x.toNat, by exact_mod_cast (by omega : (x.toNat : ℤ) < (Q * L * M : ℕ))⟩,
            Finset.mem_univ _, Int.toNat_of_nonneg hx.1⟩)
        (fun _ _ ↦ rfl)
    rw [hbij1, ← Equiv.sum_comp (blockResidueEquiv hQ hL), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    symm
    refine Finset.sum_bij (fun (u : ℤ) hu ↦ ⟨u.toNat, by rw [Finset.mem_Ico] at hu; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ hu₁ u₂ hu₂ h ↦ by
        rw [Finset.mem_Ico] at hu₁ hu₂
        have hv : (u₁.toNat : ℤ) = (u₂.toNat : ℤ) := congrArg (fun x : Fin L ↦ (x.val : ℤ)) h
        rw [Int.toNat_of_nonneg hu₁.1, Int.toNat_of_nonneg hu₂.1] at hv; exact hv)
      (fun u _ ↦ ⟨(u.val : ℤ), Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr u.isLt⟩,
        Fin.ext (Int.toNat_natCast u.val)⟩)
      (fun u hu ↦ by
        rw [Finset.mem_Ico] at hu
        change CircleMethod.stdExp (f ((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) +
          (Q : ℤ) * u)) =
          CircleMethod.stdExp (f ((z.val + Q * (u.toNat + L * b.val) : ℕ) : ℤ))
        congr 2; push_cast; rw [Int.toNat_of_nonneg hu.1]; ring)
  have hmain_bd : ‖∑ x ∈ Finset.Ico (0 : ℤ) (Q * L * M : ℕ), CircleMethod.stdExp (f x)‖ ≤
      ∑ b : Fin M, ∑ z : Fin Q,
        ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
          CircleMethod.stdExp (f ((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) +
            (Q : ℤ) * u))‖ := by
    rw [hmain_eq]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
  exact (norm_add_le _ _).trans (add_le_add hmain_bd htail)

/-! ### Part 2: Major boxes and downward Weyl–Dirichlet dichotomy -/

/-- Major box around the rational point `(a_1/q, ..., a_k/q)` in `[0, 1]^k` with radius
`R * N ^ (-j)` in coordinate `j` modulo `ℤ`. -/
def majorBox (k N q : ℕ) (a : Fin k → ℤ) (R : ℝ) : Set (Fin k → ℝ) :=
  {α : Fin k → ℝ |
    (∀ j : Fin k, α j ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : Fin k,
      Real.distInt (α j - (a j : ℝ) / (q : ℝ)) ≤
        R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)))}

/-- Definitional unfolding of `majorBox`. -/
theorem majorBox_def (k N q : ℕ) (a : Fin k → ℤ) (R : ℝ) :
    majorBox k N q a R =
      {α : Fin k → ℝ |
        (∀ j : Fin k, α j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : Fin k,
          Real.distInt (α j - (a j : ℝ) / (q : ℝ)) ≤
            R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)))} := by
  rfl

/-- Union of primitive major boxes with modulus `1 ≤ q ≤ ⌊R⌋₊` and
`gcd(|a_1|, ..., |a_k|, q) = 1`. -/
def majorBoxUnion (k N : ℕ) (R : ℝ) : Set (Fin k → ℝ) :=
  ⋃ q ∈ Finset.Icc 1 ⌊R⌋₊,
    ⋃ a ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) q).filter
      (fun a ↦ Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs) q),
      majorBox k N q a R

/-- Definitional unfolding of `majorBoxUnion`. -/
theorem majorBoxUnion_def (k N : ℕ) (R : ℝ) :
    majorBoxUnion k N R =
      ⋃ q ∈ Finset.Icc 1 ⌊R⌋₊,
        ⋃ a ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) q).filter
          (fun a ↦ Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs) q),
          majorBox k N q a R := by
  rfl

/-- Measurability of `majorBox`. -/
theorem measurableSet_majorBox (k N q : ℕ) (a : Fin k → ℤ) (R : ℝ) :
    MeasurableSet (majorBox k N q a R) := by
  rw [majorBox_def]
  have h1 : MeasurableSet {α : Fin k → ℝ | ∀ j : Fin k, α j ∈ Set.Icc (0 : ℝ) 1} := by
    have heq : {α : Fin k → ℝ | ∀ j : Fin k, α j ∈ Set.Icc (0 : ℝ) 1} =
        Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h2 : MeasurableSet {α : Fin k → ℝ |
      ∀ j : Fin k,
        Real.distInt (α j - (a j : ℝ) / (q : ℝ)) ≤
          R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))} := by
    have heq : {α : Fin k → ℝ |
        ∀ j : Fin k,
          Real.distInt (α j - (a j : ℝ) / (q : ℝ)) ≤
            R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))} =
        ⋂ j : Fin k, {α : Fin k → ℝ |
          Real.distInt (α j - (a j : ℝ) / (q : ℝ)) ≤
            R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))} := by
      ext α; simp
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    have hcont : Continuous fun α : Fin k → ℝ ↦
        Real.distInt (α j - (a j : ℝ) / (q : ℝ)) :=
      Real.continuous_distInt.comp ((continuous_apply j).sub continuous_const)
    exact (isClosed_le hcont continuous_const).measurableSet
  exact h1.inter h2

/-- Measurability of `majorBoxUnion`. -/
theorem measurableSet_majorBoxUnion (k N : ℕ) (R : ℝ) :
    MeasurableSet (majorBoxUnion k N R) := by
  rw [majorBoxUnion_def]
  exact Finset.measurableSet_biUnion _ fun q _ ↦
    Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_majorBox k N q a R

private lemma mem_majorBoxUnion_of_unreduced {k N q : ℕ} {R : ℝ} (hq1 : 1 ≤ q) (hqR : (q : ℝ) ≤ R)
    {a : Fin k → ℤ} {α : Fin k → ℝ} (hα : α ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)
    (happrox : ∀ j : Fin k,
      |α j - (a j : ℝ) / (q : ℝ)| ≤ R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))) :
    α ∈ majorBoxUnion k N R := by
  let g : ℕ := Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs
  let d : ℕ := Nat.gcd g q
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right g hq1
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right g q
  have hd_dvd_a : ∀ j : Fin k, (d : ℤ) ∣ a j := fun j ↦
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left g q) (Finset.gcd_dvd (Finset.mem_univ j)))
  let q' : ℕ := q / d
  let a' : Fin k → ℤ := fun j ↦ a j / (d : ℤ)
  let a'' : Fin k → ℤ := fun j ↦ a' j % (q' : ℤ)
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd_q) hd_pos
  have hq'_R : q' ≤ ⌊R⌋₊ := (Nat.div_le_self q d).trans (Nat.le_floor hqR)
  have hcop' : Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a' j).natAbs) q' := by
    refine Nat.coprime_of_dvd' fun p hp hp_a hp_q ↦ ?_
    have hp_mul_d : p * d ∣ q := by
      have hqd : q' * d = q := Nat.div_mul_cancel hd_dvd_q
      rcases hp_q with ⟨u, hu⟩
      rw [← hqd, hu]; exact ⟨u, by ring⟩
    have hp_mul_g : p * d ∣ g := by
      refine Finset.dvd_gcd fun j _ ↦ ?_
      have hn : (a' j).natAbs * d = (a j).natAbs := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using
          congrArg Int.natAbs (Int.ediv_mul_cancel (hd_dvd_a j))
      rcases dvd_trans hp_a (Finset.gcd_dvd (Finset.mem_univ j)) with ⟨v, hv⟩
      rw [← hn, hv]; exact ⟨v, by ring⟩
    have hle : p * d ≤ d := Nat.le_of_dvd hd_pos (Nat.dvd_gcd hp_mul_g hp_mul_d)
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hcop'' : Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a'' j).natAbs) q' := by
    refine Nat.coprime_of_dvd' fun p hp hp_a hp_q ↦ ?_
    have hp_dvd_a' : ∀ j : Fin k, p ∣ (a' j).natAbs := fun j ↦ by
      have hp_a'' : (p : ℤ) ∣ a'' j :=
        Int.natCast_dvd.mpr (dvd_trans hp_a (Finset.gcd_dvd (Finset.mem_univ j)))
      have hdiv : a'' j + (q' : ℤ) * (a' j / (q' : ℤ)) = a' j := Int.emod_add_mul_ediv _ _
      exact Int.natCast_dvd.mp
        (hdiv ▸ dvd_add hp_a'' (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hp_q) _))
    exact (hp.not_dvd_one (hcop'.gcd_eq_one ▸
      Nat.dvd_gcd (Finset.dvd_gcd fun j _ ↦ hp_dvd_a' j) hp_q)).elim
  have ha''_box : ∀ j : Fin k, a'' j ∈ Finset.Ico (0 : ℤ) q' := fun j ↦ by
    have hqp : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'_pos
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hqp.ne', Int.emod_lt_of_pos _ hqp⟩
  have hfrac : ∀ j : Fin k, (a' j : ℝ) / (q' : ℝ) = (a j : ℝ) / (q : ℝ) := fun j ↦ by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq'0 : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (a' j : ℝ) * (d : ℝ) = (a j : ℝ) := by exact_mod_cast Int.ediv_mul_cancel (hd_dvd_a j)
    have h2 : (q' : ℝ) * (d : ℝ) = (q : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd_dvd_q
    rw [← h1, ← h2]; field_simp [hd0, hq'0]
  have hdist : ∀ j : Fin k,
      Real.distInt (α j - (a'' j : ℝ) / (q' : ℝ)) ≤
        R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) := fun j ↦ by
    have hq'0 : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : (a' j : ℝ) = (a'' j : ℝ) + (q' : ℝ) * ((a' j / (q' : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (a' j) q').symm
    have hshift : (a' j : ℝ) / (q' : ℝ) = (a'' j : ℝ) / (q' : ℝ) + ((a' j / (q' : ℤ) : ℤ) : ℝ) := by
      rw [hcast, add_div, mul_div_cancel_left₀ _ hq'0]
    rw [show α j - (a'' j : ℝ) / (q' : ℝ) =
        (α j - (a' j : ℝ) / (q' : ℝ)) + ((a' j / (q' : ℤ) : ℤ) : ℝ) by linarith [hshift],
      Real.distInt_add_intCast, hfrac j]
    exact (Real.distInt_le_abs_sub_int (α j - (a j : ℝ) / (q : ℝ)) 0).trans
      (by simpa using happrox j)
  rw [majorBoxUnion_def, mem_iUnion]
  refine ⟨q', mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hq'_pos, hq'_R⟩, mem_iUnion.mpr ⟨a'', ?_⟩⟩⟩
  refine mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha''_box, hcop''⟩, ?_⟩
  rw [majorBox_def]
  exact ⟨fun j ↦ hα j (Set.mem_univ j), hdist⟩

/-- Phase difference bound: freezing degrees `m > r` on a block of length `L` starting at `y₀`
gives phase perturbation bounded by `∑_{m ≥ r} (m+1) * N^m * Q * L * |β_m|`. -/
private lemma norm_sum_stdExp_drop_high_le {k r Q L : ℕ} (hrk : r ≤ k)
    (α : Fin k → ℝ) (a : Fin k → ℤ) (q : ℕ) (hq : 1 ≤ q)
    (hq_dvd : q ∣ Q) (N : ℕ) (y₀ : ℤ) (hy₀0 : 0 ≤ y₀) (z : ℕ) (hL : 1 ≤ L)
    (hupper : (Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * ((L : ℤ) - 1) + 1 ≤ (N : ℤ)) :
    ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
        CircleMethod.stdExp (∑ j : Fin k, α j *
          (((Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * u + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1))‖ ≤
      ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
        CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ))‖ +
      2 * Real.pi * (L : ℝ) *
        ∑ j : Fin k, if r ≤ j.val then
          (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) * (Q : ℝ) * (L : ℝ) *
            |α j - (a j : ℝ) / (q : ℝ)| else 0 := by
  let x₀ : ℤ := (Q : ℤ) * y₀ + (z : ℤ) + 1
  let c₀ : ℝ := ∑ j : Fin k, if r ≤ j.val then
      ((a j : ℝ) / (q : ℝ)) * (x₀ : ℝ) ^ ((j : ℕ) + 1) +
      (α j - (a j : ℝ) / (q : ℝ)) * (x₀ : ℝ) ^ ((j : ℕ) + 1)
    else 0
  have hnorm_c : ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
      CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ))‖ =
      ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
        CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ) + c₀)‖ := by
    have hmul : (∑ u ∈ Finset.Ico (0 : ℤ) L,
          CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ) + c₀)) =
        CircleMethod.stdExp c₀ * ∑ u ∈ Finset.Ico (0 : ℤ) L,
          CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [CircleMethod.stdExp_add, mul_comm]
    rw [hmul, norm_mul, CircleMethod.norm_stdExp, one_mul]
  rw [hnorm_c]
  let D : ℝ := 2 * Real.pi * ∑ j : Fin k, if r ≤ j.val then
      (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) * (Q : ℝ) * (L : ℝ) *
        |α j - (a j : ℝ) / (q : ℝ)| else 0
  have hdiff : ∀ u ∈ Finset.Ico (0 : ℤ) L,
      ‖CircleMethod.stdExp (∑ j : Fin k, α j *
          (((Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * u + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1)) -
        CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ) + c₀)‖ ≤ D := by
    intro u hu
    rw [Finset.mem_Ico] at hu
    let xu : ℤ := (Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * u + 1
    have hxu_eq : xu = x₀ + (Q : ℤ) * u := by dsimp [x₀]; ring
    have hxu_pos : 1 ≤ xu := by dsimp [xu]; nlinarith [hu.1]
    have hxu_leN : xu ≤ (N : ℤ) := by
      have hmul : (Q : ℤ) * u ≤ (Q : ℤ) * ((L : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg Q)
      dsimp [xu]; linarith
    have hx₀_pos : 1 ≤ x₀ := by dsimp [x₀]; nlinarith
    have hmod_int : ∀ j : Fin k, r ≤ j.val →
        CircleMethod.stdExp (((a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1)) =
        CircleMethod.stdExp (((a j : ℝ) / (q : ℝ)) * (x₀ : ℝ) ^ ((j : ℕ) + 1)) := fun j _ ↦ by
      have hdvd_diff : (q : ℤ) ∣ xu - x₀ := by
        rw [hxu_eq, add_sub_cancel_left]
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq_dvd) u
      rcases dvd_trans hdvd_diff (sub_dvd_pow_sub_pow xu x₀ _) with ⟨m, hm⟩
      have hm_eq : ((xu : ℝ) ^ ((j : ℕ) + 1)) - ((x₀ : ℝ) ^ ((j : ℕ) + 1)) = (q : ℝ) * (m : ℝ) := by
        exact_mod_cast hm
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : ((a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1) =
          ((a j : ℝ) / (q : ℝ)) * (x₀ : ℝ) ^ ((j : ℕ) + 1) + ((a j * m : ℤ) : ℝ) := by
        calc ((a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1)
            = ((a j : ℝ) / (q : ℝ)) * ((x₀ : ℝ) ^ ((j : ℕ) + 1) + (q : ℝ) * (m : ℝ)) := by
              congr 1; linarith [hm_eq]
          _ = _ := by push_cast; field_simp [hq0]
      rw [harg, CircleMethod.stdExp_add_intCast]
    have hprod_aux : ∀ (g : Fin k → ℝ),
        CircleMethod.stdExp (∑ j : Fin k, if r ≤ j.val then
          g j + (α j - (a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1) else 0) =
        (∏ j : Fin k, CircleMethod.stdExp (if r ≤ j.val then g j else 0)) *
        CircleMethod.stdExp (∑ j : Fin k, if r ≤ j.val then
          (α j - (a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1) else 0) := fun g ↦ by
      rw [← stdExp_sum, ← CircleMethod.stdExp_add]; congr 1
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    have hsplit_sum :
        CircleMethod.stdExp (∑ j : Fin k, α j * (xu : ℝ) ^ ((j : ℕ) + 1)) =
        CircleMethod.stdExp (
          (∑ j : Fin k, if j.val < r then α j * (xu : ℝ) ^ ((j : ℕ) + 1) else 0) +
          (∑ j : Fin k, if r ≤ j.val then
            ((a j : ℝ) / (q : ℝ)) * (x₀ : ℝ) ^ ((j : ℕ) + 1) +
            (α j - (a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1) else 0)) := by
      have hsplit1 : (∑ j : Fin k, α j * (xu : ℝ) ^ ((j : ℕ) + 1)) =
          (∑ j : Fin k, if j.val < r then α j * (xu : ℝ) ^ ((j : ℕ) + 1) else 0) +
          (∑ j : Fin k, if r ≤ j.val then
            ((a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1) +
            (α j - (a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1) else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val < r
        · have hnot : ¬ r ≤ j.val := by omega
          simp only [hj, ↓reduceIte, hnot, add_zero]
        · simp only [hj, ↓reduceIte, (by omega : r ≤ j.val), zero_add]; ring
      rw [hsplit1, CircleMethod.stdExp_add, CircleMethod.stdExp_add]; congr 1
      rw [hprod_aux, hprod_aux]; congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · exact hmod_int j hj
      · rfl
    have heval_eq : (shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ) =
        ∑ j : Fin k, if j.val < r then α j * (xu : ℝ) ^ ((j : ℕ) + 1) else 0 := by
      rw [eval_shiftResiduePoly hrk α Q y₀ z (u : ℝ)]
      have hcast_u : ((Q : ℝ) * (y₀ : ℝ) + (z : ℝ) + 1) + (Q : ℝ) * (u : ℝ) = (xu : ℝ) := by
        dsimp [xu]; push_cast; ring
      simp_rw [hcast_u]
      symm
      rw [← Finset.sum_filter (p := fun j : Fin k ↦ j.val < r)]
      refine Finset.sum_bij (fun (j : Fin k) hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [show (∑ j : Fin k, α j *
        (((Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * u + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1)) =
        ∑ j : Fin k, α j * (xu : ℝ) ^ ((j : ℕ) + 1) from rfl, hsplit_sum, heval_eq]
    refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub_eq :
        ((∑ j : Fin k, if j.val < r then α j * (xu : ℝ) ^ ((j : ℕ) + 1) else 0) +
          (∑ j : Fin k, if r ≤ j.val then
            ((a j : ℝ) / (q : ℝ)) * (x₀ : ℝ) ^ ((j : ℕ) + 1) +
            (α j - (a j : ℝ) / (q : ℝ)) * (xu : ℝ) ^ ((j : ℕ) + 1) else 0)) -
        ((∑ j : Fin k, if j.val < r then α j * (xu : ℝ) ^ ((j : ℕ) + 1) else 0) + c₀) =
        ∑ j : Fin k, if r ≤ j.val then
          (α j - (a j : ℝ) / (q : ℝ)) * ((xu : ℝ) ^ ((j : ℕ) + 1) - (x₀ : ℝ) ^ ((j : ℕ) + 1))
        else 0 := by
      dsimp [c₀]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
    rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs with hj
    · rw [abs_mul, mul_comm |α j - (a j : ℝ) / (q : ℝ)|]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hx0_nn : (0 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast (by omega : 0 ≤ x₀)
      have hxu_nn : (0 : ℝ) ≤ (xu : ℝ) := by exact_mod_cast (by omega : 0 ≤ xu)
      have hx_le : (x₀ : ℝ) ≤ (xu : ℝ) := by
        rw [hxu_eq]; exact_mod_cast (by nlinarith [hu.1] : x₀ ≤ x₀ + (Q : ℤ) * u)
      have hxu_N_r : (xu : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxu_leN
      have hsub_r : (xu : ℝ) - (x₀ : ℝ) = (Q : ℝ) * (u : ℝ) := by rw [hxu_eq]; push_cast; ring
      have hu_le_L : (u : ℝ) ≤ (L : ℝ) := by exact_mod_cast hu.2.le
      have hdiff_pow := (geom_sum₂_mul (xu : ℝ) (x₀ : ℝ) ((j : ℕ) + 1)).symm
      rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx0_nn hx_le _)), hdiff_pow, hsub_r,
        mul_comm _ ((Q : ℝ) * (u : ℝ))]
      have hsum_le : (∑ m ∈ Finset.range ((j : ℕ) + 1),
            (xu : ℝ) ^ m * (x₀ : ℝ) ^ ((j : ℕ) + 1 - 1 - m)) ≤
          (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) := by
        calc (∑ m ∈ Finset.range ((j : ℕ) + 1), (xu : ℝ) ^ m * (x₀ : ℝ) ^ ((j : ℕ) + 1 - 1 - m))
            ≤ ∑ _m ∈ Finset.range ((j : ℕ) + 1), (N : ℝ) ^ (j : ℕ) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm_le : m ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              calc (xu : ℝ) ^ m * (x₀ : ℝ) ^ ((j : ℕ) + 1 - 1 - m)
                  ≤ (N : ℝ) ^ m * (N : ℝ) ^ ((j : ℕ) + 1 - 1 - m) :=
                    mul_le_mul (pow_le_pow_left₀ hxu_nn hxu_N_r m)
                      (pow_le_pow_left₀ hx0_nn (hx_le.trans hxu_N_r) _)
                      (by positivity) (by positivity)
                _ = (N : ℝ) ^ (j : ℕ) := by
                    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le hm_le]
          _ = (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      calc (Q : ℝ) * (u : ℝ) * ∑ m ∈ Finset.range ((j : ℕ) + 1),
            (xu : ℝ) ^ m * (x₀ : ℝ) ^ ((j : ℕ) + 1 - 1 - m)
          ≤ (Q : ℝ) * (L : ℝ) * ((((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu_le_L (by positivity))
              hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) * (Q : ℝ) * (L : ℝ) := by ring
    · simp
  have htri : ‖(∑ u ∈ Finset.Ico (0 : ℤ) L,
        CircleMethod.stdExp (∑ j : Fin k, α j *
          (((Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * u + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1))) -
      (∑ u ∈ Finset.Ico (0 : ℤ) L,
        CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ) + c₀))‖ ≤
      (L : ℝ) * D := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ Finset.Ico (0 : ℤ) L, ‖CircleMethod.stdExp _ - CircleMethod.stdExp _‖
        ≤ ∑ _u ∈ Finset.Ico (0 : ℤ) L, D := Finset.sum_le_sum fun u hu ↦ hdiff u hu
      _ = (L : ℝ) * D := by simp [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
  have hnorm_sub := norm_le_norm_sub_add
    (∑ u ∈ Finset.Ico (0 : ℤ) L,
      CircleMethod.stdExp (∑ j : Fin k, α j *
        (((Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * u + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1)))
    (∑ u ∈ Finset.Ico (0 : ℤ) L,
      CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ) + c₀))
  linarith [hnorm_sub, htri]

/-! ### Part 3: Downward Weyl--Dirichlet cascade -/

private lemma descFactorial_mul_factorial {k m : ℕ} (hm : m ≤ k) :
    k.descFactorial m * (k - m).factorial = k.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : k - (m + 1) = k - m - 1 := by omega
    rw [Nat.descFactorial_succ, mul_comm (k - m), mul_assoc, hsub,
      Nat.mul_factorial_pred (by omega)]
    exact ih (by omega)

private noncomputable def cascadeSeq (c : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => c + ((k - m : ℕ) : ℝ) * cascadeSeq c k m

private lemma cascadeSeq_nonneg {c : ℝ} (hc : 0 ≤ c) (k m : ℕ) : 0 ≤ cascadeSeq c k m := by
  induction m with
  | zero => simp only [cascadeSeq, le_rfl]
  | succ m ih => simp only [cascadeSeq]; positivity

private lemma cascadeSeq_le {c : ℝ} (hc : 0 ≤ c) {k m : ℕ} (hm : m ≤ k) :
    cascadeSeq c k m ≤ ((k + 1).factorial : ℝ) * c := by
  have hbound : ∀ n ≤ k, cascadeSeq c k n ≤ ((n + 1 : ℕ) : ℝ) * (k.descFactorial n : ℝ) * c := by
    intro n; induction n with
    | zero =>
      intro _; rw [cascadeSeq]
      simp only [zero_add, Nat.descFactorial_zero, Nat.cast_one, one_mul]
      exact hc
    | succ n ih =>
      intro hn; rw [cascadeSeq]
      have hdf_pos : (1 : ℝ) ≤ (k.descFactorial (n + 1) : ℝ) := by
        exact_mod_cast Nat.descFactorial_pos.mpr hn
      have hdf_succ : ((k - n : ℕ) : ℝ) * (k.descFactorial n : ℝ) =
          (k.descFactorial (n + 1) : ℝ) := by exact_mod_cast (Nat.descFactorial_succ k n).symm
      have h1 : ((k - n : ℕ) : ℝ) * cascadeSeq c k n ≤
          ((n + 1 : ℕ) : ℝ) * (k.descFactorial (n + 1) : ℝ) * c :=
        calc ((k - n : ℕ) : ℝ) * cascadeSeq c k n
            ≤ ((k - n : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (k.descFactorial n : ℝ) * c) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (Nat.cast_nonneg _)
          _ = ((n + 1 : ℕ) : ℝ) * (((k - n : ℕ) : ℝ) * (k.descFactorial n : ℝ)) * c := by ring
          _ = ((n + 1 : ℕ) : ℝ) * (k.descFactorial (n + 1) : ℝ) * c := by rw [hdf_succ]
      calc c + ((k - n : ℕ) : ℝ) * cascadeSeq c k n
          ≤ (k.descFactorial (n + 1) : ℝ) * c +
              ((n + 1 : ℕ) : ℝ) * (k.descFactorial (n + 1) : ℝ) * c :=
            add_le_add (le_mul_of_one_le_left hc hdf_pos) h1
        _ = ((n + 1 + 1 : ℕ) : ℝ) * (k.descFactorial (n + 1) : ℝ) * c := by push_cast; ring
  have hdf_le : k.descFactorial m ≤ k.factorial := by
    have hmul := descFactorial_mul_factorial hm
    exact Nat.le_of_mul_le_mul_right (by nlinarith [Nat.factorial_pos (k - m)])
      (Nat.factorial_pos (k - m))
  have hreal : ((m + 1 : ℕ) : ℝ) * (k.descFactorial m : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast (by rw [Nat.factorial_succ]; exact Nat.mul_le_mul (by omega) hdf_le)
  exact (hbound m hm).trans (mul_le_mul_of_nonneg_right hreal hc)

private lemma distInt_intCast_div_ge_of_coprime {p : ℤ} {q : ℕ} (hq : 2 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) :
    (1 : ℝ) / (q : ℝ) ≤ Real.distInt ((p : ℝ) / (q : ℝ)) := by
  let m : ℤ := round ((p : ℝ) / (q : ℝ))
  have hne : p - (q : ℤ) * m ≠ 0 := fun h0 ↦ by
    have hq1 : q ∣ 1 := hcop.gcd_eq_one ▸
      Nat.dvd_gcd (Int.natCast_dvd.mp ⟨m, by omega⟩) (dvd_refl q)
    have := Nat.le_of_dvd Nat.zero_lt_one hq1; omega
  have h1R : (1 : ℝ) ≤ |((p - (q : ℤ) * m : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : Real.distInt ((p : ℝ) / (q : ℝ)) = |((p - (q : ℤ) * m : ℤ) : ℝ)| / (q : ℝ) := by
    rw [Real.distInt_def]
    have hsub : (p : ℝ) / (q : ℝ) - (m : ℝ) = ((p - (q : ℤ) * m : ℤ) : ℝ) / (q : ℝ) := by
      push_cast; field_simp [hq0.ne']
    rw [hsub, abs_div, abs_of_pos hq0]
  rw [heq]; exact div_le_div_of_nonneg_right h1R hq0.le

private lemma norm_sum_Ico_linear_shift_le {L : ℕ} (hL : 1 ≤ L) (ξ c : ℝ) :
    ‖∑ u ∈ Finset.Ico (0 : ℤ) L, CircleMethod.stdExp (ξ * (u : ℝ) + c)‖ ≤
      Real.expSumCap (L : ℝ) ξ := by
  have hmul : (∑ u ∈ Finset.Ico (0 : ℤ) L, CircleMethod.stdExp (ξ * (u : ℝ) + c)) =
      CircleMethod.stdExp c *
        ∑ u ∈ Finset.Ioc (-1 : ℤ) ((L : ℤ) - 1), CircleMethod.stdExp ((u : ℝ) * ξ) := by
    have hset : Finset.Ico (0 : ℤ) L = Finset.Ioc (-1 : ℤ) ((L : ℤ) - 1) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    rw [hset, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← CircleMethod.stdExp_add, add_comm c _, mul_comm ξ _]
  rw [hmul, norm_mul, CircleMethod.norm_stdExp, one_mul]
  have hcap := CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap
    (by omega : (-1 : ℤ) ≤ (L : ℤ) - 1) ξ
  have hdiff : (((L : ℤ) - 1 - (-1) : ℤ) : ℝ) = (L : ℝ) := by push_cast; ring
  rwa [hdiff] at hcap

private lemma weyl_block_sum_le {k r Q L N : ℕ} (hrk : r ≤ k) (hQ : 1 ≤ Q) (hL : 1 ≤ L)
    (hN : 1 ≤ N) (α : Fin k → ℝ) (a : Fin k → ℤ) {K eExp B : ℝ} (hK : 0 ≤ K)
    (hB : 0 ≤ B)
    (happrox : ∀ j : Fin k, r ≤ j.val →
      |α j - (a j : ℝ) / (Q : ℝ)| ≤ K * (N : ℝ) ^ eExp * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)))
    (hblock : ∀ (y₀ : ℤ) (z : ℕ), 0 ≤ y₀ → z < Q →
      (Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * ((L : ℤ) - 1) + 1 ≤ (N : ℤ) →
      ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
        CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ))‖ ≤ B) :
    ‖MeasureTheory.weylExponentialSum k N α‖ ≤
      ((N : ℝ) / (L : ℝ)) * B +
        2 * Real.pi * ((k : ℝ) ^ 2) * ((Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp) +
        (Q : ℝ) * (L : ℝ) := by
  rw [weylExponentialSum_eq_sum_Ico_poly]
  have hbase := norm_sum_Ico_stdExp_le_block_add_tail (N := N) hQ hL
    (fun x : ℤ ↦ ∑ j : Fin k, α j * ((x + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let E_err : ℝ :=
    2 * Real.pi * (L : ℝ) * ((k : ℝ) ^ 2 * (N : ℝ)⁻¹ * (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp)
  have herr_sum : (2 * Real.pi * (L : ℝ) * ∑ j : Fin k, if r ≤ j.val then
      (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) * (Q : ℝ) * (L : ℝ) *
        |α j - (a j : ℝ) / (Q : ℝ)| else 0) ≤ E_err := by
    dsimp [E_err]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hterm : ∀ j : Fin k, (if r ≤ j.val then
        (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) * (Q : ℝ) * (L : ℝ) *
          |α j - (a j : ℝ) / (Q : ℝ)| else 0) ≤
        (k : ℝ) * (N : ℝ)⁻¹ * (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp := fun j ↦ by
      split_ifs with hj
      · have hj_le : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt j.isLt
        have hpow_eq : (N : ℝ) ^ (j : ℕ) * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) = (N : ℝ)⁻¹ := by
          rw [zpow_neg, zpow_natCast, pow_succ]; field_simp [hNpos.ne']
        calc (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) * (Q : ℝ) * (L : ℝ) *
              |α j - (a j : ℝ) / (Q : ℝ)|
            ≤ (k : ℝ) * (N : ℝ) ^ (j : ℕ) * (Q : ℝ) * (L : ℝ) *
                (K * (N : ℝ) ^ eExp * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))) :=
              mul_le_mul (by gcongr) (happrox j hj) (abs_nonneg _) (by positivity)
          _ = (k : ℝ) * ((N : ℝ) ^ (j : ℕ) * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))) *
                (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp := by ring
          _ = (k : ℝ) * (N : ℝ)⁻¹ * (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp := by rw [hpow_eq]
      · positivity
    calc ∑ j : Fin k, _
        ≤ ∑ _j : Fin k, (k : ℝ) * (N : ℝ)⁻¹ * (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (k : ℝ) ^ 2 * (N : ℝ)⁻¹ * (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hinner_bd : ∀ (b : Fin (N / (Q * L))) (z : Fin Q),
      ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
        CircleMethod.stdExp (∑ j : Fin k, α j *
          ((((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) + (Q : ℤ) * u) + 1 : ℤ) : ℝ) ^
            ((j : ℕ) + 1))‖ ≤ B + E_err := fun b z ↦ by
    let y₀ : ℤ := ((L * b.val : ℕ) : ℤ)
    have hupper : (Q : ℤ) * y₀ + (z.val : ℤ) + (Q : ℤ) * ((L : ℤ) - 1) + 1 ≤ (N : ℤ) := by
      have hb_Z : ((Q * L * (b.val + 1) : ℕ) : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast (Nat.mul_le_mul_left (Q * L) b.isLt).trans (Nat.mul_div_le N (Q * L))
      have hz_lt : (z.val : ℤ) < (Q : ℤ) := by exact_mod_cast z.isLt
      have hrew : (Q : ℤ) * y₀ + (z.val : ℤ) + (Q : ℤ) * ((L : ℤ) - 1) + 1 =
          ((Q * L * (b.val + 1) : ℕ) : ℤ) - ((Q : ℤ) - 1 - (z.val : ℤ)) := by
        simp only [y₀, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      omega
    have hdrop := norm_sum_stdExp_drop_high_le hrk α a Q hQ (dvd_refl Q) N y₀
      (Int.natCast_nonneg _) z.val hL hupper
    have heq_sum :
        (∑ u ∈ Finset.Ico (0 : ℤ) L, CircleMethod.stdExp (∑ j : Fin k, α j *
          ((((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) + (Q : ℤ) * u) + 1 : ℤ) : ℝ) ^
            ((j : ℕ) + 1))) =
        (∑ u ∈ Finset.Ico (0 : ℤ) L, CircleMethod.stdExp (∑ j : Fin k, α j *
          (((Q : ℤ) * y₀ + (z.val : ℤ) + (Q : ℤ) * u + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1))) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [show (z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) + (Q : ℤ) * u + 1 =
        (Q : ℤ) * y₀ + (z.val : ℤ) + (Q : ℤ) * u + 1 by dsimp [y₀]; ring]
    rw [heq_sum]
    exact hdrop.trans (add_le_add (hblock y₀ z.val (Int.natCast_nonneg _) z.isLt hupper) herr_sum)
  have hcount : ((N / (Q * L) : ℕ) : ℝ) * (Q : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
    have hreal : ((N / (Q * L) : ℕ) : ℝ) * (Q : ℝ) * (L : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using Nat.div_mul_le_self N (Q * L))
    exact (le_div_iff₀ hLpos).mpr hreal
  have herr_cancel : ((N : ℝ) / (L : ℝ)) * E_err =
      2 * Real.pi * ((k : ℝ) ^ 2) * ((Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp) := by
    dsimp [E_err]; field_simp [hLpos.ne', hNpos.ne']
  have hsum_bd :
      (∑ b : Fin (N / (Q * L)), ∑ z : Fin Q,
        ‖∑ u ∈ Finset.Ico (0 : ℤ) L, CircleMethod.stdExp (∑ j : Fin k, α j *
          ((((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) + (Q : ℤ) * u) + 1 : ℤ) : ℝ) ^
            ((j : ℕ) + 1))‖) ≤ ((N : ℝ) / (L : ℝ)) * (B + E_err) := by
    calc (∑ b : Fin (N / (Q * L)), ∑ z : Fin Q,
          ‖∑ u ∈ Finset.Ico (0 : ℤ) L, CircleMethod.stdExp (∑ j : Fin k, α j *
            ((((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) + (Q : ℤ) * u) + 1 : ℤ) : ℝ) ^
              ((j : ℕ) + 1))‖)
        ≤ ∑ _b : Fin (N / (Q * L)), ∑ _z : Fin Q, (B + E_err) :=
          Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun z _ ↦ hinner_bd b z
      _ = ((N / (Q * L) : ℕ) : ℝ) * (Q : ℝ) * (B + E_err) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ ((N : ℝ) / (L : ℝ)) * (B + E_err) :=
          mul_le_mul_of_nonneg_right hcount (add_nonneg hB (by dsimp [E_err]; positivity))
  calc ‖∑ x ∈ Finset.Ico (0 : ℤ) N,
          CircleMethod.stdExp (∑ j : Fin k, α j * ((x + 1 : ℤ) : ℝ) ^ ((j : ℕ) + 1))‖
      ≤ (∑ b : Fin (N / (Q * L)), ∑ z : Fin Q,
          ‖∑ u ∈ Finset.Ico (0 : ℤ) L, CircleMethod.stdExp (∑ j : Fin k, α j *
            ((((z.val : ℤ) + (Q : ℤ) * ((L * b.val : ℕ) : ℤ) + (Q : ℤ) * u) + 1 : ℤ) : ℝ) ^
              ((j : ℕ) + 1))‖) + ((Q * L : ℕ) : ℝ) := hbase
    _ ≤ ((N : ℝ) / (L : ℝ)) * (B + E_err) + ((Q * L : ℕ) : ℝ) := add_le_add hsum_bd le_rfl
    _ = ((N : ℝ) / (L : ℝ)) * B +
          2 * Real.pi * ((k : ℝ) ^ 2) * ((Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp) +
          (Q : ℝ) * (L : ℝ) := by push_cast; rw [mul_add, herr_cancel]

private lemma cascade_step {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {η qExp eExp K : ℝ} (hη0 : 0 < η) (hη_le : η ≤ 1 / 16)
    (he0 : 0 ≤ eExp) (hsum_le : η + qExp + eExp ≤ 3 / 16) (hK : 1 ≤ K) :
    let δ : ℝ := η / (4 * (2 : ℝ) ^ (k - 1))
    ∃ C_step N_step : ℝ, 0 < C_step ∧ 1 ≤ N_step ∧
      ∀ (N : ℕ), N_step ≤ (N : ℝ) → ∀ (α : Fin k → ℝ) (Q : ℕ) (a : Fin k → ℤ),
        1 ≤ Q → (Q : ℝ) ≤ (N : ℝ) ^ qExp →
        (∀ j : Fin k, r ≤ j.val →
          |α j - (a j : ℝ) / (Q : ℝ)| ≤ K * (N : ℝ) ^ eExp * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))) →
        ‖MeasureTheory.weylExponentialSum k N α‖ ≤ C_step * (N : ℝ) ^ (1 - δ) ∨
        ∃ (Q' : ℕ) (a' : Fin k → ℤ),
          1 ≤ Q' ∧ (Q' : ℝ) ≤ (N : ℝ) ^ (η + (r : ℝ) * qExp) ∧
          ∀ j : Fin k, r - 1 ≤ j.val →
            |α j - (a' j : ℝ) / (Q' : ℝ)| ≤
              max K ((2 * K) ^ r) * (N : ℝ) ^ (((k : ℝ) + 1) * η + (r : ℝ) * eExp) *
                (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) := by
  intro δ
  let ε_w : ℝ := η / (2 * (2 : ℝ) ^ (k - 1))
  have hε_w_pos : 0 < ε_w := by dsimp [ε_w]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_η : δ ≤ η := by
    have h4 : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ (k - 1) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num); linarith
    exact div_le_self hη0.le h4
  let C_w : ℝ := if 2 ≤ r then 3 * PaperLib.Polynomial.weylConst r ε_w else 2
  let C_step : ℝ := C_w + 2 * Real.pi * (k : ℝ) ^ 2 + 1
  let N_step : ℝ := max 64 ((4 * K) ^ 4)
  have hC_step_pos : 0 < C_step := by
    have hCw_pos : 0 < C_w := by
      dsimp [C_w]; split_ifs
      · exact mul_pos (by norm_num) (PaperLib.Polynomial.weylConst_pos r ε_w)
      · norm_num
    dsimp [C_step]; positivity
  refine ⟨C_step, N_step, hC_step_pos, le_trans (by norm_num) (le_max_left _ _),
    fun N hN α Q a hQ hQ_bd happrox ↦ ?_⟩
  have hN64 : (64 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hN4K : (4 * K) ^ 4 ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_nat : 1 ≤ N := by exact_mod_cast hN1
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  let x : ℝ := (N : ℝ) ^ (1 - η) / ((Q : ℝ) * K * (N : ℝ) ^ eExp)
  have hx_ge : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ x := by
    have hden_le : (Q : ℝ) * K * (N : ℝ) ^ eExp ≤ K * (N : ℝ) ^ (qExp + eExp) :=
      calc (Q : ℝ) * K * (N : ℝ) ^ eExp ≤ (N : ℝ) ^ qExp * K * (N : ℝ) ^ eExp := by gcongr
        _ = K * ((N : ℝ) ^ qExp * (N : ℝ) ^ eExp) := by ring
        _ = K * (N : ℝ) ^ (qExp + eExp) := by rw [← Real.rpow_add hNpos]
    have hdiv1 : (N : ℝ) ^ (1 - η) / (K * (N : ℝ) ^ (qExp + eExp)) ≤ x :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _) (by positivity) hden_le
    have hpow13 : (1 / K) * (N : ℝ) ^ ((13 : ℝ) / 16) ≤
        (N : ℝ) ^ (1 - η) / (K * (N : ℝ) ^ (qExp + eExp)) := by
      have hr : (N : ℝ) ^ ((13 : ℝ) / 16) ≤ (N : ℝ) ^ (1 - η - (qExp + eExp)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      rw [Real.rpow_sub hNpos] at hr
      calc (1 / K) * (N : ℝ) ^ ((13 : ℝ) / 16)
          ≤ (1 / K) * ((N : ℝ) ^ (1 - η) / (N : ℝ) ^ (qExp + eExp)) :=
            mul_le_mul_of_nonneg_left hr (by positivity)
        _ = _ := by ring
    have hpow516 : 4 * K ≤ (N : ℝ) ^ ((5 : ℝ) / 16) := by
      have h14 : 4 * K ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have hp := Real.rpow_le_rpow (by positivity) hN4K (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (4 * K) 4, ← Real.rpow_mul (by positivity)] at hp; simpa using hp
      exact h14.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    have hsplit : (N : ℝ) ^ ((13 : ℝ) / 16) =
        (N : ℝ) ^ ((5 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    have hlow : 4 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / K) * (N : ℝ) ^ ((13 : ℝ) / 16) := by
      rw [hsplit, show (1 / K) * ((N : ℝ) ^ ((5 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 2)) =
          ((N : ℝ) ^ ((5 : ℝ) / 16) / K) * (N : ℝ) ^ ((1 : ℝ) / 2) by ring]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith)).mpr (by linarith))
        (Real.rpow_nonneg hNpos.le _)
    exact hlow.trans (hpow13.trans hdiv1)
  have hsqrt8 : (8 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by norm_num) hN64 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h64_eq : (64 : ℝ) ^ ((1 : ℝ) / 2) = 8 := by
      rw [show (64 : ℝ) = 8 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  let L : ℕ := ⌊x⌋₊
  have hL_ge_half : x / 2 ≤ (L : ℝ) := by have := Nat.lt_floor_add_one x; dsimp [L]; linarith
  have hL_le_x : (L : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hL_ge_sqrt : 2 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by linarith
  have hL_ge_16 : 16 ≤ L := by exact_mod_cast (by linarith : (16 : ℝ) ≤ (L : ℝ))
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hL1_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hL_le_N : (L : ℝ) ≤ (N : ℝ) := by
    have hden1 : 1 ≤ (Q : ℝ) * K * (N : ℝ) ^ eExp :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 hK)
        (Real.one_le_rpow hN1 he0)
    have hx_le_N : x ≤ (N : ℝ) :=
      calc (N : ℝ) ^ (1 - η) / ((Q : ℝ) * K * (N : ℝ) ^ eExp)
          ≤ (N : ℝ) ^ (1 - η) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
        _ = (N : ℝ) ^ (1 - η) := div_one _
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact hL_le_x.trans hx_le_N
  have hQL_le : (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp ≤ (N : ℝ) ^ (1 - η) :=
    calc (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp ≤ (Q : ℝ) * x * K * (N : ℝ) ^ eExp := by gcongr
      _ = (N : ℝ) ^ (1 - η) := by dsimp [x]; field_simp [hQpos.ne', (by linarith : K ≠ 0)]
  have hQL_le_tail : (Q : ℝ) * (L : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
    have hKNe : 1 ≤ K * (N : ℝ) ^ eExp :=
      one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hN1 he0)
    calc (Q : ℝ) * (L : ℝ) ≤ (Q : ℝ) * (L : ℝ) * (K * (N : ℝ) ^ eExp) :=
          le_mul_of_one_le_right (by positivity) hKNe
      _ = (Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp := by ring
      _ ≤ (N : ℝ) ^ (1 - η) := hQL_le
  have hQL_ge : (N : ℝ) ^ (1 - η) / (2 * K * (N : ℝ) ^ eExp) ≤ (Q : ℝ) * (L : ℝ) :=
    calc (N : ℝ) ^ (1 - η) / (2 * K * (N : ℝ) ^ eExp) = (Q : ℝ) * (x / 2) := by
          dsimp [x]; field_simp [hQpos.ne', (by linarith : K ≠ 0)]
      _ ≤ (Q : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge_half hQpos.le
  let M : ℕ := ⌊(L : ℝ) ^ ((r : ℝ) - η)⌋₊
  have hM1 : 1 ≤ M := by
    have hrη : (3 : ℝ) / 4 ≤ (r : ℝ) - η := by
      have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hpow8 : (8 : ℝ) ≤ (L : ℝ) ^ ((r : ℝ) - η) :=
      calc (8 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
        _ = (16 : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
        _ ≤ (L : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hL_ge_16) (by norm_num)
        _ ≤ (L : ℝ) ^ ((r : ℝ) - η) := Real.rpow_le_rpow_of_exponent_le hL1_real hrη
    exact Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ (L : ℝ) ^ ((r : ℝ) - η)))
  obtain ⟨p', q', hq'1, hq'M, hcop', hap'⟩ :=
    exists_rat_approx_with_coprime (α ⟨r - 1, by omega⟩ * (Q : ℝ) ^ r) hM1
  have hq'_le_L : (q' : ℝ) ≤ (L : ℝ) ^ ((r : ℝ) - η) :=
    (by exact_mod_cast hq'M : (q' : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le (Real.rpow_nonneg hLpos.le _))
  have hL_lt_M1 : (L : ℝ) ^ ((r : ℝ) - η) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq'pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'1
  have hap'_L : |α ⟨r - 1, by omega⟩ * (Q : ℝ) ^ r - (p' : ℝ) / (q' : ℝ)| ≤
      1 / ((L : ℝ) ^ ((r : ℝ) - η) * (q' : ℝ)) :=
    hap'.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hL_lt_M1.le hq'pos.le))
  have hap'_sq : |α ⟨r - 1, by omega⟩ * (Q : ℝ) ^ r - (p' : ℝ) / (q' : ℝ)| ≤ 1 / (q' : ℝ) ^ 2 := by
    refine hap'.trans ?_; rw [sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hq'pos.le)
  have hdescend : (q' : ℝ) ≤ (N : ℝ) ^ η →
      ∃ (Q' : ℕ) (a' : Fin k → ℤ),
        1 ≤ Q' ∧ (Q' : ℝ) ≤ (N : ℝ) ^ (η + (r : ℝ) * qExp) ∧
        ∀ j : Fin k, r - 1 ≤ j.val →
          |α j - (a' j : ℝ) / (Q' : ℝ)| ≤
            max K ((2 * K) ^ r) * (N : ℝ) ^ (((k : ℝ) + 1) * η + (r : ℝ) * eExp) *
              (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) := fun hq'_N ↦ by
    let Q' : ℕ := q' * Q ^ r
    let a' : Fin k → ℤ := fun j ↦ if j.val = r - 1 then p' else a j * (q' : ℤ) * (Q : ℤ) ^ (r - 1)
    have hQ'_bd : (Q' : ℝ) ≤ (N : ℝ) ^ (η + (r : ℝ) * qExp) := by
      have hQr : ((Q ^ r : ℕ) : ℝ) ≤ (N : ℝ) ^ (qExp * (r : ℝ)) := by
        have h1 : ((Q ^ r : ℕ) : ℝ) ≤ ((N : ℝ) ^ qExp) ^ r := by
          rw [Nat.cast_pow]; exact pow_le_pow_left₀ hQpos.le hQ_bd r
        rwa [← Real.rpow_natCast ((N : ℝ) ^ qExp) r, ← Real.rpow_mul hNpos.le] at h1
      calc (Q' : ℝ) = (q' : ℝ) * ((Q ^ r : ℕ) : ℝ) := by dsimp [Q']; push_cast; rfl
        _ ≤ (N : ℝ) ^ η * (N : ℝ) ^ (qExp * (r : ℝ)) :=
            mul_le_mul hq'_N hQr (by positivity) (by positivity)
        _ = (N : ℝ) ^ (η + (r : ℝ) * qExp) := by rw [← Real.rpow_add hNpos, mul_comm qExp (r : ℝ)]
    refine ⟨Q', a', Nat.mul_pos hq'1 (Nat.one_le_pow r Q hQ), hQ'_bd, fun j hj ↦ ?_⟩
    by_cases hj_eq : j.val = r - 1
    · have hj_fin : j = ⟨r - 1, by omega⟩ := Fin.ext hj_eq
      have ha'_eq : a' j = p' := by dsimp [a']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_eq h]
      rw [ha'_eq, hj_fin]
      have hQr0 : (Q : ℝ) ^ r ≠ 0 := pow_ne_zero r hQpos.ne'
      have hdiv_eq : α ⟨r - 1, by omega⟩ - (p' : ℝ) / (Q' : ℝ) =
          (α ⟨r - 1, by omega⟩ * (Q : ℝ) ^ r - (p' : ℝ) / (q' : ℝ)) / (Q : ℝ) ^ r := by
        dsimp [Q']; push_cast; field_simp [hQr0, hq'pos.ne']
      rw [hdiv_eq, abs_div, abs_of_pos (pow_pos hQpos r)]
      have hstep1 : |α ⟨r - 1, by omega⟩ * (Q : ℝ) ^ r - (p' : ℝ) / (q' : ℝ)| / (Q : ℝ) ^ r ≤
          (L : ℝ) ^ η / ((Q : ℝ) * (L : ℝ)) ^ r := by
        have hL_sub : (L : ℝ) ^ ((r : ℝ) - η) = (L : ℝ) ^ r / (L : ℝ) ^ η := by
          rw [Real.rpow_sub hLpos, Real.rpow_natCast]
        have hq'R1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
        have hden : ((L : ℝ) ^ r / (L : ℝ) ^ η) * 1 * (Q : ℝ) ^ r ≤
            ((L : ℝ) ^ r / (L : ℝ) ^ η) * (q' : ℝ) * (Q : ℝ) ^ r := by gcongr
        have h1 : 1 / ((L : ℝ) ^ ((r : ℝ) - η) * (q' : ℝ)) / (Q : ℝ) ^ r ≤
            (L : ℝ) ^ η / ((Q : ℝ) * (L : ℝ)) ^ r := by
          rw [hL_sub, mul_pow]
          calc 1 / (((L : ℝ) ^ r / (L : ℝ) ^ η) * (q' : ℝ)) / (Q : ℝ) ^ r
              = 1 / (((L : ℝ) ^ r / (L : ℝ) ^ η) * (q' : ℝ) * (Q : ℝ) ^ r) := by ring
            _ ≤ 1 / (((L : ℝ) ^ r / (L : ℝ) ^ η) * 1 * (Q : ℝ) ^ r) :=
                one_div_le_one_div_of_le (by positivity) hden
            _ = (L : ℝ) ^ η / ((Q : ℝ) ^ r * (L : ℝ) ^ r) := by field_simp [hLpos.ne', hQr0]
        exact (div_le_div_of_nonneg_right hap'_L (by positivity)).trans h1
      have hQLr : (N : ℝ) ^ ((r : ℝ) * (1 - η - eExp)) / (2 * K) ^ r ≤ ((Q : ℝ) * (L : ℝ)) ^ r := by
        have hlow_r := pow_le_pow_left₀ (by positivity) hQL_ge r
        rw [div_pow, mul_pow (2 * K), ← Real.rpow_natCast ((N : ℝ) ^ (1 - η)) r,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_natCast ((N : ℝ) ^ eExp) r,
          ← Real.rpow_mul hNpos.le] at hlow_r
        have heq_r : (N : ℝ) ^ ((1 - η) * (r : ℝ)) / ((2 * K) ^ r * (N : ℝ) ^ (eExp * (r : ℝ))) =
            (N : ℝ) ^ ((r : ℝ) * (1 - η - eExp)) / (2 * K) ^ r := by
          rw [show (r : ℝ) * (1 - η - eExp) = (1 - η) * (r : ℝ) - eExp * (r : ℝ) by ring,
            Real.rpow_sub hNpos]; ring
        rwa [heq_r] at hlow_r
      have hNr : (N : ℝ) ^ ((r + 1 : ℝ) * η + (r : ℝ) * eExp) ≤
          (N : ℝ) ^ (((k : ℝ) + 1) * η + (r : ℝ) * eExp) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by
          have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
          linarith [mul_le_mul_of_nonneg_right hrkR hη0.le])
      have hmul_eq : (2 * K) ^ r * ((N : ℝ) ^ η / (N : ℝ) ^ ((r : ℝ) * (1 - η - eExp))) =
          (2 * K) ^ r * (N : ℝ) ^ ((r + 1 : ℝ) * η + (r : ℝ) * eExp) *
            (N : ℝ) ^ (-(((r - 1 + 1 : ℕ) : ℤ))) := by
        rw [zpow_neg, zpow_natCast, Nat.sub_add_cancel hr1, ← Real.rpow_natCast (N : ℝ) r,
          div_eq_mul_inv, ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
        rw [mul_assoc ((2 * K) ^ r), ← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
        congr 2; ring
      calc |α ⟨r - 1, by omega⟩ * (Q : ℝ) ^ r - (p' : ℝ) / (q' : ℝ)| / (Q : ℝ) ^ r
          ≤ (L : ℝ) ^ η / ((Q : ℝ) * (L : ℝ)) ^ r := hstep1
        _ ≤ (N : ℝ) ^ η / ((N : ℝ) ^ ((r : ℝ) * (1 - η - eExp)) / (2 * K) ^ r) :=
            div_le_div₀ (by positivity) (Real.rpow_le_rpow hLpos.le hL_le_N hη0.le)
              (by positivity) hQLr
        _ = (2 * K) ^ r * ((N : ℝ) ^ η / (N : ℝ) ^ ((r : ℝ) * (1 - η - eExp))) := by
            rw [div_div_eq_mul_div, mul_comm ((N : ℝ) ^ η), mul_div_assoc]
        _ = _ := hmul_eq
        _ ≤ max K ((2 * K) ^ r) * (N : ℝ) ^ (((k : ℝ) + 1) * η + (r : ℝ) * eExp) *
              (N : ℝ) ^ (-(((r - 1 + 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hNr
              (by positivity) (by positivity)) (by positivity)
    · have hj_ge : r ≤ j.val := by omega
      dsimp [a', Q']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_eq]
      have hfrac : ((a j * (q' : ℤ) * (Q : ℤ) ^ (r - 1) : ℤ) : ℝ) / ((q' * Q ^ r : ℕ) : ℝ) =
          (a j : ℝ) / (Q : ℝ) := by
        have hQr : (Q : ℝ) ^ r = (Q : ℝ) ^ (r - 1) * (Q : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hr1]
        push_cast; rw [hQr]; field_simp [hq'pos.ne', hQpos.ne', pow_ne_zero (r - 1) hQpos.ne']
      rw [hfrac]
      have hNe : (N : ℝ) ^ eExp ≤ (N : ℝ) ^ (((k : ℝ) + 1) * η + (r : ℝ) * eExp) := by
        have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        exact Real.rpow_le_rpow_of_exponent_le hN1
          (by linarith [le_mul_of_one_le_left he0 hrR,
            show (0 : ℝ) ≤ ((k : ℝ) + 1) * η by positivity])
      exact (happrox j hj_ge).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) hNe (by positivity) (by positivity)) (by positivity))
  have hfinish : ∀ {c ε_b : ℝ}, 0 ≤ c → 0 < ε_b → δ ≤ ε_b / 2 → c ≤ C_w →
      (∀ (y₀ : ℤ) (z : ℕ), 0 ≤ y₀ → z < Q →
        (Q : ℤ) * y₀ + (z : ℤ) + (Q : ℤ) * ((L : ℤ) - 1) + 1 ≤ (N : ℤ) →
        ‖∑ u ∈ Finset.Ico (0 : ℤ) L,
          CircleMethod.stdExp ((shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ))‖ ≤
          c * (L : ℝ) ^ (1 - ε_b)) →
      ‖MeasureTheory.weylExponentialSum k N α‖ ≤ C_step * (N : ℝ) ^ (1 - δ) := by
    intro c ε_b hc hεb hδε hcw hB
    have hwb :=
      weyl_block_sum_le hrk hQ hL1 hN1_nat α a (by positivity) (by positivity) happrox hB
    have hL_split : ((N : ℝ) / (L : ℝ)) * (L : ℝ) ^ (1 - ε_b) = (N : ℝ) * (L : ℝ) ^ (-ε_b) := by
      rw [Real.rpow_sub hLpos, Real.rpow_one, Real.rpow_neg hLpos.le]; field_simp [hLpos.ne']
    have hL_N : (L : ℝ) ^ (-ε_b) ≤ (N : ℝ) ^ (-δ) := by
      have hNsq_le_L : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
        have := Real.rpow_nonneg hNpos.le ((1 : ℝ) / 2); linarith
      have h1 : (L : ℝ) ^ (-ε_b) ≤ ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (-ε_b) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hNsq_le_L (neg_nonpos.mpr hεb.le)
      rw [← Real.rpow_mul hNpos.le] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hmain_term : ((N : ℝ) / (L : ℝ)) * (c * (L : ℝ) ^ (1 - ε_b)) ≤ c * (N : ℝ) ^ (1 - δ) :=
      calc ((N : ℝ) / (L : ℝ)) * (c * (L : ℝ) ^ (1 - ε_b))
          = c * ((N : ℝ) * (L : ℝ) ^ (-ε_b)) := by rw [← hL_split]; ring
        _ ≤ c * ((N : ℝ) * (N : ℝ) ^ (-δ)) := by gcongr
        _ = c * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-δ)) := by rw [Real.rpow_one]
        _ = c * (N : ℝ) ^ (1 - δ) := by rw [← Real.rpow_add hNpos, sub_eq_add_neg]
    have hN1η_le : (N : ℝ) ^ (1 - η) ≤ (N : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have herr_term : 2 * Real.pi * ((k : ℝ) ^ 2) * ((Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp) ≤
        2 * Real.pi * ((k : ℝ) ^ 2) * (N : ℝ) ^ (1 - δ) :=
      mul_le_mul_of_nonneg_left (hQL_le.trans hN1η_le) (by positivity)
    have htail_term : (Q : ℝ) * (L : ℝ) ≤ (N : ℝ) ^ (1 - δ) := hQL_le_tail.trans hN1η_le
    calc ‖MeasureTheory.weylExponentialSum k N α‖
        ≤ ((N : ℝ) / (L : ℝ)) * (c * (L : ℝ) ^ (1 - ε_b)) +
            2 * Real.pi * ((k : ℝ) ^ 2) * ((Q : ℝ) * (L : ℝ) * K * (N : ℝ) ^ eExp) +
            (Q : ℝ) * (L : ℝ) := hwb
      _ ≤ (c + 2 * Real.pi * ((k : ℝ) ^ 2) + 1) * (N : ℝ) ^ (1 - δ) := by linarith
      _ ≤ C_step * (N : ℝ) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_step]; linarith) (by positivity)
  by_cases hr2 : 2 ≤ r
  · by_cases hq'_L : (L : ℝ) ^ η ≤ (q' : ℝ)
    · left
      refine hfinish (c := 3 * PaperLib.Polynomial.weylConst r ε_w) (ε_b := ε_w)
        (by have := PaperLib.Polynomial.weylConst_pos r ε_w; positivity) hε_w_pos
        (by dsimp [δ, ε_w]; ring_nf; exact le_rfl)
        (by dsimp [C_w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr2 h]) fun y₀ z _ _ _ ↦ ?_
      let P := shiftResiduePoly hrk α Q y₀ z
      have hweyl := PaperLib.Polynomial.norm_sum_stdExp_le_of_natDegree_le hr2 hrk hL1
        (natDegree_shiftResiduePoly_le hrk α Q y₀ z) hq'1 hcop'
        (by rw [coeff_shiftResiduePoly_top hr1 hrk α Q y₀ z]; exact hap'_sq) hε_w_pos
      have hbr : 1 / (q' : ℝ) + 1 / (L : ℝ) + (q' : ℝ) / (L : ℝ) ^ r ≤ 3 * (L : ℝ) ^ (-η) := by
        have h1 : 1 / (q' : ℝ) ≤ (L : ℝ) ^ (-η) := by
          rw [Real.rpow_neg hLpos.le, one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos hLpos _) hq'_L
        have h2 : 1 / (L : ℝ) ≤ (L : ℝ) ^ (-η) := by
          rw [Real.rpow_neg hLpos.le, one_div]
          exact inv_anti₀ (Real.rpow_pos_of_pos hLpos _)
            (by simpa using Real.rpow_le_rpow_of_exponent_le hL1_real (by linarith : η ≤ 1))
        have h3 : (q' : ℝ) / (L : ℝ) ^ r ≤ (L : ℝ) ^ (-η) :=
          calc (q' : ℝ) / (L : ℝ) ^ r ≤ (L : ℝ) ^ ((r : ℝ) - η) / (L : ℝ) ^ r :=
                div_le_div_of_nonneg_right hq'_le_L (by positivity)
            _ = (L : ℝ) ^ (-η) := by
                rw [Real.rpow_sub hLpos, ← Real.rpow_natCast (L : ℝ) r,
                  div_div_cancel_left₀ (Real.rpow_pos_of_pos hLpos _).ne',
                  Real.rpow_neg hLpos.le, ← one_div, one_div]
        linarith
      let pw : ℝ := 1 / (2 : ℝ) ^ (k - 1)
      have hrp : (1 / (q' : ℝ) + 1 / (L : ℝ) + (q' : ℝ) / (L : ℝ) ^ r) ^ pw ≤
          3 * (L : ℝ) ^ (-2 * ε_w) := by
        have hpw_le1 : pw ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
        have h1 : (1 / (q' : ℝ) + 1 / (L : ℝ) + (q' : ℝ) / (L : ℝ) ^ r) ^ pw ≤
            (3 * (L : ℝ) ^ (-η)) ^ pw :=
          Real.rpow_le_rpow (by positivity) hbr (by positivity)
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hLpos.le _),
          ← Real.rpow_mul hLpos.le, show -η * pw = -2 * ε_w by dsimp [pw, ε_w]; ring] at h1
        have h3_le : (3 : ℝ) ^ pw ≤ 3 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpw_le1).trans_eq (Real.rpow_one 3)
        exact h1.trans (mul_le_mul_of_nonneg_right h3_le (by positivity))
      calc ‖∑ u ∈ Finset.Ico (0 : ℤ) L, CircleMethod.stdExp (P.eval (u : ℝ))‖
          ≤ PaperLib.Polynomial.weylConst r ε_w * (L : ℝ) ^ (1 + ε_w) *
              (1 / (q' : ℝ) + 1 / (L : ℝ) + (q' : ℝ) / (L : ℝ) ^ r) ^ pw := hweyl
        _ ≤ PaperLib.Polynomial.weylConst r ε_w * (L : ℝ) ^ (1 + ε_w) *
              (3 * (L : ℝ) ^ (-2 * ε_w)) :=
            mul_le_mul_of_nonneg_left hrp
              (mul_nonneg (PaperLib.Polynomial.weylConst_pos r ε_w).le (by positivity))
        _ = 3 * PaperLib.Polynomial.weylConst r ε_w *
              ((L : ℝ) ^ (1 + ε_w) * (L : ℝ) ^ (-2 * ε_w)) := by ring
        _ = 3 * PaperLib.Polynomial.weylConst r ε_w * (L : ℝ) ^ (1 - ε_w) := by
            rw [← Real.rpow_add hLpos]; congr 2; ring
    · push Not at hq'_L; right
      exact hdescend (hq'_L.le.trans (Real.rpow_le_rpow hLpos.le hL_le_N hη0.le))
  · have hr_eq1 : r = 1 := by omega
    subst hr_eq1
    rcases le_or_gt 2 q' with hq'2 | hq'lt2
    · left
      have hdist_p := distInt_intCast_div_ge_of_coprime hq'2 hcop'
      have hdist_err : Real.distInt (α ⟨0, hrk⟩ * (Q : ℝ) - (p' : ℝ) / (q' : ℝ)) ≤
          1 / (2 * (q' : ℝ)) := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hM1
        have h1 : |α ⟨0, hrk⟩ * (Q : ℝ) - (p' : ℝ) / (q' : ℝ)| ≤ 1 / (2 * (q' : ℝ)) := by
          have hap1 : |α ⟨0, hrk⟩ * (Q : ℝ) - (p' : ℝ) / (q' : ℝ)| ≤
              1 / (((M : ℝ) + 1) * (q' : ℝ)) := by simpa using hap'
          exact hap1.trans (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_right hM2 hq'pos.le))
        exact (Real.distInt_le_abs_sub_int _ 0).trans (by simpa using h1)
      have hdist_alpha : 1 / (2 * (q' : ℝ)) ≤ Real.distInt (α ⟨0, hrk⟩ * (Q : ℝ)) := by
        have htri := Real.distInt_sub_le ((p' : ℝ) / (q' : ℝ)) (α ⟨0, hrk⟩ * (Q : ℝ)) 0
        rw [sub_zero, sub_zero, Real.distInt_sub_comm ((p' : ℝ) / (q' : ℝ)) _] at htri
        have hhalf : 1 / (q' : ℝ) - 1 / (2 * (q' : ℝ)) = 1 / (2 * (q' : ℝ)) := by ring
        linarith
      have hδ_half : δ ≤ η / 2 := by
        have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
        have hdiv : η / (4 * (2 : ℝ) ^ (k - 1)) ≤ η / 4 :=
          div_le_div_of_nonneg_left hη0.le (by positivity) (by linarith)
        linarith
      refine hfinish (c := 2) (ε_b := η) zero_le_two hη0 hδ_half
        (by dsimp [C_w]; exact le_rfl) fun y₀ z _ _ _ ↦ ?_
      have heval : ∀ u : ℤ, (shiftResiduePoly hrk α Q y₀ z).eval (u : ℝ) =
          (α ⟨0, hrk⟩ * (Q : ℝ)) * (u : ℝ) + α ⟨0, hrk⟩ * ((Q : ℝ) * (y₀ : ℝ) + (z : ℝ) + 1) :=
        fun u ↦ by
          rw [eval_shiftResiduePoly hrk α Q y₀ z (u : ℝ), Fin.sum_univ_one]
          simp only [Fin.val_zero, zero_add, pow_one]; ring
      simp_rw [heval]
      have hlin := norm_sum_Ico_linear_shift_le hL1 (α ⟨0, hrk⟩ * (Q : ℝ))
        (α ⟨0, hrk⟩ * ((Q : ℝ) * (y₀ : ℝ) + (z : ℝ) + 1))
      have hcap := Real.expSumCap_le_inv_distInt (Y := (L : ℝ))
        (lt_of_lt_of_le (by positivity) hdist_alpha)
      have hinv : (Real.distInt (α ⟨0, hrk⟩ * (Q : ℝ)))⁻¹ ≤ 2 * (q' : ℝ) := by
        simpa [one_div] using one_div_le_one_div_of_le (by positivity) hdist_alpha
      have hq'L : 2 * (q' : ℝ) ≤ 2 * (L : ℝ) ^ (1 - η) := by
        have hqL : (q' : ℝ) ≤ (L : ℝ) ^ ((1 : ℕ) - η) := hq'_le_L
        simpa using mul_le_mul_of_nonneg_left hqL zero_le_two
      exact hlin.trans (hcap.trans (hinv.trans hq'L))
    · have hq'_eq1 : q' = 1 := by omega
      right
      exact hdescend (by rw [hq'_eq1, Nat.cast_one]; exact Real.one_le_rpow hN1 hη0.le)

/-- **Weyl--Dirichlet minor-arc dichotomy**: for every degree $k \ge 1$, there exist $\delta > 0$
and $C > 0$ such that for every $N \ge 1$ and $\alpha \in [0, 1]^k$, either $\alpha$ lies in
`majorBoxUnion k N ((N : ℝ) ^ (1 / 8))` or `‖weylExponentialSum k N α‖ ≤ C * N ^ (1 - δ)`. -/
theorem weylExponentialSum_minor_or_major {k : ℕ} (hk : 1 ≤ k) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ α : Fin k → ℝ,
        (∀ j, α j ∈ Set.Icc (0 : ℝ) 1) →
        α ∈ majorBoxUnion k N ((N : ℝ) ^ ((1 : ℝ) / 8)) ∨
          ‖MeasureTheory.weylExponentialSum k N α‖ ≤ C * (N : ℝ) ^ (1 - δ) := by
  let η : ℝ := 1 / (32 * ((k + 2).factorial : ℝ))
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 16 := by
    have hfac : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 2)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let δ : ℝ := η / (4 * (2 : ℝ) ^ (k - 1))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ (k - 1) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num); linarith
    dsimp [δ]; exact (div_le_self hη0.le h1).trans (hη_le.trans (by norm_num))
  have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 2)
  have hq_le : ∀ {m : ℕ}, m ≤ k → cascadeSeq η k m ≤ 1 / 32 := fun {m} hm ↦
    calc cascadeSeq η k m ≤ ((k + 1).factorial : ℝ) * η := cascadeSeq_le hη0.le hm
      _ ≤ ((k + 2).factorial : ℝ) * η :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (by omega)) hη0.le
      _ = 1 / 32 := by dsimp [η]; field_simp [hfac_pos.ne']
  have he_le : ∀ {m : ℕ}, m ≤ k → cascadeSeq (((k : ℝ) + 1) * η) k m ≤ 1 / 32 := fun {m} hm ↦
    calc cascadeSeq (((k : ℝ) + 1) * η) k m
        ≤ ((k + 1).factorial : ℝ) * (((k : ℝ) + 1) * η) := cascadeSeq_le (by positivity) hm
      _ ≤ ((k + 1).factorial : ℝ) * (((k : ℝ) + 2) * η) := by gcongr; linarith
      _ = ((k + 2).factorial : ℝ) * η := by rw [Nat.factorial_succ (k + 1)]; push_cast; ring
      _ = 1 / 32 := by dsimp [η]; field_simp [hfac_pos.ne']
  have hcascade : ∀ m : ℕ, m ≤ k →
      ∃ K C N₀ : ℝ, 1 ≤ K ∧ 0 < C ∧ 1 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ (N : ℝ) → ∀ α : Fin k → ℝ,
          ‖MeasureTheory.weylExponentialSum k N α‖ ≤ C * (N : ℝ) ^ (1 - δ) ∨
          ∃ (Q : ℕ) (a : Fin k → ℤ),
            1 ≤ Q ∧ (Q : ℝ) ≤ (N : ℝ) ^ cascadeSeq η k m ∧
            ∀ j : Fin k, k - m ≤ j.val →
              |α j - (a j : ℝ) / (Q : ℝ)| ≤
                K * (N : ℝ) ^ cascadeSeq (((k : ℝ) + 1) * η) k m *
                  (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨1, 1, 1, le_rfl, zero_lt_one, le_rfl, fun N _ α ↦ ?_⟩
      right; refine ⟨1, 0, le_rfl, by simp [cascadeSeq], fun j hj ↦ ?_⟩; omega
    | succ m ih =>
      intro hm
      obtain ⟨K, C, N₀, hK1, hC0, hN₀1, hIH⟩ := ih (by omega)
      have hsum_le : η + cascadeSeq η k m + cascadeSeq (((k : ℝ) + 1) * η) k m ≤ 3 / 16 := by
        linarith [hq_le (by omega : m ≤ k), he_le (by omega : m ≤ k)]
      let r : ℕ := k - m
      obtain ⟨C_step, N_step, _, _, hstep⟩ := cascade_step (by omega : 1 ≤ r) (Nat.sub_le k m)
        hη0 hη_le (cascadeSeq_nonneg (by positivity) k m) hsum_le hK1
      refine ⟨max K ((2 * K) ^ r), max C C_step, max N₀ N_step, le_trans hK1 (le_max_left _ _),
        lt_of_lt_of_le hC0 (le_max_left _ _), le_trans hN₀1 (le_max_left _ _), fun N hN α ↦ ?_⟩
      rcases hIH N ((le_max_left _ _).trans hN) α with hminor | ⟨Q, a, hQ1, hQ_bd, happrox⟩
      · exact Or.inl
          (hminor.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      · rcases hstep N ((le_max_right _ _).trans hN) α Q a hQ1 hQ_bd happrox with
          hminor | ⟨Q', a', hQ'1, hQ'_bd, happrox'⟩
        · exact Or.inl
            (hminor.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
        · right
          rw [show k - (m + 1) = r - 1 by dsimp [r]; omega, cascadeSeq, cascadeSeq]
          exact ⟨Q', a', hQ'1, hQ'_bd, happrox'⟩
  obtain ⟨K_fin, C_fin, N₀, _, hC0, hN₀1, hfin⟩ := hcascade k le_rfl
  let N₁ : ℝ := max N₀ (K_fin ^ (16 : ℕ))
  let C_total : ℝ := max C_fin N₁
  refine ⟨δ, C_total, hδ0, lt_of_lt_of_le hC0 (le_max_left _ _), fun N hN α hα ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases le_or_gt N₁ (N : ℝ) with hN_big | hN_small
  · rcases hfin N ((le_max_left _ _).trans hN_big) α with hminor | ⟨Q, a, hQ1, hQ_bd, happrox⟩
    · exact Or.inr (hminor.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · left
      have hQ_R : (Q : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) :=
        hQ_bd.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hq_le le_rfl]))
      have hK_le_N : K_fin ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
        have hp := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hN_big)
          (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_natCast K_fin 16, ← Real.rpow_mul (by positivity)] at hp; simpa using hp
      have hKE_le_R : K_fin * (N : ℝ) ^ cascadeSeq (((k : ℝ) + 1) * η) k k ≤
          (N : ℝ) ^ ((1 : ℝ) / 8) :=
        calc K_fin * (N : ℝ) ^ cascadeSeq (((k : ℝ) + 1) * η) k k
            ≤ (N : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 32 : ℝ) :=
              mul_le_mul hK_le_N (Real.rpow_le_rpow_of_exponent_le hN1 (he_le le_rfl))
                (by positivity) (by positivity)
          _ = (N : ℝ) ^ ((3 : ℝ) / 32) := by
              rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      refine mem_majorBoxUnion_of_unreduced (a := a) hQ1 hQ_R (Set.mem_univ_pi.mpr hα) fun j ↦ ?_
      exact (happrox j (by omega)).trans (mul_le_mul_of_nonneg_right hKE_le_R (by positivity))
  · right
    have hpow1 : 1 ≤ (N : ℝ) ^ (1 - δ) := Real.one_le_rpow hN1 (by linarith)
    calc ‖MeasureTheory.weylExponentialSum k N α‖
        ≤ (N : ℝ) := MeasureTheory.norm_weylExponentialSum_le k N α
      _ ≤ C_total := hN_small.le.trans (le_max_right _ _)
      _ ≤ C_total * (N : ℝ) ^ (1 - δ) :=
          le_mul_of_one_le_right (lt_of_lt_of_le hC0 (le_max_left _ _)).le hpow1

end Papers.arxiv_2107_14536
