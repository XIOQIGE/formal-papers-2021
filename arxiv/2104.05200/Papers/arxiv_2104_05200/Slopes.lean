module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriu Motroi, Stefan Ciobaca, "A Note on
   the Performance of Algorithms for Solving Linear Diophantine Equations in the Naturals",
   arXiv:2104.05200, https://arxiv.org/abs/2104.05200. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2104_05200.Graph
public import Papers.arxiv_2104_05200.Lexicographic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Slopes Algorithm, 2D Congruence Projection, and Four-Algorithm Agreement

This module formalizes Section 2.4 (`sec:SlopesAlg`), Equations (4)-(5) (`eq:lde3unk`,
`eq:lde3unk2dspace`), Figure 3 (`fig:slopesalg`), and concrete witnesses including Equation (6)
(`eqToSolve`) of Valeriu Motroi and Stefan Ciobaca, *"A Note on the Performance of Algorithms
for Solving Linear Diophantine Equations in the Naturals"* (`arXiv:2104.05200`,
`main.tex:315-363`, `main.tex:477-489`):

- Equivalence between Equation (4) (`a x = b y + c z + v`) and Equation (5)
  (`b y + c z ≡ -v [ZMOD a]`) over integral `x` (`lde3_intSol_iff_congruence`), and over natural
  `x` when `v ≥ 0` (`lde3_natSol_iff_congruence_of_nonneg`).
- Equivalence between minimal nonzero solutions of `a x = b y + c z` and the 2D Pareto frontier
  in the `YZ`-plane (`isMinimalHom3Sol_iff_paretoMinimal2D`, `main.tex:322-328`).
- The repaired Filgueiras-Tomas Slopes algorithm (`slopesAlg`, Figure 3), proved terminating,
  sound, complete, duplicate-free, and strictly ordered with `z` increasing and `y` decreasing
  (`slopesAlg_mem_iff`, `slopesAlg_nodup`, `slopesAlg_pairwise_z_lt_y_gt`) via a unimodular
  lattice-basis determinant invariant `y * dk + dy * k = ymax`.
- Equivalence of all four algorithms (`lexAlg`, `lexAlgLambert`, `compAlg`, `graphAlg`, and
  `slopesAlg`) on homogeneous 3-variable equations `a x = b y + c z`
  (`four_algorithms_agree_hom3`).
- Two concrete counterexamples documenting statement discrepancies in Figure 3
  (`main.tex:347-359`):
  1. Reversed arguments `multiplier(b, a)` vs. `multiplier(a, b)` on `(5, 2, 3)`
     (`fig3_multiplier_arg_order_counterexample`).
  2. Unconditional insertion of the third tuple when `dy = 0` on `(6, 4, 3)`
     (`fig3_dy_zero_nonminimal_counterexample`).
- Concrete non-degenerate joint-hypothesis witnesses, including a verified minimal solution of
  Section 4's 8-variable ACU-unification equation (6) (`eqToSolve_minimalSolution_witness`).

## Main definitions

- `Papers.arxiv_2104_05200.IsLde3Sol`, `Papers.arxiv_2104_05200.IsLde3IntSol`,
  `Papers.arxiv_2104_05200.IsLde3Congruence`: Equations (4) and (5).
- `Papers.arxiv_2104_05200.IsMinimalHom3Sol`, `Papers.arxiv_2104_05200.IsParetoMinimal2D`:
  minimal solutions of `a x = b y + c z` and their 2D `YZ`-plane Pareto frontier.
- `Papers.arxiv_2104_05200.slopesMultiplier`, `Papers.arxiv_2104_05200.slopesAlg`:
  repaired Filgueiras-Tomas Slopes algorithm.
- `Papers.arxiv_2104_05200.eqToSolveWeights`: signed weight vector of Equation (6).

## Main results

- `Papers.arxiv_2104_05200.lde3_intSol_iff_congruence`: exact equivalence of Equations (4)
  and (5).
- `Papers.arxiv_2104_05200.isMinimalHom3Sol_iff_paretoMinimal2D`: Pareto-frontier projection.
- `Papers.arxiv_2104_05200.slopesAlg_mem_iff`, `Papers.arxiv_2104_05200.slopesAlg_nodup`,
  `Papers.arxiv_2104_05200.slopesAlg_pairwise_z_lt_y_gt`: full correctness of `slopesAlg`.
- `Papers.arxiv_2104_05200.four_algorithms_agree_hom3`: all four LDE algorithms agree on
  every positive 3-variable homogeneous equation.
- `Papers.arxiv_2104_05200.fig3_multiplier_arg_order_counterexample`,
  `Papers.arxiv_2104_05200.fig3_dy_zero_nonminimal_counterexample`: Figure 3 counterexamples.
- `Papers.arxiv_2104_05200.eqToSolve_minimalSolution_witness`: concrete minimal solution of
  Equation (6).
-/

public section

namespace Papers.arxiv_2104_05200

section Equations4And5

/-- Natural solutions `(x, y, z)` of Equation (4) (`eq:lde3unk`, `main.tex:317-319`):
`a x = b y + c z + v`. -/
def IsLde3Sol (a b c : ℕ) (v : ℤ) (x y z : ℕ) : Prop :=
  (a : ℤ) * (x : ℤ) = (b : ℤ) * (y : ℤ) + (c : ℤ) * (z : ℤ) + v

/-- Integral-`x` solutions `(x, y, z) ∈ ℤ × ℕ × ℕ` of Equation (4) (`main.tex:334-336`). -/
def IsLde3IntSol (a b c : ℕ) (v : ℤ) (x : ℤ) (y z : ℕ) : Prop :=
  (a : ℤ) * x = (b : ℤ) * (y : ℤ) + (c : ℤ) * (z : ℤ) + v

/-- The 2D congruence of Equation (5) (`eq:lde3unk2dspace`, `main.tex:331-333`):
`b y + c z ≡ -v [ZMOD a]`. -/
def IsLde3Congruence (a b c : ℕ) (v : ℤ) (y z : ℕ) : Prop :=
  ((b : ℤ) * (y : ℤ) + (c : ℤ) * (z : ℤ)) ≡ -v [ZMOD (a : ℤ)]

/-- Characterization of `IsLde3Sol`. -/
theorem isLde3Sol_iff (a b c : ℕ) (v : ℤ) (x y z : ℕ) :
    IsLde3Sol a b c v x y z ↔
      (a : ℤ) * (x : ℤ) = (b : ℤ) * (y : ℤ) + (c : ℤ) * (z : ℤ) + v := by
  rfl

/-- Characterization of `IsLde3IntSol`. -/
theorem isLde3IntSol_iff (a b c : ℕ) (v : ℤ) (x : ℤ) (y z : ℕ) :
    IsLde3IntSol a b c v x y z ↔
      (a : ℤ) * x = (b : ℤ) * (y : ℤ) + (c : ℤ) * (z : ℤ) + v := by
  rfl

/-- Characterization of `IsLde3Congruence`. -/
theorem isLde3Congruence_iff (a b c : ℕ) (v : ℤ) (y z : ℕ) :
    IsLde3Congruence a b c v y z ↔
      ((b : ℤ) * (y : ℤ) + (c : ℤ) * (z : ℤ)) ≡ -v [ZMOD (a : ℤ)] := by
  rfl

/-- Equivalence of Equation (4) and Equation (5) (`main.tex:329-336`): every solution of
Equation (4) satisfies Equation (5), and reciprocally every `(y, z)` satisfying Equation (5)
corresponds to an integral solution `x ∈ ℤ` of Equation (4). -/
theorem lde3_intSol_iff_congruence (a b c : ℕ) (v : ℤ) (y z : ℕ) :
    (∃ x : ℤ, IsLde3IntSol a b c v x y z) ↔ IsLde3Congruence a b c v y z := by
  rw [isLde3Congruence_iff, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨x, hx⟩
    rw [isLde3IntSol_iff] at hx
    refine ⟨-x, ?_⟩
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    rw [isLde3IntSol_iff]
    linarith

/-- Nonnegative-`v` natural-solution equivalence: when `a > 0` and `v ≥ 0`, `(y, z)` satisfies
Equation (5) iff there exists a natural solution `x ∈ ℕ` of Equation (4). -/
theorem lde3_natSol_iff_congruence_of_nonneg {a : ℕ} (ha : 0 < a) (b c : ℕ) {v : ℤ} (hv : 0 ≤ v)
    (y z : ℕ) :
    (∃ x : ℕ, IsLde3Sol a b c v x y z) ↔ IsLde3Congruence a b c v y z := by
  rw [← lde3_intSol_iff_congruence]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x : ℤ), hx⟩
  · rintro ⟨x, hx⟩
    rw [isLde3IntSol_iff] at hx
    have hnonneg : 0 ≤ (a : ℤ) * x := by
      have hb : (0 : ℤ) ≤ (b : ℤ) * (y : ℤ) := by positivity
      have hc : (0 : ℤ) ≤ (c : ℤ) * (z : ℤ) := by positivity
      linarith
    have hx_nonneg : 0 ≤ x := nonneg_of_mul_nonneg_right hnonneg (Nat.cast_pos.mpr ha)
    refine ⟨x.toNat, ?_⟩
    rw [isLde3Sol_iff, Int.toNat_of_nonneg hx_nonneg]
    exact hx

end Equations4And5

section Homogeneous3VarAndPareto

/-- Weight vector `![a, -b, -c]` for the homogeneous 3-variable equation `a x = b y + c z`
(Figure 3, `main.tex:361-362`). -/
def hom3Weights (a b c : ℕ) : Fin 3 → ℤ :=
  ![(a : ℤ), -(b : ℤ), -(c : ℤ)]

/-- Embedding a triple `(x, y, z) : ℕ × ℕ × ℕ` as a vector `Fin 3 → ℕ`. -/
def tripleToVec (t : ℕ × ℕ × ℕ) : Fin 3 → ℕ :=
  ![t.1, t.2.1, t.2.2]

/-- A minimal nonzero solution `(x, y, z)` of `a x = b y + c z`. -/
def IsMinimalHom3Sol (a b c : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  IsMinimalSolution (hom3Weights a b c) (tripleToVec t)

/-- A 2D Pareto-minimal nonzero pair `(y, z) ∈ ℕ² \ {(0, 0)}` satisfying `a ∣ b y + c z`
(`main.tex:322-328`). -/
def IsParetoMinimal2D (a b c : ℕ) (y z : ℕ) : Prop :=
  a ∣ b * y + c * z ∧ (y ≠ 0 ∨ z ≠ 0) ∧
    ∀ y' z' : ℕ, a ∣ b * y' + c * z' → (y' ≠ 0 ∨ z' ≠ 0) →
      y' ≤ y → z' ≤ z → y' = y ∧ z' = z

/-- Characterization of `IsParetoMinimal2D`. -/
theorem isParetoMinimal2D_iff (a b c y z : ℕ) :
    IsParetoMinimal2D a b c y z ↔
      a ∣ b * y + c * z ∧ (y ≠ 0 ∨ z ≠ 0) ∧
        ∀ y' z' : ℕ, a ∣ b * y' + c * z' → (y' ≠ 0 ∨ z' ≠ 0) →
          y' ≤ y → z' ≤ z → y' = y ∧ z' = z := by
  rfl

/-- Characterization of `IsMinimalHom3Sol`. -/
theorem isMinimalHom3Sol_iff (a b c : ℕ) (t : ℕ × ℕ × ℕ) :
    IsMinimalHom3Sol a b c t ↔ IsMinimalSolution (hom3Weights a b c) (tripleToVec t) := by
  rfl

private theorem defect_hom3Weights (a b c : ℕ) (v : Fin 3 → ℕ) :
    defect (hom3Weights a b c) v =
      (a : ℤ) * (v 0 : ℤ) - (b : ℤ) * (v 1 : ℤ) - (c : ℤ) * (v 2 : ℤ) := by
  rw [defect_eq_sum, Fin.sum_univ_three]
  simp only [hom3Weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem isWeightSolution_hom3_iff (a b c : ℕ) (v : Fin 3 → ℕ) :
    IsWeightSolution (hom3Weights a b c) v ↔ a * v 0 = b * v 1 + c * v 2 := by
  rw [isWeightSolution_iff, defect_hom3Weights]
  constructor
  · intro h
    have hz : ((a * v 0 : ℕ) : ℤ) = ((b * v 1 + c * v 2 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Nat.cast_injective hz
  · intro h
    have hz : ((a * v 0 : ℕ) : ℤ) = ((b * v 1 + c * v 2 : ℕ) : ℤ) := congrArg Nat.cast h
    push_cast at hz
    linarith

/-- Equivalence between minimal nonzero solutions of `a x = b y + c z` and the 2D Pareto
frontier in the `YZ`-plane (`main.tex:322-328`). -/
theorem isMinimalHom3Sol_iff_paretoMinimal2D {a b c : ℕ}
    (ha : 0 < a) (x y z : ℕ) :
    IsMinimalHom3Sol a b c (x, y, z) ↔ a * x = b * y + c * z ∧ IsParetoMinimal2D a b c y z := by
  rw [isMinimalHom3Sol_iff, isMinimalSolution_iff, isParetoMinimal2D_iff]
  have hvec_eq : ∀ u : Fin 3 → ℕ, u = tripleToVec (u 0, u 1, u 2) := fun u ↦ by
    ext i; fin_cases i <;> rfl
  have htriple_sol : IsWeightSolution (hom3Weights a b c) (tripleToVec (x, y, z)) ↔
      a * x = b * y + c * z := by
    rw [isWeightSolution_hom3_iff]
    rfl
  constructor
  · rintro ⟨hnz, hmin⟩
    have heq : a * x = b * y + c * z := htriple_sol.mp hnz.isSolution
    have hdvd : a ∣ b * y + c * z := ⟨x, heq.symm⟩
    have hyz_ne : y ≠ 0 ∨ z ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hy0, hz0⟩
      have hx0 : x = 0 := by
        have : a * x = 0 := by rw [heq, hy0, hz0]; simp
        rcases Nat.mul_eq_zero.mp this with ha0 | hx0
        · omega
        · exact hx0
      apply hnz.ne_zero
      ext i
      fin_cases i <;> simp [tripleToVec, hx0, hy0, hz0]
    refine ⟨heq, hdvd, hyz_ne, fun y' z' hdvd' hyz' hyle hzle ↦ ?_⟩
    rcases hdvd' with ⟨x', hx'⟩
    have hx'le : x' ≤ x := by
      have hmul : a * x' ≤ a * x := by
        rw [← hx', heq]
        exact Nat.add_le_add (Nat.mul_le_mul_left b hyle) (Nat.mul_le_mul_left c hzle)
      exact Nat.le_of_mul_le_mul_left hmul ha
    have hv'_nz : IsNonzeroSolution (hom3Weights a b c) (tripleToVec (x', y', z')) := by
      refine IsNonzeroSolution.mk ((isWeightSolution_hom3_iff a b c _).mpr hx'.symm) ?_
      intro h0
      rcases hyz' with hy' | hz'
      · exact hy' (by simpa [tripleToVec] using congrFun h0 1)
      · exact hz' (by simpa [tripleToVec] using congrFun h0 2)
    have hle : tripleToVec (x', y', z') ≤ tripleToVec (x, y, z) := by
      intro i
      fin_cases i
      · exact hx'le
      · exact hyle
      · exact hzle
    have hEq := hmin _ hv'_nz hle
    exact ⟨by simpa [tripleToVec] using congrFun hEq 1,
      by simpa [tripleToVec] using congrFun hEq 2⟩
  · rintro ⟨heq, _, hyz_ne, hpareto⟩
    have hnz : IsNonzeroSolution (hom3Weights a b c) (tripleToVec (x, y, z)) := by
      refine IsNonzeroSolution.mk (htriple_sol.mpr heq) ?_
      intro h0
      rcases hyz_ne with hy | hz
      · exact hy (by simpa [tripleToVec] using congrFun h0 1)
      · exact hz (by simpa [tripleToVec] using congrFun h0 2)
    refine ⟨hnz, fun u hu hule ↦ ?_⟩
    have hu_eq : a * u 0 = b * u 1 + c * u 2 := (isWeightSolution_hom3_iff a b c u).mp hu.isSolution
    have hu_dvd : a ∣ b * u 1 + c * u 2 := ⟨u 0, hu_eq.symm⟩
    have hu_yz : u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hu0 : u 0 = 0 := by
        have : a * u 0 = 0 := by rw [hu_eq, hboth.1, hboth.2]; simp
        rcases Nat.mul_eq_zero.mp this with ha0 | h0
        · omega
        · exact h0
      apply hu.ne_zero
      ext i
      fin_cases i <;> simp [hu0, hboth.1, hboth.2]
    have hle1 : u 1 ≤ y := hule 1
    have hle2 : u 2 ≤ z := hule 2
    rcases hpareto (u 1) (u 2) hu_dvd hu_yz hle1 hle2 with ⟨h1, h2⟩
    have h0 : u 0 = x := by
      have : a * u 0 = a * x := by rw [hu_eq, h1, h2, heq]
      exact Nat.eq_of_mul_eq_mul_left ha this
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

end Homogeneous3VarAndPareto

section SlopesAlgorithmAndCorrectness

/-- Bézout multiplier `m_b` satisfying `gcd(a, b) = m_a * a + m_b * b` (`main.tex:359`). -/
def slopesMultiplier (a b : ℕ) : ℤ :=
  Nat.gcdB a b

/-- Bézout specification matching `main.tex:359`. -/
theorem slopesMultiplier_spec (a b : ℕ) :
    (Nat.gcd a b : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * slopesMultiplier a b :=
  Nat.gcd_eq_gcd_ab a b

/-- Inner `while y > dy` loop of Figure 3 (`main.tex:351-354`), emitting all solutions along
the current slope `(-dy, dz)` and returning `(emitted, finalY, finalZ)`. -/
def slopesInner (a b c y z dy dz : ℕ) : List (ℕ × ℕ × ℕ) × ℕ × ℕ :=
  if 0 < dy ∧ dy < y then
    let y' := y - dy
    let z' := z + dz
    let pt := ((b * y' + c * z') / a, y', z')
    let res := slopesInner a b c y' z' dy dz
    (pt :: res.1, res.2.1, res.2.2)
  else
    ([], y, z)
termination_by y
decreasing_by omega

/-- Outer `while dy > 0` loop of Figure 3 (`main.tex:350-356`), updating `(dy, dz)` by
Euclidean division `f = dy / y`, `dy := dy % y`, `dz := f * z + dz`. -/
def slopesOuter (a b c y z dy dz : ℕ) : List (ℕ × ℕ × ℕ) :=
  if 0 < dy ∧ 0 < y then
    let res := slopesInner a b c y z dy dz
    let y' := res.2.1
    let z' := res.2.2
    if 0 < y' then
      let f := dy / y'
      let dy' := dy % y'
      let dz' := f * z' + dz
      if dy' < dy then
        res.1 ++ slopesOuter a b c y' z' dy' dz'
      else
        res.1
    else
      res.1
  else
    []
termination_by dy

/-- Repaired Filgueiras-Tomas Slopes algorithm for `a x = b y + c z` (Figure 3,
`main.tex:344-359`): uses `slopesMultiplier a b` (fixing the `multiplier(b, a)` argument order
typo of line 347) and guards the third initial tuple on `dy > 0` (fixing the `dy = 0`
non-minimal emission of line 349). Output triples are emitted in strictly increasing `z` (and
strictly decreasing `y`) order. -/
def slopesAlg (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  let gb := Nat.gcd a b
  let gc := Nat.gcd a c
  let G := Nat.gcd gb c
  let ymax := a / gb
  let zmax := a / gc
  let dz := gb / G
  let dy := ((((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ)).toNat
  if dy = 0 then
    [(b / gb, ymax, 0), (c / gc, 0, zmax)]
  else
    let y₀ := ymax - dy
    let z₀ := dz
    [(b / gb, ymax, 0), ((b * y₀ + c * z₀) / a, y₀, z₀)] ++
      slopesOuter a b c y₀ z₀ dy dz ++ [(c / gc, 0, zmax)]

/-- Monotonicity of endpoints `(finalY, finalZ)` returned by `slopesInner`. -/
private theorem slopesInner_mono (a b c y z dy dz : ℕ) :
    (slopesInner a b c y z dy dz).2.1 ≤ y ∧ z ≤ (slopesInner a b c y z dy dz).2.2 := by
  induction y using Nat.strong_induction_on generalizing z with
  | ind y ih =>
    rw [slopesInner]
    split_ifs with h
    · have hrec := ih (y - dy) (by omega) (z + dz)
      exact ⟨le_trans hrec.1 (Nat.sub_le y dy), le_trans (Nat.le_add_right z dz) hrec.2⟩
    · exact ⟨le_rfl, le_rfl⟩

/-- Reduced-lattice equivalence: for `a > 0`, `a ∣ b y + c z` iff `z = k * dz` and
`y + k * dy ≡ 0 [ZMOD ymax]`. -/
private theorem dvd_iff_reduced {a b c : ℕ} (ha : 0 < a) (y z : ℕ) :
    let gb := Nat.gcd a b
    let G := Nat.gcd gb c
    let ymax := a / gb
    let dz := gb / G
    let dy := ((((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ)).toNat
    a ∣ b * y + c * z ↔
      ∃ k : ℕ, z = k * dz ∧ ((y : ℤ) + (k : ℤ) * (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
  intro gb G ymax dz dy
  have hgb_pos : 0 < gb := Nat.gcd_pos_of_pos_left b ha
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left c hgb_pos
  have hgb_a : gb ∣ a := Nat.gcd_dvd_left a b
  have hgb_b : gb ∣ b := Nat.gcd_dvd_right a b
  have hG_gb : G ∣ gb := Nat.gcd_dvd_left gb c
  have hG_c : G ∣ c := Nat.gcd_dvd_right gb c
  have ha_eq : gb * ymax = a := Nat.mul_div_cancel' hgb_a
  have hb_eq : gb * (b / gb) = b := Nat.mul_div_cancel' hgb_b
  have hgb_eq : G * dz = gb := Nat.mul_div_cancel' hG_gb
  have hc_eq : G * (c / G) = c := Nat.mul_div_cancel' hG_c
  have hymax_pos : 0 < ymax := by
    have : 0 < gb * ymax := ha_eq.symm ▸ ha
    exact Nat.pos_of_mul_pos_left this
  have hdy_mod : (dy : ℤ) = (((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hymax_pos)))
  have hdy_modeq : (dy : ℤ) ≡ ((c / G : ℕ) : ℤ) * slopesMultiplier a b [ZMOD (ymax : ℤ)] := by
    rw [hdy_mod]
    exact Int.mod_modEq _ _
  have hbez : ((b / gb : ℕ) : ℤ) * slopesMultiplier a b ≡ 1 [ZMOD (ymax : ℤ)] := by
    have h1 := slopesMultiplier_spec a b
    have h2 : (gb : ℤ) * (((b / gb : ℕ) : ℤ) * slopesMultiplier a b - 1) =
        (gb : ℤ) * (-(ymax : ℤ) * Nat.gcdA a b) := by
      have haZ : (gb : ℤ) * (ymax : ℤ) = (a : ℤ) := by exact_mod_cast ha_eq
      have hbZ : (gb : ℤ) * ((b / gb : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast hb_eq
      calc (gb : ℤ) * (((b / gb : ℕ) : ℤ) * slopesMultiplier a b - 1)
          = ((gb : ℤ) * ((b / gb : ℕ) : ℤ)) * slopesMultiplier a b - (gb : ℤ) := by ring
        _ = (b : ℤ) * slopesMultiplier a b - (gb : ℤ) := by rw [hbZ]
        _ = -(a : ℤ) * Nat.gcdA a b := by linarith
        _ = -((gb : ℤ) * (ymax : ℤ)) * Nat.gcdA a b := by rw [haZ]
        _ = (gb : ℤ) * (-(ymax : ℤ) * Nat.gcdA a b) := by ring
    have hgb_ne : (gb : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hgb_pos)
    have h3 : ((b / gb : ℕ) : ℤ) * slopesMultiplier a b - 1 = -(ymax : ℤ) * Nat.gcdA a b :=
      mul_left_cancel₀ hgb_ne h2
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdA a b, by linarith⟩
  have hstep_z : ∀ k : ℕ,
      a ∣ b * y + c * (k * dz) ↔
        ((y : ℤ) + (k : ℤ) * (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
    intro k
    have hfac : b * y + c * (k * dz) = gb * ((b / gb) * y + (c / G) * k) := by
      calc b * y + c * (k * dz)
          = (gb * (b / gb)) * y + (G * (c / G)) * (k * dz) := by rw [hb_eq, hc_eq]
        _ = gb * ((b / gb) * y) + (G * dz) * ((c / G) * k) := by ring
        _ = gb * ((b / gb) * y) + gb * ((c / G) * k) := by rw [hgb_eq]
        _ = gb * ((b / gb) * y + (c / G) * k) := by ring
    rw [← ha_eq, hfac, mul_dvd_mul_iff_left (Nat.ne_of_gt hgb_pos)]
    have hdvd_iff : ymax ∣ (b / gb) * y + (c / G) * k ↔
        (((b / gb : ℕ) : ℤ) * (y : ℤ) + ((c / G : ℕ) : ℤ) * (k : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact_mod_cast Iff.rfl
    rw [hdvd_iff]
    constructor
    · intro hmod
      have hmul :
          slopesMultiplier a b * (((b / gb : ℕ) : ℤ) * (y : ℤ) + ((c / G : ℕ) : ℤ) * (k : ℤ)) ≡
            slopesMultiplier a b * 0 [ZMOD (ymax : ℤ)] :=
        Int.ModEq.mul_left _ hmod
      rw [mul_zero] at hmul
      have hrew :
          slopesMultiplier a b * (((b / gb : ℕ) : ℤ) * (y : ℤ) + ((c / G : ℕ) : ℤ) * (k : ℤ)) ≡
            (y : ℤ) + (k : ℤ) * (dy : ℤ) [ZMOD (ymax : ℤ)] := by
        have h1 :
            slopesMultiplier a b * (((b / gb : ℕ) : ℤ) * (y : ℤ)) ≡
              (y : ℤ) [ZMOD (ymax : ℤ)] := by
          have := Int.ModEq.mul_right (y : ℤ) hbez
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        have h2 : slopesMultiplier a b * (((c / G : ℕ) : ℤ) * (k : ℤ)) ≡
            (k : ℤ) * (dy : ℤ) [ZMOD (ymax : ℤ)] := by
          have := Int.ModEq.mul_left (k : ℤ) hdy_modeq.symm
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        rw [mul_add]
        exact h1.add h2
      exact hrew.symm.trans hmul
    · intro hmod
      have hmul :
          ((b / gb : ℕ) : ℤ) * ((y : ℤ) + (k : ℤ) * (dy : ℤ)) ≡
            ((b / gb : ℕ) : ℤ) * 0 [ZMOD (ymax : ℤ)] :=
        Int.ModEq.mul_left _ hmod
      rw [mul_zero] at hmul
      have hrew :
          ((b / gb : ℕ) : ℤ) * ((y : ℤ) + (k : ℤ) * (dy : ℤ)) ≡
            ((b / gb : ℕ) : ℤ) * (y : ℤ) + ((c / G : ℕ) : ℤ) * (k : ℤ) [ZMOD (ymax : ℤ)] := by
        rw [mul_add]
        refine Int.ModEq.add rfl ?_
        have h1 : ((b / gb : ℕ) : ℤ) * ((k : ℤ) * (dy : ℤ)) ≡
            ((b / gb : ℕ) : ℤ) * ((k : ℤ) * (((c / G : ℕ) : ℤ) * slopesMultiplier a b))
              [ZMOD (ymax : ℤ)] :=
          Int.ModEq.mul_left _ (Int.ModEq.mul_left _ hdy_modeq)
        have h2 :
            ((b / gb : ℕ) : ℤ) * ((k : ℤ) * (((c / G : ℕ) : ℤ) * slopesMultiplier a b)) ≡
              ((c / G : ℕ) : ℤ) * (k : ℤ) [ZMOD (ymax : ℤ)] := by
          have := Int.ModEq.mul_right (((c / G : ℕ) : ℤ) * (k : ℤ)) hbez
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        exact h1.trans h2
      exact hrew.symm.trans hmul
  constructor
  · intro hdvd
    have hgb_sum : gb ∣ b * y + c * z := dvd_trans hgb_a hdvd
    have hgb_cz : gb ∣ c * z := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgb_b y)).mp hgb_sum
    have hdz_cz : dz ∣ (c / G) * z := by
      rw [← hgb_eq, ← hc_eq, mul_assoc] at hgb_cz
      exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hG_pos)).mp hgb_cz
    have hcop : Nat.Coprime dz (c / G) := Nat.coprime_div_gcd_div_gcd hG_pos
    have hdz_z : dz ∣ z := hcop.dvd_of_dvd_mul_left hdz_cz
    rcases hdz_z with ⟨k, hk⟩
    refine ⟨k, by rw [hk, mul_comm], (hstep_z k).mp ?_⟩
    rwa [mul_comm k dz, ← hk]
  · rintro ⟨k, rfl, hmod⟩
    exact (hstep_z k).mpr hmod

/-- The unimodular lattice-basis invariant of the Slopes loop:
`u = (-y, k)` and `v = (dy, dk)` form a `ℤ`-basis of the congruence lattice
`{(a, b) | a ≡ b * dy_init [ZMOD ymax]}` with determinant `-ymax`. -/
private structure SlopesInv (ymax dyInit y k dy dk : ℕ) : Prop where
  y_pos : 0 < y
  y_lt : y < ymax
  k_pos : 0 < k
  dk_pos : 0 < dk
  det_eq : y * dk + dy * k = ymax
  pt_mod : ((y : ℤ) + (k : ℤ) * (dyInit : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)]
  step_mod : ((dk : ℤ) * (dyInit : ℤ)) ≡ (dy : ℤ) [ZMOD (ymax : ℤ)]

/-- Unimodular basis representation: under `SlopesInv`, every pair `(y', k')` satisfying
`y' + k' * dyInit ≡ 0 [ZMOD ymax]` is an integer linear combination of `(-y, k)` and `(dy, dk)`.
-/
private theorem unimodular_decomp {ymax dyInit y k dy dk : ℕ}
    (hinv : SlopesInv ymax dyInit y k dy dk) {y' k' : ℕ}
    (hmod : ((y' : ℤ) + (k' : ℤ) * (dyInit : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)]) :
    ∃ α β : ℤ,
      (y' : ℤ) = α * (y : ℤ) - β * (dy : ℤ) ∧
      (k' : ℤ) = α * (k : ℤ) + β * (dk : ℤ) ∧
      α * (ymax : ℤ) = (y' : ℤ) * (dk : ℤ) + (dy : ℤ) * (k' : ℤ) ∧
      β * (ymax : ℤ) = (y : ℤ) * (k' : ℤ) - (y' : ℤ) * (k : ℤ) := by
  have hymax_pos : 0 < ymax := lt_trans hinv.y_pos hinv.y_lt
  have hymax_ne : (ymax : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hymax_pos)
  have hdet : (y : ℤ) * (dk : ℤ) + (dy : ℤ) * (k : ℤ) = (ymax : ℤ) := by
    exact_mod_cast hinv.det_eq
  set A : ℤ := (y' : ℤ) * (dk : ℤ) + (dy : ℤ) * (k' : ℤ)
  set B : ℤ := (y : ℤ) * (k' : ℤ) - (y' : ℤ) * (k : ℤ)
  have hA_dvd : (ymax : ℤ) ∣ A := by
    rw [← Int.modEq_zero_iff_dvd]
    have h1 : (y' : ℤ) * (dk : ℤ) + (k' : ℤ) * ((dk : ℤ) * (dyInit : ℤ)) ≡
        0 [ZMOD (ymax : ℤ)] := by
      have hm : ((y' : ℤ) + (k' : ℤ) * (dyInit : ℤ)) * (dk : ℤ) ≡ 0 [ZMOD (ymax : ℤ)] := by
        simpa using Int.ModEq.mul_right (dk : ℤ) hmod
      have hring : ((y' : ℤ) + (k' : ℤ) * (dyInit : ℤ)) * (dk : ℤ) =
          (y' : ℤ) * (dk : ℤ) + (k' : ℤ) * ((dk : ℤ) * (dyInit : ℤ)) := by ring
      rwa [hring] at hm
    have h2 : (k' : ℤ) * ((dk : ℤ) * (dyInit : ℤ)) ≡ (dy : ℤ) * (k' : ℤ) [ZMOD (ymax : ℤ)] := by
      have hm := Int.ModEq.mul_left (k' : ℤ) hinv.step_mod
      simpa [mul_comm] using hm
    exact (Int.ModEq.add rfl h2.symm).trans h1
  have hB_dvd : (ymax : ℤ) ∣ B := by
    rw [← Int.modEq_zero_iff_dvd]
    have h1 : ((y : ℤ) + (k : ℤ) * (dyInit : ℤ)) * (k' : ℤ) ≡ 0 [ZMOD (ymax : ℤ)] := by
      simpa using Int.ModEq.mul_right (k' : ℤ) hinv.pt_mod
    have h2 : ((y' : ℤ) + (k' : ℤ) * (dyInit : ℤ)) * (k : ℤ) ≡ 0 [ZMOD (ymax : ℤ)] := by
      simpa using Int.ModEq.mul_right (k : ℤ) hmod
    have hsub := h1.sub h2
    have hident :
        ((y : ℤ) + (k : ℤ) * (dyInit : ℤ)) * (k' : ℤ) -
          ((y' : ℤ) + (k' : ℤ) * (dyInit : ℤ)) * (k : ℤ) = B := by
      dsimp only [B]
      ring
    simpa [hident] using hsub
  rcases hA_dvd with ⟨α, hα⟩
  rcases hB_dvd with ⟨β, hβ⟩
  refine ⟨α, β, ?_, ?_, by linarith, by linarith⟩
  · apply mul_left_cancel₀ hymax_ne
    calc (ymax : ℤ) * (y' : ℤ)
        = (y' : ℤ) * ((y : ℤ) * (dk : ℤ) + (dy : ℤ) * (k : ℤ)) := by rw [hdet]; ring
      _ = A * (y : ℤ) - B * (dy : ℤ) := by dsimp only [A, B]; ring
      _ = ((ymax : ℤ) * α) * (y : ℤ) - ((ymax : ℤ) * β) * (dy : ℤ) := by rw [hα, hβ]
      _ = (ymax : ℤ) * (α * (y : ℤ) - β * (dy : ℤ)) := by ring
  · apply mul_left_cancel₀ hymax_ne
    calc (ymax : ℤ) * (k' : ℤ)
        = (k' : ℤ) * ((y : ℤ) * (dk : ℤ) + (dy : ℤ) * (k : ℤ)) := by rw [hdet]; ring
      _ = A * (k : ℤ) + B * (dk : ℤ) := by dsimp only [A, B]; ring
      _ = ((ymax : ℤ) * α) * (k : ℤ) + ((ymax : ℤ) * β) * (dk : ℤ) := by rw [hα, hβ]
      _ = (ymax : ℤ) * (α * (k : ℤ) + β * (dk : ℤ)) := by ring

/-- Key step lemma: when `0 < dy < y`, `(y - dy, k + dk)` is the unique lattice point with
`y' < y` minimizing `k'`, so every Pareto-minimal point with `0 < y' < y` either equals
`(y - dy, k + dk)` or satisfies `y' < y - dy`. -/
private theorem slopes_next_minimal_of_gt {ymax dyInit y k dy dk : ℕ}
    (hinv : SlopesInv ymax dyInit y k dy dk) (hdy_pos : 0 < dy) (hdy_lt : dy < y) :
    SlopesInv ymax dyInit (y - dy) (k + dk) dy dk ∧
      (∀ y' k' : ℕ, ((y' : ℤ) + (k' : ℤ) * (dyInit : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] →
        y' < y → 0 < k' → k + dk ≤ k' ∧ (k' = k + dk → y' = y - dy)) := by
  have hymax_pos : 0 < ymax := lt_trans hinv.y_pos hinv.y_lt
  have hinv' : SlopesInv ymax dyInit (y - dy) (k + dk) dy dk := {
    y_pos := by omega
    y_lt := by have := hinv.y_lt; omega
    k_pos := by have := hinv.k_pos; omega
    dk_pos := hinv.dk_pos
    det_eq := by
      have hdet := hinv.det_eq
      have hsub : (y - dy) * dk + dy * (k + dk) = y * dk + dy * k := by
        zify [Nat.le_of_lt hdy_lt]
        ring
      omega
    pt_mod := by
      have h1 := hinv.pt_mod
      have h2 := hinv.step_mod
      have hsub : (((y - dy : ℕ) : ℤ) + ((k + dk : ℕ) : ℤ) * (dyInit : ℤ)) =
          ((y : ℤ) + (k : ℤ) * (dyInit : ℤ)) + ((dk : ℤ) * (dyInit : ℤ) - (dy : ℤ)) := by
        rw [Nat.cast_sub (Nat.le_of_lt hdy_lt), Nat.cast_add]
        ring
      rw [hsub]
      have hzero : ((dk : ℤ) * (dyInit : ℤ) - (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
        have := h2.sub_right (dy : ℤ)
        simpa using this
      simpa using h1.add hzero
    step_mod := hinv.step_mod
  }
  refine ⟨hinv', fun y' k' hmod hy' hk' ↦ ?_⟩
  rcases unimodular_decomp hinv hmod with ⟨α, β, hy'_eq, hk'_eq, hα_eq, _⟩
  have hα_pos : 1 ≤ α := by
    have hpos : 0 < α * (ymax : ℤ) := by
      rw [hα_eq]
      have h1 : (0 : ℤ) ≤ (y' : ℤ) * (dk : ℤ) := by positivity
      have h2 : (0 : ℤ) < (dy : ℤ) * (k' : ℤ) :=
        mul_pos (Nat.cast_pos.mpr hdy_pos) (Nat.cast_pos.mpr hk')
      linarith
    have hα_gt : 0 < α := pos_of_mul_pos_left hpos (Nat.cast_nonneg ymax)
    omega
  have hβ_pos : 1 ≤ β := by
    by_contra hle
    have hβ_le : β ≤ 0 := by omega
    have h1 : (y : ℤ) ≤ α * (y : ℤ) := by
      nlinarith [hinv.y_pos]
    have h2 : 0 ≤ -β * (dy : ℤ) := by nlinarith
    have : (y : ℤ) ≤ (y' : ℤ) := by linarith
    have : y ≤ y' := by exact_mod_cast this
    omega
  have hk'_ge : k + dk ≤ k' := by
    have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hinv.k_pos
    have hdk_pos : (0 : ℤ) < (dk : ℤ) := Nat.cast_pos.mpr hinv.dk_pos
    have : (k : ℤ) + (dk : ℤ) ≤ (k' : ℤ) := by nlinarith
    exact_mod_cast this
  refine ⟨hk'_ge, fun hk'_eq_nat ↦ ?_⟩
  have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hinv.k_pos
  have hdk_pos : (0 : ℤ) < (dk : ℤ) := Nat.cast_pos.mpr hinv.dk_pos
  have hk'_eqZ : (k' : ℤ) = (k : ℤ) + (dk : ℤ) := by exact_mod_cast hk'_eq_nat
  have hα1 : α = 1 := by nlinarith
  have hβ1 : β = 1 := by nlinarith
  have : (y' : ℤ) = (y : ℤ) - (dy : ℤ) := by rw [hy'_eq, hα1, hβ1]; ring
  have : (y' : ℤ) = ((y - dy : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hdy_lt)]
    exact this
  exact_mod_cast this

/-- Outer-loop step preserves `SlopesInv` and strictly decreases `dy` when `0 < y ≤ dy`. -/
private theorem slopes_outer_step_inv {ymax dyInit y k dy dk : ℕ}
    (hinv : SlopesInv ymax dyInit y k dy dk) :
    SlopesInv ymax dyInit y k (dy % y) ((dy / y) * k + dk) := by
  have hy_pos := hinv.y_pos
  set f := dy / y
  have hdiv : dy = y * f + dy % y := (Nat.div_add_mod dy y).symm
  refine {
    y_pos := hy_pos
    y_lt := hinv.y_lt
    k_pos := hinv.k_pos
    dk_pos := by have := hinv.dk_pos; omega
    det_eq := by
      have hdet := hinv.det_eq
      calc y * (f * k + dk) + (dy % y) * k
          = y * dk + (y * f + dy % y) * k := by ring
        _ = y * dk + dy * k := by rw [← hdiv]
        _ = ymax := hdet
    pt_mod := hinv.pt_mod
    step_mod := by
      have h1 := Int.ModEq.mul_left (f : ℤ) hinv.pt_mod
      have h2 := hinv.step_mod
      have hadd := h2.add h1
      have hdivZ : (dy : ℤ) = (y : ℤ) * (f : ℤ) + ((dy % y : ℕ) : ℤ) := by exact_mod_cast hdiv
      have hident :
          (((f * k + dk : ℕ) : ℤ) * (dyInit : ℤ)) =
            ((dk : ℤ) * (dyInit : ℤ) + (f : ℤ) * ((y : ℤ) + (k : ℤ) * (dyInit : ℤ))) -
              (f : ℤ) * (y : ℤ) := by
        push_cast
        ring
      rw [hident]
      have hsub := hadd.sub_right ((f : ℤ) * (y : ℤ))
      have hrhs : (dy : ℤ) + (f : ℤ) * 0 - (f : ℤ) * (y : ℤ) = ((dy % y : ℕ) : ℤ) := by
        linarith
      rwa [hrhs] at hsub
  }

/-- Termination lemma: when `dy = 0`, no lattice point `(y', k')` has `0 < y' < y`. -/
private theorem slopes_no_interior_when_dy_zero {ymax dyInit y k dk : ℕ}
    (hinv : SlopesInv ymax dyInit y k 0 dk) {y' k' : ℕ}
    (hmod : ((y' : ℤ) + (k' : ℤ) * (dyInit : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)])
    (hy'_pos : 0 < y') (hy'_lt : y' < y) : False := by
  rcases unimodular_decomp hinv hmod with ⟨α, β, hy'_eq, _, _, _⟩
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hy'_eq
  have hy_pos : (0 : ℤ) < (y : ℤ) := Nat.cast_pos.mpr hinv.y_pos
  have hy'_posZ : (0 : ℤ) < (y' : ℤ) := Nat.cast_pos.mpr hy'_pos
  have hy'_ltZ : (y' : ℤ) < (y : ℤ) := Nat.cast_lt.mpr hy'_lt
  have hα_pos : 0 < α := pos_of_mul_pos_left (hy'_eq ▸ hy'_posZ) (le_of_lt hy_pos)
  have hα_ge : 1 ≤ α := by omega
  nlinarith

/-- Specification of `slopesInner`: emits precisely the Pareto-minimal solutions with
`finalY ≤ y' < y`, ordered by strictly increasing `z` and strictly decreasing `y`, and returns
`(finalY, finalZ)` satisfying `SlopesInv` with `0 < finalY ≤ dy`. -/
private theorem slopesInner_spec {a b c : ℕ} (ha : 0 < a) :
    ∀ (y k dy dk : ℕ),
      let gb := Nat.gcd a b
      let G := Nat.gcd gb c
      let ymax := a / gb
      let dz := gb / G
      let dyInit := ((((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ)).toNat
      SlopesInv ymax dyInit y k dy dk → 0 < dy →
      (∀ t : ℕ × ℕ × ℕ, IsMinimalHom3Sol a b c t → t.2.1 < y → k * dz < t.2.2) →
      let res := slopesInner a b c y (k * dz) dy (dk * dz)
      ∃ kFinal : ℕ,
        res.2.2 = kFinal * dz ∧
        res.2.1 ≤ dy ∧
        SlopesInv ymax dyInit res.2.1 kFinal dy dk ∧
        (∀ t ∈ res.1, k * dz < t.2.2 ∧ t.2.2 ≤ kFinal * dz ∧ res.2.1 ≤ t.2.1 ∧ t.2.1 < y) ∧
        (res.1.Pairwise fun t₁ t₂ ↦ t₁.2.2 < t₂.2.2 ∧ t₂.2.1 < t₁.2.1) ∧
        (∀ t : ℕ × ℕ × ℕ, t ∈ res.1 ↔ IsMinimalHom3Sol a b c t ∧ res.2.1 ≤ t.2.1 ∧ t.2.1 < y) ∧
        (∀ t : ℕ × ℕ × ℕ, IsMinimalHom3Sol a b c t → t.2.1 < res.2.1 → kFinal * dz < t.2.2) := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro k dy dk gb G ymax dz dyInit hinv hdy_pos hprev_z
    have hgb_pos : 0 < gb := Nat.gcd_pos_of_pos_left b ha
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left c hgb_pos
    have hdz_pos : 0 < dz := Nat.div_pos (Nat.le_of_dvd hgb_pos (Nat.gcd_dvd_left gb c)) hG_pos
    rw [slopesInner]
    by_cases hlt : dy < y
    · have hcond : 0 < dy ∧ dy < y := ⟨hdy_pos, hlt⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      dsimp only
      rcases slopes_next_minimal_of_gt hinv hdy_pos hlt with ⟨hinv1, hnext⟩
      set y₁ := y - dy
      set k₁ := k + dk
      have hz₁_eq : k * dz + dk * dz = k₁ * dz := by dsimp only [k₁]; ring
      rw [hz₁_eq]
      have hdvd₁ : a ∣ b * y₁ + c * (k₁ * dz) :=
        (dvd_iff_reduced ha y₁ (k₁ * dz)).mpr ⟨k₁, rfl, hinv1.pt_mod⟩
      set x₁ := (b * y₁ + c * (k₁ * dz)) / a
      have hx₁_eq : a * x₁ = b * y₁ + c * (k₁ * dz) := Nat.mul_div_cancel' hdvd₁
      have hpt_min : IsMinimalHom3Sol a b c (x₁, y₁, k₁ * dz) := by
        rw [isMinimalHom3Sol_iff_paretoMinimal2D ha, isParetoMinimal2D_iff]
        refine ⟨hx₁_eq, hdvd₁, Or.inl (Nat.ne_of_gt hinv1.y_pos),
          fun y' z' hdvd' hyz' hyle hzle ↦ ?_⟩
        rcases (dvd_iff_reduced ha y' z').mp hdvd' with ⟨k', rfl, hmod'⟩
        have hk'_pos : 0 < k' := by
          by_contra hk'0
          have hk'z : k' = 0 := Nat.le_zero.mp (le_of_not_gt hk'0)
          subst hk'z
          simp only [Nat.cast_zero, zero_mul, add_zero, Int.modEq_zero_iff_dvd] at hmod'
          have hymax_dvd : ymax ∣ y' := by exact_mod_cast hmod'
          have hy'_pos : 0 < y' := by
            rcases hyz' with hy' | hz'
            · exact Nat.pos_of_ne_zero hy'
            · simp at hz'
          have hy'_ge : ymax ≤ y' := Nat.le_of_dvd hy'_pos hymax_dvd
          have := hinv1.y_lt
          omega
        have hk'_le : k' ≤ k₁ := Nat.le_of_mul_le_mul_right hzle hdz_pos
        have hstep := hnext y' k' hmod' (lt_of_le_of_lt hyle (by omega)) hk'_pos
        have hk'_eq : k' = k₁ := le_antisymm hk'_le hstep.1
        exact ⟨hstep.2 hk'_eq, by rw [hk'_eq]⟩
      have hnext_z : ∀ t : ℕ × ℕ × ℕ, IsMinimalHom3Sol a b c t → t.2.1 < y₁ → k₁ * dz < t.2.2 := by
        intro ⟨x', y', z'⟩ hmin' hy'_lt
        dsimp only at hy'_lt ⊢
        have hpar := ((isMinimalHom3Sol_iff_paretoMinimal2D ha x' y' z').mp hmin').2
        rcases (isParetoMinimal2D_iff a b c y' z').mp hpar with ⟨hdvd', hyz', _⟩
        rcases (dvd_iff_reduced ha y' z').mp hdvd' with ⟨k', rfl, hmod'⟩
        have hk'_pos : 0 < k' := by
          by_contra hk'0
          have hk'z : k' = 0 := Nat.le_zero.mp (le_of_not_gt hk'0)
          subst hk'z
          simp only [Nat.cast_zero, zero_mul, add_zero, Int.modEq_zero_iff_dvd] at hmod'
          have hymax_dvd : ymax ∣ y' := by exact_mod_cast hmod'
          have hy'_pos : 0 < y' := by
            rcases hyz' with hy' | hz'
            · exact Nat.pos_of_ne_zero hy'
            · simp at hz'
          have hy'_ge : ymax ≤ y' := Nat.le_of_dvd hy'_pos hymax_dvd
          have := hinv1.y_lt
          omega
        have hstep := hnext y' k' hmod' (lt_trans hy'_lt (by omega)) hk'_pos
        have hk'_gt : k₁ < k' := by
          rcases Nat.lt_or_eq_of_le hstep.1 with h | heq
          · exact h
          · have := hstep.2 heq.symm
            omega
        exact Nat.mul_lt_mul_of_pos_right hk'_gt hdz_pos
      rcases ih y₁ (by omega) k₁ dy dk hinv1 hdy_pos hnext_z with
        ⟨kFinal, hkF_z, hyF_le, hinvF, hbounds, hpw, hmem, htail_z⟩
      have hk_lt_k₁ : k * dz < k₁ * dz := by
        have := hinv.dk_pos
        exact Nat.mul_lt_mul_of_pos_right (by omega) hdz_pos
      have hmono := slopesInner_mono a b c y₁ (k₁ * dz) dy (dk * dz)
      have hyF_le_y₁ : (slopesInner a b c y₁ (k₁ * dz) dy (dk * dz)).2.1 ≤ y₁ := hmono.1
      have hk₁_le_kF : k₁ * dz ≤ kFinal * dz := hkF_z ▸ hmono.2
      refine ⟨kFinal, hkF_z, hyF_le, hinvF, ?_, ?_, ?_, htail_z⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact ⟨hk_lt_k₁, hk₁_le_kF, hyF_le_y₁, Nat.sub_lt hinv.y_pos hdy_pos⟩
        · have hb' := hbounds t ht'
          exact ⟨lt_trans hk_lt_k₁ hb'.1, hb'.2.1, hb'.2.2.1,
            lt_trans hb'.2.2.2 (Nat.sub_lt hinv.y_pos hdy_pos)⟩
      · rw [List.pairwise_cons]
        refine ⟨fun t ht ↦ ?_, hpw⟩
        have hb' := hbounds t ht
        exact ⟨hb'.1, hb'.2.2.2⟩
      · intro t
        rw [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨hmin, hlo, hhi⟩)
          · exact ⟨hpt_min, hyF_le_y₁, Nat.sub_lt hinv.y_pos hdy_pos⟩
          · exact ⟨hmin, hlo, lt_trans hhi (Nat.sub_lt hinv.y_pos hdy_pos)⟩
        · rintro ⟨hmin, hlo, hhi⟩
          by_cases hty : t.2.1 < y₁
          · exact Or.inr ⟨hmin, hlo, hty⟩
          · left
            rcases t with ⟨xt, yt, zt⟩
            dsimp only at hlo hhi hty
            have hpar := ((isMinimalHom3Sol_iff_paretoMinimal2D ha xt yt zt).mp hmin).2
            rcases (isParetoMinimal2D_iff a b c yt zt).mp hpar with ⟨hdvd_t, _, hmin_t⟩
            have hxt_eq := ((isMinimalHom3Sol_iff_paretoMinimal2D ha xt yt zt).mp hmin).1
            rcases (dvd_iff_reduced ha yt zt).mp hdvd_t with ⟨kt, rfl, hmod_t⟩
            have hkt_pos : 0 < kt := by
              have hzt_gt : k * dz < kt * dz := hprev_z (xt, yt, kt * dz) hmin hhi
              have hlt_k : k < kt := Nat.lt_of_mul_lt_mul_right hzt_gt
              omega
            have hstep := hnext yt kt hmod_t hhi hkt_pos
            have hy₁_le : y₁ ≤ yt := le_of_not_gt hty
            have hk₁_le : k₁ * dz ≤ kt * dz := Nat.mul_le_mul_right dz hstep.1
            rcases hmin_t y₁ (k₁ * dz) hdvd₁ (Or.inl (Nat.ne_of_gt hinv1.y_pos)) hy₁_le hk₁_le with
              ⟨hy_eq, hz_eq⟩
            have hx_eq : x₁ = xt := by
              have : a * x₁ = a * xt := by rw [hx₁_eq, hxt_eq, hy_eq, hz_eq]
              exact Nat.eq_of_mul_eq_mul_left ha this
            exact Prod.ext hx_eq.symm (Prod.ext hy_eq.symm hz_eq.symm)
    · have hnot : ¬(0 < dy ∧ dy < y) := fun h ↦ hlt h.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      refine ⟨k, rfl, le_of_not_gt hlt, hinv, by simp, List.Pairwise.nil, ?_, hprev_z⟩
      intro t
      simp only [List.not_mem_nil, false_iff, not_and]
      intro _ hlo hhi
      omega

/-- Specification of `slopesOuter`: emits precisely all minimal solutions `(x', y', z')` with
`0 < y' < y`, ordered by strictly increasing `z'` and strictly decreasing `y'`. -/
private theorem slopesOuter_spec {a b c : ℕ} (ha : 0 < a) :
    ∀ (dy y k dk : ℕ),
      let gb := Nat.gcd a b
      let G := Nat.gcd gb c
      let ymax := a / gb
      let dz := gb / G
      let dyInit := ((((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ)).toNat
      SlopesInv ymax dyInit y k dy dk →
      (∀ t : ℕ × ℕ × ℕ, IsMinimalHom3Sol a b c t → t.2.1 < y → k * dz < t.2.2) →
      let out := slopesOuter a b c y (k * dz) dy (dk * dz)
      (∀ t ∈ out, k * dz < t.2.2 ∧ 0 < t.2.1 ∧ t.2.1 < y) ∧
        (out.Pairwise fun t₁ t₂ ↦ t₁.2.2 < t₂.2.2 ∧ t₂.2.1 < t₁.2.1) ∧
        (∀ t : ℕ × ℕ × ℕ, t ∈ out ↔ IsMinimalHom3Sol a b c t ∧ 0 < t.2.1 ∧ t.2.1 < y) := by
  intro dy
  induction dy using Nat.strong_induction_on with
  | ind dy ih =>
    intro y k dk gb G ymax dz dyInit hinv hprev_z
    rw [slopesOuter]
    by_cases hdy0 : dy = 0
    · subst hdy0
      have hnot : ¬(0 < 0 ∧ 0 < y) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      refine ⟨by simp, List.Pairwise.nil, fun ⟨xt, yt, zt⟩ ↦ ?_⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hmin hy_pos hy_lt
      have hpar := ((isMinimalHom3Sol_iff_paretoMinimal2D ha xt yt zt).mp hmin).2
      have hdvd := ((isParetoMinimal2D_iff a b c yt zt).mp hpar).1
      rcases (dvd_iff_reduced ha yt zt).mp hdvd with ⟨kt, _, hmod⟩
      exact slopes_no_interior_when_dy_zero hinv hmod hy_pos hy_lt
    · have hdy_pos : 0 < dy := Nat.pos_of_ne_zero hdy0
      have hcond : 0 < dy ∧ 0 < y := ⟨hdy_pos, hinv.y_pos⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      dsimp only
      rcases slopesInner_spec ha y k dy dk hinv hdy_pos hprev_z with
        ⟨kF, hkF_z, hyF_le, hinvF, hbounds, hpw, hmem, htail_z⟩
      set res := slopesInner a b c y (k * dz) dy (dk * dz)
      have hmono := slopesInner_mono a b c y (k * dz) dy (dk * dz)
      have hyF_le_y : res.2.1 ≤ y := hmono.1
      have hk_le_kF : k * dz ≤ kF * dz := hkF_z ▸ hmono.2
      have hyF_pos : 0 < res.2.1 := hinvF.y_pos
      have hdy'_lt : dy % res.2.1 < dy :=
        lt_of_lt_of_le (Nat.mod_lt dy hyF_pos) hyF_le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hyF_pos h,
        ite_eq_left_iff.mpr fun h ↦ absurd hdy'_lt h]
      have hinv_next : SlopesInv ymax dyInit res.2.1 kF (dy % res.2.1) ((dy / res.2.1) * kF + dk) :=
        slopes_outer_step_inv hinvF
      have hdz'_eq : (dy / res.2.1) * res.2.2 + dk * dz = ((dy / res.2.1) * kF + dk) * dz := by
        rw [hkF_z]
        ring
      rw [hdz'_eq, hkF_z]
      rcases ih (dy % res.2.1) hdy'_lt res.2.1 kF ((dy / res.2.1) * kF + dk) hinv_next htail_z with
        ⟨hbounds', hpw', hmem'⟩
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · have hb1 := hbounds t h1
          exact ⟨hb1.1, lt_of_lt_of_le hyF_pos hb1.2.2.1, hb1.2.2.2⟩
        · have hb2 := hbounds' t h2
          exact ⟨lt_of_le_of_lt hk_le_kF hb2.1, hb2.2.1, lt_of_lt_of_le hb2.2.2 hyF_le_y⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, hpw', fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        have hb1 := hbounds t₁ ht₁
        have hb2 := hbounds' t₂ ht₂
        exact ⟨lt_of_le_of_lt hb1.2.1 hb2.1, lt_of_lt_of_le hb2.2.2 hb1.2.2.1⟩
      · intro t
        rw [List.mem_append, hmem, hmem']
        constructor
        · rintro (⟨hmin, hlo, hhi⟩ | ⟨hmin, hlo, hhi⟩)
          · exact ⟨hmin, lt_of_lt_of_le hyF_pos hlo, hhi⟩
          · exact ⟨hmin, hlo, lt_of_lt_of_le hhi hyF_le_y⟩
        · rintro ⟨hmin, hlo, hhi⟩
          by_cases hty : t.2.1 < res.2.1
          · exact Or.inr ⟨hmin, hlo, hty⟩
          · exact Or.inl ⟨hmin, le_of_not_gt hty, hhi⟩

/-- Boundary minimal solution `(b / gcd(a, b), a / gcd(a, b), 0)`. -/
private theorem isMinimalHom3Sol_left_endpoint {a b c : ℕ} (ha : 0 < a) :
    IsMinimalHom3Sol a b c (b / Nat.gcd a b, a / Nat.gcd a b, 0) := by
  set gb := Nat.gcd a b
  have hgb_pos : 0 < gb := Nat.gcd_pos_of_pos_left b ha
  have ha_eq : gb * (a / gb) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : gb * (b / gb) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hymax_pos : 0 < a / gb := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hgb_pos
  have heq : a * (b / gb) = b * (a / gb) + c * 0 := by
    calc a * (b / gb) = (gb * (a / gb)) * (b / gb) := by rw [ha_eq]
      _ = (gb * (b / gb)) * (a / gb) + c * 0 := by ring
      _ = b * (a / gb) + c * 0 := by rw [hb_eq]
  rw [isMinimalHom3Sol_iff_paretoMinimal2D ha, isParetoMinimal2D_iff]
  refine ⟨heq, ⟨b / gb, heq.symm⟩, Or.inl (Nat.ne_of_gt hymax_pos),
    fun y' z' hdvd' hyz' hyle hzle ↦ ?_⟩
  have hz'0 : z' = 0 := Nat.le_zero.mp hzle
  subst hz'0
  simp only [mul_zero, add_zero] at hdvd'
  have hy'_pos : 0 < y' := by
    rcases hyz' with h | h
    · exact Nat.pos_of_ne_zero h
    · exact absurd rfl h
  have hdvd_y : a / gb ∣ y' := by
    rw [← ha_eq, ← hb_eq, mul_assoc, mul_dvd_mul_iff_left (Nat.ne_of_gt hgb_pos)] at hdvd'
    exact (Nat.coprime_div_gcd_div_gcd hgb_pos).dvd_of_dvd_mul_left hdvd'
  exact ⟨le_antisymm hyle (Nat.le_of_dvd hy'_pos hdvd_y), rfl⟩

/-- Boundary minimal solution `(c / gcd(a, c), 0, a / gcd(a, c))`. -/
private theorem isMinimalHom3Sol_right_endpoint {a b c : ℕ} (ha : 0 < a) :
    IsMinimalHom3Sol a b c (c / Nat.gcd a c, 0, a / Nat.gcd a c) := by
  set gc := Nat.gcd a c
  have hgc_pos : 0 < gc := Nat.gcd_pos_of_pos_left c ha
  have ha_eq : gc * (a / gc) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have hc_eq : gc * (c / gc) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have hzmax_pos : 0 < a / gc := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a c)) hgc_pos
  have heq : a * (c / gc) = b * 0 + c * (a / gc) := by
    calc a * (c / gc) = (gc * (a / gc)) * (c / gc) := by rw [ha_eq]
      _ = b * 0 + (gc * (c / gc)) * (a / gc) := by ring
      _ = b * 0 + c * (a / gc) := by rw [hc_eq]
  rw [isMinimalHom3Sol_iff_paretoMinimal2D ha, isParetoMinimal2D_iff]
  refine ⟨heq, ⟨c / gc, heq.symm⟩, Or.inr (Nat.ne_of_gt hzmax_pos),
    fun y' z' hdvd' hyz' hyle hzle ↦ ?_⟩
  have hy'0 : y' = 0 := Nat.le_zero.mp hyle
  subst hy'0
  simp only [mul_zero, zero_add] at hdvd'
  have hz'_pos : 0 < z' := by
    rcases hyz' with h | h
    · exact absurd rfl h
    · exact Nat.pos_of_ne_zero h
  have hdvd_z : a / gc ∣ z' := by
    rw [← ha_eq, ← hc_eq, mul_assoc, mul_dvd_mul_iff_left (Nat.ne_of_gt hgc_pos)] at hdvd'
    exact (Nat.coprime_div_gcd_div_gcd hgc_pos).dvd_of_dvd_mul_left hdvd'
  exact ⟨rfl, le_antisymm hzle (Nat.le_of_dvd hz'_pos hdvd_z)⟩

/-- Any minimal solution of `a x = b y + c z` has `y ≤ a / gcd(a, b)` (with equality only at
the left endpoint) and `z ≤ a / gcd(a, c)` (with equality only at the right endpoint). -/
private theorem minimalHom3Sol_bounds {a b c x y z : ℕ}
    (ha : 0 < a) (hmin : IsMinimalHom3Sol a b c (x, y, z)) :
    (y = a / Nat.gcd a b ∧ x = b / Nat.gcd a b ∧ z = 0) ∨
      (y = 0 ∧ x = c / Nat.gcd a c ∧ z = a / Nat.gcd a c) ∨
      (0 < y ∧ y < a / Nat.gcd a b ∧ 0 < z ∧ z < a / Nat.gcd a c) := by
  have hleft := isMinimalHom3Sol_left_endpoint (b := b) (c := c) ha
  have hright := isMinimalHom3Sol_right_endpoint (b := b) (c := c) ha
  have hpar := ((isMinimalHom3Sol_iff_paretoMinimal2D ha x y z).mp hmin).2
  have heq := ((isMinimalHom3Sol_iff_paretoMinimal2D ha x y z).mp hmin).1
  have hpar_min := ((isParetoMinimal2D_iff a b c y z).mp hpar).2.2
  have hleft_par := ((isMinimalHom3Sol_iff_paretoMinimal2D ha _ _ _).mp hleft).2
  have hright_par := ((isMinimalHom3Sol_iff_paretoMinimal2D ha _ _ _).mp hright).2
  by_cases hy_ge : a / Nat.gcd a b ≤ y
  · left
    rcases hpar_min (a / Nat.gcd a b) 0
      ((isParetoMinimal2D_iff ..).mp hleft_par).1
      ((isParetoMinimal2D_iff ..).mp hleft_par).2.1
      hy_ge (Nat.zero_le z) with ⟨hy_eq, hz_eq⟩
    have hx_eq : x = b / Nat.gcd a b := by
      have h1 := ((isMinimalHom3Sol_iff_paretoMinimal2D ha _ _ _).mp hleft).1
      have : a * x = a * (b / Nat.gcd a b) := by rw [heq, h1, hy_eq, hz_eq]
      exact Nat.eq_of_mul_eq_mul_left ha this
    exact ⟨hy_eq.symm, hx_eq, hz_eq.symm⟩
  · by_cases hy0 : y = 0
    · right; left
      have hz_ge : a / Nat.gcd a c ≤ z := by
        have hdvd := ((isParetoMinimal2D_iff ..).mp hpar).1
        have hyz := ((isParetoMinimal2D_iff ..).mp hpar).2.1
        rw [hy0, mul_zero, zero_add] at hdvd
        have hz_pos : 0 < z := by
          rcases hyz with h | h
          · exact absurd hy0 h
          · exact Nat.pos_of_ne_zero h
        set gc := Nat.gcd a c
        have hgc_pos : 0 < gc := Nat.gcd_pos_of_pos_left c ha
        have ha_eq : gc * (a / gc) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
        have hc_eq : gc * (c / gc) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
        rw [← ha_eq, ← hc_eq, mul_assoc, mul_dvd_mul_iff_left (Nat.ne_of_gt hgc_pos)] at hdvd
        exact Nat.le_of_dvd hz_pos ((Nat.coprime_div_gcd_div_gcd hgc_pos).dvd_of_dvd_mul_left hdvd)
      rcases hpar_min 0 (a / Nat.gcd a c)
        ((isParetoMinimal2D_iff ..).mp hright_par).1
        ((isParetoMinimal2D_iff ..).mp hright_par).2.1
        (by omega) hz_ge with ⟨_, hz_eq⟩
      have hx_eq : x = c / Nat.gcd a c := by
        have h1 := ((isMinimalHom3Sol_iff_paretoMinimal2D ha _ _ _).mp hright).1
        have : a * x = a * (c / Nat.gcd a c) := by rw [heq, h1, hy0, hz_eq]
        exact Nat.eq_of_mul_eq_mul_left ha this
      exact ⟨hy0, hx_eq, hz_eq.symm⟩
    · right; right
      have hz_lt : z < a / Nat.gcd a c := by
        by_contra hz_ge
        rcases hpar_min 0 (a / Nat.gcd a c)
          ((isParetoMinimal2D_iff ..).mp hright_par).1
          ((isParetoMinimal2D_iff ..).mp hright_par).2.1
          (Nat.zero_le y) (le_of_not_gt hz_ge) with ⟨hy_eq, _⟩
        exact hy0 hy_eq.symm
      have hz_pos : 0 < z := by
        by_contra hz0
        have hz_eq0 : z = 0 := Nat.le_zero.mp (le_of_not_gt hz0)
        have hdvd := ((isParetoMinimal2D_iff ..).mp hpar).1
        rw [hz_eq0, mul_zero, add_zero] at hdvd
        set gb := Nat.gcd a b
        have hgb_pos : 0 < gb := Nat.gcd_pos_of_pos_left b ha
        have ha_eq : gb * (a / gb) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
        have hb_eq : gb * (b / gb) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
        rw [← ha_eq, ← hb_eq, mul_assoc, mul_dvd_mul_iff_left (Nat.ne_of_gt hgb_pos)] at hdvd
        have hy_ge' : a / gb ≤ y :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hy0)
            ((Nat.coprime_div_gcd_div_gcd hgb_pos).dvd_of_dvd_mul_left hdvd)
        exact hy_ge hy_ge'
      exact ⟨Nat.pos_of_ne_zero hy0, lt_of_not_ge hy_ge, hz_pos, hz_lt⟩

/-- Full combined correctness theorem for `slopesAlg`: exact membership, strict `z`-increasing /
`y`-decreasing order, and `Nodup`. -/
private theorem slopesAlg_spec {a b c : ℕ} (ha : 0 < a) :
    ((slopesAlg a b c).Pairwise fun t₁ t₂ ↦ t₁.2.2 < t₂.2.2 ∧ t₂.2.1 < t₁.2.1) ∧
      ∀ t : ℕ × ℕ × ℕ, t ∈ slopesAlg a b c ↔ IsMinimalHom3Sol a b c t := by
  rw [slopesAlg]
  dsimp only
  set gb := Nat.gcd a b
  set gc := Nat.gcd a c
  set G := Nat.gcd gb c
  set ymax := a / gb
  set zmax := a / gc
  set dz := gb / G
  set dy := ((((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ)).toNat
  have hgb_pos : 0 < gb := Nat.gcd_pos_of_pos_left b ha
  have hgc_pos : 0 < gc := Nat.gcd_pos_of_pos_left c ha
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left c hgb_pos
  have hymax_pos : 0 < ymax := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hgb_pos
  have hzmax_pos : 0 < zmax := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a c)) hgc_pos
  have hdz_pos : 0 < dz := Nat.div_pos (Nat.le_of_dvd hgb_pos (Nat.gcd_dvd_left gb c)) hG_pos
  have hdy_lt : dy < ymax := by
    have hlt : (((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ) < (ymax : ℤ) :=
      Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hymax_pos)
    have hnn : 0 ≤ (((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ) :=
      Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hymax_pos))
    omega
  have hleft := isMinimalHom3Sol_left_endpoint (b := b) (c := c) ha
  have hright := isMinimalHom3Sol_right_endpoint (b := b) (c := c) ha
  by_cases hdy0 : dy = 0
  · simp only [hdy0, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun t ht ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp ht]
      exact ⟨hzmax_pos, hymax_pos⟩
    · intro ⟨xt, yt, zt⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h)
        · exact h ▸ hleft
        · exact h ▸ hright
      · intro hmin
        rcases minimalHom3Sol_bounds ha hmin with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hy_pos, hy_lt, _, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have hpar := ((isMinimalHom3Sol_iff_paretoMinimal2D ha xt yt zt).mp hmin).2
          have hdvd := ((isParetoMinimal2D_iff a b c yt zt).mp hpar).1
          rcases (dvd_iff_reduced ha yt zt).mp hdvd with ⟨kt, _, hmod⟩
          change ((yt : ℤ) + (kt : ℤ) * (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] at hmod
          rw [hdy0] at hmod
          simp only [Nat.cast_zero, mul_zero, add_zero, Int.modEq_zero_iff_dvd] at hmod
          have hymax_dvd : ymax ∣ yt := by exact_mod_cast hmod
          have hle := Nat.le_of_dvd hy_pos hymax_dvd
          have hymax_def : a / Nat.gcd a b = ymax := rfl
          omega
  · simp only [hdy0, ↓reduceIte]
    have hdy_pos : 0 < dy := Nat.pos_of_ne_zero hdy0
    set y₀ := ymax - dy
    have hinv₀ : SlopesInv ymax dy y₀ 1 dy 1 := {
      y_pos := by omega
      y_lt := by omega
      k_pos := Nat.succ_pos 0
      dk_pos := Nat.succ_pos 0
      det_eq := by omega
      pt_mod := by
        rw [Int.modEq_zero_iff_dvd]
        refine ⟨1, ?_⟩
        rw [Nat.cast_sub (Nat.le_of_lt hdy_lt)]
        push_cast
        ring
      step_mod := by simp [Int.ModEq.refl]
    }
    have hdvd₀ : a ∣ b * y₀ + c * dz :=
      (dvd_iff_reduced ha y₀ dz).mpr ⟨1, (one_mul dz).symm, hinv₀.pt_mod⟩
    set x₀ := (b * y₀ + c * dz) / a
    have hx₀_eq : a * x₀ = b * y₀ + c * dz := Nat.mul_div_cancel' hdvd₀
    have hpt₀_min : IsMinimalHom3Sol a b c (x₀, y₀, dz) := by
      rw [isMinimalHom3Sol_iff_paretoMinimal2D ha, isParetoMinimal2D_iff]
      refine ⟨hx₀_eq, hdvd₀, Or.inl (Nat.ne_of_gt hinv₀.y_pos),
        fun y' z' hdvd' hyz' hyle hzle ↦ ?_⟩
      rcases (dvd_iff_reduced ha y' z').mp hdvd' with ⟨k', rfl, hmod'⟩
      change ((y' : ℤ) + (k' : ℤ) * (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] at hmod'
      have hk'_pos : 0 < k' := by
        by_contra hk'0
        have hk'z : k' = 0 := Nat.le_zero.mp (le_of_not_gt hk'0)
        subst hk'z
        simp only [Nat.cast_zero, zero_mul, add_zero, Int.modEq_zero_iff_dvd] at hmod'
        have hymax_dvd : ymax ∣ y' := by exact_mod_cast hmod'
        have hy'_pos : 0 < y' := by
          rcases hyz' with h | h
          · exact Nat.pos_of_ne_zero h
          · simp at h
        have := Nat.le_of_dvd hy'_pos hymax_dvd
        omega
      have hk'_le : k' ≤ 1 := by
        have hmul : k' * dz ≤ 1 * dz := by simpa only [one_mul] using hzle
        exact Nat.le_of_mul_le_mul_right hmul hdz_pos
      have hk'1 : k' = 1 := le_antisymm hk'_le hk'_pos
      subst hk'1
      have hmod1 : ((y' : ℤ) + (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
        simpa only [Nat.cast_one, one_mul] using hmod'
      have h1 : ((y₀ : ℤ) + (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
        simpa only [Nat.cast_one, one_mul] using hinv₀.pt_mod
      have hdiff : ((y₀ : ℤ) - (y' : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
        have hsub := h1.sub hmod1
        have hid : ((y₀ : ℤ) + (dy : ℤ)) - ((y' : ℤ) + (dy : ℤ)) = (y₀ : ℤ) - (y' : ℤ) := by ring
        rw [hid, sub_self] at hsub
        exact hsub
      rw [Int.modEq_zero_iff_dvd] at hdiff
      have hnat_dvd : ymax ∣ y₀ - y' := by
        have hcast : ((y₀ - y' : ℕ) : ℤ) = (y₀ : ℤ) - (y' : ℤ) := Nat.cast_sub hyle
        rw [← hcast] at hdiff
        exact_mod_cast hdiff
      have hsub0 : y₀ - y' = 0 := by
        by_contra hne0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hnat_dvd
        omega
      exact ⟨by omega, one_mul dz⟩
    have hprev₀ : ∀ t : ℕ × ℕ × ℕ, IsMinimalHom3Sol a b c t → t.2.1 < y₀ → 1 * dz < t.2.2 := by
      intro ⟨xt, yt, zt⟩ hmin' hy'_lt
      dsimp only at hy'_lt ⊢
      have hpar := ((isMinimalHom3Sol_iff_paretoMinimal2D ha xt yt zt).mp hmin').2
      rcases (isParetoMinimal2D_iff a b c yt zt).mp hpar with ⟨hdvd', hyz', _⟩
      rcases (dvd_iff_reduced ha yt zt).mp hdvd' with ⟨kt, rfl, hmod'⟩
      change ((yt : ℤ) + (kt : ℤ) * (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] at hmod'
      have hkt_pos : 0 < kt := by
        by_contra h0
        have hk0 : kt = 0 := Nat.le_zero.mp (le_of_not_gt h0)
        subst hk0
        simp only [Nat.cast_zero, zero_mul, add_zero, Int.modEq_zero_iff_dvd] at hmod'
        have hymax_dvd : ymax ∣ yt := by exact_mod_cast hmod'
        have hy'_pos : 0 < yt := by
          rcases hyz' with h | h
          · exact Nat.pos_of_ne_zero h
          · simp at h
        have := Nat.le_of_dvd hy'_pos hymax_dvd
        omega
      have hkt_gt1 : 1 < kt := by
        by_contra hle
        have hkt1 : kt = 1 := by omega
        subst hkt1
        have hmod1 : ((yt : ℤ) + (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
          simpa only [Nat.cast_one, one_mul] using hmod'
        have h1 : ((y₀ : ℤ) + (dy : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
          simpa only [Nat.cast_one, one_mul] using hinv₀.pt_mod
        have hdiff : ((y₀ : ℤ) - (yt : ℤ)) ≡ 0 [ZMOD (ymax : ℤ)] := by
          have hsub := h1.sub hmod1
          have hid : ((y₀ : ℤ) + (dy : ℤ)) - ((yt : ℤ) + (dy : ℤ)) = (y₀ : ℤ) - (yt : ℤ) := by ring
          rw [hid, sub_self] at hsub
          exact hsub
        rw [Int.modEq_zero_iff_dvd] at hdiff
        have hnat_dvd : ymax ∣ y₀ - yt := by
          have hcast : ((y₀ - yt : ℕ) : ℤ) = (y₀ : ℤ) - (yt : ℤ) :=
            Nat.cast_sub (Nat.le_of_lt hy'_lt)
          rw [← hcast] at hdiff
          exact_mod_cast hdiff
        have := Nat.le_of_dvd (by omega) hnat_dvd
        omega
      exact Nat.mul_lt_mul_of_pos_right hkt_gt1 hdz_pos
    have hout := slopesOuter_spec ha dy y₀ 1 1 hinv₀ hprev₀
    simp only [one_mul] at hout
    rcases hout with ⟨hbounds, hpw_out, hmem_out⟩
    have hdz_lt_zmax : dz < zmax := by
      rcases minimalHom3Sol_bounds ha hpt₀_min with
        ⟨hy, _, _⟩ | ⟨hy, _, _⟩ | ⟨_, _, _, hz_lt⟩
      · omega
      · omega
      · exact hz_lt
    have hout_z_lt : ∀ t ∈ slopesOuter a b c y₀ dz dy dz, t.2.2 < zmax := by
      intro ⟨xt, yt, zt⟩ ht
      have hm := (hmem_out (xt, yt, zt)).mp ht
      dsimp only at hm ⊢
      rcases minimalHom3Sol_bounds ha hm.1 with
        ⟨hy, _, _⟩ | ⟨hy, _, _⟩ | ⟨_, _, _, hz_lt⟩
      · omega
      · omega
      · exact hz_lt
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨?_, hpw_out, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun t ht ↦ ?_, List.pairwise_singleton _ _⟩
          rw [List.mem_singleton.mp ht]
          exact ⟨hdz_pos, by dsimp only; omega⟩
        · intro t₁ ht₁ t₂ ht₂
          have hb₂ := hbounds t₂ ht₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₁
          rcases ht₁ with rfl | rfl
          · exact ⟨lt_trans hdz_pos hb₂.1, lt_trans hb₂.2.2 (by dsimp only; omega)⟩
          · exact ⟨hb₂.1, hb₂.2.2⟩
      · intro t₁ ht₁ t₂ ht₂
        rw [List.mem_singleton.mp ht₂]
        rcases List.mem_append.mp ht₁ with hpre | hout'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
          rcases hpre with rfl | rfl
          · exact ⟨hzmax_pos, hymax_pos⟩
          · exact ⟨hdz_lt_zmax, by dsimp only; omega⟩
        · exact ⟨hout_z_lt t₁ hout', (hbounds t₁ hout').2.1⟩
    · intro ⟨xt, yt, zt⟩
      rw [List.mem_append, List.mem_append, hmem_out]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (((h | h) | ⟨hmin, _, _⟩) | h)
        · exact h ▸ hleft
        · exact h ▸ hpt₀_min
        · exact hmin
        · exact h ▸ hright
      · intro hmin
        rcases minimalHom3Sol_bounds ha hmin with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hy_pos, hy_lt, hz_pos, _⟩
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inr rfl
        · by_cases hty : yt < y₀
          · exact Or.inl (Or.inr ⟨hmin, hy_pos, hty⟩)
          · refine Or.inl (Or.inl (Or.inr ?_))
            have hpar := ((isMinimalHom3Sol_iff_paretoMinimal2D ha xt yt zt).mp hmin).2
            have heq := ((isMinimalHom3Sol_iff_paretoMinimal2D ha xt yt zt).mp hmin).1
            rcases (isParetoMinimal2D_iff a b c yt zt).mp hpar with ⟨hdvd', _, hmin'⟩
            rcases (dvd_iff_reduced ha yt zt).mp hdvd' with ⟨kt, rfl, _⟩
            have hkt_pos : 0 < kt := Nat.pos_of_mul_pos_right hz_pos
            have hdz_le : dz ≤ kt * dz := Nat.le_mul_of_pos_left dz hkt_pos
            rcases hmin' y₀ dz hdvd₀ (Or.inl (Nat.ne_of_gt hinv₀.y_pos))
              (le_of_not_gt hty) hdz_le with ⟨hy_eq, hz_eq⟩
            have hx_eq : x₀ = xt := by
              have : a * x₀ = a * xt := by rw [hx₀_eq, heq, hy_eq, hz_eq]
              exact Nat.eq_of_mul_eq_mul_left ha this
            exact Prod.ext hx_eq.symm (Prod.ext hy_eq.symm hz_eq.symm)

/-- Soundness and completeness of the repaired Slopes algorithm `slopesAlg` (Figure 3,
`main.tex:344-359`): for all `a > 0` and `b, c : ℕ`,
`t ∈ slopesAlg a b c ↔ IsMinimalHom3Sol a b c t`. -/
theorem slopesAlg_mem_iff {a b c : ℕ} (ha : 0 < a) (t : ℕ × ℕ × ℕ) :
    t ∈ slopesAlg a b c ↔ IsMinimalHom3Sol a b c t :=
  (slopesAlg_spec ha).2 t

/-- Strict ordering of `slopesAlg` (`main.tex:322-326`): the minimal solutions emitted by
`slopesAlg` are strictly increasing in `z` and strictly decreasing in `y`. -/
theorem slopesAlg_pairwise_z_lt_y_gt {a b c : ℕ} (ha : 0 < a) :
    (slopesAlg a b c).Pairwise fun t₁ t₂ ↦ t₁.2.2 < t₂.2.2 ∧ t₂.2.1 < t₁.2.1 :=
  (slopesAlg_spec ha).1

/-- Duplicate-freeness of `slopesAlg`. -/
theorem slopesAlg_nodup {a b c : ℕ} (ha : 0 < a) :
    (slopesAlg a b c).Nodup :=
  (slopesAlg_pairwise_z_lt_y_gt ha).imp fun h heq ↦ by
    subst heq
    exact Nat.lt_irrefl _ h.1

/-- Agreement of all four algorithms studied in the paper (`lexAlg`, `lexAlgLambert`, `compAlg`,
`graphAlg`, and `slopesAlg`) on every positive 3-variable homogeneous equation
`a x = b y + c z`. -/
theorem four_algorithms_agree_hom3 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (t : ℕ × ℕ × ℕ) :
    (t ∈ slopesAlg a b c ↔ tripleToVec t ∈ lexAlg (hom3Weights a b c)) ∧
      (t ∈ slopesAlg a b c ↔ tripleToVec t ∈ lexAlgLambert (hom3Weights a b c)) ∧
      (t ∈ slopesAlg a b c ↔ tripleToVec t ∈ compAlg (hom3Weights a b c)) ∧
      (t ∈ slopesAlg a b c ↔ tripleToVec t ∈ graphAlg (hom3Weights a b c)) := by
  have hwnz : ∀ i : Fin 3, hom3Weights a b c i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hom3Weights] <;> omega
  rw [slopesAlg_mem_iff ha, lexAlg_mem_iff, lexAlgLambert_mem_iff,
    compAlg_mem_iff hwnz, graphAlg_mem_iff hwnz, isMinimalHom3Sol_iff]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

end SlopesAlgorithmAndCorrectness

section Section24FormalizationNotesAndWitnesses

/-- Counterexample to Figure 3 line 347's literal call `multiplier(b, a)` (`main.tex:347, 359`):
on `(a, b, c) = (5, 2, 3)`, evaluating `dy = (c * multiplier(b, a) / G) mod ymax` with
`multiplier(b, a) = Nat.gcdB 2 5` yields `(x, y, z) = (1, 2, 1)`, which is not even a solution
of `5 x = 2 y + 3 z` (`5 * 1 ≠ 2 * 2 + 3 * 1`). -/
theorem fig3_multiplier_arg_order_counterexample :
    let a := 5
    let b := 2
    let c := 3
    let gb := Nat.gcd a b
    let G := Nat.gcd gb c
    let ymax := a / gb
    let dz := gb / G
    let dyLit := ((((c / G : ℕ) : ℤ) * slopesMultiplier b a) % (ymax : ℤ)).toNat
    let yLit := ymax - dyLit
    let zLit := dz
    let xLit := (b * yLit + c * zLit) / a
    a * xLit ≠ b * yLit + c * zLit := by
  have hm : slopesMultiplier 2 5 = 1 := by
    rw [slopesMultiplier, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec (by decide)]
    norm_num
    rw [Nat.xgcdAux_rec (by decide)]
    norm_num
  dsimp only
  rw [hm]
  decide

/-- Counterexample to Figure 3 line 349's unconditional insertion of `((b*y+c*z)/a, y, z)`
(`main.tex:349`): even after repairing `multiplier(a, b)`, on `(a, b, c) = (6, 4, 3)` we obtain
`dy = 0`, `y = ymax = 3`, `z = dz = 2`, and `(3, 3, 2)` is NOT a minimal solution of
`6 x = 4 y + 3 z` because `(3, 3, 2) = (2, 3, 0) + (1, 0, 2)` where `(2, 3, 0)` and `(1, 0, 2)`
are minimal solutions. -/
theorem fig3_dy_zero_nonminimal_counterexample :
    let a := 6
    let b := 4
    let c := 3
    let gb := Nat.gcd a b
    let G := Nat.gcd gb c
    let ymax := a / gb
    let dz := gb / G
    let dy := ((((c / G : ℕ) : ℤ) * slopesMultiplier a b) % (ymax : ℤ)).toNat
    let y := ymax - dy
    let z := dz
    let x := (b * y + c * z) / a
    dy = 0 ∧ (x, y, z) = (3, 3, 2) ∧
      IsMinimalHom3Sol a b c (2, 3, 0) ∧
      IsMinimalHom3Sol a b c (1, 0, 2) ∧
      ¬IsMinimalHom3Sol a b c (x, y, z) := by
  have h1 : IsMinimalHom3Sol 6 4 3 (2, 3, 0) := by
    have := isMinimalHom3Sol_left_endpoint (a := 6) (b := 4) (c := 3) (by decide)
    simpa using this
  have h2 : IsMinimalHom3Sol 6 4 3 (1, 0, 2) := by
    have := isMinimalHom3Sol_right_endpoint (a := 6) (b := 4) (c := 3) (by decide)
    simpa using this
  have hnot : ¬IsMinimalHom3Sol 6 4 3 (3, 3, 2) := by
    intro hmin
    have hle : tripleToVec (2, 3, 0) ≤ tripleToVec (3, 3, 2) := by
      intro i; fin_cases i <;> decide
    have hEq := ((isMinimalHom3Sol_iff 6 4 3 (3, 3, 2)).mp hmin).eq_of_le
      ((isMinimalHom3Sol_iff 6 4 3 (2, 3, 0)).mp h1).isNonzero hle
    have h0 := congrFun hEq 0
    simp [tripleToVec] at h0
  have hdy : ((((3 / Nat.gcd (Nat.gcd 6 4) 3 : ℕ) : ℤ) * slopesMultiplier 6 4) %
      ((6 / Nat.gcd 6 4 : ℕ) : ℤ)).toNat = 0 := by
    have hcG : 3 / Nat.gcd (Nat.gcd 6 4) 3 = 3 := by decide
    have hym : 6 / Nat.gcd 6 4 = 3 := by decide
    rw [hcG, hym, Int.mul_emod_right]
    rfl
  have htriple :
      let dy := ((((3 / Nat.gcd (Nat.gcd 6 4) 3 : ℕ) : ℤ) * slopesMultiplier 6 4) %
        ((6 / Nat.gcd 6 4 : ℕ) : ℤ)).toNat
      let y := 6 / Nat.gcd 6 4 - dy
      let z := Nat.gcd 6 4 / Nat.gcd (Nat.gcd 6 4) 3
      ((4 * y + 3 * z) / 6, y, z) = (3, 3, 2) := by
    dsimp only
    rw [hdy]
    decide
  refine ⟨hdy, htriple, h1, h2, ?_⟩
  rw [htriple]
  exact hnot

/-- Signed weight vector of the 8-variable ACU-unification benchmark Equation (6) (`eqToSolve`,
`main.tex:477-479`):
`104 x_1 + 167 x_2 = 165 x_3 + 154 x_4 + 148 x_5 + 159 x_6 + 174 x_7 + 150 x_8`. -/
def eqToSolveWeights : Fin 8 → ℤ :=
  ![104, 167, -165, -154, -148, -159, -174, -150]

/-- Arithmetic uniqueness helper for `eqToSolve_minimalSolution_witness`. -/
private theorem eqToSolve_arith (a0 a1 a4 a5 a7 : ℕ)
    (h0 : a0 ≤ 1) (h1 : a1 ≤ 3) (h4 : a4 ≤ 2) (h5 : a5 ≤ 1) (h7 : a7 ≤ 1)
    (hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a4 ≠ 0 ∨ a5 ≠ 0 ∨ a7 ≠ 0)
    (heq : 104 * a0 + 167 * a1 = 148 * a4 + 159 * a5 + 150 * a7) :
    a0 = 1 ∧ a1 = 3 ∧ a4 = 2 ∧ a5 = 1 ∧ a7 = 1 := by
  have h1' : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
  have h4' : a4 = 0 ∨ a4 = 1 ∨ a4 = 2 := by omega
  rcases h1' with rfl | rfl | rfl | rfl <;> rcases h4' with rfl | rfl | rfl <;> omega

/-- Non-degenerate concrete minimal-solution witness for Equation (6) (`eqToSolve`,
`main.tex:477-479`): `![1, 3, 0, 0, 2, 1, 0, 1]` satisfies
`104 * 1 + 167 * 3 = 605 = 148 * 2 + 159 * 1 + 150 * 1` and is minimal. -/
theorem eqToSolve_minimalSolution_witness :
    IsMinimalSolution eqToSolveWeights ![1, 3, 0, 0, 2, 1, 0, 1] := by
  rw [isMinimalSolution_iff]
  refine ⟨IsNonzeroSolution.mk ((isWeightSolution_iff _ _).mpr ?_) ?_, ?_⟩
  · rw [defect_eq_sum, Fin.sum_univ_eight]
    rfl
  · intro h
    have h0 : (1 : ℕ) = 0 := congrFun h 0
    exact Nat.one_ne_zero h0
  · intro y hy hyle
    have h2 : y 2 = 0 := Nat.le_zero.mp (hyle 2)
    have h3 : y 3 = 0 := Nat.le_zero.mp (hyle 3)
    have h6 : y 6 = 0 := Nat.le_zero.mp (hyle 6)
    have hdef : defect eqToSolveWeights y = 0 := (isWeightSolution_iff _ _).mp hy.isSolution
    rw [defect_eq_sum, Fin.sum_univ_eight] at hdef
    have hdef' : 104 * y 0 + 167 * y 1 = 148 * y 4 + 159 * y 5 + 150 * y 7 := by
      have hw0 : eqToSolveWeights 0 = 104 := rfl
      have hw1 : eqToSolveWeights 1 = 167 := rfl
      have hw4 : eqToSolveWeights 4 = -148 := rfl
      have hw5 : eqToSolveWeights 5 = -159 := rfl
      have hw7 : eqToSolveWeights 7 = -150 := rfl
      rw [hw0, hw1, hw4, hw5, hw7, h2, h3, h6] at hdef
      simp only [Nat.cast_zero, mul_zero, add_zero] at hdef
      omega
    have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 4 ≠ 0 ∨ y 5 ≠ 0 ∨ y 7 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy.ne_zero
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact h2
      · exact h3
      · exact hall.2.2.1
      · exact hall.2.2.2.1
      · exact h6
      · exact hall.2.2.2.2
    obtain ⟨e0, e1, e4, e5, e7⟩ :=
      eqToSolve_arith (y 0) (y 1) (y 4) (y 5) (y 7)
        (hyle 0) (hyle 1) (hyle 4) (hyle 5) (hyle 7) hne hdef'
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact h2
    · exact h3
    · exact e4
    · exact e5
    · exact h6
    · exact e7

/-- Non-degenerate concrete witness verifying all five minimal solutions of `7 x = 3 y + 5 z`
computed by `slopesAlg 7 3 5`. -/
theorem slopesAlg_concrete_witness :
    slopesAlg 7 3 5 = [(3, 7, 0), (2, 3, 1), (3, 2, 3), (4, 1, 5), (5, 0, 7)] := by
  have hm : slopesMultiplier 7 3 = -2 := by
    rw [slopesMultiplier, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec (by decide)]
    norm_num
    rw [Nat.xgcdAux_rec (by decide)]
    norm_num
    rw [Nat.xgcdAux_rec (by decide)]
    norm_num
  have hinner1 : slopesInner 7 3 5 3 1 4 1 = ([], 3, 1) := by
    rw [slopesInner]
    norm_num
  have hinner2 : slopesInner 7 3 5 3 1 1 2 = ([(3, 2, 3), (4, 1, 5)], 1, 5) := by
    rw [slopesInner]
    norm_num
    rw [slopesInner]
    norm_num
    rw [slopesInner]
    norm_num
  have houter0 : slopesOuter 7 3 5 1 5 0 7 = [] := by
    rw [slopesOuter]
    norm_num
  have houter1 : slopesOuter 7 3 5 3 1 1 2 = [(3, 2, 3), (4, 1, 5)] := by
    rw [slopesOuter]
    norm_num [hinner2, houter0]
  have houter2 : slopesOuter 7 3 5 3 1 4 1 = [(3, 2, 3), (4, 1, 5)] := by
    rw [slopesOuter]
    norm_num [hinner1, houter1]
  rw [slopesAlg]
  norm_num [hm, houter2]

end Section24FormalizationNotesAndWitnesses

end Papers.arxiv_2104_05200
