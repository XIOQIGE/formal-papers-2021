module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Defs.Lattice

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Preliminaries: Algebraic vs. Order-Theoretic Lattices, PNT, and Nagura's Theorem

This module formalizes Section 2 of Besfort Shala, *"The Probabilistic Zeta Function of a Finite
Lattice"* (Rocky Mountain J. Math. 54 (5), 1511–1526, 2024; `arXiv:2112.13766`):

1. **Algebraic and order-theoretic lattices**: `AlgebraicLattice L` via commutative, associative,
   idempotent join/meet and absorption laws; equivalence with Mathlib's order-theoretic `Lattice L`
   (`AlgebraicLattice.toLattice`, `Lattice.toAlgebraicLattice`, unique pairwise LUB/GLB properties,
   poset-with-pairwise-bounds construction `latticeOfPartialOrder`, and round-trip identities).
2. **Prime Number Theorem and short-interval primes**: asymptotic ratio
   `primeCounting_tendsto_div_log` and existence of primes in $(x, (1 + \varepsilon) x)$ for
   sufficiently large $x$ (`exists_prime_between_mul_one_add`).
3. **Nagura's theorem**: unconditional proof of `nagura_exists_prime`, asserting that for every
   natural number $n \ge 25$ there exists a prime $p$ with $n < p < 6 n / 5$.

## Main declarations

- `AlgebraicLattice`, `AlgebraicLattice.toLattice`, `Lattice.toAlgebraicLattice`,
  `latticeOfPartialOrder`, `algebraicLatticeOfPartialOrder`
- `AlgebraicLattice.le_iff_sup_eq`, `toLattice_toAlgebraicLattice_eq`,
  `toAlgebraicLattice_toLattice_eq`
- `primeCounting_tendsto_div_log`, `exists_prime_between_mul_one_add`
- `nagura_exists_prime`

## Source correspondence

- `paper.tex`, Section 2 (`lines 110–137`):
  - Definition (`paper.tex:114–116`): `AlgebraicLattice`
  - Proposition (`paper.tex:120–122`): `AlgebraicLattice.toLattice`,
    `AlgebraicLattice.le_iff_sup_eq`, `AlgebraicLattice.isLUB_sup`, `AlgebraicLattice.unique_isLUB`,
    `AlgebraicLattice.isGLB_inf`, `AlgebraicLattice.unique_isGLB`, `Lattice.toAlgebraicLattice`,
    `latticeOfPartialOrder`, `algebraicLatticeOfPartialOrder`, `toLattice_toAlgebraicLattice_eq`,
    `toAlgebraicLattice_toLattice_eq`
  - Theorem (`paper.tex:130–132`): `primeCounting_tendsto_div_log`,
    `exists_prime_between_mul_one_add`
  - Theorem (`paper.tex:136`): `nagura_exists_prime`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2112_13766

open Filter Finset
open scoped Topology

public section

/-! ### 1. Algebraic and Order-Theoretic Lattices -/

/-- An algebraic lattice $(L, \vee, \wedge)$ on a nonempty carrier type `L`, given by two
commutative, associative, idempotent binary operations satisfying the absorption laws
$x \vee (x \wedge y) = x$ and $x \wedge (x \vee y) = x$. -/
@[ext]
structure AlgebraicLattice (L : Type*) [Nonempty L] where
  /-- Binary join (supremum) operation. -/
  sup : L → L → L
  /-- Binary meet (infimum) operation. -/
  inf : L → L → L
  /-- Commutativity of join. -/
  sup_comm : ∀ x y : L, sup x y = sup y x
  /-- Associativity of join. -/
  sup_assoc : ∀ x y z : L, sup (sup x y) z = sup x (sup y z)
  /-- Idempotence of join. -/
  sup_idem : ∀ x : L, sup x x = x
  /-- Commutativity of meet. -/
  inf_comm : ∀ x y : L, inf x y = inf y x
  /-- Associativity of meet. -/
  inf_assoc : ∀ x y z : L, inf (inf x y) z = inf x (inf y z)
  /-- Idempotence of meet. -/
  inf_idem : ∀ x : L, inf x x = x
  /-- Absorption law $x \vee (x \wedge y) = x$. -/
  sup_inf_self : ∀ x y : L, sup x (inf x y) = x
  /-- Absorption law $x \wedge (x \vee y) = x$. -/
  inf_sup_self : ∀ x y : L, inf x (sup x y) = x

/-- Order-theoretic `Lattice` constructed from an `AlgebraicLattice` by defining
$x \le y \iff x \vee y = y$. -/
@[instance_reducible]
def AlgebraicLattice.toLattice {L : Type*} [Nonempty L] (A : AlgebraicLattice L) :
    Lattice L :=
  @Lattice.mk' L ⟨A.sup⟩ ⟨A.inf⟩
    A.sup_comm A.sup_assoc A.inf_comm A.inf_assoc A.sup_inf_self A.inf_sup_self

/-- Definitional evaluation formula for join in `AlgebraicLattice.toLattice`. -/
@[simp]
theorem AlgebraicLattice.toLattice_sup {L : Type*} [Nonempty L] (A : AlgebraicLattice L)
    (x y : L) :
    @Max.max L A.toLattice.toMax x y = A.sup x y := by
  rfl

/-- Definitional evaluation formula for meet in `AlgebraicLattice.toLattice`. -/
@[simp]
theorem AlgebraicLattice.toLattice_inf {L : Type*} [Nonempty L] (A : AlgebraicLattice L)
    (x y : L) :
    @Min.min L A.toLattice.toMin x y = A.inf x y := by
  rfl

/-- Characterization of the partial order induced by `AlgebraicLattice.toLattice`:
$x \le y \iff x \vee y = y$. -/
theorem AlgebraicLattice.le_iff_sup_eq {L : Type*} [Nonempty L] (A : AlgebraicLattice L)
    (x y : L) :
    @LE.le L A.toLattice.toLE x y ↔ A.sup x y = y := by
  rfl

/-- In the partial order induced by `AlgebraicLattice.toLattice`, `A.sup x y` is a least upper
bound of `{x, y}`. -/
theorem AlgebraicLattice.isLUB_sup {L : Type*} [Nonempty L] (A : AlgebraicLattice L)
    (x y : L) :
    @IsLUB L A.toLattice.toLE {x, y} (A.sup x y) := by
  let _ : Lattice L := A.toLattice
  simpa only [AlgebraicLattice.toLattice_sup] using (isLUB_pair : IsLUB {x, y} (x ⊔ y))

/-- Uniqueness of the supremum of `{x, y}` in `AlgebraicLattice.toLattice`: any least upper bound
equals `A.sup x y`. -/
theorem AlgebraicLattice.unique_isLUB {L : Type*} [Nonempty L] (A : AlgebraicLattice L)
    (x y s : L) (hs : @IsLUB L A.toLattice.toLE {x, y} s) :
    s = A.sup x y := by
  let _ : Lattice L := A.toLattice
  exact hs.unique (A.isLUB_sup x y)

/-- In the partial order induced by `AlgebraicLattice.toLattice`, `A.inf x y` is a greatest lower
bound of `{x, y}`. -/
theorem AlgebraicLattice.isGLB_inf {L : Type*} [Nonempty L] (A : AlgebraicLattice L)
    (x y : L) :
    @IsGLB L A.toLattice.toLE {x, y} (A.inf x y) := by
  let _ : Lattice L := A.toLattice
  simpa only [AlgebraicLattice.toLattice_inf] using (isGLB_pair : IsGLB {x, y} (x ⊓ y))

/-- Uniqueness of the infimum of `{x, y}` in `AlgebraicLattice.toLattice`: any greatest lower
bound equals `A.inf x y`. -/
theorem AlgebraicLattice.unique_isGLB {L : Type*} [Nonempty L] (A : AlgebraicLattice L)
    (x y i : L) (hi : @IsGLB L A.toLattice.toLE {x, y} i) :
    i = A.inf x y := by
  let _ : Lattice L := A.toLattice
  exact hi.unique (A.isGLB_inf x y)

/-- Algebraic lattice extracted from an order-theoretic `Lattice` on a nonempty type `L`. -/
def Lattice.toAlgebraicLattice (L : Type*) [Lattice L] [Nonempty L] : AlgebraicLattice L where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  sup_comm := _root_.sup_comm
  sup_assoc := _root_.sup_assoc
  sup_idem := _root_.sup_idem
  inf_comm := _root_.inf_comm
  inf_assoc := _root_.inf_assoc
  inf_idem := _root_.inf_idem
  sup_inf_self _ _ := _root_.sup_inf_self
  inf_sup_self _ _ := _root_.inf_sup_self

/-- Definitional evaluation formula for join in `Lattice.toAlgebraicLattice`. -/
@[simp]
theorem Lattice.toAlgebraicLattice_sup (L : Type*) [Lattice L] [Nonempty L] (x y : L) :
    (Lattice.toAlgebraicLattice L).sup x y = x ⊔ y := by
  rfl

/-- Definitional evaluation formula for meet in `Lattice.toAlgebraicLattice`. -/
@[simp]
theorem Lattice.toAlgebraicLattice_inf (L : Type*) [Lattice L] [Nonempty L] (x y : L) :
    (Lattice.toAlgebraicLattice L).inf x y = x ⊓ y := by
  rfl

/-- Converting an order-theoretic `Lattice` to an `AlgebraicLattice` and back recovers the
identical `Lattice` instance. -/
theorem toLattice_toAlgebraicLattice_eq (L : Type*) [inst : Lattice L] [Nonempty L] :
    (Lattice.toAlgebraicLattice L).toLattice = inst := by
  refine _root_.Lattice.ext fun x y ↦ ?_
  change @LE.le L (Lattice.toAlgebraicLattice L).toLattice.toLE x y ↔ x ≤ y
  rw [AlgebraicLattice.le_iff_sup_eq, Lattice.toAlgebraicLattice_sup, sup_eq_right]

/-- Order equivalence for the `Lattice → AlgebraicLattice → Lattice` round trip. -/
theorem toLattice_toAlgebraicLattice_le_iff {L : Type*} [Lattice L] [Nonempty L] (x y : L) :
    @LE.le L (Lattice.toAlgebraicLattice L).toLattice.toLE x y ↔ x ≤ y := by
  rw [AlgebraicLattice.le_iff_sup_eq, Lattice.toAlgebraicLattice_sup, sup_eq_right]

/-- Join preservation for the `Lattice → AlgebraicLattice → Lattice` round trip. -/
theorem toLattice_toAlgebraicLattice_sup {L : Type*} [Lattice L] [Nonempty L] (x y : L) :
    @Max.max L (Lattice.toAlgebraicLattice L).toLattice.toMax x y = x ⊔ y := by
  rfl

/-- Meet preservation for the `Lattice → AlgebraicLattice → Lattice` round trip. -/
theorem toLattice_toAlgebraicLattice_inf {L : Type*} [Lattice L] [Nonempty L] (x y : L) :
    @Min.min L (Lattice.toAlgebraicLattice L).toLattice.toMin x y = x ⊓ y := by
  rfl

/-- Converting an `AlgebraicLattice` to a `Lattice` and back recovers the identical
`AlgebraicLattice`. -/
theorem toAlgebraicLattice_toLattice_eq {L : Type*} [Nonempty L] (A : AlgebraicLattice L) :
    @Lattice.toAlgebraicLattice L A.toLattice ‹Nonempty L› = A := by
  ext x y <;> rfl

/-- Construct an order-theoretic `Lattice` from a partial order in which every pair of elements
admits a supremum and an infimum, preserving the underlying partial order. -/
@[instance_reducible]
noncomputable def latticeOfPartialOrder {L : Type*} [inst : PartialOrder L]
    (hlub : ∀ x y : L, ∃ s : L, IsLUB {x, y} s)
    (hglb : ∀ x y : L, ∃ i : L, IsGLB {x, y} i) :
    Lattice L where
  toPartialOrder := inst
  sup x y := Classical.choose (hlub x y)
  le_sup_left x y := (Classical.choose_spec (hlub x y)).1 (by simp)
  le_sup_right x y := (Classical.choose_spec (hlub x y)).1 (by simp)
  sup_le x y z hxz hyz := by
    refine (Classical.choose_spec (hlub x y)).2 fun w hw ↦ ?_
    rcases hw with rfl | rfl <;> assumption
  inf x y := Classical.choose (hglb x y)
  inf_le_left x y := (Classical.choose_spec (hglb x y)).1 (by simp)
  inf_le_right x y := (Classical.choose_spec (hglb x y)).1 (by simp)
  le_inf x y z hxy hxz := by
    refine (Classical.choose_spec (hglb y z)).2 fun w hw ↦ ?_
    rcases hw with rfl | rfl <;> assumption

/-- Construct an `AlgebraicLattice` from a nonempty partial order in which every pair of elements
admits a supremum and an infimum. -/
noncomputable def algebraicLatticeOfPartialOrder {L : Type*} [PartialOrder L] [Nonempty L]
    (hlub : ∀ x y : L, ∃ s : L, IsLUB {x, y} s)
    (hglb : ∀ x y : L, ∃ i : L, IsGLB {x, y} i) :
    AlgebraicLattice L :=
  @Lattice.toAlgebraicLattice L (latticeOfPartialOrder hlub hglb) ‹Nonempty L›

/-- The order induced by `algebraicLatticeOfPartialOrder` agrees with the original partial
order. -/
theorem algebraicLatticeOfPartialOrder_le_iff {L : Type*} [inst : PartialOrder L] [Nonempty L]
    (hlub : ∀ x y : L, ∃ s : L, IsLUB {x, y} s)
    (hglb : ∀ x y : L, ∃ i : L, IsGLB {x, y} i) (x y : L) :
    @LE.le L (algebraicLatticeOfPartialOrder hlub hglb).toLattice.toLE x y ↔
      @LE.le L inst.toLE x y := by
  let _ : Lattice L := latticeOfPartialOrder hlub hglb
  exact toLattice_toAlgebraicLattice_le_iff x y

/-- Concrete non-chain witness showing `AlgebraicLattice` is inhabited on genuine finite lattices
such as `Fin 2 → Bool`. -/
theorem algebraicLattice_nonvacuous :
    ∃ A : AlgebraicLattice (Fin 2 → Bool),
      A.sup (fun i ↦ if i = 0 then true else false) (fun i ↦ if i = 0 then false else true) =
        (fun _ ↦ true) ∧
      A.inf (fun i ↦ if i = 0 then true else false) (fun i ↦ if i = 0 then false else true) =
        (fun _ ↦ false) := by
  refine ⟨Lattice.toAlgebraicLattice (Fin 2 → Bool), ?_, ?_⟩
  · funext i; fin_cases i <;> decide
  · funext i; fin_cases i <;> decide

/-! ### 2. Prime Number Theorem and Short-Interval Primes -/

/-- **The Prime Number Theorem**: $\pi(\lfloor x \rfloor_+) / (x / \log x) \to 1$ as
$x \to \infty$. -/
theorem primeCounting_tendsto_div_log :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) :=
  Nat.tendsto_primeCounting_floor_div_div_log

private lemma tendsto_log_div_log_mul_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hx0.ne']
  field_simp [hlogx]

/-- For every $\varepsilon > 0$, there exists $N \ge 2$ such that for all $x \ge N$, there is a
prime $p$ satisfying $x < p < (1 + \varepsilon) x$. -/
theorem exists_prime_between_mul_one_add {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 2 ≤ N ∧ ∀ x : ℝ, N ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) < (1 + ε) * x := by
  let c : ℝ := 1 + ε / 2
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith
  have hc_pos : 0 < c := by linarith
  have hPNT := primeCounting_tendsto_div_log
  have hPNTc :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / ((c * x) / Real.log (c * x)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop hc_pos)
  have hc_term : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 c) := by
    have hprod := (hPNTc.mul (tendsto_log_div_log_mul_const hc_pos)).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hcx1 : 1 < c * x := by nlinarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos hcx1).ne'
    field_simp [hc_pos.ne', hx0, hlogx, hlogcx]
  have hdiff : Tendsto
      (fun x : ℝ ↦ ((Nat.primeCounting ⌊c * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
        (x / Real.log x)) atTop (𝓝 (ε / 2)) := by
    have hsub := hc_term.sub hPNT
    have heq : c - 1 = ε / 2 := by dsimp only [c]; ring
    rw [heq] at hsub
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hdiff) (ε / 2) (half_pos hε))
  refine ⟨max 2 B, le_max_left 2 B, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left 2 B).trans hx
  have hxB : B ≤ x := (le_max_right 2 B).trans hx
  have hx_pos : 0 < x := by linarith
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos hx_pos (Real.log_pos (by linarith))
  have hdist := Real.dist_eq _ (ε / 2) ▸ hB x hxB
  have hq_pos :
      0 < ((Nat.primeCounting ⌊c * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ)) /
        (x / Real.log x) := by
    linarith [(abs_lt.mp hdist).1]
  have hlt_pi : (Nat.primeCounting ⌊x⌋₊ : ℝ) < (Nat.primeCounting ⌊c * x⌋₊ : ℝ) := by
    have := mul_pos hq_pos hquot_pos
    rw [div_mul_cancel₀ _ hquot_pos.ne'] at this
    linarith
  let y : ℝ := (ε / 2) * x
  have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
  have hxy : x + y = c * x := by dsimp only [y, c]; ring
  have hcard_pos : 0 < (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) := by
    rw [Nat.cast_card_primes_Ioc_floor_eq_primeCounting_sub x hy_nn, hxy]
    linarith
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  obtain ⟨hp_prime, hxp, hpxy⟩ := (Nat.mem_primes_Ioc_floor_iff hx_pos.le hy_nn).mp hp
  refine ⟨p, hp_prime, hxp, lt_of_le_of_lt hpxy ?_⟩
  rw [hxy]
  dsimp only [c]
  nlinarith

/-! ### 3. Nagura's Theorem -/

private def validNaguraChain (a : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => decide (a < p) && decide (5 * p < 6 * a) && validNaguraChain p rest

private lemma exists_mem_of_validNaguraChain {a n : ℕ} {ps : List ℕ}
    (hchain : validNaguraChain a ps = true) (hprime : ∀ p ∈ ps, Nat.Prime p)
    (han : a ≤ n) (hlt : ∃ q ∈ ps, n < q) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  induction ps generalizing a with
  | nil =>
    obtain ⟨q, hq, _⟩ := hlt
    simp at hq
  | cons p rest ih =>
    simp only [validNaguraChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨⟨hap, h56⟩, hrest⟩ := hchain
    rcases lt_or_ge n p with hnp | hpn
    · refine ⟨p, hprime p (by simp), hnp, ?_⟩
      omega
    · refine ih hrest (fun q hq ↦ hprime q (List.mem_cons_of_mem p hq)) hpn ?_
      obtain ⟨q, hq, hnq⟩ := hlt
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · omega
      · exact ⟨q, hq_rest, hnq⟩

private def naguraPrimes : List ℕ :=
  [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487,
   577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609,
   10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639,
   109961, 131947, 158329, 189989, 227977]

private lemma validNaguraChain_naguraPrimes :
    validNaguraChain 25 naguraPrimes = true := by
  decide

private lemma naguraPrimes_prime : ∀ p ∈ naguraPrimes, Nat.Prime p := by
  intro p hp
  simp only [naguraPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

private lemma nagura_small {n : ℕ} (hn25 : 25 ≤ n) (hn_lt : n < 200000) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  refine exists_mem_of_validNaguraChain validNaguraChain_naguraPrimes naguraPrimes_prime hn25 ?_
  refine ⟨227977, ?_, by omega⟩
  decide

private lemma nagura_large {n : ℕ} (hn : 200000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  set x : ℝ := (n : ℝ)
  have hx : (200000 : ℝ) ≤ x := Nat.cast_le.mpr hn
  have hx_pos : 0 < x := by linarith
  have hexp10 : Real.exp 10 ≤ x := by
    have h1 : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by
      rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h2 : (Real.exp 1) ^ 10 ≤ (3 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 10
    linarith [show (3 : ℝ) ^ 10 ≤ 200000 by norm_num]
  have hpsi_raw :=
    Complex.psi_div_x_sub_one_le (x := x) (η := 1 / 50) (T1 := 100000)
      hexp10 (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hpsi_raw
  set L : ℝ := Real.log x
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hexp_negL : Real.exp (-L) ≤ 1 / 200000 := by
    rw [Real.exp_neg, Real.exp_log hx_pos, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx
  have hexp_half : Real.exp (-L / 2) ≤ 1 / 400 := by
    have hsq : (Real.exp (-L / 2)) ^ 2 ≤ (1 / 400 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-L / 2) = -L by push_cast; ring]
      exact hexp_negL.trans (by norm_num)
    nlinarith [Real.exp_pos (-L / 2)]
  have hexp_2L : Real.exp (-2 * L) ≤ (1 / 200000 : ℝ) ^ 2 := by
    rw [show -2 * L = (2 : ℕ) * (-L) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos (-L)).le hexp_negL 2
  have hexp_mid : Real.exp (-L / ((97 / 10) * Real.log 100000)) ≤ 1 := by
    have hlogT1 : 0 < Real.log 100000 := Real.log_pos (by norm_num)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hlogT1_le : Real.log 100000 ≤ 17 := by
    have h1 : Real.log (100000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 17) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith [Real.log_two_lt_d9]
  have hlog_ratio_le : Real.log (100000 / (2 * Real.pi * Real.exp 1)) ≤ 17 := by
    have hden : 1 ≤ 2 * Real.pi * Real.exp 1 := by
      have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d2]
      have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    have hdiv : (100000 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ 100000 :=
      div_le_self (by norm_num) hden
    exact (Real.log_le_log (by positivity) hdiv).trans hlogT1_le
  have hlog_eta_le : (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 ≤ 81 := by
    have harg : (2 : ℝ) / (1 / 50 : ℝ) = 100 := by norm_num
    rw [harg]
    have hlo : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
    have hhi : Real.log (100 : ℝ) ≤ 7 := by
      have h1 : Real.log (100 : ℝ) ≤ Real.log ((2 : ℝ) ^ 7) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1
      norm_num at h1
      linarith [Real.log_two_lt_d9]
    nlinarith
  have hT1_pi_le :
      (1 / (3 * Real.pi * (100000 : ℝ) ^ 3)) *
          (Real.log (100000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤
        (1 / (9 * (100000 : ℝ) ^ 3)) * (17 + 4 / 3) := by
    have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d2]
    have h1 : 1 / (3 * Real.pi * (100000 : ℝ) ^ 3) ≤ 1 / (9 * (100000 : ℝ) ^ 3) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : Real.log (100000 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ 17 + 4 / 3 := by linarith
    exact mul_le_mul h1 h2 (by
      have : 1 ≤ 100000 / (2 * Real.pi * Real.exp 1) := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        rw [one_le_div (by positivity)]
        nlinarith
      linarith [Real.log_nonneg this]) (by positivity)
  have hpsi_ub : Chebyshev.psi x / x ≤ 105 / 100 := by
    have hpoly : (20 * Real.log 100000 + 92) / (100000 : ℝ) ^ 4 ≤
        (20 * 17 + 92) / (100000 : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hcoeff :
        (235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log 100000)) +
          ((1 / (3 * Real.pi * (100000 : ℝ) ^ 3)) *
            (Real.log (100000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
            (20 * Real.log 100000 + 92) / (100000 : ℝ) ^ 4) ≤
          235 / 10 ^ 11 + ((1 / (9 * (100000 : ℝ) ^ 3)) * (17 + 4 / 3) +
            (20 * 17 + 92) / (100000 : ℝ) ^ 4) := by
      have h235 : (235 / 10 ^ 11 : ℝ) * Real.exp (-L / ((97 / 10) * Real.log 100000)) ≤
          235 / 10 ^ 11 :=
        mul_le_of_le_one_right (by norm_num) hexp_mid
      linarith
    have hprod3 :
        ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log 100000)) +
          ((1 / (3 * Real.pi * (100000 : ℝ) ^ 3)) *
            (Real.log (100000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
            (20 * Real.log 100000 + 92) / (100000 : ℝ) ^ 4)) *
            ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50)) ^ 3 ≤
          (235 / 10 ^ 11 + ((1 / (9 * (100000 : ℝ) ^ 3)) * (17 + 4 / 3) +
            (20 * 17 + 92) / (100000 : ℝ) ^ 4)) * ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50)) ^ 3 :=
      mul_le_mul_of_nonneg_right hcoeff (by norm_num)
    have hlast :
        30 * (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 * Real.exp (-2 * L) ≤
          30 * 81 * (1 / 200000 : ℝ) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlog_eta_le (by norm_num)) hexp_2L
        (Real.exp_pos _).le (by norm_num)
    linarith
  have htheta_x_ub : Chebyshev.theta x ≤ (105 / 100) * x := by
    have h1 := Chebyshev.theta_le_psi x
    have h2 : Chebyshev.psi x ≤ (105 / 100) * x := (div_le_iff₀ hx_pos).mp hpsi_ub
    linarith
  have hx65 : 200000 ≤ 6 * x / 5 := by linarith
  have htheta_y_lb : (110 / 100) * x ≤ Chebyshev.theta (6 * x / 5) := by
    have hrs := Nat.ExplicitPrimeAbundancy.theta_ge_of_ge_200000 hx65
    have hlog65 : (122 / 10 : ℝ) ≤ Real.log (6 * x / 5) :=
      Nat.ExplicitPrimeAbundancy.log_200000_ge.trans (Real.log_le_log (by norm_num) hx65)
    have hfac : 1 - 19 / 20 / (122 / 10) ≤ 1 - 19 / 20 / Real.log (6 * x / 5) := by
      have : 19 / 20 / Real.log (6 * x / 5) ≤ 19 / 20 / (122 / 10) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog65
      linarith
    have hmul : (6 * x / 5) * (1 - 19 / 20 / (122 / 10)) ≤
        (6 * x / 5) * (1 - 19 / 20 / Real.log (6 * x / 5)) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    linarith
  have htheta_lt : Chebyshev.theta x < Chebyshev.theta (6 * x / 5) := by linarith
  have hsum_pos : 0 < ∑ p ∈ (Ioc n ⌊6 * x / 5⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
    have hsum := Nat.sum_log_primes_Ioc_floor_eq_theta_sub x (by positivity : 0 ≤ x / 5)
    have hfl : ⌊x⌋₊ = n := Nat.floor_natCast n
    have hadd : x + x / 5 = 6 * x / 5 := by ring
    rw [hfl, hadd] at hsum
    linarith
  have hne : ((Ioc n ⌊6 * x / 5⌋₊).filter Nat.Prime).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  obtain ⟨p, hp⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hnp, hp_fl⟩, hp_prime⟩ := hp
  have hp_le_65 : (p : ℝ) ≤ 6 * x / 5 := (Nat.le_floor_iff (by positivity)).mp hp_fl
  have h5p_le : 5 * p ≤ 6 * n := by
    have : (5 : ℝ) * (p : ℝ) ≤ 6 * (n : ℝ) := by dsimp only [x] at hp_le_65; linarith
    exact_mod_cast this
  refine ⟨p, hp_prime, hnp, ?_⟩
  rcases h5p_le.eq_or_lt with h5p_eq | h5p_lt
  · exfalso
    have h2_dvd : 2 ∣ 5 * p := by rw [h5p_eq]; exact ⟨3 * n, by ring⟩
    rcases Nat.prime_two.dvd_mul.mp h2_dvd with h25 | h2p
    · omega
    · have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p).symm
      omega
  · exact h5p_lt

/-- **Nagura's theorem**: for every natural number $n \ge 25$, there exists a prime $p$ strictly
between $n$ and $6 n / 5$ ($n < p$ and $5 p < 6 n$). -/
theorem nagura_exists_prime (n : ℕ) (hn : 25 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  by_cases hlt : n < 200000
  · exact nagura_small hn hlt
  · exact nagura_large (not_lt.mp hlt)

end

end Papers.arxiv_2112_13766
