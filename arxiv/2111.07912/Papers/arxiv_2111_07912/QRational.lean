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

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# $q$-Rational Numbers and $\mathrm{PSL}_2(\mathbb{Z})$-Equivariance

This module formalizes Section 1 (`qrats.tex` lines 73–76) and Section 2 (`qrats.tex` lines
301–361) of Nicholas Ovenhouse, *$q$-Rationals and Finite Schubert Varieties* (`arXiv:2111.07912`,
`qrats.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_07912.EvenCF`, `EvenCF.toRat`, `EvenCF.ofRat`,
  `Papers.arxiv_2111_07912.evenCFEquivRatGtOne`: even-length positive continued fractions
  $[a_1, a_2, \dots, a_{2m}]$ and their bijection with $\{x \in \mathbb{Q} \mid 1 < x\}$.
- `Papers.arxiv_2111_07912.qMatA`, `Papers.arxiv_2111_07912.qMatB`, `EvenCF.qMatrix`,
  `EvenCF.numPoly`, `EvenCF.denPoly`, `Papers.arxiv_2111_07912.qRationalNum`,
  `Papers.arxiv_2111_07912.qRationalDen`, `EvenCF.qContFract`: polynomial matrices $A_q, B_q$,
  coprime polynomials $\mathcal{R}(q), \mathcal{S}(q) \in \mathbb{Z}[q]$, and nested $q$-continued
  fractions.
- `Papers.arxiv_2111_07912.qRational`, `Papers.arxiv_2111_07912.PGL2RatFunc`,
  `Papers.arxiv_2111_07912.PSL2qZ`, `Papers.arxiv_2111_07912.qDeformProj`,
  `Papers.arxiv_2111_07912.qDeformPSL`, `Papers.arxiv_2111_07912.qDeformPSLEquiv`,
  `Papers.arxiv_2111_07912.qDeformProj_smul`, `Papers.arxiv_2111_07912.qRational_sl2_moebius`:
  full $q$-deformation $\mathbb{Q} \to \mathbb{Q}(q)$, $\mathrm{PSL}_2^q(\mathbb{Z})$, and
  $\mathrm{PSL}_2(\mathbb{Z})$-equivariance on $\mathbb{P}^1$.
- `Papers.arxiv_2111_07912.exists_intPowerSeries_eq_qRational_of_nonneg`,
  `Papers.arxiv_2111_07912.not_exists_intPowerSeries_eq_qRational_neg_one`,
  `Papers.arxiv_2111_07912.qRational_seven_thirds`,
  `Papers.arxiv_2111_07912.qRational_five_halves`,
  `Papers.arxiv_2111_07912.qRational_ten_sevenths`: power-series formalization note,
  counterexample $A_q^{-1} \cdot 0 = [-1]_q = -q^{-1} \notin \mathbb{Z}[[q]]$, and examples.

## Source correspondence

- `qrats.tex`, Section 1, lines 73–76: `qRational_five_halves`,
  `qRational_ten_sevenths`.
- `qrats.tex`, Section 2 (`\label{sec:q_rational_def}`), lines
  305–341: `EvenCF`, `evenCFEquivRatGtOne`, `EvenCF.qContFract`, `matA`, `matB`,
  `closure_pslA_pslB`, `qMatA`, `qMatB`, `qRationalNum`, `qRationalDen`, `PSL2qZ`, `qDeformPSL`.
- `\label{thm:q_matrices}` (Theorem 2.0.1, lines 345–347): `qDeformProj_smul`,
  `qRational_sl2_moebius`.
- `\label{ex:seven_thirds_computed}` (Example 2.0.1, lines 351–360): `evenCF_seven_thirds`,
  `qRationalNum_seven_thirds`, `qRationalDen_seven_thirds`, `qRational_seven_thirds`,
  `pglAq_sq_mul_pglBq_sq_smul_one`.

## Formalization notes

- Formalization notes on Section 2 (`qrats.tex` lines 308 and 338–340):
  1. Line 308 writes `(and a_1 > 1)` for $[a_1, \dots, a_{2m}]$; the intended condition for
     $r/s > 1$ is $a_1 \ge 1$ (`0 < a_1`), as used in $[10/7]_q$ on line 76 ($10/7 = [1, 2, 2, 1]$).
  2. Line 340 states that $\mathrm{PSL}_2^q(\mathbb{Z})$ acts on $\mathbb{Z}[[q]] \cup \{\infty\}$.
     While $[x]_q \in \mathbb{Z}[[q]]$ for all $x \ge 0$
     (`exists_intPowerSeries_eq_qRational_of_nonneg`), group inverses introduce negative powers of
     $q$: $A_q^{-1} \cdot 0 = [-1]_q = -q^{-1} \notin \mathbb{Z}[[q]]$ (`pglAq_inv_smul_zero`,
     `not_exists_intPowerSeries_eq_qRational_neg_one`), so the full group acts on
     $\mathbb{Q}(q) \cup \{\infty\}$ modulo $\pm q^{\mathbb{Z}}$ scalar matrices (`PGL2RatFunc`).
-/

public section

namespace Papers.arxiv_2111_07912

open scoped Matrix Polynomial PowerSeries LaurentSeries RatFunc MatrixGroups
  LinearAlgebra.Projectivization

/-! ### Part 1: Even-length positive continued fractions and `{x : ℚ // 1 < x}` -/

/-- An even-length positive simple continued fraction $[a_1, a_2, \dots, a_{2m}]$, represented by
its non-empty list of positive odd-even index pairs $(a_{2i-1}, a_{2i})$. -/
@[ext]
structure EvenCF where
  /-- The non-empty list of pairs $(a_1, a_2), \dots, (a_{2m-1}, a_{2m})$. -/
  pairs : List (ℕ × ℕ)
  /-- The list of pairs is non-empty ($m \ge 1$). -/
  nonempty : pairs ≠ []
  /-- Every odd-indexed partial quotient $a_{2i-1}$ is strictly positive. -/
  pos_fst : ∀ p ∈ pairs, 0 < p.1
  /-- Every even-indexed partial quotient $a_{2i}$ is strictly positive. -/
  pos_snd : ∀ p ∈ pairs, 0 < p.2

/-- Decidable equality on `EvenCF` inherited from its underlying list of pairs. -/
instance instDecidableEqEvenCF : DecidableEq EvenCF :=
  fun x y ↦ decidable_of_iff (x.pairs = y.pairs) EvenCF.ext_iff.symm

namespace EvenCF

/-- Convenience constructor building an `EvenCF` from an explicit list of positive pairs. -/
def ofPairs (pairs : List (ℕ × ℕ)) (h_ne : pairs ≠ [])
    (h_fst : ∀ p ∈ pairs, 0 < p.1) (h_snd : ∀ p ∈ pairs, 0 < p.2) : EvenCF :=
  ⟨pairs, h_ne, h_fst, h_snd⟩
@[simp] lemma ofPairs_pairs (pairs : List (ℕ × ℕ)) (h_ne : pairs ≠ [])
    (h_fst : ∀ p ∈ pairs, 0 < p.1) (h_snd : ∀ p ∈ pairs, 0 < p.2) :
    (ofPairs pairs h_ne h_fst h_snd).pairs = pairs := by rfl
/-- Length-two continued fraction $[a, b]$ with $a, b > 0$. -/
def single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : EvenCF :=
  ⟨[(a, b)], List.cons_ne_nil _ _, fun _ hp ↦ (List.mem_singleton.mp hp) ▸ ha,
    fun _ hp ↦ (List.mem_singleton.mp hp) ▸ hb⟩
@[simp] lemma single_pairs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).pairs = [(a, b)] := by rfl
/-- Prepends a positive pair $(a, b)$ to an `EvenCF`, forming $[a, b, a_1, \dots, a_{2m}]$. -/
def cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) : EvenCF :=
  ⟨(a, b) :: cf.pairs, List.cons_ne_nil _ _,
    fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ha) (cf.pos_fst p),
    fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hb) (cf.pos_snd p)⟩
@[simp] lemma cons_pairs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).pairs = (a, b) :: cf.pairs := by rfl

/-- Structural induction principle for `EvenCF` decomposing into `single` and `cons`. -/
theorem induction_on {motive : EvenCF → Prop} (cf : EvenCF)
    (single : ∀ (a b : ℕ) (ha : 0 < a) (hb : 0 < b), motive (EvenCF.single a b ha hb))
    (cons : ∀ (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (rest : EvenCF),
      motive rest → motive (EvenCF.cons a b ha hb rest)) : motive cf := by
  rcases cf with ⟨l, hne, hfst, hsnd⟩; induction l with
  | nil => exact absurd rfl hne
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    have ha := hfst (a, b) List.mem_cons_self; have hb := hsnd (a, b) List.mem_cons_self
    cases tl with
    | nil => exact single a b ha hb
    | cons q tl' =>
      let rest : EvenCF := ⟨q :: tl', List.cons_ne_nil _ _,
        fun r hr ↦ hfst r (List.mem_cons_of_mem _ hr),
        fun r hr ↦ hsnd r (List.mem_cons_of_mem _ hr)⟩
      exact cons a b ha hb rest (ih rest.nonempty rest.pos_fst rest.pos_snd)

/-- Sum $\sum_{i=1}^m a_{2i-1}$ of the odd-indexed partial quotients of `cf`. -/
def oddSum (cf : EvenCF) : ℕ := (cf.pairs.map Prod.fst).sum
lemma oddSum_def (cf : EvenCF) : cf.oddSum = (cf.pairs.map Prod.fst).sum := by rfl
@[simp] lemma oddSum_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).oddSum = a := by simp [oddSum]
@[simp] lemma oddSum_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).oddSum = a + cf.oddSum := by simp [oddSum]
/-- Sum $\sum_{i=1}^m a_{2i}$ of the even-indexed partial quotients of `cf`. -/
def evenSum (cf : EvenCF) : ℕ := (cf.pairs.map Prod.snd).sum
lemma evenSum_def (cf : EvenCF) : cf.evenSum = (cf.pairs.map Prod.snd).sum := by rfl
@[simp] lemma evenSum_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).evenSum = b := by simp [evenSum]
@[simp] lemma evenSum_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).evenSum = b + cf.evenSum := by simp [evenSum]
/-- Total sum $N = \sum_{i=1}^{2m} a_i$ of all partial quotients of `cf`. -/
def totalSum (cf : EvenCF) : ℕ := cf.oddSum + cf.evenSum
lemma totalSum_def (cf : EvenCF) : cf.totalSum = cf.oddSum + cf.evenSum := by rfl
@[simp] lemma totalSum_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).totalSum = a + b := by simp [totalSum]
@[simp] lemma totalSum_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).totalSum = a + b + cf.totalSum := by
  simp only [totalSum_def, oddSum_cons, evenSum_cons]; omega
/-- The sum of odd-indexed partial quotients of any `EvenCF` is strictly positive. -/
theorem oddSum_pos (cf : EvenCF) : 0 < cf.oddSum := by
  induction cf using EvenCF.induction_on <;> simp only [oddSum_single, oddSum_cons] <;> omega
/-- The sum of even-indexed partial quotients of any `EvenCF` is strictly positive. -/
theorem evenSum_pos (cf : EvenCF) : 0 < cf.evenSum := by
  induction cf using EvenCF.induction_on <;> simp only [evenSum_single, evenSum_cons] <;> omega
/-- Every `EvenCF` has total partial-quotient sum at least $2$. -/
theorem two_le_totalSum (cf : EvenCF) : 2 ≤ cf.totalSum := by
  have := cf.oddSum_pos; have := cf.evenSum_pos; rw [totalSum_def]; omega
/-- The even-indexed partial-quotient sum does not exceed `totalSum`. -/
theorem evenSum_le_totalSum (cf : EvenCF) : cf.evenSum ≤ cf.totalSum := Nat.le_add_left _ _
@[simp] lemma totalSum_sub_evenSum (cf : EvenCF) : cf.totalSum - cf.evenSum = cf.oddSum :=
  Nat.add_sub_cancel_right _ _

private def evalPairsRat : List (ℕ × ℕ) → ℚ
  | [] => 0
  | [(a, b)] => (a : ℚ) + (b : ℚ)⁻¹
  | (a, b) :: p :: rest => (a : ℚ) + ((b : ℚ) + (evalPairsRat (p :: rest))⁻¹)⁻¹
/-- Classical rational value of an even-length positive continued fraction. -/
def toRat (cf : EvenCF) : ℚ := evalPairsRat cf.pairs
@[simp] lemma toRat_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).toRat = (a : ℚ) + (b : ℚ)⁻¹ := by rfl
@[simp] lemma toRat_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).toRat = (a : ℚ) + ((b : ℚ) + cf.toRat⁻¹)⁻¹ := by
  rcases cf with ⟨_ | ⟨p, rest⟩, hne, _, _⟩; · exact absurd rfl hne
  · dsimp [toRat, cons, evalPairsRat]
/-- Every `EvenCF` evaluates to a rational number strictly greater than $1$. -/
theorem one_lt_toRat (cf : EvenCF) : 1 < cf.toRat := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb =>
    have ha' : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hb' : (0 : ℚ) < (b : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hb)
    rw [toRat_single]; linarith
  | cons a b ha hb rest ih =>
    have ha' : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    have hrest : (0 : ℚ) < rest.toRat⁻¹ := inv_pos.mpr (lt_trans zero_lt_one ih)
    have hinv : (0 : ℚ) < ((b : ℚ) + rest.toRat⁻¹)⁻¹ := inv_pos.mpr (by linarith)
    rw [toRat_cons]; linarith

private lemma floor_pos_of_one_lt {x : ℚ} (hx : 1 < x) : 0 < (⌊x⌋.toNat : ℕ) := by
  have : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by norm_num; linarith)
  omega
private lemma natCast_toNat_floor {x : ℚ} (hx : 1 < x) : ((⌊x⌋.toNat : ℕ) : ℚ) = (⌊x⌋ : ℚ) := by
  have : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by norm_num; linarith)
  exact_mod_cast Int.toNat_of_nonneg (a := ⌊x⌋) (by omega)
private lemma fract_pos_of_den_ne_one {x : ℚ} (hx : x.den ≠ 1) : 0 < Int.fract x :=
  lt_of_le_of_ne (Int.fract_nonneg x) fun h ↦ hx <| by
    have heq : x = (⌊x⌋ : ℚ) := by linarith [Int.floor_add_fract x, h]
    rw [heq, Rat.den_intCast]
private lemma one_lt_inv_fract {x : ℚ} (hx : x.den ≠ 1) : 1 < (Int.fract x)⁻¹ :=
  (one_lt_inv₀ (fract_pos_of_den_ne_one hx)).mpr (Int.fract_lt_one x)
private lemma inv_fract_den_lt {x : ℚ} (hx0 : 0 < x) (hx : x.den ≠ 1) :
    ((Int.fract x)⁻¹).den < x.den := by
  have hpos := fract_pos_of_den_ne_one hx; have hlt := Int.fract_lt_one x
  set r : ℤ := x.num - x.den * ⌊x⌋
  have hd_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have hfr : Int.fract x = (r : ℚ) / (x.den : ℚ) := by
    dsimp [r]; push_cast
    rw [sub_div, mul_div_cancel_left₀ _ hd_pos.ne', Rat.num_div_den, Int.self_sub_floor]
  have hr_pos : 0 < r := by exact_mod_cast (div_pos_iff_of_pos_right hd_pos).mp (hfr ▸ hpos)
  have hr_lt : r < (x.den : ℤ) := by exact_mod_cast (div_lt_one hd_pos).mp (hfr ▸ hlt)
  have hxnum : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hx0).le
  have hxdiv : ((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) = x := by
    rw [show ((x.num.natAbs : ℕ) : ℚ) = ((x.num.natAbs : ℤ) : ℚ) from rfl, hxnum, Rat.num_div_den]
  have hcop : Nat.Coprime x.den r.natAbs := by
    have h := Nat.coprime_sub_mul_floor_rat_div_of_coprime x.reduced
    rwa [hxdiv, hxnum, Nat.coprime_comm] at h
  have hinv_eq : (Int.fract x)⁻¹ = ((x.den : ℤ) : ℚ) / (r : ℚ) := by rw [hfr, inv_div]; simp
  have hden := Rat.den_div_eq_of_coprime (a := (x.den : ℤ)) hr_pos (by simpa using hcop)
  rw [← hinv_eq] at hden; omega
private lemma two_le_num_of_one_lt_of_den_eq_one {x : ℚ} (hx : 1 < x) (hden : x.den = 1) :
    2 ≤ x.num := by
  have h1 : (1 : ℚ) < (x.num : ℚ) := by rwa [Rat.intCast_num_of_den_eq_one hden]
  have h2 : (1 : ℤ) < x.num := by exact_mod_cast h1
  omega

/-- Canonical even-length positive continued fraction expansion of a rational number $x > 1$. -/
def ofRat (x : ℚ) (hx : 1 < x) : EvenCF :=
  if hx1 : x.den = 1 then
    have := two_le_num_of_one_lt_of_den_eq_one hx hx1
    single (x.num.natAbs - 1) 1 (by omega) Nat.one_pos
  else
    let y : ℚ := (Int.fract x)⁻¹
    have hy : 1 < y := one_lt_inv_fract hx1
    if hy1 : y.den = 1 then
      have := two_le_num_of_one_lt_of_den_eq_one hy hy1
      single ⌊x⌋.toNat y.num.natAbs (floor_pos_of_one_lt hx) (by omega)
    else
      cons ⌊x⌋.toNat ⌊y⌋.toNat (floor_pos_of_one_lt hx) (floor_pos_of_one_lt hy)
        (ofRat (Int.fract y)⁻¹ (one_lt_inv_fract hy1))
termination_by x.den
decreasing_by
  exact Nat.lt_trans (inv_fract_den_lt (lt_trans zero_lt_one hy) hy1)
    (inv_fract_den_lt (lt_trans zero_lt_one hx) hx1)

@[simp] theorem toRat_ofRat {x : ℚ} (hx : 1 < x) : (ofRat x hx).toRat = x := by
  induction hn : x.den using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [ofRat]; split_ifs with hx1
    · rw [toRat_single, Nat.cast_one, inv_one]
      have := two_le_num_of_one_lt_of_den_eq_one hx hx1
      have hnat : ((x.num.natAbs - 1 : ℕ) : ℚ) = (x.num : ℚ) - 1 := by
        exact_mod_cast (show ((x.num.natAbs - 1 : ℕ) : ℤ) = x.num - 1 by omega)
      rw [hnat, sub_add_cancel, Rat.intCast_num_of_den_eq_one hx1]
    · dsimp only; set y : ℚ := (Int.fract x)⁻¹; have hy : 1 < y := one_lt_inv_fract hx1
      split_ifs with hy1
      · rw [toRat_single, natCast_toNat_floor hx]
        have hy1' : y.den = 1 := hy1; have := two_le_num_of_one_lt_of_den_eq_one hy hy1'
        have hynat : ((y.num.natAbs : ℕ) : ℚ) = y := by
          rw [show ((y.num.natAbs : ℕ) : ℚ) = ((y.num.natAbs : ℤ) : ℚ) from rfl,
            Int.natAbs_of_nonneg (by omega), Rat.intCast_num_of_den_eq_one hy1']
        rw [hynat, inv_inv, Int.floor_add_fract]
      · have hz_lt : ((Int.fract y)⁻¹).den < n := hn ▸ Nat.lt_trans
          (inv_fract_den_lt (lt_trans zero_lt_one hy) hy1)
          (inv_fract_den_lt (lt_trans zero_lt_one hx) hx1)
        rw [toRat_cons, natCast_toNat_floor hx, natCast_toNat_floor hy,
          ih _ hz_lt (one_lt_inv_fract hy1) rfl, inv_inv, Int.floor_add_fract, inv_inv,
          Int.floor_add_fract]

private lemma add_inv_props {a : ℕ} {y : ℚ} (hy : 1 < y) :
    ((a : ℚ) + y⁻¹).den ≠ 1 ∧ ⌊(a : ℚ) + y⁻¹⌋ = (a : ℤ) ∧
      (Int.fract ((a : ℚ) + y⁻¹))⁻¹ = y := by
  have hy0 : 0 < y⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hy)
  have hy1 : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy
  have hfl : ⌊(a : ℚ) + y⁻¹⌋ = (a : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by simp [hy0.le], by push_cast; linarith⟩
  have hfr : (Int.fract ((a : ℚ) + y⁻¹))⁻¹ = y := by
    rw [Int.fract, hfl]; push_cast; rw [add_sub_cancel_left, inv_inv]
  refine ⟨fun hden ↦ ?_, hfl, hfr⟩
  have hint := Rat.intCast_num_of_den_eq_one hden
  have hfl_num : ⌊(a : ℚ) + y⁻¹⌋ = ((a : ℚ) + y⁻¹).num := by
    conv_lhs => rw [← hint]
    exact Int.floor_intCast _
  have : (a : ℚ) + y⁻¹ = (a : ℚ) := by rw [← hint, ← hfl_num, hfl]; norm_cast
  linarith

@[simp] theorem ofRat_toRat (cf : EvenCF) : ofRat cf.toRat cf.one_lt_toRat = cf := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb =>
    rw [ofRat]; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | hb2
    · have hval : (single a 1 ha hb).toRat = ((a + 1 : ℕ) : ℚ) := by
        rw [toRat_single]; push_cast; ring
      have hden : (single a 1 ha hb).toRat.den = 1 := hval ▸ Rat.den_natCast _
      have hnat : (single a 1 ha hb).toRat.num.natAbs - 1 = a := by
        have hnum : (single a 1 ha hb).toRat.num = (a + 1 : ℕ) := hval ▸ Rat.num_natCast _
        rw [hnum]; omega
      simp only [hden, ↓reduceDIte]; apply EvenCF.ext; rw [single_pairs, single_pairs, hnat]
    · obtain ⟨hden, hfl, hfr⟩ := add_inv_props (a := a) (y := (b : ℚ)) (by exact_mod_cast hb2)
      have hden' : (single a b ha hb).toRat.den ≠ 1 := by simpa using hden
      have hy_eq : (Int.fract (single a b ha hb).toRat)⁻¹ = (b : ℚ) := by rwa [toRat_single]
      have hy1 : ((Int.fract (single a b ha hb).toRat)⁻¹).den = 1 := hy_eq ▸ Rat.den_natCast b
      simp only [hden', ↓reduceDIte, hy1]; apply EvenCF.ext
      rw [single_pairs, single_pairs, hy_eq, toRat_single, hfl]; simp
  | cons a b ha hb rest ih =>
    have hrest : 1 < rest.toRat := rest.one_lt_toRat
    obtain ⟨hyden, hyfl, hyfr⟩ := add_inv_props (a := b) hrest
    set y : ℚ := (b : ℚ) + rest.toRat⁻¹
    have hy_gt : 1 < y := by
      have hb1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
      have hr0 : (0 : ℚ) < rest.toRat⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hrest)
      linarith
    obtain ⟨hxden, hxfl, hxfr⟩ := add_inv_props (a := a) hy_gt
    have hxden' : (cons a b ha hb rest).toRat.den ≠ 1 := by simpa [y] using hxden
    have hy_rec : (Int.fract (cons a b ha hb rest).toRat)⁻¹ = y := by rw [toRat_cons]; exact hxfr
    have hy1 : ¬ ((Int.fract (cons a b ha hb rest).toRat)⁻¹).den = 1 := hy_rec ▸ hyden
    conv_lhs => rw [ofRat]
    simp only [hxden', ↓reduceDIte, hy1]; apply EvenCF.ext
    rw [cons_pairs, cons_pairs, List.cons.injEq, Prod.mk.injEq]
    have hcongr : ∀ (w : ℚ) (hw : 1 < w), w = rest.toRat → (ofRat w hw).pairs = rest.pairs := by
      rintro _ _ rfl; rw [ih]
    refine ⟨⟨?_, by rw [hy_rec, hyfl]; simp⟩, hcongr _ _ (by rw [hy_rec]; exact hyfr)⟩
    rw [toRat_cons, show (b : ℚ) + rest.toRat⁻¹ = y from rfl, hxfl]; simp

end EvenCF

/-- Canonical bijection between even-length positive continued fractions $[a_1, a_2, \dots, a_{2m}]$
and rational numbers strictly greater than $1$. -/
def evenCFEquivRatGtOne : EvenCF ≃ {x : ℚ // 1 < x} where
  toFun cf := ⟨cf.toRat, cf.one_lt_toRat⟩
  invFun x := EvenCF.ofRat x.1 x.2
  left_inv cf := cf.ofRat_toRat
  right_inv x := Subtype.ext (EvenCF.toRat_ofRat x.2)
@[simp] lemma evenCFEquivRatGtOne_apply_coe (cf : EvenCF) :
    (evenCFEquivRatGtOne cf : ℚ) = cf.toRat := by rfl
@[simp] lemma evenCFEquivRatGtOne_symm_apply (x : {x : ℚ // 1 < x}) :
    evenCFEquivRatGtOne.symm x = EvenCF.ofRat x.1 x.2 := by rfl

/-! ### Part 2: Matrix generators, coprime polynomial numerators/denominators, and `qContFract` -/

/-- Classical upper-triangular generator $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{SL}_2(\mathbb{Z})$. -/
def matA : SL(2, ℤ) := ⟨Matrix.of ![![1, 1], ![0, 1]], by decide⟩
lemma matA_coe : (matA : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![0, 1]] := by rfl
/-- `matA` agrees with `ModularGroup.T`. -/
lemma matA_eq_T : matA = ModularGroup.T := by ext i j; fin_cases i <;> fin_cases j <;> decide
/-- Classical lower-triangular generator $B = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ in
$\mathrm{SL}_2(\mathbb{Z})$. -/
def matB : SL(2, ℤ) := ⟨Matrix.of ![![1, 0], ![1, 1]], by decide⟩
lemma matB_coe : (matB : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![1, 1]] := by rfl
private lemma matA_mul_matB_inv_mul_matA : matA * matB⁻¹ * matA = -ModularGroup.S := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
private lemma S_mul_matA_inv_mul_S_inv : ModularGroup.S * matA⁻¹ * ModularGroup.S⁻¹ = matB := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The projections of $A$ and $B$ generate $\mathrm{PSL}_2(\mathbb{Z})$. -/
theorem closure_pslA_pslB : Subgroup.closure {(matA : PSL(2, ℤ)), (matB : PSL(2, ℤ))} = ⊤ := by
  rw [eq_top_iff]; intro g _; induction g using QuotientGroup.induction_on with
  | H m =>
    have hm : m ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    refine Subgroup.closure_induction (p := fun (x : SL(2, ℤ)) _ ↦
        (x : PSL(2, ℤ)) ∈ Subgroup.closure {(matA : PSL(2, ℤ)), (matB : PSL(2, ℤ))})
      (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [QuotientGroup.mk_mul]; exact mul_mem hx hy)
      (fun x _ hx ↦ by rw [QuotientGroup.mk_inv]; exact inv_mem hx) hm
    rcases Set.mem_insert_iff.mp hx with rfl | hT
    · rw [← Matrix.ProjectiveSpecialLinearGroup.mk_neg ModularGroup.S, ← matA_mul_matB_inv_mul_matA,
        QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact mul_mem (mul_mem (Subgroup.subset_closure (by simp))
        (inv_mem (Subgroup.subset_closure (by simp)))) (Subgroup.subset_closure (by simp))
    · rw [(Set.mem_singleton_iff.mp hT), ← matA_eq_T]; exact Subgroup.subset_closure (by simp)

noncomputable section
/-- Classical decidable equality on `RatFunc ℚ` for local projective coordinates. -/
local instance instDecidableEqRatFunc : DecidableEq (RatFunc ℚ) := Classical.decEq _

/-- Polynomial $q$-deformed generator $A_q = \begin{pmatrix} X & 1 \\ 0 & 1 \end{pmatrix}$. -/
def qMatA : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.of ![![Polynomial.X, 1], ![0, 1]]
lemma qMatA_def : qMatA = Matrix.of ![![Polynomial.X, 1], ![0, 1]] := by rfl
/-- Polynomial $q$-deformed generator $B_q = \begin{pmatrix} X & 0 \\ X & 1 \end{pmatrix}$. -/
def qMatB : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.of ![![Polynomial.X, 0], ![Polynomial.X, 1]]
lemma qMatB_def : qMatB = Matrix.of ![![Polynomial.X, 0], ![Polynomial.X, 1]] := by rfl
@[simp] lemma det_qMatA : qMatA.det = Polynomial.X := by simp [qMatA, Matrix.det_fin_two]
@[simp] lemma det_qMatB : qMatB.det = Polynomial.X := by simp [qMatB, Matrix.det_fin_two]

/-- Explicit closed form for powers $A_q^a$ in terms of $q$-integers $[a]_X$. -/
theorem qMatA_pow (a : ℕ) :
    qMatA ^ a = Matrix.of ![![Polynomial.X ^ a, QAnalogue.polyQInt ℤ a], ![0, 1]] := by
  induction a with
  | zero => refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  | succ a ih =>
    rw [pow_succ, ih]; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [qMatA, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, QAnalogue.polyQInt_succ, add_comm]
/-- Explicit closed form for powers $B_q^b$ in terms of $q$-integers $[b]_X$. -/
theorem qMatB_pow (b : ℕ) :
    qMatB ^ b =
      Matrix.of ![![Polynomial.X ^ b, 0], ![Polynomial.X * QAnalogue.polyQInt ℤ b, 1]] := by
  induction b with
  | zero => refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  | succ b ih =>
    have h10 : Polynomial.X * QAnalogue.polyQInt ℤ b * Polynomial.X + Polynomial.X =
        Polynomial.X * QAnalogue.polyQInt ℤ (b + 1) := by
      rw [QAnalogue.polyQInt_def, QAnalogue.polyQInt_def, QAnalogue.qInt_succ']; ring
    rw [pow_succ, ih]; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [qMatB, Matrix.mul_apply, Fin.sum_univ_two, pow_succ, h10]

/-- Canonical ring homomorphism $\mathbb{Z}[X] \to+* \mathbb{Q}(X)$ sending $X \mapsto X$. -/
def intPolyToRatFunc : ℤ[X] →+* RatFunc ℚ := (Polynomial.aeval (RatFunc.X : RatFunc ℚ)).toRingHom
lemma intPolyToRatFunc_def (P : ℤ[X]) :
    intPolyToRatFunc P = Polynomial.aeval (RatFunc.X : RatFunc ℚ) P := by rfl
@[simp] lemma intPolyToRatFunc_X : intPolyToRatFunc Polynomial.X = RatFunc.X := by
  simp [intPolyToRatFunc_def]
@[simp] lemma intPolyToRatFunc_polyQInt (n : ℕ) :
    intPolyToRatFunc (QAnalogue.polyQInt ℤ n) = QAnalogue.qInt (RatFunc.X : RatFunc ℚ) n := by
  simp [intPolyToRatFunc_def]
/-- `intPolyToRatFunc` agrees with `Polynomial.map` to $\mathbb{Q}[X]$ followed by `algebraMap`. -/
lemma intPolyToRatFunc_eq_algebraMap_map (P : ℤ[X]) :
    intPolyToRatFunc P = algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) := by
  rw [intPolyToRatFunc_def]; induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; simp
/-- The canonical embedding $\mathbb{Z}[X] \to+* \mathbb{Q}(X)$ is injective. -/
lemma intPolyToRatFunc_injective : Function.Injective intPolyToRatFunc := fun _ _ hpq ↦ by
  rw [intPolyToRatFunc_eq_algebraMap_map, intPolyToRatFunc_eq_algebraMap_map] at hpq
  exact Polynomial.map_injective _ (Int.cast_injective (α := ℚ))
    ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hpq)
/-- Nonzero integer polynomials map to nonzero rational functions in $\mathbb{Q}(X)$. -/
lemma intPolyToRatFunc_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : intPolyToRatFunc P ≠ 0 :=
  fun h ↦ hP (intPolyToRatFunc_injective (h.trans intPolyToRatFunc.map_zero.symm))
private lemma intPolyToRatFunc_ne_zero_of_coeff_zero {Q : ℤ[X]} (h : Q.coeff 0 = 1) :
    intPolyToRatFunc Q ≠ 0 := intPolyToRatFunc_ne_zero (P := Q) fun h0 ↦ by simp [h0] at h
private lemma intPolyToRatFunc_ne_zero_of_eval_one_pos {P : ℤ[X]} (h : 0 < P.eval 1) :
    intPolyToRatFunc P ≠ 0 := intPolyToRatFunc_ne_zero (P := P) fun h0 ↦ by simp [h0] at h

namespace EvenCF
private def qMatrixAux : List (ℕ × ℕ) → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | [(a, b)] => qMatA ^ a * qMatB ^ (b - 1)
  | (a, b) :: p :: rest => qMatA ^ a * qMatB ^ b * qMatrixAux (p :: rest)
/-- Polynomial matrix product $A_q^{a_1} B_q^{a_2} \cdots A_q^{a_{2m-1}} B_q^{a_{2m}-1}$ of `cf`. -/
def qMatrix (cf : EvenCF) : Matrix (Fin 2) (Fin 2) ℤ[X] := qMatrixAux cf.pairs
@[simp] lemma qMatrix_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).qMatrix = qMatA ^ a * qMatB ^ (b - 1) := by rfl
@[simp] lemma qMatrix_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).qMatrix = qMatA ^ a * qMatB ^ b * cf.qMatrix := by
  rcases cf with ⟨_ | ⟨p, rest⟩, hne, _, _⟩; · exact absurd rfl hne
  · dsimp [qMatrix, cons, qMatrixAux]
/-- Numerator polynomial $\mathcal{R}(X) \in \mathbb{Z}[X]$ of the $q$-rational of `cf`. -/
def numPoly (cf : EvenCF) : ℤ[X] := (cf.qMatrix *ᵥ ![1, 1]) 0
lemma numPoly_def (cf : EvenCF) : cf.numPoly = (cf.qMatrix *ᵥ ![1, 1]) 0 := by rfl
/-- Denominator polynomial $\mathcal{S}(X) \in \mathbb{Z}[X]$ of the $q$-rational of `cf`. -/
def denPoly (cf : EvenCF) : ℤ[X] := (cf.qMatrix *ᵥ ![1, 1]) 1
lemma denPoly_def (cf : EvenCF) : cf.denPoly = (cf.qMatrix *ᵥ ![1, 1]) 1 := by rfl
/-- Applying `cf.qMatrix` to $(1, 1)^T$ yields `(cf.numPoly, cf.denPoly)`. -/
lemma qMatrix_mulVec_ones (cf : EvenCF) : cf.qMatrix *ᵥ ![1, 1] = ![cf.numPoly, cf.denPoly] := by
  ext i; fin_cases i <;> rfl
private lemma X_mul_polyQInt_pred_add_one {b : ℕ} (hb : 0 < b) :
    Polynomial.X * QAnalogue.polyQInt ℤ (b - 1) + 1 = QAnalogue.polyQInt ℤ b := by
  conv_rhs => rw [← Nat.sub_add_cancel hb]
  rw [QAnalogue.polyQInt_def, QAnalogue.polyQInt_def, QAnalogue.qInt_succ', add_comm]
/-- Closed form for `numPoly` on a length-two continued fraction $[a, b]$. -/
lemma numPoly_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).numPoly =
      Polynomial.X ^ (a + b - 1) + QAnalogue.polyQInt ℤ a * QAnalogue.polyQInt ℤ b := by
  rw [numPoly_def, qMatrix_single, ← Matrix.mulVec_mulVec, qMatB_pow, qMatA_pow]
  simp only [Matrix.mulVec_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, add_zero]
  rw [X_mul_polyQInt_pred_add_one hb, ← pow_add, show a + (b - 1) = a + b - 1 by omega]
/-- Closed form for `denPoly` on a length-two continued fraction $[a, b]$. -/
lemma denPoly_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).denPoly = QAnalogue.polyQInt ℤ b := by
  rw [denPoly_def, qMatrix_single, ← Matrix.mulVec_mulVec, qMatB_pow, qMatA_pow]
  simp only [Matrix.mulVec_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, mul_one, zero_mul, zero_add, add_zero]
  exact X_mul_polyQInt_pred_add_one hb
/-- Recurrence for `numPoly` when prepending a pair $(a, b)$. -/
lemma numPoly_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).numPoly =
      Polynomial.X ^ (a + b) * cf.numPoly + QAnalogue.polyQInt ℤ a *
        (Polynomial.X * QAnalogue.polyQInt ℤ b * cf.numPoly + cf.denPoly) := by
  rw [numPoly_def, qMatrix_cons, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, qMatrix_mulVec_ones, qMatB_pow, qMatA_pow]
  simp only [Matrix.mulVec_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, add_zero, one_mul, ← mul_assoc, ← pow_add]
/-- Recurrence for `denPoly` when prepending a pair $(a, b)$. -/
lemma denPoly_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).denPoly =
      Polynomial.X * QAnalogue.polyQInt ℤ b * cf.numPoly + cf.denPoly := by
  rw [denPoly_def, qMatrix_cons, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, qMatrix_mulVec_ones, qMatB_pow, qMatA_pow]
  simp only [Matrix.mulVec_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring
/-- The determinant of `cf.qMatrix` is $X^{N - 1}$ where $N = \sum_{i=1}^{2m} a_i$. -/
theorem det_qMatrix (cf : EvenCF) : cf.qMatrix.det = Polynomial.X ^ (cf.totalSum - 1) := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb =>
    rw [qMatrix_single, Matrix.det_mul, Matrix.det_pow, Matrix.det_pow, det_qMatA, det_qMatB,
      ← pow_add, totalSum_single]; congr 1; omega
  | cons a b ha hb rest ih =>
    have := rest.two_le_totalSum
    rw [qMatrix_cons, Matrix.det_mul, Matrix.det_mul, Matrix.det_pow, Matrix.det_pow, det_qMatA,
      det_qMatB, ih, ← pow_add, ← pow_add, totalSum_cons]; congr 1; omega
private lemma coeff_zero_polyQInt_of_pos {n : ℕ} (hn : 0 < n) :
    (QAnalogue.polyQInt ℤ n).coeff 0 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [QAnalogue.polyQInt_def, QAnalogue.qInt_succ']; simp
/-- Both `numPoly` and `denPoly` have constant term $1$. -/
theorem coeff_zero_numPoly_and_denPoly (cf : EvenCF) :
    cf.numPoly.coeff 0 = 1 ∧ cf.denPoly.coeff 0 = 1 := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb =>
    rw [numPoly_single, denPoly_single]; have hab : (0 : ℕ) ≠ a + b - 1 := by omega
    simp [coeff_zero_polyQInt_of_pos ha, coeff_zero_polyQInt_of_pos hb, Polynomial.coeff_X_pow, hab,
      Polynomial.mul_coeff_zero]
  | cons a b ha hb rest ih =>
    have hden : (cons a b ha hb rest).denPoly.coeff 0 = 1 := by
      rw [denPoly_cons, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_X_mul_zero, zero_add,
        ih.2]
    refine ⟨?_, hden⟩
    rw [numPoly_cons, ← denPoly_cons a b ha hb rest]; have hab : (0 : ℕ) ≠ a + b := by omega
    simp [Polynomial.coeff_X_pow, hab, Polynomial.mul_coeff_zero, coeff_zero_polyQInt_of_pos ha,
      hden]
@[simp] theorem coeff_zero_numPoly (cf : EvenCF) : cf.numPoly.coeff 0 = 1 :=
  cf.coeff_zero_numPoly_and_denPoly.1
@[simp] theorem coeff_zero_denPoly (cf : EvenCF) : cf.denPoly.coeff 0 = 1 :=
  cf.coeff_zero_numPoly_and_denPoly.2
/-- The numerator polynomial `cf.numPoly` is nonzero. -/
theorem numPoly_ne_zero (cf : EvenCF) : cf.numPoly ≠ 0 := fun h ↦ by
  have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h; simp at this
/-- The denominator polynomial `cf.denPoly` is nonzero. -/
theorem denPoly_ne_zero (cf : EvenCF) : cf.denPoly ≠ 0 := fun h ↦ by
  have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h; simp at this
private lemma isUnit_of_dvd_X_pow_of_isUnit_eval_zero {d : ℤ[X]} :
    ∀ (k : ℕ), d ∣ Polynomial.X ^ k → IsUnit (d.eval 0) → IsUnit d
  | 0, hd, _ => isUnit_of_dvd_one (by simpa using hd)
  | k + 1, ⟨q, hq⟩, h0 => by
    have hprod0 : d.eval 0 * q.eval 0 = 0 := by
      simpa [pow_succ] using congrArg (Polynomial.eval 0) hq.symm
    have hq0 : q.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact (mul_eq_zero.mp hprod0).resolve_left h0.ne_zero
    obtain ⟨q', rfl⟩ := Polynomial.X_dvd_iff.mpr hq0
    refine isUnit_of_dvd_X_pow_of_isUnit_eval_zero k
      ⟨q', mul_left_cancel₀ Polynomial.X_ne_zero ?_⟩ h0
    calc Polynomial.X * Polynomial.X ^ k = Polynomial.X ^ (k + 1) := (pow_succ' _ _).symm
      _ = d * (Polynomial.X * q') := hq
      _ = Polynomial.X * (d * q') := by ring
private lemma exists_bezout_X_pow (cf : EvenCF) :
    ∃ u v : ℤ[X], cf.numPoly * u - cf.denPoly * v = Polynomial.X ^ (cf.totalSum - 1) := by
  let E : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.of ![![1, 0], ![1, 1]]
  let M : Matrix (Fin 2) (Fin 2) ℤ[X] := cf.qMatrix * E
  have hE : E.det = 1 := by simp [E, Matrix.det_fin_two]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = Polynomial.X ^ (cf.totalSum - 1) := by
    rw [← Matrix.det_fin_two, show M = cf.qMatrix * E from rfl, Matrix.det_mul, cf.det_qMatrix, hE,
      mul_one]
  have hM00 : M 0 0 = cf.numPoly := by
    simp [M, E, numPoly_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec_fin_two]
  have hM10 : M 1 0 = cf.denPoly := by
    simp [M, E, denPoly_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec_fin_two]
  exact ⟨M 1 1, M 0 1, by linear_combination hdet + (M 0 1) * hM10 - (M 1 1) * hM00⟩
/-- The numerator and denominator polynomials $\mathcal{R}(X), \mathcal{S}(X) \in \mathbb{Z}[X]$ of
any $q$-rational are relatively prime in $\mathbb{Z}[X]$. -/
theorem isRelPrime_numPoly_denPoly (cf : EvenCF) : IsRelPrime cf.numPoly cf.denPoly := by
  intro d hd_num hd_den; obtain ⟨u, v, hbez⟩ := cf.exists_bezout_X_pow
  have hd_pow : d ∣ Polynomial.X ^ (cf.totalSum - 1) :=
    hbez ▸ dvd_sub (dvd_mul_of_dvd_left hd_num u) (dvd_mul_of_dvd_left hd_den v)
  have hd0 : d.eval 0 ∣ 1 := by
    have h1 : cf.numPoly.eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, cf.coeff_zero_numPoly]
    obtain ⟨w, hw⟩ := hd_num; exact h1 ▸ ⟨w.eval 0, by simp [hw]⟩
  exact isUnit_of_dvd_X_pow_of_isUnit_eval_zero _ hd_pow (isUnit_of_dvd_one hd0)
private lemma eval_one_pos_coprime_and_div (cf : EvenCF) :
    0 < cf.denPoly.eval 1 ∧ Nat.Coprime (cf.numPoly.eval 1).natAbs (cf.denPoly.eval 1).natAbs ∧
      ((cf.numPoly.eval 1 : ℤ) : ℚ) / ((cf.denPoly.eval 1 : ℤ) : ℚ) = cf.toRat := by
  have hpos_div : 0 < cf.numPoly.eval 1 ∧ 0 < cf.denPoly.eval 1 ∧
      ((cf.numPoly.eval 1 : ℤ) : ℚ) / ((cf.denPoly.eval 1 : ℤ) : ℚ) = cf.toRat := by
    induction cf using EvenCF.induction_on with
    | single a b ha hb =>
      rw [numPoly_single, denPoly_single, toRat_single]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
        Polynomial.eval_mul, QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left]
      have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
      have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      exact ⟨by positivity, hb', by push_cast; field_simp; ring⟩
    | cons a b ha hb rest ih =>
      rcases ih with ⟨hnum_pos, hden_pos, hdiv⟩
      rw [numPoly_cons, denPoly_cons, toRat_cons]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, one_mul, QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left]
      have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      have hb' : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
      set p : ℤ := rest.numPoly.eval 1; set q : ℤ := rest.denPoly.eval 1
      have hpq_pos : 0 < (b : ℤ) * p + q := by positivity
      have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hnum_pos.ne'
      have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hpq_ne : ((b : ℤ) * p + q : ℚ) ≠ 0 := by exact_mod_cast hpq_pos.ne'
      exact ⟨by positivity, hpq_pos, by rw [← hdiv]; push_cast; rw [inv_div]; field_simp; ring⟩
  obtain ⟨u, v, hbez⟩ := cf.exists_bezout_X_pow
  have hcop : IsCoprime (cf.numPoly.eval 1) (cf.denPoly.eval 1) := ⟨u.eval 1, -v.eval 1, by
    have h1 := congrArg (Polynomial.eval 1) hbez
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow] at h1; linarith⟩
  exact ⟨hpos_div.2.1, Int.isCoprime_iff_nat_coprime.mp hcop, hpos_div.2.2⟩
/-- Specializing $\mathcal{R}(X)$ at $X = 1$ recovers the reduced numerator of `cf.toRat`. -/
@[simp] theorem eval_one_numPoly (cf : EvenCF) : cf.numPoly.eval 1 = cf.toRat.num := by
  obtain ⟨hden_pos, hcop, hdiv⟩ := cf.eval_one_pos_coprime_and_div
  rw [← hdiv, Rat.num_div_eq_of_coprime hden_pos hcop]
/-- Specializing $\mathcal{S}(X)$ at $X = 1$ recovers the reduced denominator of `cf.toRat`. -/
@[simp] theorem eval_one_denPoly (cf : EvenCF) : cf.denPoly.eval 1 = (cf.toRat.den : ℤ) := by
  obtain ⟨hden_pos, hcop, hdiv⟩ := cf.eval_one_pos_coprime_and_div
  rw [← hdiv, Rat.den_div_eq_of_coprime hden_pos hcop]

private noncomputable def evalQContFract : List (ℕ × ℕ) → RatFunc ℚ
  | [] => 0
  | [(a, b)] => QAnalogue.qInt (RatFunc.X : RatFunc ℚ) a +
      (RatFunc.X : RatFunc ℚ) ^ a / QAnalogue.qInt (RatFunc.X : RatFunc ℚ)⁻¹ b
  | (a, b) :: p :: rest => QAnalogue.qInt (RatFunc.X : RatFunc ℚ) a +
      (RatFunc.X : RatFunc ℚ) ^ a / (QAnalogue.qInt (RatFunc.X : RatFunc ℚ)⁻¹ b +
        ((RatFunc.X : RatFunc ℚ) ^ b)⁻¹ / evalQContFract (p :: rest))

/-- Direct nested $q$-continued fraction evaluation of `cf : EvenCF` in $\mathbb{Q}(X)$. -/
def qContFract (cf : EvenCF) : RatFunc ℚ := evalQContFract cf.pairs
@[simp] lemma qContFract_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (single a b ha hb).qContFract = QAnalogue.qInt (RatFunc.X : RatFunc ℚ) a +
      (RatFunc.X : RatFunc ℚ) ^ a / QAnalogue.qInt (RatFunc.X : RatFunc ℚ)⁻¹ b := by rfl
@[simp] lemma qContFract_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (cons a b ha hb cf).qContFract = QAnalogue.qInt (RatFunc.X : RatFunc ℚ) a +
      (RatFunc.X : RatFunc ℚ) ^ a / (QAnalogue.qInt (RatFunc.X : RatFunc ℚ)⁻¹ b +
        ((RatFunc.X : RatFunc ℚ) ^ b)⁻¹ / cf.qContFract) := by
  rcases cf with ⟨_ | ⟨p, rest⟩, hne, _, _⟩
  · exact absurd rfl hne
  · dsimp [qContFract, cons, evalQContFract]

private lemma pow_mul_qInt_inv {F : Type*} [Field F] {q : F} (hq : q ≠ 0) :
    ∀ {b : ℕ}, 0 < b → q ^ (b - 1) * QAnalogue.qInt q⁻¹ b = QAnalogue.qInt q b
  | 0, hb => absurd hb (Nat.lt_irrefl 0)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_mul_qInt_inv hq (Nat.succ_pos k)
    change q ^ (k + 1) * QAnalogue.qInt q⁻¹ (k + 2) = QAnalogue.qInt q (k + 2)
    change q ^ k * QAnalogue.qInt q⁻¹ (k + 1) = QAnalogue.qInt q (k + 1) at ih
    rw [QAnalogue.qInt_succ' q⁻¹ (k + 1), pow_succ, mul_add, mul_one, mul_assoc (q ^ k) q,
      mul_inv_cancel_left₀ hq, ih, add_comm, ← pow_succ, (QAnalogue.qInt_succ q (k + 1)).symm]

/-- The nested $q$-continued fraction `cf.qContFract` equals $\mathcal{R}(X) / \mathcal{S}(X)$. -/
theorem qContFract_eq_numPoly_div_denPoly (cf : EvenCF) :
    cf.qContFract = intPolyToRatFunc cf.numPoly / intPolyToRatFunc cf.denPoly := by
  let X : RatFunc ℚ := RatFunc.X
  have hX : X ≠ 0 := RatFunc.X_ne_zero
  induction cf using EvenCF.induction_on with
  | single a b ha hb =>
    have hV_ne := intPolyToRatFunc_ne_zero (single a b ha hb).denPoly_ne_zero
    have hV_eq : intPolyToRatFunc (single a b ha hb).denPoly = QAnalogue.qInt X b := by
      simp [denPoly_single, X]
    have hU_eq : intPolyToRatFunc (single a b ha hb).numPoly =
        X ^ (a + b - 1) + QAnalogue.qInt X a * QAnalogue.qInt X b := by simp [numPoly_single, X]
    have hqb_ne : QAnalogue.qInt X b ≠ 0 := hV_eq ▸ hV_ne
    have hinv_b : QAnalogue.qInt X⁻¹ b = QAnalogue.qInt X b / X ^ (b - 1) :=
      (eq_div_iff (pow_ne_zero _ hX)).mpr (by rw [mul_comm, pow_mul_qInt_inv hX hb])
    rw [qContFract_single, show (RatFunc.X : RatFunc ℚ) = X from rfl, hinv_b, div_div_eq_mul_div,
      hU_eq, hV_eq, eq_div_iff hqb_ne, add_mul, div_mul_cancel₀ _ hqb_ne, ← pow_add,
      show a + (b - 1) = a + b - 1 by omega]; ring
  | cons a b ha hb rest ih =>
    set U := intPolyToRatFunc rest.numPoly; set V := intPolyToRatFunc rest.denPoly
    have hU_ne : U ≠ 0 := intPolyToRatFunc_ne_zero rest.numPoly_ne_zero
    have hden_ne := intPolyToRatFunc_ne_zero (cons a b ha hb rest).denPoly_ne_zero
    have hden_eq : intPolyToRatFunc (cons a b ha hb rest).denPoly =
        X * QAnalogue.qInt X b * U + V := by simp [denPoly_cons, U, V, X]
    have hnum_eq : intPolyToRatFunc (cons a b ha hb rest).numPoly =
        X ^ (a + b) * U + QAnalogue.qInt X a * (X * QAnalogue.qInt X b * U + V) := by
      simp [numPoly_cons, U, V, X]
    have hpow_b : X ^ b = X * X ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
    have hW_ne : X * QAnalogue.qInt X b * U + V ≠ 0 := hden_eq ▸ hden_ne
    have hD : QAnalogue.qInt X⁻¹ b + (X ^ b)⁻¹ / (U / V) =
        (X * QAnalogue.qInt X b * U + V) / (X ^ b * U) := by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero b hX) hU_ne), add_mul]
      have h1 : QAnalogue.qInt X⁻¹ b * (X ^ b * U) = X * QAnalogue.qInt X b * U := by
        calc QAnalogue.qInt X⁻¹ b * (X ^ b * U)
            = (X ^ (b - 1) * QAnalogue.qInt X⁻¹ b) * X * U := by rw [hpow_b]; ring
          _ = X * QAnalogue.qInt X b * U := by rw [pow_mul_qInt_inv hX hb]; ring
      have h2 : ((X ^ b)⁻¹ / (U / V)) * (X ^ b * U) = V := by field_simp
      rw [h1, h2]
    rw [qContFract_cons, show (RatFunc.X : RatFunc ℚ) = X from rfl, ih, hD, div_div_eq_mul_div,
      hnum_eq, hden_eq, eq_div_iff hW_ne, add_mul, div_mul_cancel₀ _ hW_ne, pow_add]; ring

end EvenCF

/-- Numerator polynomial $\mathcal{R}(X) \in \mathbb{Z}[X]$ of $[x]_q$ for $x > 1$. -/
def qRationalNum (x : ℚ) (hx : 1 < x) : ℤ[X] := (EvenCF.ofRat x hx).numPoly
lemma qRationalNum_def (x : ℚ) (hx : 1 < x) : qRationalNum x hx = (EvenCF.ofRat x hx).numPoly := by
  rfl
/-- Denominator polynomial $\mathcal{S}(X) \in \mathbb{Z}[X]$ of $[x]_q$ for $x > 1$. -/
def qRationalDen (x : ℚ) (hx : 1 < x) : ℤ[X] := (EvenCF.ofRat x hx).denPoly
lemma qRationalDen_def (x : ℚ) (hx : 1 < x) : qRationalDen x hx = (EvenCF.ofRat x hx).denPoly := by
  rfl
@[simp] lemma qRationalNum_toRat (cf : EvenCF) :
    qRationalNum cf.toRat cf.one_lt_toRat = cf.numPoly := by simp [qRationalNum]
@[simp] lemma qRationalDen_toRat (cf : EvenCF) :
    qRationalDen cf.toRat cf.one_lt_toRat = cf.denPoly := by simp [qRationalDen]
/-- For every rational $x > 1$, `qRationalNum x hx` and `qRationalDen x hx` are relatively prime. -/
theorem isRelPrime_qRationalNum_qRationalDen {x : ℚ} (hx : 1 < x) :
    IsRelPrime (qRationalNum x hx) (qRationalDen x hx) :=
  (EvenCF.ofRat x hx).isRelPrime_numPoly_denPoly
@[simp] theorem eval_one_qRationalNum {x : ℚ} (hx : 1 < x) :
    (qRationalNum x hx).eval 1 = x.num := by
  rw [qRationalNum_def, EvenCF.eval_one_numPoly, EvenCF.toRat_ofRat]
@[simp] theorem eval_one_qRationalDen {x : ℚ} (hx : 1 < x) :
    (qRationalDen x hx).eval 1 = (x.den : ℤ) := by
  rw [qRationalDen_def, EvenCF.eval_one_denPoly, EvenCF.toRat_ofRat]

/-! ### Part 3: Full $q$-deformation `qRational` and $\mathrm{PSL}_2(\mathbb{Z})$-equivariance -/

private lemma sb_sub_one_measure_lt {x : ℚ} (hx : 1 < x) :
    (x - 1).num.natAbs + (x - 1).den < x.num.natAbs + x.den := by
  have hden : (x - 1).den = x.den := by
    rw [sub_eq_add_neg, show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num, Rat.add_intCast_den]
  have hd_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have hlt : ((x - 1).num : ℚ) / (x.den : ℚ) < (x.num : ℚ) / (x.den : ℚ) := by
    rw [← hden, Rat.num_div_den, hden, Rat.num_div_den]; exact sub_lt_self x zero_lt_one
  have hnum_lt : (x - 1).num < x.num := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hd_pos).mp hlt
  have := Rat.num_pos.mpr (lt_trans zero_lt_one hx)
  have := Rat.num_pos.mpr (sub_pos.mpr hx); rw [hden]; omega
private lemma sb_div_one_sub_measure_lt {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x / (1 - x)).num.natAbs + (x / (1 - x)).den < x.num.natAbs + x.den := by
  have hx_num : 0 < x.num := Rat.num_pos.mpr hx0
  have hd_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have hnum_lt : x.num < (x.den : ℤ) := by
    exact_mod_cast (show (x.num : ℚ) < (x.den : ℚ) from
      (div_lt_one hd_pos).mp (by rwa [Rat.num_div_den]))
  set d' : ℤ := (x.den : ℤ) - x.num
  have hd'_pos : 0 < d' := by omega
  have hdiv_eq : x / (1 - x) = (x.num : ℚ) / (d' : ℚ) := by
    dsimp [d']; push_cast; conv_lhs => rw [← Rat.num_div_den x]
    rw [show 1 - (x.num : ℚ) / x.den = (x.den - x.num : ℚ) / x.den by field_simp,
      div_div_div_cancel_right₀ hd_pos.ne']
  have hcop : Nat.Coprime x.num.natAbs d'.natAbs := Nat.coprime_self_add_right.mp
    (by have h := x.reduced; rwa [show x.den = x.num.natAbs + d'.natAbs by omega] at h)
  have hnum_new : (x / (1 - x)).num = x.num := hdiv_eq ▸ Rat.num_div_eq_of_coprime hd'_pos hcop
  have hden_new : ((x / (1 - x)).den : ℤ) = d' := hdiv_eq ▸ Rat.den_div_eq_of_coprime hd'_pos hcop
  rw [hnum_new]; omega

/-- Stern–Brocot $q$-deformation for strictly positive rational numbers $x > 0$. -/
def qRationalPos (x : ℚ) (hx : 0 < x) : RatFunc ℚ :=
  if hx1 : x = 1 then 1
  else if hgt : 1 < x then 1 + RatFunc.X * qRationalPos (x - 1) (sub_pos.mpr hgt)
  else
    let z := qRationalPos (x / (1 - x))
      (div_pos hx (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hgt) hx1)))
    RatFunc.X * z / (1 + RatFunc.X * z)
termination_by x.num.natAbs + x.den
decreasing_by
  · exact sb_sub_one_measure_lt hgt
  · exact sb_div_one_sub_measure_lt hx (lt_of_le_of_ne (le_of_not_gt hgt) hx1)
private lemma qRationalPos_congr {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (h : x = y) :
    qRationalPos x hx = qRationalPos y hy := by subst h; rfl
@[simp] lemma qRationalPos_one : qRationalPos 1 zero_lt_one = 1 := by rw [qRationalPos]; simp
/-- Translation recurrence $[x + 1]_q = 1 + q [x]_q$ on strictly positive rationals. -/
lemma qRationalPos_add_one {x : ℚ} (hx : 0 < x) :
    qRationalPos (x + 1) (by linarith) = 1 + RatFunc.X * qRationalPos x hx := by
  have hgt : 1 < x + 1 := by linarith
  conv_lhs => rw [qRationalPos]
  simp [hgt.ne', hgt]
/-- Lower-triangular recurrence $[x / (x + 1)]_q = q [x]_q / (1 + q [x]_q)$ for $x > 0$. -/
lemma qRationalPos_actB {x : ℚ} (hx : 0 < x) :
    qRationalPos (x / (x + 1)) (div_pos hx (by linarith)) =
      RatFunc.X * qRationalPos x hx / (1 + RatFunc.X * qRationalPos x hx) := by
  have hlt : x / (x + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  conv_lhs => rw [qRationalPos]
  simp only [hlt.ne, ↓reduceDIte, not_lt_of_gt hlt]
  rw [qRationalPos_congr _ hx (by field_simp; ring)]
private lemma qRationalPos_exists_poly_rep (x : ℚ) (hx : 0 < x) :
    ∃ P Q : ℤ[X], 0 < P.eval 1 ∧ Q.coeff 0 = 1 ∧ 0 < Q.eval 1 ∧
      qRationalPos x hx = intPolyToRatFunc P / intPolyToRatFunc Q := by
  induction hm : x.num.natAbs + x.den using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have hy : 0 < x / (1 - x) := div_pos hx (sub_pos.mpr hlt)
      obtain ⟨P, Q, hP1, hQ0, hQ1, hz⟩ :=
        ih _ (hm ▸ sb_div_one_sub_measure_lt hx hlt) (x / (1 - x)) hy rfl
      have hpos_val : qRationalPos x hx = RatFunc.X * qRationalPos (x / (1 - x)) hy /
          (1 + RatFunc.X * qRationalPos (x / (1 - x)) hy) := by
        conv_lhs => rw [qRationalPos]
        simp [hlt.ne, not_lt_of_gt hlt]
      have hQP1 : 0 < (Q + Polynomial.X * P).eval 1 := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul]; linarith
      have hQ_ne := intPolyToRatFunc_ne_zero_of_coeff_zero hQ0
      have hQP_ne : intPolyToRatFunc Q + RatFunc.X * intPolyToRatFunc P ≠ 0 := by
        rw [← intPolyToRatFunc_X, ← map_mul, ← map_add]
        exact intPolyToRatFunc_ne_zero_of_eval_one_pos hQP1
      refine ⟨Polynomial.X * P, Q + Polynomial.X * P, by simpa using hP1, by simp [hQ0], hQP1, ?_⟩
      rw [hpos_val, hz, map_add, map_mul, intPolyToRatFunc_X]; field_simp
    · exact ⟨1, 1, by simp, by simp, by simp, by simp⟩
    · have hy : 0 < x - 1 := sub_pos.mpr hgt
      obtain ⟨P, Q, hP1, hQ0, hQ1, hz⟩ := ih _ (hm ▸ sb_sub_one_measure_lt hgt) (x - 1) hy rfl
      have hpos_val : qRationalPos x hx = 1 + RatFunc.X * qRationalPos (x - 1) hy := by
        conv_lhs => rw [qRationalPos]
        simp [hgt.ne', hgt]
      have hQ_ne := intPolyToRatFunc_ne_zero_of_coeff_zero hQ0
      refine ⟨Q + Polynomial.X * P, Q,
        by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul];
           linarith, hQ0, hQ1, ?_⟩
      rw [hpos_val, hz, map_add, map_mul, intPolyToRatFunc_X]; field_simp
private lemma qRationalPos_ne_zero {x : ℚ} (hx : 0 < x) : qRationalPos x hx ≠ 0 := by
  obtain ⟨P, Q, hP1, _, hQ1, heq⟩ := qRationalPos_exists_poly_rep x hx
  exact heq ▸ div_ne_zero (intPolyToRatFunc_ne_zero_of_eval_one_pos hP1)
    (intPolyToRatFunc_ne_zero_of_eval_one_pos hQ1)
private lemma one_add_X_mul_qRationalPos_ne_zero {x : ℚ} (hx : 0 < x) :
    1 + RatFunc.X * qRationalPos x hx ≠ 0 := by
  rw [← qRationalPos_add_one hx]; exact qRationalPos_ne_zero (by linarith)
private lemma qRationalPos_nat_add {y : ℚ} (hy : 0 < y) (a : ℕ) :
    qRationalPos ((a : ℚ) + y) (by positivity) = QAnalogue.qInt (RatFunc.X : RatFunc ℚ) a +
      (RatFunc.X : RatFunc ℚ) ^ a * qRationalPos y hy := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [qRationalPos_congr _ (by positivity) (show ((a + 1 : ℕ) : ℚ) + y = ((a : ℚ) + y) + 1 by
      push_cast; ring), qRationalPos_add_one (by positivity), ih, QAnalogue.qInt_succ', pow_succ']
    ring
private lemma qRationalPos_inv_nat_add_inv :
    ∀ (b : ℕ) {w : ℚ} (hw : 0 < w),
      qRationalPos (((b : ℚ) + w⁻¹)⁻¹) (inv_pos.mpr (by positivity)) =
        (QAnalogue.qInt (RatFunc.X : RatFunc ℚ)⁻¹ b +
          ((RatFunc.X : RatFunc ℚ) ^ b)⁻¹ / qRationalPos w hw)⁻¹
  | 0, w, hw => by rw [qRationalPos_congr _ hw (by simp)]; simp
  | b + 1, w, hw => by
    have hw' : 0 < w / (w + 1) := div_pos hw (by linarith)
    have hstep : ((b + 1 : ℕ) : ℚ) + w⁻¹ = (b : ℚ) + (w / (w + 1))⁻¹ := by
      have := hw.ne'; push_cast; field_simp; ring
    rw [qRationalPos_congr _ (inv_pos.mpr (by positivity)) (congrArg Inv.inv hstep),
      qRationalPos_inv_nat_add_inv b hw', qRationalPos_actB hw]; congr 1
    have hz := qRationalPos_ne_zero hw; have h1z := one_add_X_mul_qRationalPos_ne_zero hw
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    rw [QAnalogue.qInt_succ, inv_pow, pow_succ]; field_simp; ring

/-- On rational numbers $x > 1$, `qRationalPos` agrees with `EvenCF.qContFract`. -/
theorem qRationalPos_toRat (cf : EvenCF) :
    qRationalPos cf.toRat (lt_trans zero_lt_one cf.one_lt_toRat) = cf.qContFract := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb =>
    have hb_eq : (b : ℚ)⁻¹ = (((b - 1 : ℕ) : ℚ) + (1 : ℚ)⁻¹)⁻¹ := by
      have : ((b - 1 : ℕ) : ℚ) + 1 = (b : ℚ) := by exact_mod_cast Nat.sub_add_cancel hb
      simp [this]
    have hpos_y : 0 < (((b - 1 : ℕ) : ℚ) + (1 : ℚ)⁻¹)⁻¹ := inv_pos.mpr (by positivity)
    rw [qRationalPos_congr (y := (a : ℚ) + (((b - 1 : ℕ) : ℚ) + (1 : ℚ)⁻¹)⁻¹) _ (by positivity)
      (by rw [EvenCF.toRat_single, hb_eq]), qRationalPos_nat_add hpos_y a,
      qRationalPos_inv_nat_add_inv (b - 1) zero_lt_one, qRationalPos_one, div_one, ← inv_pow,
      ← QAnalogue.qInt_succ, Nat.sub_add_cancel hb, EvenCF.qContFract_single, div_eq_mul_inv]
  | cons a b ha hb rest ih =>
    have hrest : 0 < rest.toRat := lt_trans zero_lt_one rest.one_lt_toRat
    have hpos_y : 0 < ((b : ℚ) + rest.toRat⁻¹)⁻¹ := inv_pos.mpr (by positivity)
    rw [qRationalPos_congr (y := (a : ℚ) + ((b : ℚ) + rest.toRat⁻¹)⁻¹) _ (by positivity)
      (EvenCF.toRat_cons a b ha hb rest), qRationalPos_nat_add hpos_y a,
      qRationalPos_inv_nat_add_inv b hrest, ih, EvenCF.qContFract_cons, div_eq_mul_inv,
      div_eq_mul_inv]
private noncomputable def shiftInvA (z : RatFunc ℚ) : RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ)⁻¹ * (z - 1)
private lemma shiftInvA_add_one (z : RatFunc ℚ) : shiftInvA (1 + RatFunc.X * z) = z := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero; dsimp [shiftInvA]; field_simp; ring
private lemma one_add_X_mul_shiftInvA (z : RatFunc ℚ) : 1 + RatFunc.X * shiftInvA z = z := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero; dsimp [shiftInvA]; field_simp; ring
private lemma shift_pos_of_toNat (x : ℚ) : 0 < x + ((-⌊x⌋ + 1).toNat : ℚ) := by
  rcases lt_or_ge 0 x with hx | hx
  · positivity
  · have hfl_le : (⌊x⌋ : ℚ) ≤ x := Int.floor_le x
    have hfl_nonpos : ⌊x⌋ ≤ 0 := by
      by_contra h; push Not at h; have : (1 : ℚ) ≤ (⌊x⌋ : ℚ) := by exact_mod_cast h
      linarith
    have htoNat : (((-⌊x⌋ + 1).toNat : ℕ) : ℚ) = -(⌊x⌋ : ℚ) + 1 := by
      exact_mod_cast Int.toNat_of_nonneg (a := -⌊x⌋ + 1) (by omega)
    rw [htoNat]; linarith

/-- The Morier-Genoud–Ovsienko $q$-rational $[x]_q \in \mathbb{Q}(X)$ for $x \in \mathbb{Q}$. -/
def qRational (x : ℚ) : RatFunc ℚ :=
  shiftInvA^[(-⌊x⌋ + 1).toNat] (qRationalPos (x + ((-⌊x⌋ + 1).toNat : ℚ)) (shift_pos_of_toNat x))
private lemma shiftInvA_iterate_add (x : ℚ) (m : ℕ) (hm : 0 < x + (m : ℚ)) :
    ∀ d : ℕ, shiftInvA^[m + d] (qRationalPos (x + ((m + d : ℕ) : ℚ)) (by push_cast; linarith)) =
      shiftInvA^[m] (qRationalPos (x + (m : ℚ)) hm)
  | 0 => rfl
  | d + 1 => by
    have hcongr := qRationalPos_congr (x := x + ((m + (d + 1) : ℕ) : ℚ))
      (y := (x + ((m + d : ℕ) : ℚ)) + 1) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; ring)
    change shiftInvA^[(m + d) + 1] _ = _
    rw [Function.iterate_succ_apply, hcongr, qRationalPos_add_one (by push_cast; linarith),
      shiftInvA_add_one, shiftInvA_iterate_add x m hm d]
private lemma qRational_eq_shiftInvA_iterate (x : ℚ) (m : ℕ) (hm : 0 < x + (m : ℚ)) :
    qRational x = shiftInvA^[m] (qRationalPos (x + (m : ℚ)) hm) := by
  let k := (-⌊x⌋ + 1).toNat; have hk : 0 < x + (k : ℚ) := shift_pos_of_toNat x
  have hcomm : k + m = m + k := Nat.add_comm k m
  have hmid : shiftInvA^[k + m] (qRationalPos (x + ((k + m : ℕ) : ℚ)) (by push_cast; linarith)) =
      shiftInvA^[m + k] (qRationalPos (x + ((m + k : ℕ) : ℚ)) (by push_cast; linarith)) := by
    generalize_proofs hp1 hp2; revert hp1 hp2; rw [hcomm]; intro _ _; rfl
  rw [qRational, ← shiftInvA_iterate_add x k hk m, hmid, shiftInvA_iterate_add x m hm k]
/-- On strictly positive rationals, `qRational` agrees with `qRationalPos`. -/
theorem qRational_of_pos {x : ℚ} (hx : 0 < x) : qRational x = qRationalPos x hx := by
  simpa [qRationalPos_congr _ hx (add_zero x)] using
    qRational_eq_shiftInvA_iterate x 0 (by simpa using hx)
@[simp] theorem qRational_one : qRational 1 = 1 := by
  rw [qRational_of_pos zero_lt_one, qRationalPos_one]
@[simp] theorem qRational_zero : qRational 0 = 0 := by
  rw [qRational_eq_shiftInvA_iterate 0 1 (by norm_num), Function.iterate_one,
    qRationalPos_congr _ zero_lt_one (by norm_num), qRationalPos_one]; simp [shiftInvA]
/-- Translation recurrence $[x + 1]_q = 1 + q [x]_q$ for all $x \in \mathbb{Q}$. -/
theorem qRational_add_one (x : ℚ) : qRational (x + 1) = 1 + RatFunc.X * qRational x := by
  let m := (-⌊x⌋ + 1).toNat; have hm : 0 < x + (m : ℚ) := shift_pos_of_toNat x
  rw [qRational_eq_shiftInvA_iterate x (m + 1) (by push_cast; linarith),
    Function.iterate_succ_apply',
    qRationalPos_congr (y := (x + 1) + (m : ℚ)) _ (by linarith) (by push_cast; ring),
    ← qRational_eq_shiftInvA_iterate (x + 1) m (by linarith), one_add_X_mul_shiftInvA]
/-- Inverse translation recurrence $[x - 1]_q = q^{-1} ([x]_q - 1)$ for all $x \in \mathbb{Q}$. -/
theorem qRational_sub_one (x : ℚ) :
    qRational (x - 1) = (RatFunc.X : RatFunc ℚ)⁻¹ * (qRational x - 1) := by
  have h := qRational_add_one (x - 1); rw [sub_add_cancel] at h
  conv_rhs => rw [h]
  exact (shiftInvA_add_one _).symm
@[simp] theorem qRational_neg_one : qRational (-1) = -(RatFunc.X : RatFunc ℚ)⁻¹ := by
  simpa using qRational_sub_one 0
/-- For every `n : ℕ`, $[n]_q$ agrees with `QAnalogue.qInt`. -/
@[simp] theorem qRational_natCast (n : ℕ) :
    qRational (n : ℚ) = QAnalogue.qInt (RatFunc.X : RatFunc ℚ) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, qRational_add_one, ih, QAnalogue.qInt_succ']
@[simp] theorem qRational_toRat (cf : EvenCF) : qRational cf.toRat = cf.qContFract := by
  rw [qRational_of_pos (lt_trans zero_lt_one cf.one_lt_toRat), qRationalPos_toRat]
/-- For every rational $x > 1$, $[x]_q = \mathcal{R}(X) / \mathcal{S}(X)$ in $\mathbb{Q}(X)$. -/
theorem qRational_eq_num_div_den {x : ℚ} (hx : 1 < x) :
    qRational x = intPolyToRatFunc (qRationalNum x hx) / intPolyToRatFunc (qRationalDen x hx) := by
  conv_lhs => rw [← EvenCF.toRat_ofRat hx]
  rw [qRational_toRat, EvenCF.qContFract_eq_numPoly_div_denPoly, qRationalNum_def, qRationalDen_def]
private lemma qRational_neg_inv_of_pos {x : ℚ} (hx : 0 < x) :
    qRational (-x⁻¹) = -(RatFunc.X * qRational x)⁻¹ := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  induction hm : x.num.natAbs + x.den using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · let y : ℚ := x / (1 - x); have hy : 0 < y := div_pos hx (sub_pos.mpr hlt)
      have hx_eq : x = y / (y + 1) := by dsimp [y]; have := (sub_pos.mpr hlt).ne'; field_simp; ring
      have hneg_inv : -x⁻¹ = -y⁻¹ - 1 := by rw [hx_eq]; have := hy.ne'; field_simp; ring
      have hz_ne : qRational y ≠ 0 := qRational_of_pos hy ▸ qRationalPos_ne_zero hy
      have h1z_ne : 1 + RatFunc.X * qRational y ≠ 0 :=
        qRational_of_pos hy ▸ one_add_X_mul_qRationalPos_ne_zero hy
      have hqx : qRational x = RatFunc.X * qRational y / (1 + RatFunc.X * qRational y) := by
        rw [qRational_of_pos hx, qRational_of_pos hy,
          qRationalPos_congr hx (div_pos hy (by linarith)) hx_eq, qRationalPos_actB hy]
      rw [hneg_inv, qRational_sub_one, ih _ (hm ▸ sb_div_one_sub_measure_lt hx hlt) hy rfl, hqx]
      field_simp; ring
    · simp
    · let y : ℚ := x - 1; have hy : 0 < y := sub_pos.mpr hgt
      have hx_eq : x = y + 1 := (sub_add_cancel x 1).symm; have hy1 : y + 1 ≠ 0 := by linarith
      have hneg_inv : -x⁻¹ = y / (y + 1) - 1 := by rw [hx_eq]; field_simp; ring
      have h1z_ne : 1 + RatFunc.X * qRational y ≠ 0 :=
        qRational_of_pos hy ▸ one_add_X_mul_qRationalPos_ne_zero hy
      have hqB : qRational (y / (y + 1)) =
          RatFunc.X * qRational y / (1 + RatFunc.X * qRational y) := by
        rw [qRational_of_pos (div_pos hy (by linarith)), qRational_of_pos hy, qRationalPos_actB hy]
      rw [hneg_inv, qRational_sub_one, hqB, hx_eq, qRational_add_one]; field_simp; ring
/-- Inversion identity $[-x^{-1}]_q = -(q [x]_q)^{-1}$ for all nonzero $x \in \mathbb{Q}$. -/
theorem qRational_neg_inv {x : ℚ} (hx : x ≠ 0) :
    qRational (-x⁻¹) = -(RatFunc.X * qRational x)⁻¹ := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · let y : ℚ := -x⁻¹; have hy : 0 < y := neg_pos.mpr (inv_lt_zero.mpr hneg)
    have hqy_ne : qRational y ≠ 0 := qRational_of_pos hy ▸ qRationalPos_ne_zero hy
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have hqx : qRational x = -(RatFunc.X * qRational y)⁻¹ := by
      rw [show x = -y⁻¹ by simp [y], qRational_neg_inv_of_pos hy]
    change qRational y = _; rw [hqx]; field_simp
  · exact qRational_neg_inv_of_pos hpos
/-- $[x]_q = 0$ if and only if $x = 0$. -/
@[simp] theorem qRational_eq_zero_iff {x : ℚ} : qRational x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx; rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hy : 0 < -x⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hneg)
    exact (qRational_of_pos hy ▸ qRationalPos_ne_zero hy)
      (by rw [qRational_neg_inv hx, h, mul_zero, inv_zero, neg_zero])
  · exact qRationalPos_ne_zero hpos (qRational_of_pos hpos ▸ h)

/-- Projective general linear group $\mathrm{PGL}_2(\mathbb{Q}(X))$ over $\mathbb{Q}(X)$. -/
abbrev PGL2RatFunc : Type := PGL(2, RatFunc ℚ)
/-- Invertible matrix $A_q = \begin{pmatrix} X & 1 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Q}(X))$. -/
def glAq : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![RatFunc.X, 1], ![0, 1]])
    (by simp [Matrix.det_fin_two, RatFunc.X_ne_zero])
lemma glAq_def :
    (glAq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = Matrix.of ![![RatFunc.X, 1], ![0, 1]] := by rfl
/-- Invertible matrix $B_q = \begin{pmatrix} X & 0 \\ X & 1 \end{pmatrix}$ in
$\mathrm{GL}_2(\mathbb{Q}(X))$. -/
def glBq : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![RatFunc.X, 0], ![RatFunc.X, 1]])
    (by simp [Matrix.det_fin_two, RatFunc.X_ne_zero])
lemma glBq_def :
    (glBq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = Matrix.of ![![RatFunc.X, 0], ![RatFunc.X, 1]] :=
  by rfl
/-- Projective generator $[A_q] \in \mathrm{PGL}_2(\mathbb{Q}(X))$. -/
def pglAq : PGL2RatFunc := Matrix.ProjGenLinGroup.mk glAq
lemma pglAq_def : pglAq = Matrix.ProjGenLinGroup.mk glAq := by rfl
/-- Projective generator $[B_q] \in \mathrm{PGL}_2(\mathbb{Q}(X))$. -/
def pglBq : PGL2RatFunc := Matrix.ProjGenLinGroup.mk glBq
lemma pglBq_def : pglBq = Matrix.ProjGenLinGroup.mk glBq := by rfl
/-- The $q$-deformed modular group $\mathrm{PSL}_2^q(\mathbb{Z}) \le \mathrm{PGL}_2(\mathbb{Q}(X))$
generated by $[A_q]$ and $[B_q]$. -/
def PSL2qZ : Subgroup PGL2RatFunc := Subgroup.closure {pglAq, pglBq}
lemma PSL2qZ_def : PSL2qZ = Subgroup.closure {pglAq, pglBq} := by rfl
lemma pglAq_mem_PSL2qZ : pglAq ∈ PSL2qZ := Subgroup.subset_closure (by simp)
lemma pglBq_mem_PSL2qZ : pglBq ∈ PSL2qZ := Subgroup.subset_closure (by simp)

/-- Canonical homomorphism from $\mathrm{PSL}_2(\mathbb{Z})$ to $\mathrm{PGL}_2(\mathbb{Q})$. -/
def psl2zToPGL2Q : PSL(2, ℤ) →* PGL(2, ℚ) :=
  (Matrix.ProjGenLinGroup.map (Int.castRingHom ℚ)).comp Matrix.ProjectiveSpecialLinearGroup.toPGL
@[simp] lemma psl2zToPGL2Q_mk (g : SL(2, ℤ)) :
    psl2zToPGL2Q (g : PSL(2, ℤ)) =
      Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.mapGL ℚ g) := by
  simp only [psl2zToPGL2Q, MonoidHom.comp_apply, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    Matrix.ProjGenLinGroup.map_mk]; congr 1; ext i j; rfl
/-- Scoped action of $\mathrm{PSL}_2(\mathbb{Z})$ on $\mathbb{P}^1(\mathbb{Q})$. -/
scoped instance instMulActionPSL2ZProj : MulAction PSL(2, ℤ) (Projectivization ℚ (Fin 2 → ℚ)) :=
  MulAction.compHom (Projectivization ℚ (Fin 2 → ℚ)) psl2zToPGL2Q
private lemma psl2z_smul_proj_def (M : PSL(2, ℤ)) (p : Projectivization ℚ (Fin 2 → ℚ)) :
    M • p = psl2zToPGL2Q M • p := rfl

/-- Affine chart embedding $x \mapsto [x : 1]$ into $\mathbb{P}^1(\mathbb{Q})$. -/
def projOfRat (x : ℚ) : Projectivization ℚ (Fin 2 → ℚ) := Projectivization.mk ℚ ![x, 1] (by simp)
/-- The point at infinity $[1 : 0]$ in $\mathbb{P}^1(\mathbb{Q})$. -/
def projInftyQ : Projectivization ℚ (Fin 2 → ℚ) := Projectivization.mk ℚ ![1, 0] (by simp)
/-- Affine chart embedding $f \mapsto [f : 1]$ into $\mathbb{P}^1(\mathbb{Q}(X))$. -/
def projOfRatFunc (f : RatFunc ℚ) : Projectivization (RatFunc ℚ) (Fin 2 → RatFunc ℚ) :=
  Projectivization.mk (RatFunc ℚ) ![f, 1] (by simp)
/-- The point at infinity $[1 : 0]$ in $\mathbb{P}^1(\mathbb{Q}(X))$. -/
def projInftyRatFunc : Projectivization (RatFunc ℚ) (Fin 2 → RatFunc ℚ) :=
  Projectivization.mk (RatFunc ℚ) ![1, 0] (by simp)
private noncomputable def qDeformOnePoint : OnePoint ℚ → OnePoint (RatFunc ℚ)
  | OnePoint.infty => OnePoint.infty
  | (x : ℚ) => (qRational x : OnePoint (RatFunc ℚ))
@[simp] private lemma qDeformOnePoint_infty : qDeformOnePoint OnePoint.infty = OnePoint.infty := rfl
@[simp] private lemma qDeformOnePoint_coe (x : ℚ) :
    qDeformOnePoint (x : OnePoint ℚ) = (qRational x : OnePoint (RatFunc ℚ)) := rfl

/-- Projective $q$-deformation map $\mathbb{P}^1(\mathbb{Q}) \to \mathbb{P}^1(\mathbb{Q}(X))$
sending $[x : 1] \mapsto [[x]_q : 1]$ and $[1 : 0] \mapsto [1 : 0]$. -/
def qDeformProj (p : Projectivization ℚ (Fin 2 → ℚ)) :
    Projectivization (RatFunc ℚ) (Fin 2 → RatFunc ℚ) :=
  OnePoint.equivProjectivization (RatFunc ℚ)
    (qDeformOnePoint ((OnePoint.equivProjectivization ℚ).symm p))
@[simp] theorem qDeformProj_projInfty : qDeformProj projInftyQ = projInftyRatFunc := by
  rw [qDeformProj, show projInftyQ = OnePoint.equivProjectivization ℚ OnePoint.infty by rfl,
    Equiv.symm_apply_apply]; rfl
@[simp] theorem qDeformProj_projOfRat (x : ℚ) :
    qDeformProj (projOfRat x) = projOfRatFunc (qRational x) := by
  rw [qDeformProj, show projOfRat x = OnePoint.equivProjectivization ℚ (x : ℚ) by rfl,
    Equiv.symm_apply_apply]; rfl
/-- Explicit action of `qDeformProj` on arbitrary homogeneous coordinates $[v_0 : v_1]$. -/
theorem qDeformProj_mk (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    qDeformProj (Projectivization.mk ℚ v hv) =
      if v 1 = 0 then projInftyRatFunc else projOfRatFunc (qRational (v 0 / v 1)) := by
  rw [qDeformProj, OnePoint.equivProjectivization_symm_apply_mk]; split_ifs with h1
  · rfl
  · rw [div_eq_inv_mul, mul_comm (v 1)⁻¹ (v 0), ← div_eq_mul_inv]; rfl

private lemma equivProjectivization_pgl_smul {K : Type*} [Field K] [DecidableEq K]
    (g : PGL(2, K)) (c : OnePoint K) :
    OnePoint.equivProjectivization K (g • c) = g • OnePoint.equivProjectivization K c := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk m => rw [OnePoint.pglMk_smul, OnePoint.equivProjectivization_smul]; rfl
@[simp] private lemma mapGL_coe_apply (m : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℚ m : Matrix (Fin 2) (Fin 2) ℚ) i j = (m.1 i j : ℚ) := by simp
private lemma mapGL_smul_infty (m : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℚ m • (OnePoint.infty : OnePoint ℚ) =
      if m.1 1 0 = 0 then OnePoint.infty else (((m.1 0 0 : ℚ) / (m.1 1 0 : ℚ)) : OnePoint ℚ) := by
  rw [OnePoint.smul_infty_eq_ite]; simp only [mapGL_coe_apply, Int.cast_eq_zero]
private lemma mapGL_smul_some (m : SL(2, ℤ)) (x : ℚ) :
    Matrix.SpecialLinearGroup.mapGL ℚ m • (x : OnePoint ℚ) =
      if (m.1 1 0 : ℚ) * x + (m.1 1 1 : ℚ) = 0 then OnePoint.infty
      else ((((m.1 0 0 : ℚ) * x + (m.1 0 1 : ℚ)) /
        ((m.1 1 0 : ℚ) * x + (m.1 1 1 : ℚ))) : OnePoint ℚ) := by
  rw [OnePoint.smul_some_eq_ite]; simp only [mapGL_coe_apply]
private lemma sl2z_smul_projOfRat (m : SL(2, ℤ)) (x : ℚ)
    (h : (m.1 1 0 : ℚ) * x + (m.1 1 1 : ℚ) ≠ 0) :
    (m : PSL(2, ℤ)) • projOfRat x =
      projOfRat (((m.1 0 0 : ℚ) * x + (m.1 0 1 : ℚ)) / ((m.1 1 0 : ℚ) * x + (m.1 1 1 : ℚ))) := by
  change psl2zToPGL2Q (m : PSL(2, ℤ)) • OnePoint.equivProjectivization ℚ (x : OnePoint ℚ) = _
  rw [← equivProjectivization_pgl_smul, psl2zToPGL2Q_mk, OnePoint.pglMk_smul, mapGL_smul_some]
  simp only [h, ↓reduceIte]; rfl

/-- Three-point rigidity on $\mathbb{P}^1(\mathbb{Q}(X))$: two elements of `PGL2RatFunc` agreeing on
$[1 : 0]$, $[0 : 1]$, and $[1 : 1]$ are equal. -/
theorem pgl2RatFunc_eq_of_smul_three (g₁ g₂ : PGL2RatFunc)
    (h_inf : g₁ • projInftyRatFunc = g₂ • projInftyRatFunc)
    (h_zero : g₁ • projOfRatFunc 0 = g₂ • projOfRatFunc 0)
    (h_one : g₁ • projOfRatFunc 1 = g₂ • projOfRatFunc 1) : g₁ = g₂ := by
  obtain ⟨m₁, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g₁
  obtain ⟨m₂, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g₂
  have hinj := (OnePoint.equivProjectivization (RatFunc ℚ)).injective
  have hfix : ∀ c : OnePoint (RatFunc ℚ),
      Matrix.ProjGenLinGroup.mk m₁ • OnePoint.equivProjectivization (RatFunc ℚ) c =
        Matrix.ProjGenLinGroup.mk m₂ • OnePoint.equivProjectivization (RatFunc ℚ) c →
      (m₂⁻¹ * m₁) • c = c := fun c hc ↦ by
    rw [← equivProjectivization_pgl_smul, ← equivProjectivization_pgl_smul] at hc
    have hc' : m₁ • c = m₂ • c := by simpa using hinj hc
    rw [mul_smul, hc', ← mul_smul, inv_mul_cancel, one_smul]
  have hone : Matrix.ProjGenLinGroup.mk (m₂⁻¹ * m₁) = 1 :=
    Matrix.ProjGenLinGroup.mk_eq_one.mpr (TauCeti.mem_center_of_smul_zero_one_infty_eq_self
      (hfix (0 : RatFunc ℚ) h_zero) (hfix (1 : RatFunc ℚ) h_one) (hfix OnePoint.infty h_inf))
  rw [map_mul, map_inv, inv_mul_eq_one] at hone; exact hone.symm

private noncomputable def glRq : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![0, 1], ![-1, 1]])
    (by simp [Matrix.det_fin_two])
private noncomputable def glSq : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![0, 1], ![-RatFunc.X, 0]])
    (by simp [Matrix.det_fin_two, RatFunc.X_ne_zero])
private lemma glSq_def :
    (glSq : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = Matrix.of ![![0, 1], ![-RatFunc.X, 0]] := rfl
private noncomputable def pglSq : PGL2RatFunc := pglAq * pglBq⁻¹ * pglAq
private lemma pglSq_eq_mk_glSq : pglSq = Matrix.ProjGenLinGroup.mk glSq := by
  have hRB : glRq * glBq = glAq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [glRq, glBq, glAq, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hRA : glRq * glAq = glSq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [glRq, glAq, glSq, Matrix.mul_apply,
      Fin.sum_univ_two]
  have h1 : Matrix.ProjGenLinGroup.mk glRq * pglBq = pglAq := by
    rw [pglBq_def, pglAq_def, ← map_mul, hRB]
  rw [pglSq, ← eq_mul_inv_of_mul_eq h1, pglAq_def, ← map_mul, hRA]
private lemma pglSq_mem_PSL2qZ : pglSq ∈ PSL2qZ :=
  mul_mem (mul_mem pglAq_mem_PSL2qZ (inv_mem pglBq_mem_PSL2qZ)) pglAq_mem_PSL2qZ
private lemma pglSq_mul_pglAq_inv_mul_pglSq_inv : pglSq * pglAq⁻¹ * pglSq⁻¹ = pglBq := by
  have hrel : pglBq * pglSq * pglAq = pglSq := by
    rw [pglBq_def, pglSq_eq_mk_glSq, pglAq_def, ← map_mul, ← map_mul, eq_comm,
      Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, Units.ext ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [glBq_def, glSq_def, glAq_def, Matrix.mul_apply, Fin.sum_univ_two]
  exact (calc
    pglBq = (pglBq * pglSq * pglAq) * pglAq⁻¹ * pglSq⁻¹ := by group
    _ = pglSq * pglAq⁻¹ * pglSq⁻¹ := by rw [hrel]).symm

private lemma qDeformOnePoint_equivariant_iff {M : PSL(2, ℤ)} {g : PGL2RatFunc} :
    (∀ p, qDeformProj (M • p) = g • qDeformProj p) ↔
      ∀ c : OnePoint ℚ, qDeformOnePoint (psl2zToPGL2Q M • c) = g • qDeformOnePoint c := by
  refine ⟨fun h c ↦ ?_, fun h p ↦ ?_⟩
  · have hc := h (OnePoint.equivProjectivization ℚ c)
    rw [psl2z_smul_proj_def, ← equivProjectivization_pgl_smul, qDeformProj, qDeformProj,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← equivProjectivization_pgl_smul] at hc
    exact (OnePoint.equivProjectivization (RatFunc ℚ)).injective hc
  · obtain ⟨c, rfl⟩ := (OnePoint.equivProjectivization ℚ).surjective p
    rw [psl2z_smul_proj_def, ← equivProjectivization_pgl_smul, qDeformProj, qDeformProj,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← equivProjectivization_pgl_smul, h c]
private lemma qDeformProj_T_smul (p : Projectivization ℚ (Fin 2 → ℚ)) :
    qDeformProj ((ModularGroup.T : PSL(2, ℤ)) • p) = pglAq • qDeformProj p := by
  revert p; rw [qDeformOnePoint_equivariant_iff]; intro c
  rw [psl2zToPGL2Q_mk, OnePoint.pglMk_smul, pglAq_def, OnePoint.pglMk_smul]
  cases c with
  | infty =>
    rw [show Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.T • (OnePoint.infty : OnePoint ℚ) =
        OnePoint.infty by rw [mapGL_smul_infty]; simp [ModularGroup.T],
      qDeformOnePoint_infty, OnePoint.smul_infty_eq_ite, glAq_def]; simp
  | coe x =>
    rw [show Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.T • (x : OnePoint ℚ) =
        ((x + 1 : ℚ) : OnePoint ℚ) by rw [mapGL_smul_some]; simp [ModularGroup.T],
      qDeformOnePoint_coe, qDeformOnePoint_coe, OnePoint.smul_some_eq_ite]
    simp [glAq_def, qRational_add_one, add_comm]
private lemma qDeformProj_S_smul (p : Projectivization ℚ (Fin 2 → ℚ)) :
    qDeformProj ((ModularGroup.S : PSL(2, ℤ)) • p) = pglSq • qDeformProj p := by
  revert p; rw [qDeformOnePoint_equivariant_iff]; intro c
  rw [psl2zToPGL2Q_mk, OnePoint.pglMk_smul, pglSq_eq_mk_glSq, OnePoint.pglMk_smul]
  cases c with
  | infty =>
    rw [show Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.S • (OnePoint.infty : OnePoint ℚ) =
        ((0 : ℚ) : OnePoint ℚ) by rw [mapGL_smul_infty]; simp [ModularGroup.S],
      qDeformOnePoint_infty, qDeformOnePoint_coe, qRational_zero, OnePoint.smul_infty_eq_ite,
      glSq_def]; simp [RatFunc.X_ne_zero]
  | coe x =>
    by_cases hx : x = 0
    · subst hx
      rw [show Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.S • ((0 : ℚ) : OnePoint ℚ) =
          OnePoint.infty by rw [mapGL_smul_some]; simp [ModularGroup.S],
        qDeformOnePoint_infty, qDeformOnePoint_coe, qRational_zero, OnePoint.smul_some_eq_ite,
        glSq_def]; simp
    · have hSx : Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.S • (x : OnePoint ℚ) =
          ((-x⁻¹ : ℚ) : OnePoint ℚ) := by
        rw [mapGL_smul_some]
        have hx' : (ModularGroup.S.1 1 0 : ℚ) * x + (ModularGroup.S.1 1 1 : ℚ) ≠ 0 := by
          simpa [ModularGroup.S] using hx
        simp only [hx', ↓reduceIte]; simp [ModularGroup.S, neg_div]
      have hqx_ne : -(RatFunc.X : RatFunc ℚ) * qRational x ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr RatFunc.X_ne_zero) (qRational_eq_zero_iff.not.mpr hx)
      have hSqx : glSq • (qRational x : OnePoint (RatFunc ℚ)) =
          ((-(RatFunc.X * qRational x)⁻¹ : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
        rw [OnePoint.smul_some_eq_ite, glSq_def]
        have h10 : (Matrix.of ![![(0 : RatFunc ℚ), 1], ![-RatFunc.X, 0]] : Matrix _ _ _) 1 0 *
            qRational x +
            (Matrix.of ![![(0 : RatFunc ℚ), 1], ![-RatFunc.X, 0]] : Matrix _ _ _) 1 1 ≠ 0 := by
          simpa using hqx_ne
        simp only [h10, ↓reduceIte, OnePoint.coe_eq_coe]
        change (0 * qRational x + 1) / (-RatFunc.X * qRational x + 0) = _
        rw [zero_mul, zero_add, add_zero, neg_mul, div_neg, one_div]
      rw [hSx, qDeformOnePoint_coe, qDeformOnePoint_coe, hSqx, qRational_neg_inv hx]
private lemma exists_unique_psl2qZ_smul (M : PSL(2, ℤ)) :
    ∃! g : PSL2qZ, ∀ p : Projectivization ℚ (Fin 2 → ℚ),
      qDeformProj (M • p) = (g : PGL2RatFunc) • qDeformProj p := by
  have hexists : ∃ g : PSL2qZ, ∀ p : Projectivization ℚ (Fin 2 → ℚ),
      qDeformProj (M • p) = (g : PGL2RatFunc) • qDeformProj p := by
    let H : Subgroup PSL(2, ℤ) :=
      { carrier := {N | ∃ g : PSL2qZ, ∀ p, qDeformProj (N • p) = (g : PGL2RatFunc) • qDeformProj p}
        one_mem' := ⟨1, fun p ↦ by simp⟩
        mul_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦
          ⟨g₁ * g₂, fun p ↦ by rw [mul_smul, hg₁, hg₂, Subgroup.coe_mul, mul_smul]⟩
        inv_mem' := fun {N} ⟨g, hg⟩ ↦ ⟨g⁻¹, fun p ↦ by
          have h := hg (N⁻¹ • p); rw [smul_inv_smul] at h
          rw [h, Subgroup.coe_inv, inv_smul_smul]⟩ }
    change M ∈ H; induction M using QuotientGroup.induction_on with
    | H m =>
      have hm : m ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
        rw [SpecialLinearGroup.SL2Z_generators]; trivial
      refine Subgroup.closure_induction (p := fun (x : SL(2, ℤ)) _ ↦ (x : PSL(2, ℤ)) ∈ H)
        (fun x hx ↦ ?_) H.one_mem
        (fun x y _ _ hx hy ↦ by rw [QuotientGroup.mk_mul]; exact H.mul_mem hx hy)
        (fun x _ hx ↦ by rw [QuotientGroup.mk_inv]; exact H.inv_mem hx) hm
      rcases Set.mem_insert_iff.mp hx with rfl | hT
      · exact ⟨⟨pglSq, pglSq_mem_PSL2qZ⟩, qDeformProj_S_smul⟩
      · rcases Set.mem_singleton_iff.mp hT with rfl
        exact ⟨⟨pglAq, pglAq_mem_PSL2qZ⟩, qDeformProj_T_smul⟩
  obtain ⟨g, hg⟩ := hexists
  refine ⟨g, hg, fun g' hg' ↦ Subtype.ext (pgl2RatFunc_eq_of_smul_three _ _ ?_ ?_ ?_)⟩
  · simpa using (hg' projInftyQ).symm.trans (hg projInftyQ)
  · simpa using (hg' (projOfRat 0)).symm.trans (hg (projOfRat 0))
  · simpa using (hg' (projOfRat 1)).symm.trans (hg (projOfRat 1))

/-- Canonical group homomorphism $M \mapsto [M]_q$ from $\mathrm{PSL}_2(\mathbb{Z})$ to
$\mathrm{PSL}_2^q(\mathbb{Z})$ intertwining the Möbius actions along `qDeformProj`. -/
def qDeformPSL : PSL(2, ℤ) →* PSL2qZ where
  toFun M := (exists_unique_psl2qZ_smul M).choose
  map_one' := (exists_unique_psl2qZ_smul 1).unique
    (exists_unique_psl2qZ_smul 1).choose_spec.1 (fun p ↦ by simp)
  map_mul' M₁ M₂ := (exists_unique_psl2qZ_smul (M₁ * M₂)).unique
    (exists_unique_psl2qZ_smul (M₁ * M₂)).choose_spec.1 (fun p ↦ by
      rw [mul_smul, (exists_unique_psl2qZ_smul M₁).choose_spec.1,
        (exists_unique_psl2qZ_smul M₂).choose_spec.1, Subgroup.coe_mul, mul_smul])
/-- The $q$-deformation map $\mathbb{P}^1(\mathbb{Q}) \to \mathbb{P}^1(\mathbb{Q}(X))$ commutes
with the $\mathrm{PSL}_2(\mathbb{Z})$ action: $[M \cdot p]_q = [M]_q \cdot [p]_q$. -/
theorem qDeformProj_smul (M : PSL(2, ℤ)) (p : Projectivization ℚ (Fin 2 → ℚ)) :
    qDeformProj (M • p) = (qDeformPSL M : PGL2RatFunc) • qDeformProj p :=
  (exists_unique_psl2qZ_smul M).choose_spec.1 p
@[simp] theorem qDeformPSL_matA : (qDeformPSL (matA : PSL(2, ℤ)) : PGL2RatFunc) = pglAq :=
  congrArg Subtype.val <| (exists_unique_psl2qZ_smul (matA : PSL(2, ℤ))).unique
    (y₂ := ⟨pglAq, pglAq_mem_PSL2qZ⟩) (qDeformProj_smul _) (matA_eq_T ▸ qDeformProj_T_smul)
@[simp] theorem qDeformPSL_S :
    (qDeformPSL (ModularGroup.S : PSL(2, ℤ)) : PGL2RatFunc) = pglAq * pglBq⁻¹ * pglAq :=
  congrArg Subtype.val <| (exists_unique_psl2qZ_smul (ModularGroup.S : PSL(2, ℤ))).unique
    (y₂ := ⟨pglSq, pglSq_mem_PSL2qZ⟩) (qDeformProj_smul _) qDeformProj_S_smul
@[simp] theorem qDeformPSL_matB : (qDeformPSL (matB : PSL(2, ℤ)) : PGL2RatFunc) = pglBq := by
  have hB : (matB : PSL(2, ℤ)) =
      (ModularGroup.S : PSL(2, ℤ)) * (matA : PSL(2, ℤ))⁻¹ * (ModularGroup.S : PSL(2, ℤ))⁻¹ := by
    rw [← S_mul_matA_inv_mul_S_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv]
  rw [hB, map_mul, map_mul, map_inv, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    Subgroup.coe_inv, qDeformPSL_S, qDeformPSL_matA, ← pglSq, pglSq_mul_pglAq_inv_mul_pglSq_inv]
private lemma qDeformPSL_bijective : Function.Bijective qDeformPSL := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]; intro M hM
    induction M using QuotientGroup.induction_on with
    | H m =>
      have hfix := qDeformOnePoint_equivariant_iff.mp fun p ↦ by
        rw [qDeformProj_smul, hM, Subgroup.coe_one]
      have hm10 : m.1 1 0 = 0 := by
        have h := hfix OnePoint.infty
        rw [psl2zToPGL2Q_mk, OnePoint.pglMk_smul, one_smul, mapGL_smul_infty] at h
        split_ifs at h with hm10
        · exact hm10
        · rw [qDeformOnePoint_coe, qDeformOnePoint_infty] at h
          exact absurd h (OnePoint.coe_ne_infty _)
      have hdet : m.1 0 0 * m.1 1 1 = 1 := by
        have h := m.det_coe; rwa [Matrix.det_fin_two, hm10, mul_zero, sub_zero] at h
      have hm11_ne : (m.1 1 1 : ℚ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul_eq_one hdet
      have hm01 : m.1 0 1 = 0 := by
        have h := hfix (0 : ℚ)
        rw [psl2zToPGL2Q_mk, OnePoint.pglMk_smul, one_smul, mapGL_smul_some] at h
        have hden0 : (m.1 1 0 : ℚ) * 0 + (m.1 1 1 : ℚ) ≠ 0 := by simpa [hm10] using hm11_ne
        simp only [hden0, ↓reduceIte, qDeformOnePoint_coe, qRational_zero, OnePoint.coe_eq_coe,
          qRational_eq_zero_iff] at h
        have : (m.1 0 1 : ℚ) / (m.1 1 1 : ℚ) = 0 := by simpa [hm10] using h
        exact_mod_cast (div_eq_zero_iff.mp this).resolve_right hm11_ne
      rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
      · exact ⟨1, by simp, Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [h00, h11, hm01, hm10]⟩
      · exact ⟨-1, by simp, Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [h00, h11, hm01, hm10]⟩
  · rintro ⟨g, hg⟩
    obtain ⟨M, hM⟩ : ∃ M : PSL(2, ℤ), (qDeformPSL M : PGL2RatFunc) = g := by
      refine Subgroup.closure_induction
        (p := fun (x : PGL2RatFunc) _ ↦ ∃ M : PSL(2, ℤ), (qDeformPSL M : PGL2RatFunc) = x)
        (fun x hx ↦ ?_) ⟨1, by simp⟩
        (fun _ _ _ _ ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ ↦ ⟨M₁ * M₂, by simp [hM₁, hM₂]⟩)
        (fun _ _ ⟨M, hM⟩ ↦ ⟨M⁻¹, by simp [hM]⟩) hg
      rcases Set.mem_insert_iff.mp hx with rfl | hB
      · exact ⟨(matA : PSL(2, ℤ)), qDeformPSL_matA⟩
      · exact (Set.mem_singleton_iff.mp hB) ▸ ⟨(matB : PSL(2, ℤ)), qDeformPSL_matB⟩
    exact ⟨M, Subtype.ext hM⟩

/-- `qDeformPSL` is a group isomorphism $\mathrm{PSL}_2(\mathbb{Z}) \simeq_*
\mathrm{PSL}_2^q(\mathbb{Z})$. -/
def qDeformPSLEquiv : PSL(2, ℤ) ≃* PSL2qZ := MulEquiv.ofBijective qDeformPSL qDeformPSL_bijective
@[simp] lemma qDeformPSLEquiv_apply (M : PSL(2, ℤ)) : qDeformPSLEquiv M = qDeformPSL M := by rfl
/-- Explicit affine Möbius equivariance $[M \cdot x]_q = [M]_q \cdot [x]_q$ on finite points. -/
theorem qRational_sl2_moebius (M : SL(2, ℤ)) (g : GL (Fin 2) (RatFunc ℚ))
    (hg : Matrix.ProjGenLinGroup.mk g = (qDeformPSL (M : PSL(2, ℤ)) : PGL2RatFunc))
    (x : ℚ) (hden : (M 1 0 : ℚ) * x + (M 1 1 : ℚ) ≠ 0) :
    g 1 0 * qRational x + g 1 1 ≠ 0 ∧
      qRational (((M 0 0 : ℚ) * x + (M 0 1 : ℚ)) / ((M 1 0 : ℚ) * x + (M 1 1 : ℚ))) =
        (g 0 0 * qRational x + g 0 1) / (g 1 0 * qRational x + g 1 1) := by
  have hpt := (qDeformOnePoint_equivariant_iff.mp
    (fun p ↦ hg.symm ▸ qDeformProj_smul (M : PSL(2, ℤ)) p)) (x : ℚ)
  have hden' : (M.1 1 0 : ℚ) * x + (M.1 1 1 : ℚ) ≠ 0 := hden
  rw [psl2zToPGL2Q_mk, OnePoint.pglMk_smul, OnePoint.pglMk_smul, mapGL_smul_some] at hpt
  simp only [hden', ↓reduceIte, qDeformOnePoint_coe, OnePoint.smul_some_eq_ite] at hpt
  split_ifs at hpt with hgden
  · exact absurd hpt (OnePoint.coe_ne_infty _)
  · exact ⟨hgden, OnePoint.coe_eq_coe.mp hpt⟩

/-! ### Part 4: Formalization note on $\mathbb{Z}[[q]]$ vs Laurent series and worked examples -/

/-- Canonical ring homomorphism embedding $\mathbb{Z}[[X]]$ into $\mathbb{Q}((X))$. -/
def intPowerSeriesToLaurent : PowerSeries ℤ →+* LaurentSeries ℚ :=
  (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ)).comp (PowerSeries.map (Int.castRingHom ℚ))
private lemma intPowerSeriesToLaurent_coe_poly (P : ℤ[X]) :
    intPowerSeriesToLaurent (P : PowerSeries ℤ) =
      ((intPolyToRatFunc P : RatFunc ℚ) : LaurentSeries ℚ) := by
  have hmap : PowerSeries.map (Int.castRingHom ℚ) (P : PowerSeries ℤ) =
      ((P.map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by ext n; simp
  rw [intPowerSeriesToLaurent, RingHom.comp_apply, hmap, intPolyToRatFunc_eq_algebraMap_map]
  exact RatFunc.coe_coe (P.map (Int.castRingHom ℚ))
/-- Every non-negative rational $x \ge 0$ has $[x]_q$ represented in $\mathbb{Z}[[q]]$. -/
theorem exists_intPowerSeries_eq_qRational_of_nonneg {x : ℚ} (hx : 0 ≤ x) :
    ∃ f : PowerSeries ℤ,
      intPowerSeriesToLaurent f = ((qRational x : RatFunc ℚ) : LaurentSeries ℚ) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact ⟨0, by simp⟩
  · obtain ⟨P, Q, _, hQ0, _, hpos_eq⟩ := qRationalPos_exists_poly_rep x hpos
    let f : PowerSeries ℤ := (P : PowerSeries ℤ) * PowerSeries.invOfUnit (Q : PowerSeries ℤ) 1
    have hfQ : f * (Q : PowerSeries ℤ) = (P : PowerSeries ℤ) := by
      dsimp [f]
      rw [mul_assoc, PowerSeries.invOfUnit_mul (Q : PowerSeries ℤ) 1 (by simpa using hQ0), mul_one]
    have hQ_ne : ((intPolyToRatFunc Q : RatFunc ℚ) : LaurentSeries ℚ) ≠ 0 := fun h ↦
      intPolyToRatFunc_ne_zero_of_coeff_zero hQ0
        ((RingHom.injective (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))) (h.trans (map_zero _).symm))
    have hmul : intPowerSeriesToLaurent f * ((intPolyToRatFunc Q : RatFunc ℚ) : LaurentSeries ℚ) =
        ((intPolyToRatFunc P : RatFunc ℚ) : LaurentSeries ℚ) := by
      rw [← intPowerSeriesToLaurent_coe_poly Q, ← intPowerSeriesToLaurent_coe_poly P, ← map_mul,
        hfQ]
    refine ⟨f, ?_⟩; rw [qRational_of_pos hpos, hpos_eq]
    change intPowerSeriesToLaurent f =
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (intPolyToRatFunc P / intPolyToRatFunc Q)
    rw [map_div₀]; exact eq_div_of_mul_eq hQ_ne hmul
/-- The inverse generator $[A_q]^{-1} \in \mathrm{PSL}_2^q(\mathbb{Z})$ sends $[0 : 1]$ to
$[-q^{-1} : 1] = [[-1]_q : 1]$, leaving $\mathbb{Z}[[q]] \cup \{\infty\}$. -/
theorem pglAq_inv_smul_zero :
    pglAq⁻¹ • projOfRatFunc 0 = projOfRatFunc (-(RatFunc.X : RatFunc ℚ)⁻¹) := by
  have h := qDeformProj_smul ((matA⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) (projOfRat 0)
  have hinv : matA⁻¹ = ⟨Matrix.of ![![1, -1], ![0, 1]], by decide⟩ :=
    inv_eq_of_mul_eq_one_right (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  have hinv_coe : (matA⁻¹).1 = Matrix.of ![![1, -1], ![0, 1]] := congrArg Subtype.val hinv
  have h10 : ((matA⁻¹).1 1 0 : ℚ) * 0 + ((matA⁻¹).1 1 1 : ℚ) ≠ 0 := by rw [hinv_coe]; norm_num
  have hval : (((matA⁻¹).1 0 0 : ℚ) * 0 + ((matA⁻¹).1 0 1 : ℚ)) /
      (((matA⁻¹).1 1 0 : ℚ) * 0 + ((matA⁻¹).1 1 1 : ℚ)) = -1 := by rw [hinv_coe]; norm_num
  have hpgl : (qDeformPSL ((matA⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) : PGL2RatFunc) = pglAq⁻¹ := by
    rw [QuotientGroup.mk_inv, map_inv, Subgroup.coe_inv, qDeformPSL_matA]
  rw [sl2z_smul_projOfRat matA⁻¹ 0 h10, hval, hpgl, qDeformProj_projOfRat, qDeformProj_projOfRat,
    qRational_zero, qRational_neg_one] at h; exact h.symm
/-- Counterexample to closure of $\mathbb{Z}[[q]]$ under $\mathrm{PSL}_2^q(\mathbb{Z})$:
$[-1]_q = -q^{-1}$ is not in the image of $\mathbb{Z}[[q]]$. -/
theorem not_exists_intPowerSeries_eq_qRational_neg_one :
    ¬ ∃ f : PowerSeries ℤ,
      intPowerSeriesToLaurent f = ((qRational (-1) : RatFunc ℚ) : LaurentSeries ℚ) := by
  rintro ⟨f, hf⟩
  have hlhs : (intPowerSeriesToLaurent f).coeff (-1) = 0 := by
    rw [intPowerSeriesToLaurent, RingHom.comp_apply]
    change (((PowerSeries.map (Int.castRingHom ℚ) f : PowerSeries ℚ) : LaurentSeries ℚ)).coeff (-1)
      = 0
    rw [PowerSeries.coeff_coe]; simp
  let φ := algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
  have hX_inv : φ (RatFunc.X : RatFunc ℚ)⁻¹ = HahnSeries.single (-1 : ℤ) (1 : ℚ) := by
    rw [map_inv₀]; refine inv_eq_of_mul_eq_one_right ?_
    change ((RatFunc.X : RatFunc ℚ) : LaurentSeries ℚ) * _ = 1
    rw [RatFunc.coe_X, HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  have hrhs : (φ (qRational (-1))).coeff (-1) = -1 := by
    rw [qRational_neg_one, map_neg, hX_inv]; simp
  change intPowerSeriesToLaurent f = φ (qRational (-1)) at hf
  rw [hf, hrhs] at hlhs; exact absurd hlhs (by norm_num)

/-- The even-length continued fraction expansion of $7/3$ is $[2, 3]$. -/
theorem evenCF_seven_thirds :
    EvenCF.ofRat (7 / 3) (by norm_num) = EvenCF.single 2 3 (by decide) (by decide) := by
  have h : (EvenCF.single 2 3 (by decide) (by decide)).toRat = (7 / 3 : ℚ) := by
    rw [EvenCF.toRat_single]; norm_num
  simpa [h] using (EvenCF.single 2 3 (by decide) (by decide)).ofRat_toRat
/-- Explicit numerator polynomial $\mathcal{R}(X) = 1 + 2X + 2X^2 + X^3 + X^4$ of $[7/3]_q$. -/
theorem qRationalNum_seven_thirds :
    qRationalNum (7 / 3) (by norm_num) =
      1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [qRationalNum_def, evenCF_seven_thirds, EvenCF.numPoly_single]
  simp only [QAnalogue.polyQInt_def, QAnalogue.qInt_succ, QAnalogue.qInt_zero]; ring
/-- Explicit denominator polynomial $\mathcal{S}(X) = 1 + X + X^2$ of $[7/3]_q$. -/
theorem qRationalDen_seven_thirds :
    qRationalDen (7 / 3) (by norm_num) = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [qRationalDen_def, evenCF_seven_thirds, EvenCF.denPoly_single]
  simp only [QAnalogue.polyQInt_def, QAnalogue.qInt_succ, QAnalogue.qInt_zero]; ring
/-- Explicit rational function $[7/3]_q = (1 + 2X + 2X^2 + X^3 + X^4) / (1 + X + X^2)$. -/
theorem qRational_seven_thirds :
    qRational (7 / 3) =
      (1 + 2 * RatFunc.X + 2 * RatFunc.X ^ 2 + RatFunc.X ^ 3 + RatFunc.X ^ 4) /
        (1 + RatFunc.X + RatFunc.X ^ 2) := by
  rw [qRational_eq_num_div_den (by norm_num), qRationalNum_seven_thirds, qRationalDen_seven_thirds]
  simp [intPolyToRatFunc_def, map_ofNat]
/-- Matrix-orbit computation $[7/3]_q = A_q^2 B_q^2 \cdot 1$ in $\mathbb{P}^1(\mathbb{Q}(X))$. -/
theorem pglAq_sq_mul_pglBq_sq_smul_one :
    (pglAq ^ 2 * pglBq ^ 2) • projOfRatFunc 1 = projOfRatFunc (qRational (7 / 3)) := by
  let m : SL(2, ℤ) := matA ^ 2 * matB ^ 2
  have hm : m.1 = Matrix.of ![![5, 2], ![2, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h10 : (m.1 1 0 : ℚ) * 1 + (m.1 1 1 : ℚ) ≠ 0 := by rw [hm]; norm_num
  have hval : ((m.1 0 0 : ℚ) * 1 + (m.1 0 1 : ℚ)) / ((m.1 1 0 : ℚ) * 1 + (m.1 1 1 : ℚ)) = 7 / 3 :=
    by rw [hm]; norm_num
  have hqM : (qDeformPSL (m : PSL(2, ℤ)) : PGL2RatFunc) = pglAq ^ 2 * pglBq ^ 2 := by simp [m]
  have hsmul := qDeformProj_smul (m : PSL(2, ℤ)) (projOfRat 1)
  rw [sl2z_smul_projOfRat m 1 h10, hval, hqM, qDeformProj_projOfRat, qDeformProj_projOfRat,
    qRational_one] at hsmul; exact hsmul.symm
/-- Explicit rational function $[5/2]_q = (1 + 2X + X^2 + X^3) / (1 + X)$. -/
theorem qRational_five_halves :
    qRational (5 / 2) =
      (1 + 2 * RatFunc.X + RatFunc.X ^ 2 + RatFunc.X ^ 3) / (1 + RatFunc.X) := by
  have hcf : (EvenCF.single 2 2 (by decide) (by decide)).toRat = (5 / 2 : ℚ) := by
    rw [EvenCF.toRat_single]; norm_num
  rw [← hcf, qRational_toRat, EvenCF.qContFract_eq_numPoly_div_denPoly, EvenCF.numPoly_single,
    EvenCF.denPoly_single]
  simp only [QAnalogue.polyQInt_def, QAnalogue.qInt_succ, QAnalogue.qInt_zero, intPolyToRatFunc_def,
    map_add, map_mul, map_pow, Polynomial.aeval_X, zero_add]; ring_nf
/-- Explicit rational function
$[10/7]_q = (1 + X + 2X^2 + 3X^3 + 2X^4 + X^5) / (1 + X + 2X^2 + 2X^3 + X^4)$. -/
theorem qRational_ten_sevenths :
    qRational (10 / 7) =
      (1 + RatFunc.X + 2 * RatFunc.X ^ 2 + 3 * RatFunc.X ^ 3 + 2 * RatFunc.X ^ 4 +
        RatFunc.X ^ 5) /
        (1 + RatFunc.X + 2 * RatFunc.X ^ 2 + 2 * RatFunc.X ^ 3 + RatFunc.X ^ 4) := by
  let cf := EvenCF.cons 1 2 (by decide) (by decide) (EvenCF.single 2 1 (by decide) (by decide))
  have hcf : cf.toRat = (10 / 7 : ℚ) := by
    simp only [cf, EvenCF.toRat_cons, EvenCF.toRat_single]; norm_num
  rw [← hcf, qRational_toRat, EvenCF.qContFract_eq_numPoly_div_denPoly]
  simp only [cf, EvenCF.numPoly_cons, EvenCF.denPoly_cons, EvenCF.numPoly_single,
    EvenCF.denPoly_single, QAnalogue.polyQInt_def, QAnalogue.qInt_succ, QAnalogue.qInt_zero,
    intPolyToRatFunc_def, map_add, map_mul, map_pow, Polynomial.aeval_X, zero_add]; ring_nf

end

end Papers.arxiv_2111_07912
