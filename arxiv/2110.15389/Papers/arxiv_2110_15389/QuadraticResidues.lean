module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pérez Maletzki, "Ley de Reciprocidad
   Cuadr\'atica y aplicaciones", arXiv:2110.15389 (v1), https://arxiv.org/abs/2110.15389.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Residues Modulo $m$ and Modulo a Prime $p$

Formalization of Section 2 (first part) of Mario Pérez Maletzki,
*Ley de Reciprocidad Cuadrática y aplicaciones* (`arXiv:2110.15389v1`):
definition of quadratic residues, upper bounds on the number of quadratic residues
modulo a positive integer $m$, the exact count $(p - 1)/2$ of nonzero quadratic residues
modulo an odd prime $p$, and the multiplicative parity law for products of quadratic
residues and nonresidues modulo $p$.

## Main declarations

* `Papers.«arxiv-2110.15389».IsQuadraticResidue`: predicate expressing that an integer $n$
  coprime to $m \ge 2$ is a square modulo $m$.
* `Papers.«arxiv-2110.15389».card_squares_range_le_of_even` and
  `Papers.«arxiv-2110.15389».card_squares_range_le_of_odd`: upper bounds $m / 2 + 1$ and
  $(m + 1) / 2$ on the number of squares in $\{0, \dots, m - 1\}$.
* `Papers.«arxiv-2110.15389».card_squares_Ico_prime`: for an odd prime $p$, exactly
  $(p - 1) / 2$ elements of $\{1, \dots, p - 1\}$ are squares modulo $p$.
* `Papers.«arxiv-2110.15389».isSquare_mul_iff_of_prime`: multiplicativity of quadratic
  residuosity modulo a prime $p$ (`\label{prod-residuos}`).

## Source correspondence

* Definition (Residuo Cuadrático), `main.tex:50-52`: `IsQuadraticResidue`
* Proposition, `main.tex:60-70`: `card_squares_range_le_of_even`,
  `card_squares_range_le_of_odd`
* Theorem, `main.tex:76-83`: `card_squares_Ico_prime`
* Examples, `main.tex:85-120`: `card_squares_Ico_thirteen`, `card_squares_Ico_fifteen`
* Theorem (`\label{prod-residuos}`), `main.tex:124-134`:
  `isSquare_mul_of_isSquare_of_isSquare`, `not_isSquare_mul_of_isSquare_of_not_isSquare`,
  `isSquare_mul_of_not_isSquare_of_not_isSquare`, `isSquare_mul_iff_of_prime`
-/

public section

namespace Papers.arxiv_2110_15389

open Finset

/-- Decidability of `IsSquare a` in `ZMod m` for `[NeZero m]` via exhaustive search over `x`. -/
scoped instance instDecidableIsSquareZMod (m : ℕ) [NeZero m] (a : ZMod m) :
    Decidable (IsSquare a) :=
  decidable_of_iff (∃ x : ZMod m, x * x = a)
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- For $m \ge 2$ and an integer $n$ coprime to $m$, $n$ is a quadratic residue modulo $m$
if there exists $x \in \mathbb{Z}$ such that $x^2 \equiv n \pmod m$, i.e., `(n : ZMod m)`
is a square. -/
def IsQuadraticResidue (m : ℕ) (n : ℤ) : Prop :=
  2 ≤ m ∧ IsCoprime n m ∧ IsSquare (n : ZMod m)

/-- Unfolding lemma for `IsQuadraticResidue`. -/
theorem isQuadraticResidue_def (m : ℕ) (n : ℤ) :
    IsQuadraticResidue m n ↔ 2 ≤ m ∧ IsCoprime n m ∧ IsSquare (n : ZMod m) :=
  Iff.rfl

@[simp]
theorem isQuadraticResidue_iff {m : ℕ} {n : ℤ} :
    IsQuadraticResidue m n ↔ 2 ≤ m ∧ IsCoprime n m ∧ IsSquare (n : ZMod m) :=
  Iff.rfl

/-- Compatibility of `IsSquare` in `ZMod m` under integer congruence modulo $m$. -/
theorem isSquare_zmod_congr {m : ℕ} {n n' : ℤ} (h : n ≡ n' [ZMOD m]) :
    IsSquare (n : ZMod m) ↔ IsSquare (n' : ZMod m) := by
  have heq : (n : ZMod m) = (n' : ZMod m) := (ZMod.intCast_eq_intCast_iff n n' m).mpr h
  rw [heq]

/-- Compatibility of `IsQuadraticResidue m` under integer congruence modulo $m$. -/
theorem isQuadraticResidue_congr {m : ℕ} {n n' : ℤ} (h : n ≡ n' [ZMOD m]) :
    IsQuadraticResidue m n ↔ IsQuadraticResidue m n' := by
  simp only [isQuadraticResidue_iff]
  have hcop : IsCoprime n (m : ℤ) ↔ IsCoprime n' (m : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
    have hsub : n' = n + k * (m : ℤ) := by linarith
    rw [hsub]
    exact ⟨fun hc ↦ hc.add_mul_right_left k, fun hc ↦ by
      simpa [add_assoc] using hc.add_mul_right_left (-k)⟩
  rw [hcop, isSquare_zmod_congr h]

private lemma neg_cast_sq_zmod (m : ℕ) (x : ℕ) (hx : x ≤ m) :
    (((m - x : ℕ) : ZMod m) ^ 2) = ((x : ZMod m) ^ 2) := by
  rw [Nat.cast_sub hx, ZMod.natCast_self, zero_sub, neg_sq]

private lemma subset_image_Icc_half (m : ℕ) [NeZero m] :
    (range m).filter (fun r : ℕ ↦ IsSquare (r : ZMod m)) ⊆
      (Icc 0 (m / 2)).image (fun x : ℕ ↦ ((x : ZMod m) ^ 2).val) := by
  intro r hr
  rw [mem_filter, mem_range] at hr
  obtain ⟨hrm, ⟨y, hy⟩⟩ := hr
  have hyval : y.val < m := ZMod.val_lt y
  have hy_sq : ((y.val : ZMod m) ^ 2).val = r := by
    rw [ZMod.natCast_zmod_val, sq, ← hy, ZMod.val_natCast_of_lt hrm]
  rw [mem_image]
  by_cases hle : y.val ≤ m / 2
  · exact ⟨y.val, mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, hy_sq⟩
  · refine ⟨m - y.val, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
    rw [neg_cast_sq_zmod m y.val hyval.le, hy_sq]

/-- General upper bound on the number of squares in $\{0, 1, \dots, m - 1\}$ for any
positive integer $m$: there are at most $m / 2 + 1$ squares. -/
theorem card_squares_range_le {m : ℕ} [NeZero m] :
    #((range m).filter (fun r : ℕ ↦ IsSquare (r : ZMod m))) ≤ m / 2 + 1 := by
  calc
    #((range m).filter (fun r : ℕ ↦ IsSquare (r : ZMod m)))
      ≤ #((Icc 0 (m / 2)).image (fun x : ℕ ↦ ((x : ZMod m) ^ 2).val)) :=
        card_le_card (subset_image_Icc_half m)
    _ ≤ #(Icc 0 (m / 2)) := card_image_le
    _ = m / 2 + 1 := by simp

/-- For an even positive integer $m$, the set $\{0, 1, \dots, m - 1\}$ contains at most
$m / 2 + 1$ quadratic residues modulo $m$. -/
theorem card_squares_range_le_of_even {m : ℕ} [NeZero m] (_heven : Even m) :
    #((range m).filter (fun r : ℕ ↦ IsSquare (r : ZMod m))) ≤ m / 2 + 1 :=
  card_squares_range_le

/-- For an odd positive integer $m$, the set $\{0, 1, \dots, m - 1\}$ contains at most
$(m + 1) / 2$ quadratic residues modulo $m$. -/
theorem card_squares_range_le_of_odd {m : ℕ} [NeZero m] (hodd : Odd m) :
    #((range m).filter (fun r : ℕ ↦ IsSquare (r : ZMod m))) ≤ (m + 1) / 2 := by
  have h1 := card_squares_range_le (m := m)
  obtain ⟨k, rfl⟩ := hodd
  omega

private lemma sq_val_injOn_Icc_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Set.InjOn (fun x : ℕ ↦ ((x : ZMod p) ^ 2).val) (Icc 1 ((p - 1) / 2)) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  intro x hx y hy hxy
  rw [coe_Icc, Set.mem_Icc] at hx hy
  have hmod : ((x : ZMod p) ^ 2) = ((y : ZMod p) ^ 2) := ZMod.val_injective p hxy
  have hdiff : ((x : ZMod p) - (y : ZMod p)) * ((x : ZMod p) + (y : ZMod p)) = 0 := by
    linear_combination hmod
  rcases mul_eq_zero.mp hdiff with hsub | hadd
  · have heq : (x : ZMod p) = (y : ZMod p) := sub_eq_zero.mp hsub
    have hxp : x < p := by obtain ⟨k, rfl⟩ := hp_odd; omega
    have hyp : y < p := by obtain ⟨k, rfl⟩ := hp_odd; omega
    rw [← ZMod.val_natCast_of_lt hxp, ← ZMod.val_natCast_of_lt hyp, heq]
  · exfalso
    have hsum_pos : 0 < x + y := by omega
    have hsum_lt : x + y < p := by obtain ⟨k, rfl⟩ := hp_odd; omega
    have hcast : ((x + y : ℕ) : ZMod p) = 0 := by push_cast; exact hadd
    rw [← ZMod.val_natCast_of_lt hsum_lt, hcast, ZMod.val_zero] at hsum_pos
    exact Nat.lt_irrefl 0 hsum_pos

/-- For an odd prime $p$, exactly $(p - 1) / 2$ elements of $\{1, 2, \dots, p - 1\}$ are
squares modulo $p$. -/
theorem card_squares_Ico_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    #((Ico 1 p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))) = (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hlower : (p - 1) / 2 ≤ #((Ico 1 p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))) := by
    have hsub :
        (Icc 1 ((p - 1) / 2)).image (fun x : ℕ ↦ ((x : ZMod p) ^ 2).val) ⊆
          (Ico 1 p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p)) := by
      intro r hr
      rw [mem_image] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      rw [mem_Icc] at hx
      have hxp : x < p := by obtain ⟨k, rfl⟩ := hp_odd; omega
      have hx0 : (x : ZMod p) ≠ 0 := by
        intro h0
        have := ZMod.val_natCast_of_lt hxp
        rw [h0, ZMod.val_zero] at this
        omega
      rw [mem_filter, mem_Ico]
      refine ⟨⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩, ⟨(x : ZMod p), ?_⟩⟩
      · intro h0
        have hsq0 : (x : ZMod p) * (x : ZMod p) = 0 := by
          rw [← sq]
          exact ZMod.val_injective p (by rw [h0, ZMod.val_zero])
        rcases mul_eq_zero.mp hsq0 with h | h <;> exact hx0 h
      · rw [ZMod.natCast_zmod_val, sq]
    calc
      (p - 1) / 2 = #(Icc 1 ((p - 1) / 2)) := by simp
      _ = #((Icc 1 ((p - 1) / 2)).image (fun x : ℕ ↦ ((x : ZMod p) ^ 2).val)) :=
          (card_image_of_injOn (sq_val_injOn_Icc_half hp2)).symm
      _ ≤ #((Ico 1 p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))) := card_le_card hsub
  have hsplit :
      #((range p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))) =
        #((Ico 1 p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))) + 1 := by
    have hp_pos : 0 < p := hp.pos
    have hrange : range p = insert 0 (Ico 1 p) := by
      ext x
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    have hsq0 : IsSquare ((0 : ℕ) : ZMod p) := ⟨0, by simp⟩
    rw [hrange, filter_insert]
    split_ifs
    rw [card_insert_of_notMem (by simp)]
  refine le_antisymm ?_ hlower
  apply Nat.le_of_add_le_add_right (b := 1)
  calc
    #((Ico 1 p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))) + 1
      = #((range p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))) := hsplit.symm
    _ ≤ (p + 1) / 2 := card_squares_range_le_of_odd hp_odd
    _ = (p - 1) / 2 + 1 := by obtain ⟨k, rfl⟩ := hp_odd; omega

/-- Equivalent doubling form of `card_squares_Ico_prime`: twice the number of squares in
$\{1, \dots, p - 1\}$ equals $p - 1$. -/
theorem two_mul_card_squares_Ico_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * #((Ico 1 p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))) = p - 1 := by
  rw [card_squares_Ico_prime hp2]
  obtain ⟨k, rfl⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  omega

/-- If $p$ is prime and $a, b$ are quadratic residues modulo $p$, then $a \cdot b$ is a
quadratic residue modulo $p$. -/
theorem isSquare_mul_of_isSquare_of_isSquare {p : ℕ} {a b : ℤ}
    (ha : IsSquare (a : ZMod p)) (hb : IsSquare (b : ZMod p)) :
    IsSquare ((a * b : ℤ) : ZMod p) := by
  rw [Int.cast_mul]
  exact ha.mul hb

/-- If $p$ is prime, $a$ is coprime to $p$ and is a quadratic residue modulo $p$, and $b$
is not a quadratic residue modulo $p$, then $a \cdot b$ is not a quadratic residue
modulo $p$. -/
theorem not_isSquare_mul_of_isSquare_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha0 : (a : ZMod p) ≠ 0) (ha : IsSquare (a : ZMod p)) (hb : ¬IsSquare (b : ZMod p)) :
    ¬IsSquare ((a * b : ℤ) : ZMod p) := by
  obtain ⟨x, hx⟩ := ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hx
    exact ha0 hx
  rintro ⟨z, hz⟩
  rw [Int.cast_mul, hx] at hz
  apply hb
  refine ⟨z * x⁻¹, ?_⟩
  have h1 : (b : ZMod p) = (x⁻¹ * x⁻¹) * (x * x * (b : ZMod p)) := by
    calc
      (b : ZMod p) = (b : ZMod p) * ((x * x⁻¹) * (x * x⁻¹)) := by
        rw [mul_inv_cancel₀ hx0, mul_one, mul_one]
      _ = (x⁻¹ * x⁻¹) * (x * x * (b : ZMod p)) := by ring
  rw [h1, hz]
  ring

/-- If $p$ is prime and $a, b$ are integers coprime to $p$, neither of which is a quadratic
residue modulo $p$, then $a \cdot b$ is a quadratic residue modulo $p$. -/
theorem isSquare_mul_of_not_isSquare_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha0 : (a : ZMod p) ≠ 0) (hb0 : (b : ZMod p) ≠ 0)
    (ha : ¬IsSquare (a : ZMod p)) (hb : ¬IsSquare (b : ZMod p)) :
    IsSquare ((a * b : ℤ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exfalso
    apply ha
    generalize (a : ZMod 2) = u at ha0 ⊢
    fin_cases u
    · exact absurd rfl ha0
    · exact ⟨1, rfl⟩
  · have hp2 : p ≠ 2 := by obtain ⟨k, rfl⟩ := hp_odd; omega
    let Q := (Ico 1 p).filter (fun r : ℕ ↦ IsSquare (r : ZMod p))
    let N := (Ico 1 p).filter (fun r : ℕ ↦ ¬IsSquare (r : ZMod p))
    let f : ℕ → ℕ := fun r ↦ ((a : ZMod p) * (r : ZMod p)).val
    have hf_sub : Q.image f ⊆ N := by
      intro y hy
      rw [mem_image] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      simp only [Q, mem_filter, mem_Ico] at hr
      have hr0 : (r : ZMod p) ≠ 0 := by
        intro h0
        rw [← ZMod.val_natCast_of_lt hr.1.2, h0, ZMod.val_zero] at hr
        omega
      have har0 : ((a : ZMod p) * (r : ZMod p)) ≠ 0 := mul_ne_zero ha0 hr0
      simp only [N, mem_filter, mem_Ico]
      refine ⟨⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩, ?_⟩
      · intro h0
        exact har0 (ZMod.val_injective p (h0.trans ZMod.val_zero.symm))
      · rw [ZMod.natCast_zmod_val]
        intro hsq
        have hr0' : (((r : ℤ) : ZMod p)) ≠ 0 := by simpa using hr0
        have hr_sq : IsSquare (((r : ℤ) : ZMod p)) := by simpa using hr.2
        have hsq' : IsSquare (((r : ℤ) * a : ℤ) : ZMod p) := by
          simpa [Int.cast_mul, mul_comm] using hsq
        exact not_isSquare_mul_of_isSquare_of_not_isSquare hr0' hr_sq ha hsq'
    have hf_inj : Set.InjOn f Q := by
      intro x hx y hy hxy
      simp only [Q, coe_filter, Set.mem_ofPred_eq, mem_Ico] at hx hy
      have heq : (a : ZMod p) * (x : ZMod p) = (a : ZMod p) * (y : ZMod p) :=
        ZMod.val_injective p hxy
      have hxy_mod : (x : ZMod p) = (y : ZMod p) := mul_left_cancel₀ ha0 heq
      rw [← ZMod.val_natCast_of_lt hx.1.2, ← ZMod.val_natCast_of_lt hy.1.2, hxy_mod]
    have hcard_Q : #Q = (p - 1) / 2 := card_squares_Ico_prime hp2
    have hcard_QN : #Q + #N = p - 1 := by
      have hdisj : Disjoint Q N := disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
      have hunion : Q ∪ N = Ico 1 p := by
        ext x
        simp only [Q, N, mem_union, mem_filter]
        tauto
      rw [← card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
    have hcard_N : #N = (p - 1) / 2 := by
      have h2Q : 2 * #Q = p - 1 := two_mul_card_squares_Ico_prime hp2
      omega
    have himg_eq : Q.image f = N :=
      eq_of_subset_of_card_le hf_sub (by rw [card_image_of_injOn hf_inj, hcard_Q, hcard_N])
    have hab0 : ((a : ZMod p) * (b : ZMod p)) ≠ 0 := mul_ne_zero ha0 hb0
    by_contra hnot
    have hab_val_mem : ((a : ZMod p) * (b : ZMod p)).val ∈ N := by
      simp only [N, mem_filter, mem_Ico]
      refine ⟨⟨Nat.pos_of_ne_zero ?_, ZMod.val_lt _⟩, ?_⟩
      · intro h0
        exact hab0 (ZMod.val_injective p (h0.trans ZMod.val_zero.symm))
      · rw [ZMod.natCast_zmod_val]
        simpa [Int.cast_mul] using hnot
    rw [← himg_eq, mem_image] at hab_val_mem
    obtain ⟨r, hr, hfr⟩ := hab_val_mem
    simp only [Q, mem_filter] at hr
    have heq : (a : ZMod p) * (r : ZMod p) = (a : ZMod p) * (b : ZMod p) :=
      ZMod.val_injective p hfr
    have hrb : (r : ZMod p) = (b : ZMod p) := mul_left_cancel₀ ha0 heq
    exact hb (hrb ▸ hr.2)

/-- Combined multiplicative characterization of quadratic residuosity modulo a prime $p$
for integers $a, b$ coprime to $p$: $a \cdot b$ is a quadratic residue modulo $p$ if and
only if $a$ and $b$ have the same quadratic residuosity character modulo $p$. -/
theorem isSquare_mul_iff_of_prime {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha0 : (a : ZMod p) ≠ 0) (hb0 : (b : ZMod p) ≠ 0) :
    IsSquare ((a * b : ℤ) : ZMod p) ↔ (IsSquare (a : ZMod p) ↔ IsSquare (b : ZMod p)) := by
  by_cases ha : IsSquare (a : ZMod p) <;> by_cases hb : IsSquare (b : ZMod p)
  · have h1 := isSquare_mul_of_isSquare_of_isSquare (p := p) ha hb
    tauto
  · have h2 := not_isSquare_mul_of_isSquare_of_not_isSquare ha0 ha hb
    tauto
  · have h3 : ¬IsSquare ((a * b : ℤ) : ZMod p) := by
      rw [mul_comm]
      exact not_isSquare_mul_of_isSquare_of_not_isSquare hb0 hb ha
    tauto
  · have h4 := isSquare_mul_of_not_isSquare_of_not_isSquare ha0 hb0 ha hb
    tauto

/-- Concrete check from Section 2: modulo the prime $13$, there are exactly $6$ nonzero
quadratic residues in $\{1, \dots, 12\}$. -/
theorem card_squares_Ico_thirteen :
    #((Ico 1 13).filter (fun r : ℕ ↦ IsSquare (r : ZMod 13))) = 6 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact card_squares_Ico_prime (p := 13) (by decide)

/-- Concrete check from Section 2: modulo the composite integer $15$, there are $5$
nonzero squares in $\{1, \dots, 14\}$ (namely $1, 4, 6, 9, 10$), strictly fewer than
$(15 - 1)/2 = 7$. -/
theorem card_squares_Ico_fifteen :
    #((Ico 1 15).filter (fun r : ℕ ↦ IsSquare (r : ZMod 15))) = 5 := by
  decide

end Papers.arxiv_2110_15389
