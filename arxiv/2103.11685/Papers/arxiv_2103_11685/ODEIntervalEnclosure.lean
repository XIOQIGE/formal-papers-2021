module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.Characteristics

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Certified Dyadic Interval Taylor-2 Enclosure for the Characteristic ODE System

This module implements a kernel-decidable dyadic interval Taylor-2 propagator (`runCharSteps`)
for the coupled relativistic characteristic and variational system $(P_c, E_c, \widetilde{P},
\widetilde{E})$ of Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the
relativistic model of cold collisional plasma* (`arXiv:2103.11685`), and proves its exact soundness
against the real-valued characteristic flow.

## Main declarations

* `Papers.arxiv_2103_11685.IV`, `Papers.arxiv_2103_11685.IVBox`: scaled dyadic integer
  intervals $[a / 2^{20}, b / 2^{20}]$ and $4$-dimensional state enclosures.
* `Papers.arxiv_2103_11685.IV.Mem`, `Papers.arxiv_2103_11685.IVBox.Mem`: real-valued
  containment predicates.
* `Papers.arxiv_2103_11685.runCharSteps`: verified $n$-step Picard-validated Taylor-2 step
  propagator.
* `Papers.arxiv_2103_11685.mem_of_runCharSteps`: soundness theorem proving that if
  `runCharSteps ν_s h_s n init = some out`, then the true characteristic solution at
  $\theta = n \cdot (h_s / 2^{20})$ lies inside `out`.

## Source correspondence

* Section 3.1 (certified ODE enclosures supporting Section 3.1 errata and counterexamples in
  `Papers.arxiv_2103_11685.FirstRevolutionCounterexamples`).

## Formalization Notes

None (certified numerical enclosure infrastructure).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2103_11685

/-! ### Dyadic interval representation and containment semantics -/

/-- Dyadic scale denominator $S = 2^{20} = 1048576$. -/
@[expose] def ivScale : ℤ := 2 ^ 20

/-- Scaled closed interval $[lo / 2^{20}, hi / 2^{20}]$ represented by integers `(lo, hi)`. -/
abbrev IV := ℤ × ℤ

/-- Four-dimensional interval box enclosing $(P_c, E_c, \widetilde{P}, \widetilde{E})$. -/
abbrev IVBox := IV × IV × IV × IV

/-- Real containment predicate $lo / 2^{20} \le x \le hi / 2^{20}$. -/
def IV.Mem (I : IV) (x : ℝ) : Prop :=
  (I.1 : ℝ) / (ivScale : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) / (ivScale : ℝ)

@[simp]
theorem ivMem_iff (I : IV) (x : ℝ) :
    I.Mem x ↔ (I.1 : ℝ) / (ivScale : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) / (ivScale : ℝ) := Iff.rfl

/-- Four-dimensional box containment for $(P_c, E_c, \widetilde{P}, \widetilde{E})$. -/
def IVBox.Mem (B : IVBox) (p e pt et : ℝ) : Prop :=
  B.1.Mem p ∧ B.2.1.Mem e ∧ B.2.2.1.Mem pt ∧ B.2.2.2.Mem et

@[simp]
theorem ivBoxMem_iff (B : IVBox) (p e pt et : ℝ) :
    B.Mem p e pt et ↔ B.1.Mem p ∧ B.2.1.Mem e ∧ B.2.2.1.Mem pt ∧ B.2.2.2.Mem et := Iff.rfl

private lemma ivScale_pos : (0 : ℤ) < ivScale := by norm_num [ivScale]

private lemma ivScaleR_pos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]

private lemma ivFdiv_mul_le (a : ℤ) : (a / ivScale) * ivScale ≤ a := by
  have hmod := Int.emod_nonneg a (by norm_num [ivScale] : ivScale ≠ 0)
  have hdiv := Int.mul_ediv_add_emod a ivScale
  linarith

private lemma le_ivCdiv_mul (a : ℤ) : a ≤ -((-a) / ivScale) * ivScale := by
  have h := ivFdiv_mul_le (-a)
  linarith

private lemma ivFdiv_div_le (a : ℤ) {b : ℤ} (hb : 0 < b) : (a / b) * b ≤ a := by
  have hmod := Int.emod_nonneg a hb.ne'
  have hdiv := Int.mul_ediv_add_emod a b
  linarith

private lemma le_ivCdiv_div (a : ℤ) {b : ℤ} (hb : 0 < b) : a ≤ -((-a) / b) * b := by
  have h := ivFdiv_div_le (-a) hb
  linarith

/-! ### Sound dyadic interval operations -/

/-- Outward-exact addition on scaled dyadic intervals. -/
@[expose] def ivAdd (a b : IV) : IV := (a.1 + b.1, a.2 + b.2)

/-- Outward-exact subtraction on scaled dyadic intervals. -/
@[expose] def ivSub (a b : IV) : IV := (a.1 - b.2, a.2 - b.1)

/-- Exact negation on scaled dyadic intervals. -/
@[expose] def ivNeg (a : IV) : IV := (-a.2, -a.1)

/-- Outward-rounded multiplication on scaled dyadic intervals. -/
@[expose] def ivMul (a b : IV) : IV :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (lo / ivScale, -((-hi) / ivScale))

/-- Outward-rounded squaring on scaled dyadic intervals. -/
@[expose] def ivSq (a : IV) : IV :=
  if 0 ≤ a.1 then (a.1 * a.1 / ivScale, -(-(a.2 * a.2) / ivScale))
  else if a.2 ≤ 0 then (a.2 * a.2 / ivScale, -(-(a.1 * a.1) / ivScale))
  else (0, -(-(max (a.1 * a.1) (a.2 * a.2)) / ivScale))

/-- Kernel-computable six-step Newton lower integer square-root enclosure for $s^2 + k s$,
verified at run time to lie in $[s, \sqrt{s^2 + k s}]$. -/
@[expose] def natSqrtFloorAux (s k : ℕ) : ℕ :=
  let n := s * s + k * s
  let x := Nat.iterate (fun y ↦ (y + n / y) / 2) 6 (s + (k + 1) / 2)
  if s ≤ x ∧ x * x ≤ n then x
  else if s ≤ x - 1 ∧ (x - 1) * (x - 1) ≤ n then x - 1
  else s

/-- Kernel-computable upper integer square-root enclosure strictly exceeding $\sqrt{s^2 + k s}$. -/
@[expose] def natSqrtCeilAux (s k : ℕ) : ℕ :=
  let n := s * s + k * s
  let lo := natSqrtFloorAux s k
  if n < (lo + 1) * (lo + 1) then lo + 1 else s + (k + 1) / 2 + 1

/-- Outward-rounded enclosure for $\sqrt{1 + p^2}$ from an enclosure `p2` of $p^2$. -/
@[expose] def ivSqrtOneAddSq (p2 : IV) : IV :=
  let s : ℕ := 2 ^ 20
  let lo := Int.ofNat (natSqrtFloorAux s p2.1.toNat)
  let hi := Int.ofNat (natSqrtCeilAux s p2.2.toNat)
  (lo, hi)

/-- Outward-rounded reciprocal on strictly positive scaled dyadic intervals. -/
@[expose] def ivPosInv (a : IV) : IV :=
  let s2 := ivScale * ivScale
  (s2 / a.2, -((-s2) / a.1))

private lemma ivMem_add {a b : IV} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivAdd a b).Mem (x + y) := by
  refine ⟨?_, ?_⟩
  · push_cast [ivAdd]; rw [add_div]; linarith [hx.1, hy.1]
  · push_cast [ivAdd]; rw [add_div]; linarith [hx.2, hy.2]

private lemma ivMem_sub {a b : IV} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivSub a b).Mem (x - y) := by
  refine ⟨?_, ?_⟩
  · push_cast [ivSub]; rw [sub_div]; linarith [hx.1, hy.2]
  · push_cast [ivSub]; rw [sub_div]; linarith [hx.2, hy.1]

private lemma ivMem_neg {a : IV} {x : ℝ} (hx : a.Mem x) : (ivNeg a).Mem (-x) := by
  refine ⟨?_, ?_⟩
  · push_cast [ivNeg]; rw [neg_div]; linarith [hx.2]
  · push_cast [ivNeg]; rw [neg_div]; linarith [hx.1]

private lemma mul_mem_corners {a₁ a₂ b₁ b₂ u v : ℝ}
    (hu : a₁ ≤ u ∧ u ≤ a₂) (hv : b₁ ≤ v ∧ v ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ u * v ∧
    u * v ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  have hb : ∀ t : ℝ, a₁ * t ≤ u * t ∧ u * t ≤ a₂ * t ∨ a₂ * t ≤ u * t ∧ u * t ≤ a₁ * t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · exact Or.inl ⟨mul_le_mul_of_nonneg_right hu.1 ht, mul_le_mul_of_nonneg_right hu.2 ht⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_right hu.2 ht.le, mul_le_mul_of_nonpos_right hu.1 ht.le⟩
  have ha : ∀ r : ℝ, r * b₁ ≤ r * v ∧ r * v ≤ r * b₂ ∨ r * b₂ ≤ r * v ∧ r * v ≤ r * b₁ := by
    intro r
    rcases le_or_gt 0 r with hr | hr
    · exact Or.inl ⟨mul_le_mul_of_nonneg_left hv.1 hr, mul_le_mul_of_nonneg_left hv.2 hr⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_left hv.2 hr.le, mul_le_mul_of_nonpos_left hv.1 hr.le⟩
  constructor
  · rcases hb v with ⟨h1, _⟩ | ⟨h1, _⟩
    · rcases ha a₁ with ⟨h2, _⟩ | ⟨h2, _⟩ <;> grind
    · rcases ha a₂ with ⟨h2, _⟩ | ⟨h2, _⟩ <;> grind
  · rcases hb v with ⟨_, h1⟩ | ⟨_, h1⟩
    · rcases ha a₂ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> grind
    · rcases ha a₁ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> grind

private lemma ivMem_mul {a b : IV} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivMul a b).Mem (x * y) := by
  have hS : (0 : ℝ) < ivScale := ivScaleR_pos
  have hu : (a.1 : ℝ) ≤ x * ivScale ∧ x * ivScale ≤ (a.2 : ℝ) :=
    ⟨(div_le_iff₀ hS).1 hx.1, (le_div_iff₀ hS).1 hx.2⟩
  have hv : (b.1 : ℝ) ≤ y * ivScale ∧ y * ivScale ≤ (b.2 : ℝ) :=
    ⟨(div_le_iff₀ hS).1 hy.1, (le_div_iff₀ hS).1 hy.2⟩
  obtain ⟨hlo, hhi⟩ := mul_mem_corners hu hv
  have hloI : (((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) / ivScale) *
      ivScale : ℤ) : ℝ) ≤
      (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : ℝ) := by
    exact_mod_cast ivFdiv_mul_le _
  have hhiI : ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : ℤ) : ℝ) ≤
      ((-((-max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) / ivScale) *
        ivScale : ℤ) : ℝ) := by
    exact_mod_cast le_ivCdiv_mul _
  push_cast at hloI hhiI
  have hprod : (x * ivScale) * (y * ivScale) = x * y * ((ivScale : ℝ) * ivScale) := by ring
  rw [hprod] at hlo hhi
  refine ⟨?_, ?_⟩
  · dsimp only [ivMul]
    rw [div_le_iff₀ hS]
    have h1 : ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) / ivScale : ℤ) :
        ℝ) * (ivScale : ℝ) ≤ x * y * ((ivScale : ℝ) * ivScale) := by
      linarith
    have h2 : ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) / ivScale : ℤ) :
        ℝ) ≤ x * y * (ivScale : ℝ) := by
      nlinarith [hS]
    exact h2
  · dsimp only [ivMul]
    rw [le_div_iff₀ hS]
    have h1 : x * y * ((ivScale : ℝ) * ivScale) ≤
        ((-((-max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) / ivScale) :
          ℤ) : ℝ) * (ivScale : ℝ) := by
      push_cast at hhi ⊢; linarith
    have h2 : x * y * (ivScale : ℝ) ≤
        ((-((-max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) / ivScale) :
          ℤ) : ℝ) := by
      nlinarith [hS]
    exact h2

private lemma ivMem_sq {a : IV} {x : ℝ} (hx : a.Mem x) :
    (ivSq a).Mem (x ^ 2) ∧ 0 ≤ (ivSq a).1 := by
  have hS : (0 : ℝ) < ivScale := ivScaleR_pos
  have hu : (a.1 : ℝ) ≤ x * ivScale ∧ x * ivScale ≤ (a.2 : ℝ) :=
    ⟨(div_le_iff₀ hS).1 hx.1, (le_div_iff₀ hS).1 hx.2⟩
  have hsq_eq : x ^ 2 * (ivScale : ℝ) * ivScale = (x * ivScale) * (x * ivScale) := by ring
  dsimp only [ivSq]
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ a.1 := by exact_mod_cast h1
    have hsq_lo : (a.1 : ℝ) * a.1 ≤ (x * ivScale) * (x * ivScale) :=
      mul_self_le_mul_self h1R hu.1
    have hsq_hi : (x * ivScale) * (x * ivScale) ≤ (a.2 : ℝ) * a.2 :=
      mul_self_le_mul_self (h1R.trans hu.1) hu.2
    have hloI : (((a.1 * a.1 / ivScale : ℤ) : ℝ)) * ivScale ≤ (a.1 : ℝ) * a.1 := by
      exact_mod_cast ivFdiv_mul_le (a.1 * a.1)
    have hhiI : (a.2 : ℝ) * a.2 ≤ (((-(-(a.2 * a.2) / ivScale) : ℤ) : ℝ)) * ivScale := by
      exact_mod_cast le_ivCdiv_mul (a.2 * a.2)
    refine ⟨⟨?_, ?_⟩, Int.ediv_nonneg (mul_self_nonneg _) ivScale_pos.le⟩
    · rw [div_le_iff₀ hS]
      exact le_of_mul_le_mul_right ((hloI.trans hsq_lo).trans_eq hsq_eq.symm) hS
    · rw [le_div_iff₀ hS]
      exact le_of_mul_le_mul_right ((hsq_eq.trans_le hsq_hi).trans hhiI) hS
  · have h2R : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h2
    have hsq_lo : (a.2 : ℝ) * a.2 ≤ (x * ivScale) * (x * ivScale) := by nlinarith [hu.2, h2R]
    have hsq_hi : (x * ivScale) * (x * ivScale) ≤ (a.1 : ℝ) * a.1 := by nlinarith [hu.1, hu.2, h2R]
    have hloI : (((a.2 * a.2 / ivScale : ℤ) : ℝ)) * ivScale ≤ (a.2 : ℝ) * a.2 := by
      exact_mod_cast ivFdiv_mul_le (a.2 * a.2)
    have hhiI : (a.1 : ℝ) * a.1 ≤ (((-(-(a.1 * a.1) / ivScale) : ℤ) : ℝ)) * ivScale := by
      exact_mod_cast le_ivCdiv_mul (a.1 * a.1)
    refine ⟨⟨?_, ?_⟩, Int.ediv_nonneg (mul_self_nonneg _) ivScale_pos.le⟩
    · rw [div_le_iff₀ hS]
      exact le_of_mul_le_mul_right ((hloI.trans hsq_lo).trans_eq hsq_eq.symm) hS
    · rw [le_div_iff₀ hS]
      exact le_of_mul_le_mul_right ((hsq_eq.trans_le hsq_hi).trans hhiI) hS
  · have hm : (x * ivScale) * (x * ivScale) ≤ (max (a.1 * a.1) (a.2 * a.2) : ℤ) := by
      push_cast
      rcases le_or_gt 0 (x * ivScale) with hx0 | hx0
      · exact (mul_self_le_mul_self hx0 hu.2).trans (le_max_right _ _)
      · exact (by nlinarith [hu.1] : (x * ivScale) * (x * ivScale) ≤ (a.1 : ℝ) * a.1).trans
          (le_max_left _ _)
    have hhiI : ((max (a.1 * a.1) (a.2 * a.2) : ℤ) : ℝ) ≤
        (((-(-(max (a.1 * a.1) (a.2 * a.2)) / ivScale) : ℤ) : ℝ)) * ivScale := by
      exact_mod_cast le_ivCdiv_mul (max (a.1 * a.1) (a.2 * a.2))
    refine ⟨⟨?_, ?_⟩, le_rfl⟩
    · rw [Int.cast_zero, zero_div]; positivity
    · rw [le_div_iff₀ hS]
      exact le_of_mul_le_mul_right ((hsq_eq.trans_le hm).trans hhiI) hS

private lemma natSqrtFloorAux_le (s k : ℕ) :
    s ≤ natSqrtFloorAux s k ∧ (natSqrtFloorAux s k) ^ 2 ≤ s * s + k * s := by
  dsimp only [natSqrtFloorAux]
  split_ifs with h1 h2
  · exact ⟨h1.1, by rw [sq]; exact h1.2⟩
  · exact ⟨h2.1, by rw [sq]; exact h2.2⟩
  · exact ⟨le_rfl, by rw [sq]; exact Nat.le_add_right _ _⟩

private lemma lt_natSqrtCeilAux_sq (s k : ℕ) : s * s + k * s < (natSqrtCeilAux s k) ^ 2 := by
  dsimp only [natSqrtCeilAux]
  split_ifs with h
  · rw [sq]; exact h
  · have hk : k ≤ 2 * ((k + 1) / 2) := by omega
    rw [sq]
    nlinarith

private lemma ivMem_sqrtOneAddSq {p2 : IV} {p : ℝ} (hp2 : p2.Mem (p ^ 2)) (hp2_nn : 0 ≤ p2.1) :
    (ivSqrtOneAddSq p2).Mem √(1 + p ^ 2) ∧ ivScale ≤ (ivSqrtOneAddSq p2).1 := by
  have hS : (0 : ℝ) < ivScale := ivScaleR_pos
  have hp2_hi : 0 ≤ p2.2 := by
    have h0 : (p2.1 : ℝ) ≤ p2.2 := by
      have := hp2.1.trans hp2.2
      exact (div_le_div_iff_of_pos_right hS).1 this
    exact_mod_cast (by exact_mod_cast hp2_nn : (0 : ℝ) ≤ p2.1).trans h0
  let s : ℕ := 2 ^ 20
  have hsZ : (s : ℤ) = ivScale := by norm_num [s, ivScale]
  have hp1_toNat : (p2.1.toNat : ℤ) = p2.1 := Int.toNat_of_nonneg hp2_nn
  have hp2_toNat : (p2.2.toNat : ℤ) = p2.2 := Int.toNat_of_nonneg hp2_hi
  obtain ⟨hge_s, hloN⟩ := natSqrtFloorAux_le s p2.1.toNat
  have hhiN : s * s + p2.2.toNat * s < (natSqrtCeilAux s p2.2.toNat) ^ 2 :=
    lt_natSqrtCeilAux_sq s p2.2.toNat
  have hloZ : ((natSqrtFloorAux s p2.1.toNat : ℤ)) ^ 2 ≤
      ivScale * ivScale + p2.1 * ivScale := by
    have h : ((natSqrtFloorAux s p2.1.toNat : ℤ)) ^ 2 ≤
        (s : ℤ) * s + (p2.1.toNat : ℤ) * s := by exact_mod_cast hloN
    rwa [hsZ, hp1_toNat] at h
  have hhiZ : ivScale * ivScale + p2.2 * ivScale ≤
      ((natSqrtCeilAux s p2.2.toNat : ℤ)) ^ 2 := by
    have h : (s : ℤ) * s + (p2.2.toNat : ℤ) * s ≤
        ((natSqrtCeilAux s p2.2.toNat : ℤ)) ^ 2 := by exact_mod_cast hhiN.le
    rwa [hsZ, hp2_toNat] at h
  have hloR : (((ivSqrtOneAddSq p2).1 : ℝ) / ivScale) ^ 2 ≤ 1 + p ^ 2 := by
    dsimp only [ivSqrtOneAddSq]
    have h1 : (((natSqrtFloorAux s p2.1.toNat : ℤ) : ℝ)) ^ 2 ≤
        (ivScale : ℝ) * ivScale + p2.1 * ivScale := by exact_mod_cast hloZ
    have h1' : (((natSqrtFloorAux s p2.1.toNat : ℤ) : ℝ)) ^ 2 ≤
        (1 + (p2.1 : ℝ) / ivScale) * (ivScale : ℝ) ^ 2 := by
      calc (((natSqrtFloorAux s p2.1.toNat : ℤ) : ℝ)) ^ 2
          ≤ (ivScale : ℝ) * ivScale + p2.1 * ivScale := h1
        _ = (1 + (p2.1 : ℝ) / ivScale) * (ivScale : ℝ) ^ 2 := by field_simp [hS.ne']
    rw [div_pow]
    exact ((div_le_iff₀ (pow_pos hS 2)).2 h1').trans (add_le_add_right hp2.1 1)
  have hhiR : 1 + p ^ 2 ≤ (((ivSqrtOneAddSq p2).2 : ℝ) / ivScale) ^ 2 := by
    dsimp only [ivSqrtOneAddSq]
    have h1 : (ivScale : ℝ) * ivScale + p2.2 * ivScale ≤
        (((natSqrtCeilAux s p2.2.toNat : ℤ) : ℝ)) ^ 2 := by exact_mod_cast hhiZ
    have h1' : (1 + (p2.2 : ℝ) / ivScale) * (ivScale : ℝ) ^ 2 ≤
        (((natSqrtCeilAux s p2.2.toNat : ℤ) : ℝ)) ^ 2 := by
      calc (1 + (p2.2 : ℝ) / ivScale) * (ivScale : ℝ) ^ 2
          = (ivScale : ℝ) * ivScale + p2.2 * ivScale := by field_simp [hS.ne']
        _ ≤ (((natSqrtCeilAux s p2.2.toNat : ℤ) : ℝ)) ^ 2 := h1
    rw [div_pow]
    exact (add_le_add_right hp2.2 1).trans ((le_div_iff₀ (pow_pos hS 2)).2 h1')
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Real.le_sqrt_of_sq_le hloR
  · refine Real.sqrt_le_iff.2 ⟨?_, hhiR⟩
    dsimp only [ivSqrtOneAddSq]
    change 0 ≤ (((natSqrtCeilAux s p2.2.toNat : ℕ) : ℤ) : ℝ) / ivScale
    positivity
  · dsimp only [ivSqrtOneAddSq]
    change ivScale ≤ ((natSqrtFloorAux s p2.1.toNat : ℕ) : ℤ)
    rw [← hsZ]; exact_mod_cast hge_s

private lemma ivMem_posInv {a : IV} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.1) :
    (ivPosInv a).Mem x⁻¹ := by
  have hS : (0 : ℝ) < ivScale := ivScaleR_pos
  have ha1 : (0 : ℝ) < a.1 := by exact_mod_cast ha
  have hx_lo : (a.1 : ℝ) / ivScale ≤ x := hx.1
  have hx_hi : x ≤ (a.2 : ℝ) / ivScale := hx.2
  have ha2_pos : (0 : ℤ) < a.2 := by
    have : (a.1 : ℝ) ≤ a.2 := (div_le_div_iff_of_pos_right hS).1 (hx_lo.trans hx_hi)
    exact_mod_cast ha1.trans_le this
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos ha1 hS) hx_lo
  have hloI : (((ivScale * ivScale / a.2 : ℤ) : ℝ)) * a.2 ≤ (ivScale : ℝ) * ivScale := by
    exact_mod_cast ivFdiv_div_le (ivScale * ivScale) ha2_pos
  have hhiI : (ivScale : ℝ) * ivScale ≤
      (((-((-(ivScale * ivScale)) / a.1) : ℤ) : ℝ)) * a.1 := by
    exact_mod_cast le_ivCdiv_div (ivScale * ivScale) ha
  refine ⟨?_, ?_⟩
  · dsimp only [ivPosInv]
    rw [inv_eq_one_div, div_le_div_iff₀ hS hx_pos, one_mul]
    have hnn : (0 : ℝ) ≤ (ivScale * ivScale / a.2 : ℤ) := by
      exact_mod_cast Int.ediv_nonneg (mul_self_nonneg _) ha2_pos.le
    calc ((ivScale * ivScale / a.2 : ℤ) : ℝ) * x
        ≤ ((ivScale * ivScale / a.2 : ℤ) : ℝ) * (a.2 / ivScale) :=
            mul_le_mul_of_nonneg_left hx_hi hnn
      _ ≤ ivScale := by rw [mul_div_assoc', div_le_iff₀ hS]; exact hloI
  · dsimp only [ivPosInv]
    rw [inv_eq_one_div, div_le_div_iff₀ hx_pos hS, one_mul]
    have h1 : (ivScale : ℝ) ≤ ((-((-(ivScale * ivScale)) / a.1) : ℤ) : ℝ) * (a.1 / ivScale) := by
      rw [mul_div_assoc', le_div_iff₀ hS]; exact hhiI
    have hhi_nn : (0 : ℝ) ≤ ((-((-(ivScale * ivScale)) / a.1) : ℤ) : ℝ) := by
      have : (0 : ℝ) < ((-((-(ivScale * ivScale)) / a.1) : ℤ) : ℝ) * (a.1 / ivScale) :=
        hS.trans_le h1
      exact (pos_of_mul_pos_left this (div_nonneg ha1.le hS.le)).le
    exact h1.trans (mul_le_mul_of_nonneg_left hx_lo hhi_nn)

/-! ### Vector field $F$ and second-order Taylor generator $G = DF \cdot F$ -/

/-- Interval evaluation of the characteristic and variational vector field $F$ over `B`. -/
@[expose] def evalF (ν_s : ℤ) (B : IVBox) : IVBox :=
  let (P, E, Pt, Et) := B
  let p2 := ivSq P
  let one_p2 := (ivScale + p2.1, ivScale + p2.2)
  let gam := ivSqrtOneAddSq p2
  let g1 := ivPosInv gam
  let g2 := ivPosInv one_p2
  let K := ivMul g1 g2
  let dP := ivSub (ivNeg E) (ivMul (ν_s, ν_s) P)
  let dE := ivMul P g1
  let dPt := ivSub (ivNeg Et) (ivMul (ν_s, ν_s) Pt)
  let dEt := ivMul K Pt
  (dP, dE, dPt, dEt)

/-- Interval evaluation of the second-order Taylor generator $G = DF \cdot F$ over `B`. -/
@[expose] def evalG (ν_s : ℤ) (B : IVBox) : IVBox :=
  let (P, _E, Pt, _Et) := B
  let p2 := ivSq P
  let one_p2 := (ivScale + p2.1, ivScale + p2.2)
  let gam := ivSqrtOneAddSq p2
  let g1 := ivPosInv gam
  let g2 := ivPosInv one_p2
  let K := ivMul g1 g2
  let K5 := ivMul K g2
  let (dP, dE, dPt, dEt) := evalF ν_s B
  let ddP := ivSub (ivNeg dE) (ivMul (ν_s, ν_s) dP)
  let ddE := ivMul K dP
  let ddPt := ivSub (ivNeg dEt) (ivMul (ν_s, ν_s) dPt)
  let KpP := ivMul (-3 * ivScale, -3 * ivScale) (ivMul P K5)
  let ddEt := ivAdd (ivMul KpP (ivMul dP Pt)) (ivMul K dPt)
  (ddP, ddE, ddPt, ddEt)

private lemma ivMem_scale (ν_s : ℤ) : IV.Mem (ν_s, ν_s) ((ν_s : ℝ) / ivScale) :=
  ⟨le_rfl, le_rfl⟩

private lemma evalF_sound {ν_s : ℤ} {B : IVBox} {p e pt et : ℝ} (hB : B.Mem p e pt et) :
    (evalF ν_s B).Mem (-e - (ν_s : ℝ) / ivScale * p) (relVelocity p)
      (-et - (ν_s : ℝ) / ivScale * pt) (relCurvature p * pt) := by
  rcases hB with ⟨hp, he, hpt, het⟩
  obtain ⟨hp2, hp2_nn⟩ := ivMem_sq hp
  have hone : IV.Mem (ivScale + (ivSq B.1).1, ivScale + (ivSq B.1).2) (1 + p ^ 2) := by
    refine ⟨?_, ?_⟩
    · push_cast; rw [add_div, div_self ivScaleR_pos.ne']; linarith [hp2.1]
    · push_cast; rw [add_div, div_self ivScaleR_pos.ne']; linarith [hp2.2]
  have hone_pos : (0 : ℤ) < (ivScale + (ivSq B.1).1) := by linarith [ivScale_pos, hp2_nn]
  obtain ⟨hgam, hgam_ge⟩ := ivMem_sqrtOneAddSq hp2 hp2_nn
  have hgam_pos : (0 : ℤ) < (ivSqrtOneAddSq (ivSq B.1)).1 := lt_of_lt_of_le ivScale_pos hgam_ge
  have hg1 : (ivPosInv (ivSqrtOneAddSq (ivSq B.1))).Mem (lorentzGamma p)⁻¹ := by
    rw [lorentzGamma_apply]; exact ivMem_posInv hgam hgam_pos
  have hg2 : (ivPosInv (ivScale + (ivSq B.1).1, ivScale + (ivSq B.1).2)).Mem (1 + p ^ 2)⁻¹ :=
    ivMem_posInv hone hone_pos
  have hK : (ivMul (ivPosInv (ivSqrtOneAddSq (ivSq B.1)))
      (ivPosInv (ivScale + (ivSq B.1).1, ivScale + (ivSq B.1).2))).Mem (relCurvature p) := by
    have heq : (lorentzGamma p)⁻¹ * (1 + p ^ 2)⁻¹ = relCurvature p := by
      rw [relCurvature_eq_inv_lorentzGamma_pow, ← lorentzGamma_sq p]
      ring
    rw [← heq]
    exact ivMem_mul hg1 hg2
  refine ⟨ivMem_sub (ivMem_neg he) (ivMem_mul (ivMem_scale ν_s) hp), ?_,
    ivMem_sub (ivMem_neg het) (ivMem_mul (ivMem_scale ν_s) hpt), ivMem_mul hK hpt⟩
  rw [relVelocity_eq_div_lorentzGamma, div_eq_mul_inv]
  exact ivMem_mul hp hg1

private lemma evalG_sound {ν_s : ℤ} {B : IVBox} {p e pt et : ℝ} (hB : B.Mem p e pt et) :
    let ν : ℝ := (ν_s : ℝ) / ivScale
    let dP := -e - ν * p
    let dE := relVelocity p
    let dPt := -et - ν * pt
    let dEt := relCurvature p * pt
    (evalG ν_s B).Mem (-dE - ν * dP) (relCurvature p * dP) (-dEt - ν * dPt)
      ((-3 * (p * (relCurvature p * (1 + p ^ 2)⁻¹))) * (dP * pt) + relCurvature p * dPt) := by
  rcases hB with ⟨hp, he, hpt, het⟩
  obtain ⟨hp2, hp2_nn⟩ := ivMem_sq hp
  have hone : IV.Mem (ivScale + (ivSq B.1).1, ivScale + (ivSq B.1).2) (1 + p ^ 2) := by
    refine ⟨?_, ?_⟩
    · push_cast; rw [add_div, div_self ivScaleR_pos.ne']; linarith [hp2.1]
    · push_cast; rw [add_div, div_self ivScaleR_pos.ne']; linarith [hp2.2]
  have hone_pos : (0 : ℤ) < (ivScale + (ivSq B.1).1) := by linarith [ivScale_pos, hp2_nn]
  obtain ⟨hgam, hgam_ge⟩ := ivMem_sqrtOneAddSq hp2 hp2_nn
  have hgam_pos : (0 : ℤ) < (ivSqrtOneAddSq (ivSq B.1)).1 := lt_of_lt_of_le ivScale_pos hgam_ge
  have hg1 : (ivPosInv (ivSqrtOneAddSq (ivSq B.1))).Mem (lorentzGamma p)⁻¹ := by
    rw [lorentzGamma_apply]; exact ivMem_posInv hgam hgam_pos
  have hg2 : (ivPosInv (ivScale + (ivSq B.1).1, ivScale + (ivSq B.1).2)).Mem (1 + p ^ 2)⁻¹ :=
    ivMem_posInv hone hone_pos
  have hK : (ivMul (ivPosInv (ivSqrtOneAddSq (ivSq B.1)))
      (ivPosInv (ivScale + (ivSq B.1).1, ivScale + (ivSq B.1).2))).Mem (relCurvature p) := by
    have heq : (lorentzGamma p)⁻¹ * (1 + p ^ 2)⁻¹ = relCurvature p := by
      rw [relCurvature_eq_inv_lorentzGamma_pow, ← lorentzGamma_sq p]
      ring
    rw [← heq]
    exact ivMem_mul hg1 hg2
  have hK5 := ivMem_mul hK hg2
  obtain ⟨hdP, hdE, hdPt, hdEt⟩ := evalF_sound (ν_s := ν_s) ⟨hp, he, hpt, het⟩
  have hneg3 : IV.Mem (-3 * ivScale, -3 * ivScale) (-3 : ℝ) := by
    refine ⟨?_, ?_⟩ <;> { push_cast; rw [mul_div_cancel_right₀ _ ivScaleR_pos.ne'] }
  refine ⟨ivMem_sub (ivMem_neg hdE) (ivMem_mul (ivMem_scale ν_s) hdP), ivMem_mul hK hdP,
    ivMem_sub (ivMem_neg hdEt) (ivMem_mul (ivMem_scale ν_s) hdPt),
    ivMem_add (ivMem_mul (ivMem_mul hneg3 (ivMem_mul hp hK5)) (ivMem_mul hdP hpt))
      (ivMem_mul hK hdPt)⟩

/-! ### Picard invariance and Taylor-2 step propagator -/

/-- Candidate Picard enclosure box around `B` with step size $h_s / 2^{20}$ and slope `F0`. -/
@[expose] def ivExt (h_s : ℤ) (B F0 : IVBox) : IVBox :=
  let pad := ivScale / 64
  let mk (b f : IV) : IV :=
    let d := ivMul (h_s, h_s) f
    (b.1 + min 0 ((3 * d.1) / 2) - pad, b.2 + max 0 (-((-3 * d.2) / 2)) + pad)
  (mk B.1 F0.1, mk B.2.1 F0.2.1, mk B.2.2.1 F0.2.2.1, mk B.2.2.2 F0.2.2.2)

/-- Strict Picard containment check verifying
$B + [0, h] \cdot F(\mathrm{ext}) \subset \mathrm{int}(\mathrm{ext})$. -/
@[expose] def picardStepOk (h_s : ℤ) (B ext Fc : IVBox) : Bool :=
  let chk (b e fc : IV) : Bool :=
    let d := ivMul (h_s, h_s) fc
    decide (e.1 < b.1 + min 0 d.1) && decide (b.2 + max 0 d.2 < e.2)
  chk B.1 ext.1 Fc.1 && chk B.2.1 ext.2.1 Fc.2.1 &&
    chk B.2.2.1 ext.2.2.1 Fc.2.2.1 && chk B.2.2.2 ext.2.2.2 Fc.2.2.2

private lemma picardStepOk_iff (h_s : ℤ) (B ext Fc : IVBox) :
    picardStepOk h_s B ext Fc = true ↔
      (ext.1.1 < B.1.1 + min 0 (ivMul (h_s, h_s) Fc.1).1 ∧
        B.1.2 + max 0 (ivMul (h_s, h_s) Fc.1).2 < ext.1.2) ∧
      (ext.2.1.1 < B.2.1.1 + min 0 (ivMul (h_s, h_s) Fc.2.1).1 ∧
        B.2.1.2 + max 0 (ivMul (h_s, h_s) Fc.2.1).2 < ext.2.1.2) ∧
      (ext.2.2.1.1 < B.2.2.1.1 + min 0 (ivMul (h_s, h_s) Fc.2.2.1).1 ∧
        B.2.2.1.2 + max 0 (ivMul (h_s, h_s) Fc.2.2.1).2 < ext.2.2.1.2) ∧
      (ext.2.2.2.1 < B.2.2.2.1 + min 0 (ivMul (h_s, h_s) Fc.2.2.2).1 ∧
        B.2.2.2.2 + max 0 (ivMul (h_s, h_s) Fc.2.2.2).2 < ext.2.2.2.2) := by
  simp only [picardStepOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Single Picard-validated Taylor-2 step for the characteristic system at step size
$h = h_s / 2^{20} > 0$ and collision rate $\nu = \nu_s / 2^{20}$. -/
@[expose] def stepCharBox (ν_s h_s : ℤ) (B : IVBox) : Option IVBox :=
  if h_s ≤ 0 then none
  else
    let F0 := evalF ν_s B
    let ext := ivExt h_s B F0
    let Fc := evalF ν_s ext
    if picardStepOk h_s B ext Fc then
      let G := evalG ν_s ext
      let h2 := (h_s * h_s / (2 * ivScale), -(-(h_s * h_s) / (2 * ivScale)))
      let h_iv : IV := (h_s, h_s)
      let hnu := ivMul h_iv (ν_s, ν_s)
      let one_sub_hnu : IV := (ivScale - hnu.2, ivScale - hnu.1)
      let nP := ivAdd (ivSub (ivMul one_sub_hnu B.1) (ivMul h_iv B.2.1)) (ivMul h2 G.1)
      let nE := ivAdd (ivAdd B.2.1 (ivMul h_iv F0.2.1)) (ivMul h2 G.2.1)
      let nPt := ivAdd (ivSub (ivMul one_sub_hnu B.2.2.1) (ivMul h_iv B.2.2.2))
        (ivMul h2 G.2.2.1)
      let nEt := ivAdd (ivAdd B.2.2.2 (ivMul h_iv F0.2.2.2)) (ivMul h2 G.2.2.2)
      some (nP, nE, nPt, nEt)
    else none

/-- Iterate `stepCharBox` for $n$ steps starting from `B`. -/
@[expose] def runCharSteps (ν_s h_s : ℤ) : ℕ → IVBox → Option IVBox
  | 0, B => some B
  | n + 1, B =>
      match stepCharBox ν_s h_s B with
      | some B' => runCharSteps ν_s h_s n B'
      | none => none

private lemma hasDerivAt_relCurvature (p : ℝ) :
    HasDerivAt relCurvature (-3 * (p * (relCurvature p * (1 + p ^ 2)⁻¹))) p := by
  have hfun : relCurvature = fun x ↦ (lorentzGamma x)⁻¹ ^ 3 :=
    funext relCurvature_eq_inv_lorentzGamma_pow
  rw [hfun]
  have hinv := (hasDerivAt_lorentzGamma p).inv (lorentzGamma_pos p).ne'
  refine (hinv.pow 3).congr_deriv ?_
  have hsq : lorentzGamma p ^ 2 = 1 + p ^ 2 := lorentzGamma_sq p
  dsimp only [Pi.inv_apply]
  rw [← hsq, relVelocity_eq_div_lorentzGamma, div_eq_mul_inv, div_eq_mul_inv,
    ← inv_pow (lorentzGamma p) 2]
  norm_num
  ring

private lemma taylor2_bounds_of_deriv2 {f f' f'' : ℝ → ℝ} {a b g_lo g_hi : ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hg : ∀ t ∈ Icc a b, g_lo ≤ f'' t ∧ f'' t ≤ g_hi) :
    f a + (b - a) * f' a + ((b - a) ^ 2 / 2) * g_lo ≤ f b ∧
    f b ≤ f a + (b - a) * f' a + ((b - a) ^ 2 / 2) * g_hi := by
  have h_lo_fun : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ f' s - f' a - (s - a) * g_lo) (f'' t - g_lo) t := fun t ht ↦ by
    have hid : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
    exact (((hf' t ht).sub_const (f' a)).sub (hid.mul_const g_lo)).congr_deriv (by ring)
  have h_hi_fun : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ f' s - f' a - (s - a) * g_hi) (f'' t - g_hi) t := fun t ht ↦ by
    have hid : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
    exact (((hf' t ht).sub_const (f' a)).sub (hid.mul_const g_hi)).congr_deriv (by ring)
  have h_mono_d1 : MonotoneOn (fun s ↦ f' s - f' a - (s - a) * g_lo) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht ↦ (h_lo_fun t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h_lo_fun t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_icc := interior_subset ht
        rw [(h_lo_fun t ht_icc).deriv]
        linarith only [(hg t ht_icc).1]
  have h_anti_d1 : AntitoneOn (fun s ↦ f' s - f' a - (s - a) * g_hi) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (h_hi_fun t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h_hi_fun t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_icc := interior_subset ht
        rw [(h_hi_fun t ht_icc).deriv]
        linarith only [(hg t ht_icc).2]
  have h_d1_lo : ∀ t ∈ Icc a b, 0 ≤ f' t - f' a - (t - a) * g_lo := fun t ht ↦ by
    have hm := h_mono_d1 (left_mem_Icc.2 hab) ht ht.1
    simp only [sub_self, zero_mul] at hm
    exact hm
  have h_d1_hi : ∀ t ∈ Icc a b, f' t - f' a - (t - a) * g_hi ≤ 0 := fun t ht ↦ by
    have hm := h_anti_d1 (left_mem_Icc.2 hab) ht ht.1
    simp only [sub_self, zero_mul] at hm
    exact hm
  have h_lo_f0 : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ f s - f a - (s - a) * f' a - ((s - a) ^ 2 / 2) * g_lo)
        (f' t - f' a - (t - a) * g_lo) t := fun t ht ↦ by
    have hid : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
    have h1 := hid.mul_const (f' a)
    have h2 : HasDerivAt (fun s ↦ ((s - a) ^ 2 / 2) * g_lo) ((t - a) * g_lo) t :=
      (((hid.pow 2).div_const 2).mul_const g_lo).congr_deriv (by norm_num)
    exact ((((hf t ht).sub_const (f a)).sub h1).sub h2).congr_deriv (by ring)
  have h_hi_f0 : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ f s - f a - (s - a) * f' a - ((s - a) ^ 2 / 2) * g_hi)
        (f' t - f' a - (t - a) * g_hi) t := fun t ht ↦ by
    have hid : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
    have h1 := hid.mul_const (f' a)
    have h2 : HasDerivAt (fun s ↦ ((s - a) ^ 2 / 2) * g_hi) ((t - a) * g_hi) t :=
      (((hid.pow 2).div_const 2).mul_const g_hi).congr_deriv (by norm_num)
    exact ((((hf t ht).sub_const (f a)).sub h1).sub h2).congr_deriv (by ring)
  have h_mono_f0 :
      MonotoneOn (fun s ↦ f s - f a - (s - a) * f' a - ((s - a) ^ 2 / 2) * g_lo) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht ↦ (h_lo_f0 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h_lo_f0 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_icc := interior_subset ht
        rw [(h_lo_f0 t ht_icc).deriv]
        exact h_d1_lo t ht_icc
  have h_anti_f0 :
      AntitoneOn (fun s ↦ f s - f a - (s - a) * f' a - ((s - a) ^ 2 / 2) * g_hi) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (h_hi_f0 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h_hi_f0 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_icc := interior_subset ht
        rw [(h_hi_f0 t ht_icc).deriv]
        exact h_d1_hi t ht_icc
  have hm_lo := h_mono_f0 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hm_hi := h_anti_f0 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at hm_lo hm_hi
  exact ⟨by linarith only [hm_lo], by linarith only [hm_hi]⟩

private lemma picard_enclosure_of_step {ν_s h_s : ℤ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ t₀ : ℝ)
    {B ext : IVBox}
    (hB : B.Mem (charP ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
      (charE ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
      (charPTilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
      (charETilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀))
    (hh : 0 < h_s)
    (hok : picardStepOk h_s B ext (evalF ν_s ext) = true) :
    let ν := (ν_s : ℝ) / ivScale
    let h := (h_s : ℝ) / ivScale
    ∀ t ∈ Icc t₀ (t₀ + h),
      ext.Mem (charP ν P₀ E₀ ρ₀ t) (charE ν P₀ E₀ ρ₀ t)
        (charPTilde ν P₀ E₀ ρ₀ t) (charETilde ν P₀ E₀ ρ₀ t) := by
  intro ν h
  let P := charP ν P₀ E₀ ρ₀
  let E := charE ν P₀ E₀ ρ₀
  let Pt := charPTilde ν P₀ E₀ ρ₀
  let Et := charETilde ν P₀ E₀ ρ₀
  have hS : (0 : ℝ) < ivScale := ivScaleR_pos
  have hh_pos : 0 < h := div_pos (by exact_mod_cast hh) hS
  have hP_c : Continuous P := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charP ν P₀ E₀ ρ₀ t).continuousAt
  have hE_c : Continuous E := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charE ν P₀ E₀ ρ₀ t).continuousAt
  have hPt_c : Continuous Pt := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1.continuousAt
  have hEt_c : Continuous Et := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).2.continuousAt
  have h_in_ext_0 : ext.Mem (P t₀) (E t₀) (Pt t₀) (Et t₀) ∧
      ((ext.1.1 : ℝ) / ivScale < P t₀ ∧ P t₀ < (ext.1.2 : ℝ) / ivScale) ∧
      ((ext.2.1.1 : ℝ) / ivScale < E t₀ ∧ E t₀ < (ext.2.1.2 : ℝ) / ivScale) ∧
      ((ext.2.2.1.1 : ℝ) / ivScale < Pt t₀ ∧ Pt t₀ < (ext.2.2.1.2 : ℝ) / ivScale) ∧
      ((ext.2.2.2.1 : ℝ) / ivScale < Et t₀ ∧ Et t₀ < (ext.2.2.2.2 : ℝ) / ivScale) := by
    obtain ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩, ⟨h3l, h3r⟩, ⟨h4l, h4r⟩⟩ :=
      (picardStepOk_iff h_s B ext (evalF ν_s ext)).1 hok
    have h1lR : (ext.1.1 : ℝ) / ivScale < (B.1.1 : ℝ) / ivScale := div_lt_div_of_pos_right
      (by exact_mod_cast h1l.trans_le (add_le_of_nonpos_right (min_le_left _ _))) hS
    have h1rR : (B.1.2 : ℝ) / ivScale < (ext.1.2 : ℝ) / ivScale := div_lt_div_of_pos_right
      (by exact_mod_cast (le_add_of_nonneg_right (le_max_left _ _)).trans_lt h1r) hS
    have h2lR : (ext.2.1.1 : ℝ) / ivScale < (B.2.1.1 : ℝ) / ivScale := div_lt_div_of_pos_right
      (by exact_mod_cast h2l.trans_le (add_le_of_nonpos_right (min_le_left _ _))) hS
    have h2rR : (B.2.1.2 : ℝ) / ivScale < (ext.2.1.2 : ℝ) / ivScale := div_lt_div_of_pos_right
      (by exact_mod_cast (le_add_of_nonneg_right (le_max_left _ _)).trans_lt h2r) hS
    have h3lR : (ext.2.2.1.1 : ℝ) / ivScale < (B.2.2.1.1 : ℝ) / ivScale := div_lt_div_of_pos_right
      (by exact_mod_cast h3l.trans_le (add_le_of_nonpos_right (min_le_left _ _))) hS
    have h3rR : (B.2.2.1.2 : ℝ) / ivScale < (ext.2.2.1.2 : ℝ) / ivScale := div_lt_div_of_pos_right
      (by exact_mod_cast (le_add_of_nonneg_right (le_max_left _ _)).trans_lt h3r) hS
    have h4lR : (ext.2.2.2.1 : ℝ) / ivScale < (B.2.2.2.1 : ℝ) / ivScale := div_lt_div_of_pos_right
      (by exact_mod_cast h4l.trans_le (add_le_of_nonpos_right (min_le_left _ _))) hS
    have h4rR : (B.2.2.2.2 : ℝ) / ivScale < (ext.2.2.2.2 : ℝ) / ivScale := div_lt_div_of_pos_right
      (by exact_mod_cast (le_add_of_nonneg_right (le_max_left _ _)).trans_lt h4r) hS
    rcases hB with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩
    exact ⟨⟨⟨(h1lR.trans_le h1a).le, (h1b.trans_lt h1rR).le⟩,
      ⟨(h2lR.trans_le h2a).le, (h2b.trans_lt h2rR).le⟩,
      ⟨(h3lR.trans_le h3a).le, (h3b.trans_lt h3rR).le⟩,
      ⟨(h4lR.trans_le h4a).le, (h4b.trans_lt h4rR).le⟩⟩,
      ⟨h1lR.trans_le h1a, h1b.trans_lt h1rR⟩, ⟨h2lR.trans_le h2a, h2b.trans_lt h2rR⟩,
      ⟨h3lR.trans_le h3a, h3b.trans_lt h3rR⟩, ⟨h4lR.trans_le h4a, h4b.trans_lt h4rR⟩⟩
  by_contra hnot; push Not at hnot
  obtain ⟨t_bad, ht_bad, hnot_mem⟩ := hnot
  let BadSet := {t ∈ Icc t₀ (t₀ + h) | ¬ ext.Mem (P t) (E t) (Pt t) (Et t)}
  have hBad_ne : BadSet.Nonempty := ⟨t_bad, ht_bad, hnot_mem⟩
  have hBad_bdd : BddBelow BadSet := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let t₁ := sInf BadSet
  have ht₁_mem_Icc : t₁ ∈ Icc t₀ (t₀ + h) :=
    ⟨le_csInf hBad_ne (fun _ hs ↦ hs.1.1),
      (csInf_le hBad_bdd ⟨ht_bad, hnot_mem⟩).trans ht_bad.2⟩
  have h_before : ∀ t ∈ Ico t₀ t₁, ext.Mem (P t) (E t) (Pt t) (Et t) := fun t ht ↦ by
    by_contra hm
    exact (csInf_le hBad_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem_Icc.2⟩, hm⟩).not_gt ht.2
  have ht₁_pos : t₀ < t₁ := by
    by_contra hle; push Not at hle
    have ht₁_eq : t₁ = t₀ := le_antisymm hle ht₁_mem_Icc.1
    obtain ⟨⟨_, _⟩, h1_i, h2_i, h3_i, h4_i⟩ := h_in_ext_0
    have hev : ∀ᶠ t in 𝓝 t₀, ext.Mem (P t) (E t) (Pt t) (Et t) := by
      have h1 := (hP_c.continuousAt (x := t₀)).eventually
        (isOpen_Ioo.mem_nhds h1_i)
      have h2 := (hE_c.continuousAt (x := t₀)).eventually
        (isOpen_Ioo.mem_nhds h2_i)
      have h3 := (hPt_c.continuousAt (x := t₀)).eventually
        (isOpen_Ioo.mem_nhds h3_i)
      have h4 := (hEt_c.continuousAt (x := t₀)).eventually
        (isOpen_Ioo.mem_nhds h4_i)
      filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
      exact ⟨⟨ht1.1.le, ht1.2.le⟩, ⟨ht2.1.le, ht2.2.le⟩,
        ⟨ht3.1.le, ht3.2.le⟩, ⟨ht4.1.le, ht4.2.le⟩⟩
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hev
    have hlt_bad : ∀ t ∈ BadSet, t₀ + δ ≤ t := fun t ht ↦ by
      by_contra hlt; push Not at hlt
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1.1)]; linarith
      exact ht.2 (hδp hdist)
    have hle_inf : t₀ + δ ≤ t₁ := le_csInf hBad_ne hlt_bad
    linarith [ht₁_eq, hδ]
  have h_icc : ∀ t ∈ Icc t₀ t₁, ext.Mem (P t) (E t) (Pt t) (Et t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have h_mem_ev : ∀ᶠ s in 𝓝[<] t₁, ext.Mem (P s) (E s) (Pt s) (Et s) := by
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
        exact h_before s ⟨hs.1.le, hs.2⟩
      exact ⟨⟨ge_of_tendsto (hP_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (h_mem_ev.mono fun _ h ↦ h.1.1),
        le_of_tendsto (hP_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (h_mem_ev.mono fun _ h ↦ h.1.2)⟩,
        ⟨ge_of_tendsto (hE_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (h_mem_ev.mono fun _ h ↦ h.2.1.1),
        le_of_tendsto (hE_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (h_mem_ev.mono fun _ h ↦ h.2.1.2)⟩,
        ⟨ge_of_tendsto (hPt_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (h_mem_ev.mono fun _ h ↦ h.2.2.1.1),
        le_of_tendsto (hPt_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (h_mem_ev.mono fun _ h ↦ h.2.2.1.2)⟩,
        ⟨ge_of_tendsto (hEt_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (h_mem_ev.mono fun _ h ↦ h.2.2.2.1),
        le_of_tendsto (hEt_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (h_mem_ev.mono fun _ h ↦ h.2.2.2.2)⟩⟩
    · exact h_before t ⟨ht.1, hlt⟩
  have hcomp_strict : ∀ {f f' : ℝ → ℝ} {b_iv e_iv fc_iv : IV},
      b_iv.Mem (f t₀) →
      (∀ t ∈ Icc t₀ t₁, HasDerivAt f (f' t) t) →
      (∀ t ∈ Icc t₀ t₁, fc_iv.Mem (f' t)) →
      e_iv.1 < b_iv.1 + min 0 (ivMul (h_s, h_s) fc_iv).1 →
      b_iv.2 + max 0 (ivMul (h_s, h_s) fc_iv).2 < e_iv.2 →
      (e_iv.1 : ℝ) / ivScale < f t₁ ∧ f t₁ < (e_iv.2 : ℝ) / ivScale := by
    intro f f' b_iv e_iv fc_iv hb hf_d hfc_m hl_ok hr_ok
    have hdt : 0 ≤ t₁ - t₀ := sub_nonneg.2 ht₁_mem_Icc.1
    have hdt_le : t₁ - t₀ ≤ h := by linarith [ht₁_mem_Icc.2]
    have hmul_lo : (fc_iv.1 : ℝ) / ivScale * (t₁ - t₀) ≤ f t₁ - f t₀ :=
      (convex_Icc t₀ t₁).mul_sub_le_image_sub_of_le_deriv
        (fun t ht ↦ (hf_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hf_d t (interior_subset ht)).deriv]
          exact (hfc_m t (interior_subset ht)).1)
        t₀ (left_mem_Icc.2 ht₁_mem_Icc.1) t₁ (right_mem_Icc.2 ht₁_mem_Icc.1) ht₁_mem_Icc.1
    have hmul_hi : f t₁ - f t₀ ≤ (fc_iv.2 : ℝ) / ivScale * (t₁ - t₀) :=
      (convex_Icc t₀ t₁).image_sub_le_mul_sub_of_deriv_le
        (fun t ht ↦ (hf_d t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hf_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hf_d t (interior_subset ht)).deriv]
          exact (hfc_m t (interior_subset ht)).2)
        t₀ (left_mem_Icc.2 ht₁_mem_Icc.1) t₁ (right_mem_Icc.2 ht₁_mem_Icc.1) ht₁_mem_Icc.1
    have h_f0 : fc_iv.Mem (f' t₀) := hfc_m t₀ (left_mem_Icc.2 ht₁_mem_Icc.1)
    have hlo_t : ((ivMul (h_s, h_s) fc_iv).1 : ℝ) / ivScale ≤
        (fc_iv.1 : ℝ) / ivScale * (t₁ - t₀) ∨ 0 ≤ (fc_iv.1 : ℝ) / ivScale * (t₁ - t₀) := by
      rcases le_or_gt 0 ((fc_iv.1 : ℝ) / ivScale) with hc | hc
      · exact Or.inr (mul_nonneg hc hdt)
      · have hm := ivMem_mul (ivMem_scale h_s)
          (⟨le_rfl, h_f0.1.trans h_f0.2⟩ : fc_iv.Mem ((fc_iv.1 : ℝ) / ivScale))
        have hmul1 : h * ((fc_iv.1 : ℝ) / ivScale) ≤ (fc_iv.1 : ℝ) / ivScale * (t₁ - t₀) := by
          nlinarith [hdt_le, hc]
        exact Or.inl (hm.1.trans hmul1)
    have hhi_t : (fc_iv.2 : ℝ) / ivScale * (t₁ - t₀) ≤
        ((ivMul (h_s, h_s) fc_iv).2 : ℝ) / ivScale ∨ (fc_iv.2 : ℝ) / ivScale * (t₁ - t₀) ≤ 0 := by
      rcases le_or_gt ((fc_iv.2 : ℝ) / ivScale) 0 with hc | hc
      · exact Or.inr (mul_nonpos_of_nonpos_of_nonneg hc hdt)
      · have hm := ivMem_mul (ivMem_scale h_s)
          (⟨h_f0.1.trans h_f0.2, le_rfl⟩ : fc_iv.Mem ((fc_iv.2 : ℝ) / ivScale))
        have hmul1 : (fc_iv.2 : ℝ) / ivScale * (t₁ - t₀) ≤ h * ((fc_iv.2 : ℝ) / ivScale) := by
          nlinarith [hdt_le, hc]
        exact Or.inl (hmul1.trans hm.2)
    have hl_okR : (e_iv.1 : ℝ) / ivScale <
        (b_iv.1 : ℝ) / ivScale + min 0 (((ivMul (h_s, h_s) fc_iv).1 : ℝ) / ivScale) := by
      rcases le_or_gt 0 (ivMul (h_s, h_s) fc_iv).1 with h0 | h0
      · rw [min_eq_left (div_nonneg (by exact_mod_cast h0) hS.le), add_zero]
        have hz : e_iv.1 < b_iv.1 :=
          hl_ok.trans_le (add_le_of_nonpos_right (min_le_left _ _))
        exact div_lt_div_of_pos_right (by exact_mod_cast hz) hS
      · rw [min_eq_right (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0.le) hS.le),
          ← add_div]
        rw [min_eq_right h0.le] at hl_ok
        have hR : (e_iv.1 : ℝ) < (b_iv.1 : ℝ) + ((ivMul (h_s, h_s) fc_iv).1 : ℝ) := by
          exact_mod_cast hl_ok
        exact div_lt_div_of_pos_right hR hS
    have hr_okR : (b_iv.2 : ℝ) / ivScale + max 0 (((ivMul (h_s, h_s) fc_iv).2 : ℝ) / ivScale) <
        (e_iv.2 : ℝ) / ivScale := by
      rcases le_or_gt 0 (ivMul (h_s, h_s) fc_iv).2 with h0 | h0
      · rw [max_eq_right (div_nonneg (by exact_mod_cast h0) hS.le), ← add_div]
        rw [max_eq_right h0] at hr_ok
        have hR : (b_iv.2 : ℝ) + ((ivMul (h_s, h_s) fc_iv).2 : ℝ) < (e_iv.2 : ℝ) := by
          exact_mod_cast hr_ok
        exact div_lt_div_of_pos_right hR hS
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h0.le) hS.le),
          add_zero]
        have hz : b_iv.2 < e_iv.2 :=
          (le_add_of_nonneg_right (le_max_left _ _)).trans_lt hr_ok
        exact div_lt_div_of_pos_right (by exact_mod_cast hz) hS
    constructor
    · rcases hlo_t with ht' | ht'
      · linarith [hb.1, hmul_lo, ht', min_le_right (0 : ℝ) ((ivMul (h_s, h_s) fc_iv).1 / ivScale)]
      · linarith [hb.1, hmul_lo, ht', min_le_left (0 : ℝ) ((ivMul (h_s, h_s) fc_iv).1 / ivScale)]
    · rcases hhi_t with ht' | ht'
      · linarith [hb.2, hmul_hi, ht', le_max_right (0 : ℝ) ((ivMul (h_s, h_s) fc_iv).2 / ivScale)]
      · linarith [hb.2, hmul_hi, ht', le_max_left (0 : ℝ) ((ivMul (h_s, h_s) fc_iv).2 / ivScale)]
  obtain ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩, ⟨h3l, h3r⟩, ⟨h4l, h4r⟩⟩ :=
    (picardStepOk_iff h_s B ext (evalF ν_s ext)).1 hok
  have hP_strict := hcomp_strict hB.1 (fun t _ ↦ hasDerivAt_charP ν P₀ E₀ ρ₀ t)
    (fun t ht ↦ (evalF_sound (ν_s := ν_s) (h_icc t ht)).1) h1l h1r
  have hE_strict := hcomp_strict hB.2.1 (fun t _ ↦ hasDerivAt_charE ν P₀ E₀ ρ₀ t)
    (fun t ht ↦ (evalF_sound (ν_s := ν_s) (h_icc t ht)).2.1) h2l h2r
  have hPt_strict := hcomp_strict hB.2.2.1
    (fun t _ ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1)
    (fun t ht ↦ (evalF_sound (ν_s := ν_s) (h_icc t ht)).2.2.1) h3l h3r
  have hEt_strict := hcomp_strict hB.2.2.2
    (fun t _ ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).2)
    (fun t ht ↦ (evalF_sound (ν_s := ν_s) (h_icc t ht)).2.2.2) h4l h4r
  have hev : ∀ᶠ t in 𝓝 t₁, ext.Mem (P t) (E t) (Pt t) (Et t) := by
    have h1 := (hP_c.continuousAt (x := t₁)).eventually (isOpen_Ioo.mem_nhds hP_strict)
    have h2 := (hE_c.continuousAt (x := t₁)).eventually (isOpen_Ioo.mem_nhds hE_strict)
    have h3 := (hPt_c.continuousAt (x := t₁)).eventually (isOpen_Ioo.mem_nhds hPt_strict)
    have h4 := (hEt_c.continuousAt (x := t₁)).eventually (isOpen_Ioo.mem_nhds hEt_strict)
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    exact ⟨⟨ht1.1.le, ht1.2.le⟩, ⟨ht2.1.le, ht2.2.le⟩,
      ⟨ht3.1.le, ht3.2.le⟩, ⟨ht4.1.le, ht4.2.le⟩⟩
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hev
  have hle_bad : ∀ t ∈ BadSet, t₁ + δ ≤ t := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    have hle_t₁ : t₁ ≤ t := csInf_le hBad_bdd ht
    have hdist : dist t t₁ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle_t₁)]; linarith
    exact ht.2 (hδp hdist)
  have : t₁ + δ ≤ t₁ := le_csInf hBad_ne hle_bad
  linarith

/-- Soundness of a single Picard-validated Taylor-2 step: if `(P, E, Pt, Et)` lies in `B` at
time `t₀` and `stepCharBox ν_s h_s B = some B'`, then at time `t₀ + h_s / 2^{20}` the state
lies in `B'`. -/
theorem mem_of_stepCharBox {ν_s h_s : ℤ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ t₀ : ℝ}
    {B B' : IVBox}
    (hB : B.Mem (charP ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
      (charE ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
      (charPTilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
      (charETilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀))
    (hstep : stepCharBox ν_s h_s B = some B') :
    B'.Mem (charP ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ (t₀ + (h_s : ℝ) / ivScale))
      (charE ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ (t₀ + (h_s : ℝ) / ivScale))
      (charPTilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ (t₀ + (h_s : ℝ) / ivScale))
      (charETilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ (t₀ + (h_s : ℝ) / ivScale)) := by
  dsimp only [stepCharBox] at hstep
  split_ifs at hstep with hh hok
  have hh_pos : 0 < h_s := by linarith
  have hS : (0 : ℝ) < ivScale := ivScaleR_pos
  let ν := (ν_s : ℝ) / ivScale
  let h := (h_s : ℝ) / ivScale
  have hhR_pos : 0 < h := div_pos (by exact_mod_cast hh_pos) hS
  let ext := ivExt h_s B (evalF ν_s B)
  have hext := picard_enclosure_of_step hP₀ hE₀ ρ₀ t₀ hB hh_pos hok
  let P := charP ν P₀ E₀ ρ₀
  let E := charE ν P₀ E₀ ρ₀
  let Pt := charPTilde ν P₀ E₀ ρ₀
  let Et := charETilde ν P₀ E₀ ρ₀
  let P' : ℝ → ℝ := fun t ↦ -E t - ν * P t
  let E' : ℝ → ℝ := fun t ↦ relVelocity (P t)
  let Pt' : ℝ → ℝ := fun t ↦ -Et t - ν * Pt t
  let Et' : ℝ → ℝ := fun t ↦ relCurvature (P t) * Pt t
  let P'' : ℝ → ℝ := fun t ↦ -E' t - ν * P' t
  let E'' : ℝ → ℝ := fun t ↦ relCurvature (P t) * P' t
  let Pt'' : ℝ → ℝ := fun t ↦ -Et' t - ν * Pt' t
  let Et'' : ℝ → ℝ := fun t ↦
    (-3 * (P t * (relCurvature (P t) * (1 + P t ^ 2)⁻¹))) * (P' t * Pt t) +
      relCurvature (P t) * Pt' t
  have hP1 : ∀ t, HasDerivAt P (P' t) t := fun t ↦ hasDerivAt_charP ν P₀ E₀ ρ₀ t
  have hE1 : ∀ t, HasDerivAt E (E' t) t := fun t ↦ hasDerivAt_charE ν P₀ E₀ ρ₀ t
  have hPt1 : ∀ t, HasDerivAt Pt (Pt' t) t :=
    fun t ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1
  have hEt1 : ∀ t, HasDerivAt Et (Et' t) t :=
    fun t ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).2
  have hP2 : ∀ t, HasDerivAt P' (P'' t) t := fun t ↦
    (hE1 t).neg.sub ((hP1 t).const_mul ν)
  have hE2 : ∀ t, HasDerivAt E' (E'' t) t := fun t ↦
    (hasDerivAt_relVelocity (P t)).comp t (hP1 t)
  have hPt2 : ∀ t, HasDerivAt Pt' (Pt'' t) t := fun t ↦
    (hEt1 t).neg.sub ((hPt1 t).const_mul ν)
  have hEt2 : ∀ t, HasDerivAt Et' (Et'' t) t := fun t ↦ by
    have hK : HasDerivAt (fun s ↦ relCurvature (P s))
        ((-3 * (P t * (relCurvature (P t) * (1 + P t ^ 2)⁻¹))) * P' t) t :=
      (hasDerivAt_relCurvature (P t)).comp t (hP1 t)
    exact (hK.mul (hPt1 t)).congr_deriv (by dsimp [Et'']; ring)
  let G := evalG ν_s ext
  have hG_mem : ∀ t ∈ Icc t₀ (t₀ + h),
      G.Mem (P'' t) (E'' t) (Pt'' t) (Et'' t) := fun t ht ↦
    evalG_sound (ν_s := ν_s) (hext t ht)
  have hT_P := taylor2_bounds_of_deriv2 (le_add_of_nonneg_right hhR_pos.le)
    (fun t _ ↦ hP1 t) (fun t _ ↦ hP2 t) fun t ht ↦ (hG_mem t ht).1
  have hT_E := taylor2_bounds_of_deriv2 (le_add_of_nonneg_right hhR_pos.le)
    (fun t _ ↦ hE1 t) (fun t _ ↦ hE2 t) fun t ht ↦ (hG_mem t ht).2.1
  have hT_Pt := taylor2_bounds_of_deriv2 (le_add_of_nonneg_right hhR_pos.le)
    (fun t _ ↦ hPt1 t) (fun t _ ↦ hPt2 t) fun t ht ↦ (hG_mem t ht).2.2.1
  have hT_Et := taylor2_bounds_of_deriv2 (le_add_of_nonneg_right hhR_pos.le)
    (fun t _ ↦ hEt1 t) (fun t _ ↦ hEt2 t) fun t ht ↦ (hG_mem t ht).2.2.2
  simp only [add_sub_cancel_left] at hT_P hT_E hT_Pt hT_Et
  have h2_mem : IV.Mem (h_s * h_s / (2 * ivScale), -(-(h_s * h_s) / (2 * ivScale)))
      (h ^ 2 / 2) := by
    have h2S : (0 : ℤ) < 2 * ivScale := by norm_num [ivScale]
    have hloI : (((h_s * h_s / (2 * ivScale) : ℤ) : ℝ)) * (2 * ivScale) ≤
        (h_s : ℝ) * h_s := by
      exact_mod_cast ivFdiv_div_le (h_s * h_s) h2S
    have hhiI : (h_s : ℝ) * h_s ≤
        (((-(-(h_s * h_s) / (2 * ivScale)) : ℤ) : ℝ)) * (2 * ivScale) := by
      exact_mod_cast le_ivCdiv_div (h_s * h_s) h2S
    have hh2_eq : h ^ 2 / 2 * ivScale = (h_s : ℝ) * h_s / (2 * ivScale) := by
      calc h ^ 2 / 2 * ivScale
          = (h_s : ℝ) ^ 2 / (ivScale : ℝ) ^ 2 / 2 * ivScale := by
              dsimp [h]; rw [div_pow]
        _ = (h_s : ℝ) * h_s / (2 * ivScale) := by
              rw [sq (h_s : ℝ), div_div, div_mul_eq_mul_div, sq (ivScale : ℝ),
                show (h_s : ℝ) * h_s * ivScale / (ivScale * ivScale * 2) =
                  ((h_s : ℝ) * h_s / (2 * ivScale)) * (ivScale / ivScale) by ring,
                div_self hS.ne', mul_one]
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hS, hh2_eq, le_div_iff₀ (by positivity)]
      exact hloI
    · rw [le_div_iff₀ hS, hh2_eq, div_le_iff₀ (by positivity)]
      exact hhiI
  have h_iv : IV.Mem (h_s, h_s) h := ⟨le_rfl, le_rfl⟩
  have hnu := ivMem_mul h_iv (ivMem_scale ν_s)
  have hone_sub_hnu : IV.Mem (ivScale - (ivMul (h_s, h_s) (ν_s, ν_s)).2,
      ivScale - (ivMul (h_s, h_s) (ν_s, ν_s)).1) (1 - h * ν) := by
    refine ⟨?_, ?_⟩
    · push_cast; rw [sub_div, div_self hS.ne']; linarith [hnu.2]
    · push_cast; rw [sub_div, div_self hS.ne']; linarith [hnu.1]
  have hF0 := evalF_sound (ν_s := ν_s) hB
  obtain rfl : _ = B' := Option.some.inj hstep
  have hP_lin : (ivSub (ivMul (ivScale - (ivMul (h_s, h_s) (ν_s, ν_s)).2,
      ivScale - (ivMul (h_s, h_s) (ν_s, ν_s)).1) B.1) (ivMul (h_s, h_s) B.2.1)).Mem
      (P t₀ + h * P' t₀) := by
    have heq : P t₀ + h * P' t₀ = (1 - h * ν) * P t₀ - h * E t₀ := by dsimp [P']; ring
    rw [heq]; exact ivMem_sub (ivMem_mul hone_sub_hnu hB.1) (ivMem_mul h_iv hB.2.1)
  have hPt_lin : (ivSub (ivMul (ivScale - (ivMul (h_s, h_s) (ν_s, ν_s)).2,
      ivScale - (ivMul (h_s, h_s) (ν_s, ν_s)).1) B.2.2.1) (ivMul (h_s, h_s) B.2.2.2)).Mem
      (Pt t₀ + h * Pt' t₀) := by
    have heq : Pt t₀ + h * Pt' t₀ = (1 - h * ν) * Pt t₀ - h * Et t₀ := by dsimp [Pt']; ring
    rw [heq]; exact ivMem_sub (ivMem_mul hone_sub_hnu hB.2.2.1) (ivMem_mul h_iv hB.2.2.2)
  have hE_lin : (ivAdd B.2.1 (ivMul (h_s, h_s) (evalF ν_s B).2.1)).Mem (E t₀ + h * E' t₀) :=
    ivMem_add hB.2.1 (ivMem_mul h_iv hF0.2.1)
  have hEt_lin : (ivAdd B.2.2.2 (ivMul (h_s, h_s) (evalF ν_s B).2.2.2)).Mem
      (Et t₀ + h * Et' t₀) :=
    ivMem_add hB.2.2.2 (ivMem_mul h_iv hF0.2.2.2)
  have hwrap : ∀ {x c xlo xhi : ℝ} {i₁ i₂ : IV},
      i₁.Mem c → i₂.Mem xlo → i₂.Mem xhi →
      c + xlo ≤ x ∧ x ≤ c + xhi →
      (ivAdd i₁ i₂).Mem x := by
    intro x c xlo xhi i₁ i₂ hc hlo hhi hbd
    exact ⟨by have h := (ivMem_add hc hlo).1; dsimp [ivAdd] at h ⊢; linarith,
      by have h := (ivMem_add hc hhi).2; dsimp [ivAdd] at h ⊢; linarith⟩
  have hG0 := hG_mem t₀ (left_mem_Icc.2 (le_add_of_nonneg_right hhR_pos.le))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hwrap hP_lin
      (ivMem_mul h2_mem ⟨le_rfl, hG0.1.1.trans hG0.1.2⟩)
      (ivMem_mul h2_mem ⟨hG0.1.1.trans hG0.1.2, le_rfl⟩) hT_P
  · exact hwrap hE_lin
      (ivMem_mul h2_mem ⟨le_rfl, hG0.2.1.1.trans hG0.2.1.2⟩)
      (ivMem_mul h2_mem ⟨hG0.2.1.1.trans hG0.2.1.2, le_rfl⟩) hT_E
  · exact hwrap hPt_lin
      (ivMem_mul h2_mem ⟨le_rfl, hG0.2.2.1.1.trans hG0.2.2.1.2⟩)
      (ivMem_mul h2_mem ⟨hG0.2.2.1.1.trans hG0.2.2.1.2, le_rfl⟩) hT_Pt
  · exact hwrap hEt_lin
      (ivMem_mul h2_mem ⟨le_rfl, hG0.2.2.2.1.trans hG0.2.2.2.2⟩)
      (ivMem_mul h2_mem ⟨hG0.2.2.2.1.trans hG0.2.2.2.2, le_rfl⟩) hT_Et

/-- Multi-step soundness: if `runCharSteps ν_s h_s n init = some out` and the initial state at
time `t₀` lies in `init`, then at `t₀ + n * (h_s / 2^{20})` the characteristic state lies in `out`.
-/
theorem mem_of_runCharSteps {ν_s h_s : ℤ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ : ℝ} :
    ∀ {n : ℕ} {t₀ : ℝ} {B out : IVBox},
      B.Mem (charP ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
        (charE ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
        (charPTilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀)
        (charETilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ t₀) →
      runCharSteps ν_s h_s n B = some out →
      out.Mem (charP ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ (t₀ + n * ((h_s : ℝ) / ivScale)))
        (charE ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ (t₀ + n * ((h_s : ℝ) / ivScale)))
        (charPTilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ (t₀ + n * ((h_s : ℝ) / ivScale)))
        (charETilde ((ν_s : ℝ) / ivScale) P₀ E₀ ρ₀ (t₀ + n * ((h_s : ℝ) / ivScale)))
  | 0, t₀, B, out, hB, hrun => by
      simp only [runCharSteps, Option.some.injEq] at hrun
      subst hrun; simpa using hB
  | n + 1, t₀, B, out, hB, hrun => by
      dsimp only [runCharSteps] at hrun
      cases hstep : stepCharBox ν_s h_s B with
      | none => simp [hstep] at hrun
      | some B' =>
          rw [hstep] at hrun
          have hB' := mem_of_stepCharBox hP₀ hE₀ hB hstep
          have hnext := mem_of_runCharSteps (n := n) (t₀ := t₀ + (h_s : ℝ) / ivScale) hP₀ hE₀
            hB' hrun
          have ht_eq : (t₀ + (h_s : ℝ) / ivScale) + (n : ℝ) * ((h_s : ℝ) / ivScale) =
              t₀ + ((n + 1 : ℕ) : ℝ) * ((h_s : ℝ) / ivScale) := by
            push_cast; ring
          rwa [ht_eq] at hnext

end Papers.arxiv_2103_11685

end
