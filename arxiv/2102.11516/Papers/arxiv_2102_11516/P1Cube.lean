module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg, "Hilbert series of generic
   ideals in products of projective spaces", arXiv:2102.11516, https://arxiv.org/abs/2102.11516,
   DOI: https://doi.org/10.1080/10586458.2021.1925999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11516.CubeCert

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Hilbert Series of Generic Ideals of Tridegree `(1, 1, 1)` on `(P¹)³`

Formalizes Section 2 (`main.tex:163–164`) of Ralf Fröberg, *Hilbert series of generic ideals in
products of projective spaces* (`arXiv:2102.11516`), under standard Lean axioms: ambient graded
dimensions (`coeff_multiHilbertSeries_p1Cube`), the unconditional `r = 3` erratum in tridegree
`(1, 3, 3)` (`erratum_p1Cube_three_one_one_one_forall_tuples`,
`erratum_p1Cube_three_one_one_one`), and Fröberg equality for all `r ≠ 3`
(`p1Cube_one_one_one_ne_three`).

## Source correspondence

* `main.tex` (`arXiv:2102.11516`): Section 2 (`lines 163–164`).

## Formalization notes

See `Papers/arxiv_2102_11516/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2102_11516

open GradedAlgebra MvPolynomial MvPowerSeries TauCeti.GradedAlgebra

/-! ### 1. Ambient graded dimensions and Fröberg series for `(1, 1, 1)^r` on `(P¹)³` -/

section FrobergSeriesP1Cube

/-- Graded dimension of the `(a, b, c)`-piece of `k[x₀, x₁, y₀, y₁, z₀, z₁]` is
`(a + 1) * (b + 1) * (c + 1)`. -/
theorem finrank_p1Cube_weightedHomogeneousSubmodule (k : Type*) [Field k] (a b c : ℕ) :
    Module.finrank k (weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg a b c)) =
      (a + 1) * (b + 1) * (c + 1) := by
  have hc {e : (Fin 3 × Fin 2) →₀ ℕ} (he : Finsupp.weight (p1PowWeights 3) e = trideg a b c) :
      e (0, 0) ≤ a ∧ e (1, 0) ≤ b ∧ e (2, 0) ≤ c ∧ e = p1CubeExp (e (0, 0)) (a - e (0, 0))
        (e (1, 0)) (b - e (1, 0)) (e (2, 0)) (c - e (2, 0)) := by
    obtain ⟨_, hi, _, hj, _, hm, rfl⟩ := eq_p1CubeExp_of_weight he
    simp [p1CubeExp_def, hi, hj, hm]
  rw [finrank_weightedHomogeneousSubmodule]
  let e : {e : (Fin 3 × Fin 2) →₀ ℕ // Finsupp.weight (p1PowWeights 3) e = trideg a b c} ≃
      Fin (a + 1) × Fin (b + 1) × Fin (c + 1) :=
    { toFun := fun x ↦ let h := hc x.2
        (⟨_, Nat.lt_succ_of_le h.1⟩, ⟨_, Nat.lt_succ_of_le h.2.1⟩, ⟨_, Nat.lt_succ_of_le h.2.2.1⟩)
      invFun := fun p ↦ ⟨p1CubeExp p.1.1 (a - p.1.1) p.2.1.1 (b - p.2.1.1) p.2.2.1
        (c - p.2.2.1), by rw [p1CubeExp_weight, trideg_eq_iff]; omega⟩
      left_inv := fun x ↦ Subtype.ext (hc x.2).2.2.2.symm
      right_inv := fun _ ↦ by ext <;> simp [p1CubeExp_def] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin,
    mul_assoc]

/-- The `(a, b, c)`-coefficient of the trigraded Hilbert series of `k[x₀, x₁, y₀, y₁, z₀, z₁]`
is `(a + 1) * (b + 1) * (c + 1)`. -/
theorem coeff_multiHilbertSeries_p1Cube (k : Type*) [Field k] (a b c : ℕ) :
    MvPowerSeries.coeff (trideg a b c)
        (multiHilbertSeries k (weightedHomogeneousSubmodule k (p1PowWeights 3))) =
      ((a : ℤ) + 1) * ((b : ℤ) + 1) * ((c : ℤ) + 1) := by
  rw [coeff_multiHilbertSeries, finrank_p1Cube_weightedHomogeneousSubmodule]; push_cast; ring

private noncomputable def p1CubeRawSeries (k : Type*) [Field k] (r : ℕ) :
    MvPowerSeries (Fin 3) ℤ :=
  multiHilbertSeries k (weightedHomogeneousSubmodule k (p1PowWeights 3)) *
    (1 - MvPowerSeries.monomial (trideg 1 1 1) (1 : ℤ)) ^ r

private theorem p1CubeFrobergSeries_eq (k : Type*) [Field k] (r : ℕ) :
    frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1) =
      posPrefix (p1CubeRawSeries k r) := by
  rw [frobergSeries_def]; simp [p1CubeRawSeries, Finset.prod_const]

private def p1CubeRawCoeff : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, a, b, c => ((a : ℤ) + 1) * ((b : ℤ) + 1) * ((c : ℤ) + 1)
  | r + 1, a, b, c => if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c then
      p1CubeRawCoeff r a b c - p1CubeRawCoeff r (a - 1) (b - 1) (c - 1)
    else p1CubeRawCoeff r a b c

private theorem coeff_p1CubeRawSeries (k : Type*) [Field k] (r a b c : ℕ) :
    MvPowerSeries.coeff (trideg a b c) (p1CubeRawSeries k r) = p1CubeRawCoeff r a b c := by
  induction r generalizing a b c with
  | zero => rw [p1CubeRawSeries, pow_zero, mul_one, coeff_multiHilbertSeries_p1Cube]; rfl
  | succ r ih =>
    rw [show p1CubeRawSeries k (r + 1) = (1 - MvPowerSeries.monomial (trideg 1 1 1) 1) *
      p1CubeRawSeries k r by simp only [p1CubeRawSeries, pow_succ']; ring, sub_mul, one_mul,
      map_sub, MvPowerSeries.coeff_monomial_mul, p1CubeRawCoeff]
    by_cases h : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c
    · rw [ite_eq_left_iff.mpr (fun hp ↦ (hp ((trideg_le_iff 1 1 1 a b c).2 h)).elim),
        ite_eq_left_iff.mpr (fun hp ↦ (hp h).elim), one_mul, trideg_sub, ih, ih]
    · rw [ite_eq_right_iff.mpr (fun hl ↦ (h ((trideg_le_iff 1 1 1 a b c).1 hl)).elim),
        ite_eq_right_iff.mpr (fun hl ↦ (h hl).elim), sub_zero, ih]

private theorem p1CubeRawCoeff_of_zero (r a b c : ℕ) (h : a = 0 ∨ b = 0 ∨ c = 0) :
    p1CubeRawCoeff r a b c = ((a : ℤ) + 1) * ((b : ℤ) + 1) * ((c : ℤ) + 1) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [p1CubeRawCoeff, ite_eq_right_iff.mpr (fun _ ↦ by omega), ih]

private theorem p1CubeRawCoeff_perm01 (r a b c : ℕ) :
    p1CubeRawCoeff r a b c = p1CubeRawCoeff r b a c := by
  induction r generalizing a b c with
  | zero => simp only [p1CubeRawCoeff]; ring
  | succ r ih => simp only [p1CubeRawCoeff]; split_ifs <;> first | omega | simp [ih]

private theorem p1CubeRawCoeff_perm12 (r a b c : ℕ) :
    p1CubeRawCoeff r a b c = p1CubeRawCoeff r a c b := by
  induction r generalizing a b c with
  | zero => simp only [p1CubeRawCoeff]; ring
  | succ r ih => simp only [p1CubeRawCoeff]; split_ifs <;> first | omega | simp [ih]

private theorem trideg_mem_posPrefixSupport_iff (k : Type*) [Field k] (r a b c : ℕ) :
    trideg a b c ∈ MvPowerSeries.posPrefixSupport (p1CubeRawSeries k r) ↔
      ∀ a' : Fin (a + 1), ∀ b' : Fin (b + 1), ∀ c' : Fin (c + 1),
        0 < p1CubeRawCoeff r a'.1 b'.1 c'.1 := by
  rw [MvPowerSeries.mem_posPrefixSupport_iff]; refine ⟨fun h a' b' c' ↦ ?_, fun h β hβ ↦ ?_⟩
  · rw [← coeff_p1CubeRawSeries k r]
    exact h _ ((trideg_le_iff _ _ _ _ _ _).2 ⟨by omega, by omega, by omega⟩)
  · rw [eq_trideg β] at hβ ⊢; obtain ⟨_, _, _⟩ := (trideg_le_iff _ _ _ _ _ _).1 hβ
    rw [coeff_p1CubeRawSeries]; exact h ⟨β 0, by omega⟩ ⟨β 1, by omega⟩ ⟨β 2, by omega⟩

/-- When any coordinate of `(a, b, c)` is `0`, the `(a, b, c)`-coefficient of the Fröberg series
for `(1, 1, 1)^r` equals `(a + 1) * (b + 1) * (c + 1)`. -/
theorem coeff_p1CubeFrobergSeries_one_one_one_of_zero (k : Type*) [Field k] (r : ℕ)
    {a b c : ℕ} (h : a = 0 ∨ b = 0 ∨ c = 0) :
    MvPowerSeries.coeff (trideg a b c)
        (frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1)) =
      ((a : ℤ) + 1) * ((b : ℤ) + 1) * ((c : ℤ) + 1) := by
  rw [p1CubeFrobergSeries_eq, MvPowerSeries.coeff_posPrefix_of_mem]
  · rw [coeff_p1CubeRawSeries, p1CubeRawCoeff_of_zero r a b c h]
  · rw [trideg_mem_posPrefixSupport_iff]
    intro a' b' c'; rw [p1CubeRawCoeff_of_zero r a'.1 b'.1 c'.1 (by omega)]; positivity

private theorem coeff_p1CubeFroberg_of_pos (k : Type*) [Field k] {r a b c : ℕ}
    (hpos : ∀ a' : Fin (a + 1), ∀ b' : Fin (b + 1), ∀ c' : Fin (c + 1),
      0 < p1CubeRawCoeff r a'.1 b'.1 c'.1) : MvPowerSeries.coeff (trideg a b c)
        (frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1)) =
      p1CubeRawCoeff r a b c := by
  rw [p1CubeFrobergSeries_eq, MvPowerSeries.coeff_posPrefix_of_mem, coeff_p1CubeRawSeries]
  exact (trideg_mem_posPrefixSupport_iff k r a b c).2 hpos

private theorem coeff_p1CubeFroberg_eq_zero_of_raw_nonpos (k : Type*) [Field k]
    {r a₀ b₀ c₀ a b c : ℕ} (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c)
    (hle : p1CubeRawCoeff r a₀ b₀ c₀ ≤ 0) : MvPowerSeries.coeff (trideg a b c)
        (frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1)) = 0 := by
  rw [p1CubeFrobergSeries_eq]; refine MvPowerSeries.coeff_posPrefix_of_notMem fun hmem ↦ ?_
  have hpos := (MvPowerSeries.mem_posPrefixSupport_iff _ _).1 hmem (trideg a₀ b₀ c₀)
    ((trideg_le_iff a₀ b₀ c₀ a b c).2 ⟨ha, hb, hc⟩)
  rw [coeff_p1CubeRawSeries] at hpos; omega

private theorem p1CubeRawCoeff_r4_ray_z (c : ℕ) (hc : 1 ≤ c) : p1CubeRawCoeff 4 1 1 c = 4 := by
  have hstep (r : ℕ) : p1CubeRawCoeff (r + 1) 1 1 c = p1CubeRawCoeff r 1 1 c - (c : ℤ) := by
    rw [p1CubeRawCoeff, ite_eq_left_iff.mpr (fun hp ↦ (hp ⟨le_rfl, le_rfl, hc⟩).elim),
      Nat.sub_self, p1CubeRawCoeff_of_zero r 0 0 (c - 1) (Or.inl rfl),
      show ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 by omega]; simp
  rw [hstep 3, hstep 2, hstep 1, hstep 0, show p1CubeRawCoeff 0 1 1 c = 4 * ((c : ℤ) + 1) by
    simp only [p1CubeRawCoeff]; push_cast; ring]; ring

private theorem p1CubeRawCoeff_r4_ray_pos {a b c : ℕ}
    (h : (a ≤ 1 ∧ b ≤ 1) ∨ (a ≤ 1 ∧ c ≤ 1) ∨ (b ≤ 1 ∧ c ≤ 1)) :
    0 < p1CubeRawCoeff 4 a b c := by
  by_cases hz : a = 0 ∨ b = 0 ∨ c = 0
  · rw [p1CubeRawCoeff_of_zero 4 a b c hz]; positivity
  · rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
    · rw [show a = 1 by omega, show b = 1 by omega, p1CubeRawCoeff_r4_ray_z c (by omega)]; decide
    · rw [show a = 1 by omega, show c = 1 by omega, p1CubeRawCoeff_perm12,
        p1CubeRawCoeff_r4_ray_z b (by omega)]; decide
    · rw [show b = 1 by omega, show c = 1 by omega, p1CubeRawCoeff_perm01,
        p1CubeRawCoeff_perm12, p1CubeRawCoeff_r4_ray_z a (by omega)]; decide

private theorem coeff_p1CubeFroberg_r4_ray (k : Type*) [Field k] {a b c : ℕ}
    (h1 : (a = 1 ∧ b = 1 ∧ 1 ≤ c) ∨ (a = 1 ∧ 1 ≤ b ∧ c = 1) ∨ (1 ≤ a ∧ b = 1 ∧ c = 1)) :
    MvPowerSeries.coeff (trideg a b c)
        (frobergSeries k (p1PowWeights 3) (fun _ : Fin 4 ↦ trideg 1 1 1)) = 4 := by
  rw [coeff_p1CubeFroberg_of_pos k fun _ _ _ ↦ p1CubeRawCoeff_r4_ray_pos (by omega)]
  rcases h1 with ⟨rfl, rfl, hc⟩ | ⟨rfl, hb, rfl⟩ | ⟨ha, rfl, rfl⟩
  · exact p1CubeRawCoeff_r4_ray_z c hc
  · exact (p1CubeRawCoeff_perm12 4 1 b 1).trans (p1CubeRawCoeff_r4_ray_z b hb)
  · exact (p1CubeRawCoeff_perm01 4 a 1 1).trans
      ((p1CubeRawCoeff_perm12 4 1 a 1).trans (p1CubeRawCoeff_r4_ray_z a ha))

/-- At `r = 3` and tridegree `(1, 3, 3)`, the naive Fröberg series on `(P¹)³` for `(1, 1, 1)^3`
has coefficient `5`. -/
theorem coeff_p1CubeFrobergSeries_three_one_three_three (k : Type*) [Field k] :
    MvPowerSeries.coeff (trideg 1 3 3)
        (frobergSeries k (p1PowWeights 3) (fun _ : Fin 3 ↦ trideg 1 1 1)) = 5 := by
  rw [coeff_p1CubeFroberg_of_pos k (by decide)]; decide

private theorem p1CubeRawCoeff_ge_eight (r : ℕ) : p1CubeRawCoeff r 1 1 1 = 8 - (r : ℤ) := by
  induction r with
  | zero => simp [p1CubeRawCoeff]
  | succ r ih =>
    rw [p1CubeRawCoeff, ite_eq_left_iff.mpr (fun hp ↦ (hp ⟨le_rfl, le_rfl, le_rfl⟩).elim),
      Nat.sub_self, ih, p1CubeRawCoeff_of_zero r 0 0 0 (Or.inl rfl)]; push_cast; ring

end FrobergSeriesP1Cube

/-! ### 2. Erratum: `r = 3` disproof in tridegree `(1, 3, 3)` -/

section ErratumThree

private theorem p1Cube_split_x0_x1 {k : Type*} [Field k]
    (p : weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg 1 1 1)) :
    ∃ A B : weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg 0 1 1),
      (p : MvPolynomial (Fin 3 × Fin 2) k) =
        MvPolynomial.X ((0, 0) : Fin 3 × Fin 2) * (A : MvPolynomial (Fin 3 × Fin 2) k) +
          MvPolynomial.X ((0, 1) : Fin 3 × Fin 2) * (B : MvPolynomial (Fin 3 × Fin 2) k) := by
  classical
  have hm_sum : ∀ m ∈ p.1.support, m (0, 0) + m (0, 1) = 1 := fun m hm ↦ by
    obtain ⟨i, hi, _, _, _, _, rfl⟩ :=
      eq_p1CubeExp_of_weight (p.2 (MvPolynomial.mem_support_iff.1 hm))
    simp [p1CubeExp_def]; omega
  let piece (v : Fin 2) : MvPolynomial (Fin 3 × Fin 2) k := ∑ m ∈ p.1.support,
    if m (0, v) = 1 then MvPolynomial.monomial (m - Finsupp.single (0, v) 1) (p.1.coeff m) else 0
  have hpiece (v : Fin 2) :
      piece v ∈ weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg 0 1 1) := by
    refine Submodule.sum_mem _ fun m hm ↦ ?_; split_ifs with hv
    · refine isWeightedHomogeneous_monomial _ _ _ ?_
      have hw := p.2 (MvPolynomial.mem_support_iff.1 hm)
      rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega : 1 ≤ m (0, v))), map_add,
        show Finsupp.weight (p1PowWeights 3) (Finsupp.single (0, v) 1) = trideg 1 0 0 by
          rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), p1PowWeights_apply,
            one_smul]; ext i; fin_cases i <;> simp,
        eq_trideg (Finsupp.weight _ _), trideg_add, trideg_eq_iff] at hw
      rw [eq_trideg (Finsupp.weight _ _), trideg_eq_iff]; omega
    · exact isWeightedHomogeneous_zero _ _ _
  refine ⟨⟨piece 0, hpiece 0⟩, ⟨piece 1, hpiece 1⟩, ?_⟩
  change p.1 = MvPolynomial.X (0, 0) * piece 0 + MvPolynomial.X (0, 1) * piece 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; conv_lhs => rw [p.1.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; have hs := hm_sum m hm
  have hx (v : Fin 2) (hv : m (0, v) = 1) : MvPolynomial.X (0, v) *
      MvPolynomial.monomial (m - Finsupp.single (0, v) 1) (p.1.coeff m) =
      MvPolynomial.monomial m (p.1.coeff m) := by
    change MvPolynomial.monomial (Finsupp.single _ 1) (1 : k) * _ = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))]
  by_cases h0 : m (0, 0) = 1
  · simp [h0, show m (0, 1) ≠ 1 by omega, hx 0 h0]
  · simp [h0, show m (0, 1) = 1 by omega, hx 1 (by omega)]

private theorem exists_nonzero_syzygy_p1Cube_three {k : Type*} [Field k]
    (f : WeightedFormTuple k (p1PowWeights 3) (fun _ : Fin 3 ↦ trideg 1 1 1)) :
    ∃ g : Fin 3 → weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg 0 2 2),
      g ≠ 0 ∧ ∑ l : Fin 3, (g l : MvPolynomial (Fin 3 × Fin 2) k) * (f l) = 0 := by
  choose A B hAB using fun l : Fin 3 ↦ p1Cube_split_x0_x1 (f l)
  let S₀₁₁ := weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg 0 1 1)
  let S₀₂₂ := weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg 0 2 2)
  let a (l : Fin 3) : MvPolynomial (Fin 3 × Fin 2) k := A l
  let b (l : Fin 3) : MvPolynomial (Fin 3 × Fin 2) k := B l
  let yz : MvPolynomial (Fin 3 × Fin 2) k := MvPolynomial.X (1, 0) * MvPolynomial.X (2, 0)
  have hyz_h : yz ∈ S₀₁₁ := by
    have hm := (isWeightedHomogeneous_X k (p1PowWeights 3) (1, 0)).mul
      (isWeightedHomogeneous_X k (p1PowWeights 3) (2, 0))
    rwa [show p1PowWeights 3 (1, 0) + p1PowWeights 3 (2, 0) = trideg 0 1 1 by
      ext i; fin_cases i <;> simp [p1PowWeights_apply, trideg_def]] at hm
  have hyz_ne : yz ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)
  have hmul022 {p q : MvPolynomial (Fin 3 × Fin 2) k} (hp : p ∈ S₀₁₁) (hq : q ∈ S₀₁₁) :
      p * q ∈ S₀₂₂ := by have h := IsWeightedHomogeneous.mul hp hq; rwa [trideg_add] at h
  let mkC (i j : Fin 3) : S₀₂₂ :=
    ⟨a i * b j - a j * b i, S₀₂₂.sub_mem (hmul022 (A i).2 (B j).2) (hmul022 (A j).2 (B i).2)⟩
  let C : Fin 3 → S₀₂₂ := fun | 0 => mkC 1 2 | 1 => mkC 2 0 | 2 => mkC 0 1
  if hC : C ≠ 0 then
    exact ⟨C, hC, by rw [Fin.sum_univ_three]; dsimp only [C, mkC]; rw [hAB 0, hAB 1, hAB 2]; ring⟩
  else
    rw [not_ne_iff] at hC
    have hcr12 : a 1 * b 2 = a 2 * b 1 := sub_eq_zero.1 (congrArg Subtype.val (congrFun hC 0))
    have hcr01 : a 0 * b 1 = a 1 * b 0 := sub_eq_zero.1 (congrArg Subtype.val (congrFun hC 2))
    let mk (i j : Fin 3) (U : Fin 3 → S₀₁₁) : Fin 3 → S₀₂₂ := fun l ↦
      if l = i then ⟨-(yz * U j), S₀₂₂.neg_mem (hmul022 hyz_h (U j).2)⟩
      else if l = j then ⟨yz * U i, hmul022 hyz_h (U i).2⟩ else 0
    have hmk_ne {i j : Fin 3} (hij : j ≠ i) {U : Fin 3 → S₀₁₁}
        (hU : (U i : MvPolynomial (Fin 3 × Fin 2) k) ≠ 0 ∨
          (U j : MvPolynomial (Fin 3 × Fin 2) k) ≠ 0) : mk i j U ≠ 0 := fun h ↦ by
      rcases hU with hi | hj
      · exact hi (mul_eq_zero.1 (by
          simpa [mk, hij] using congrArg Subtype.val (congrFun h j)) |>.resolve_left hyz_ne)
      · exact hj (mul_eq_zero.1 (neg_eq_zero.1 (by
          simpa [mk] using congrArg Subtype.val (congrFun h i))) |>.resolve_left hyz_ne)
    have hpair (u0 u1 v0 v1 : MvPolynomial (Fin 3 × Fin 2) k) :
        -(yz * u1) * (MvPolynomial.X (0, 0) * u0 + MvPolynomial.X (0, 1) * v0) +
          yz * u0 * (MvPolynomial.X (0, 0) * u1 + MvPolynomial.X (0, 1) * v1) =
          yz * MvPolynomial.X (0, 1) * (u0 * v1 - u1 * v0) := by ring
    if hA0 : a 0 ≠ 0 then
      refine ⟨mk 0 1 A, hmk_ne (by decide) (Or.inl hA0), ?_⟩
      rw [Fin.sum_univ_three, hAB 0, hAB 1]; simp only [mk, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        ZeroMemClass.coe_zero, zero_mul, add_zero]
      exact (hpair (a 0) (a 1) (b 0) (b 1)).trans (by rw [hcr01, sub_self, mul_zero])
    else if hA12 : a 1 ≠ 0 ∨ a 2 ≠ 0 then
      refine ⟨mk 1 2 A, hmk_ne (by decide) hA12, ?_⟩
      rw [Fin.sum_univ_three, hAB 1, hAB 2]; simp only [mk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        ZeroMemClass.coe_zero, zero_mul, zero_add]
      exact (hpair (a 1) (a 2) (b 1) (b 2)).trans (by rw [hcr12, sub_self, mul_zero])
    else if hB0 : b 0 ≠ 0 then
      refine ⟨mk 0 1 B, hmk_ne (by decide) (Or.inl hB0), ?_⟩
      rw [Fin.sum_univ_three, hAB 0, hAB 1]; simp only [mk, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        ZeroMemClass.coe_zero, zero_mul, add_zero]
      dsimp only [a, b] at hA0 hA12; rw [not_ne_iff.1 hA0, not_ne_iff.1 (not_or.1 hA12).1]; ring
    else
      let g0 : Fin 3 → S₀₂₂ := fun | 0 => ⟨yz * yz, hmul022 hyz_h hyz_h⟩ | 1 => 0 | 2 => 0
      refine ⟨g0, fun h ↦ hyz_ne (mul_self_eq_zero.1 (congrArg Subtype.val (congrFun h 0))), ?_⟩
      dsimp only [a, b] at hA0 hB0
      rw [Fin.sum_univ_three, hAB 0, not_ne_iff.1 hA0, not_ne_iff.1 hB0]; simp [g0]

/-- **Erratum (`arXiv:2102.11516`, `main.tex:163–164`) — universal lower bound**: over ANY
field `k` and for EVERY triple `f` of `(1, 1, 1)`-forms on `(P¹)³`, the quotient piece in
tridegree `(1, 3, 3)` has dimension at least `6`. -/
theorem erratum_p1Cube_three_one_one_one_forall_tuples (k : Type*) [Field k]
    (f : WeightedFormTuple k (p1PowWeights 3) (fun _ : Fin 3 ↦ trideg 1 1 1)) :
    6 ≤ Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3))
      (idealOfTuple f) (trideg 1 3 3)) := by
  classical
  let S₀₂₂ := weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg 0 2 2)
  let S₁₃₃ := weightedHomogeneousSubmodule k (p1PowWeights 3) (trideg 1 3 3)
  let Φ : (Fin 3 → S₀₂₂) →ₗ[k] S₁₃₃ :=
    { toFun := fun g ↦ ⟨∑ l : Fin 3, (g l : MvPolynomial (Fin 3 × Fin 2) k) * (f l),
        Submodule.sum_mem _ fun l _ ↦ by
          have h := IsWeightedHomogeneous.mul (g l).2 (f l).2; rwa [trideg_add] at h⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum] }
  let q : S₁₃₃ →ₗ[k] (MvPolynomial (Fin 3 × Fin 2) k ⧸ idealOfTuple f) :=
    (Ideal.Quotient.mkₐ k (idealOfTuple f)).toLinearMap.comp S₁₃₃.subtype
  have hzero {d d₀ : Fin 3 →₀ ℕ} {p₀ : MvPolynomial (Fin 3 × Fin 2) k}
      (hp₀ : IsWeightedHomogeneous (p1PowWeights 3) p₀ d₀) (hne : d₀ ≠ d) :
      weightedHomogeneousComponent (p1PowWeights 3) d p₀ = 0 := by
    ext m; rw [MvPolynomial.coeff_weightedHomogeneousComponent]; split_ifs with hm
    · by_contra hc; exact hne ((hp₀ (by simpa using hc)).symm.trans hm)
    · rfl
  have hrange_eq_ker : LinearMap.range Φ = LinearMap.ker q := by
    ext p; rw [LinearMap.mem_range, LinearMap.mem_ker, show q p = 0 ↔
      (p : MvPolynomial (Fin 3 × Fin 2) k) ∈ idealOfTuple f from Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨?_, fun hpI ↦ ?_⟩
    · rintro ⟨g, rfl⟩
      change (∑ l : Fin 3, (g l : MvPolynomial (Fin 3 × Fin 2) k) * (f l)) ∈ idealOfTuple f
      refine Submodule.sum_mem _ fun l _ ↦ (idealOfTuple f).mul_mem_left _ ?_
      rw [idealOfTuple_def]; exact Ideal.subset_span ⟨l, rfl⟩
    · rw [idealOfTuple_def, Ideal.mem_span_range_iff_exists_fun] at hpI; obtain ⟨h, hh⟩ := hpI
      refine ⟨fun l ↦ ⟨weightedHomogeneousComponent (p1PowWeights 3) (trideg 0 2 2) (h l),
        weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩, Subtype.ext ?_⟩
      have hcomp := congrArg (weightedHomogeneousComponent (p1PowWeights 3) (trideg 1 3 3)) hh
      rw [weightedHomogeneousComponent_eq_self p.2, map_sum] at hcomp
      change (∑ l : Fin 3, weightedHomogeneousComponent (p1PowWeights 3) (trideg 0 2 2) (h l) *
        (f l).1) = p.1; rw [← hcomp]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      conv_rhs => rw [(h l).as_sum, Finset.sum_mul, map_sum]
      conv_lhs => rw [(h l).as_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hhe := isWeightedHomogeneous_monomial (p1PowWeights 3) e ((h l).coeff e) rfl
      have hmul := hhe.mul (f l).2
      have hiff : Finsupp.weight (p1PowWeights 3) e = trideg 0 2 2 ↔
          Finsupp.weight (p1PowWeights 3) e + trideg 1 1 1 = trideg 1 3 3 := by
        rw [eq_trideg (Finsupp.weight _ e), trideg_add, trideg_eq_iff, trideg_eq_iff]; omega
      by_cases he : Finsupp.weight (p1PowWeights 3) e = trideg 0 2 2
      · rw [weightedHomogeneousComponent_eq_self (he ▸ hhe),
          weightedHomogeneousComponent_eq_self (hiff.1 he ▸ hmul)]
      · rw [hzero hhe he, hzero hmul (mt hiff.2 he), zero_mul]
  let mF := moduleFinite_weightedHomogeneousSubmodule_of_ne_zero (k := k)
    (p1PowWeights_ne_zero 3)
  have _ := mF (trideg 0 2 2); have _ := mF (trideg 1 3 3)
  have _ : Module.Finite k (Fin 3 → S₀₂₂) := Module.Finite.pi
  have hker_pos : 1 ≤ Module.finrank k (LinearMap.ker Φ) := by
    obtain ⟨g, hg_ne, hg0⟩ := exists_nonzero_syzygy_p1Cube_three f
    exact Module.finrank_pos_iff.2 ⟨⟨⟨g, LinearMap.mem_ker.2 (Subtype.ext hg0)⟩, 0,
      fun h ↦ hg_ne (congrArg Subtype.val h)⟩⟩
  have hdom : Module.finrank k (Fin 3 → S₀₂₂) = 27 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      finrank_p1Cube_weightedHomogeneousSubmodule]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker Φ
  have hrn2 := LinearMap.finrank_range_add_finrank_ker q
  rw [show LinearMap.range q = quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3))
    (idealOfTuple f) (trideg 1 3 3) by rw [quotientPiece_def, LinearMap.range_comp,
      Submodule.range_subtype], ← hrange_eq_ker,
    finrank_p1Cube_weightedHomogeneousSubmodule k 1 3 3] at hrn2; omega

/-- **Erratum (`arXiv:2102.11516`, `main.tex:163–164`)**: over any infinite field `k`, the
generic Hilbert series of three `(1, 1, 1)`-forms on `(P¹)³` has `(1, 3, 3)`-coefficient `≥ 6`
and differs from the naive Fröberg series (which has `(1, 3, 3)`-coefficient `5`). -/
theorem erratum_p1Cube_three_one_one_one (k : Type*) [Field k] [Infinite k] :
    6 ≤ MvPowerSeries.coeff (trideg 1 3 3)
        (genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin 3 ↦ trideg 1 1 1)
          (p1PowWeights_ne_zero 3)) ∧
      genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin 3 ↦ trideg 1 1 1)
          (p1PowWeights_ne_zero 3) ≠
        frobergSeries k (p1PowWeights 3) (fun _ : Fin 3 ↦ trideg 1 1 1) := by
  obtain ⟨f₀, hf₀⟩ := nonempty_genericHilbertLocus (k := k)
    (d := fun _ : Fin 3 ↦ trideg 1 1 1) (p1PowWeights_ne_zero 3)
  rw [mem_genericHilbertLocus_iff] at hf₀
  have h6 : (6 : ℤ) ≤ MvPowerSeries.coeff (trideg 1 3 3) (genericHilbertSeries k
      (p1PowWeights 3) (fun _ : Fin 3 ↦ trideg 1 1 1) (p1PowWeights_ne_zero 3)) := by
    rw [← hf₀, coeff_hilbertSeriesOfTuple]
    exact Int.ofNat_le.2 (erratum_p1Cube_three_one_one_one_forall_tuples k f₀)
  refine ⟨h6, fun heq ↦ ?_⟩
  rw [heq, coeff_p1CubeFrobergSeries_three_one_three_three] at h6; omega

end ErratumThree

/-! ### 3. General reductions, `r ≤ 2`, and `r ≥ 8` -/

section SmallAndLargeR

open scoped Pointwise

private theorem isSMulRegular_X_quot_monomial_cube {k : Type*} [Field k]
    {e₀ : (Fin 3 × Fin 2) →₀ ℕ} {v : Fin 3 × Fin 2} (hv : e₀ v = 0) : IsSMulRegular
      (QuotSMulTop (MvPolynomial.monomial e₀ (1 : k)) (MvPolynomial (Fin 3 × Fin 2) k))
      (MvPolynomial.X v : MvPolynomial (Fin 3 × Fin 2) k) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]; intro p hp
  have hmem (q : MvPolynomial (Fin 3 × Fin 2) k) : q ∈ (MvPolynomial.monomial e₀ (1 : k) •
      (⊤ : Submodule (MvPolynomial (Fin 3 × Fin 2) k) _)) ↔ ∀ m ∈ q.support, e₀ ≤ m := by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, smul_eq_mul]
    rw [show (∃ r, MvPolynomial.monomial e₀ (1 : k) * r = q) ↔
        q ∈ Ideal.span ((fun s ↦ MvPolynomial.monomial s (1 : k)) '' {e₀}) by
      simp only [Set.image_singleton, Ideal.mem_span_singleton]
      exact ⟨fun ⟨r, h⟩ ↦ ⟨r, h.symm⟩, fun ⟨r, h⟩ ↦ ⟨r, h.symm⟩⟩,
      MvPolynomial.mem_ideal_span_monomial_image]; simp
  rw [hmem] at hp ⊢; rw [smul_eq_mul] at hp; intro m hm
  have hle := hp (m + Finsupp.single v 1) (by
    rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_mul_X']
    have hc : v ∈ (m + Finsupp.single v 1).support := by simp [Finsupp.mem_support_iff]
    simp only [hc, ↓reduceIte, add_tsub_cancel_right]; exact MvPolynomial.mem_support_iff.1 hm)
  intro w; by_cases hw : w = v
  · subst hw; rw [hv]; exact Nat.zero_le _
  · simpa [Finsupp.single_eq_of_ne hw] using hle w

private theorem p1Cube_one_one_one_le_two (k : Type*) [Field k] [Infinite k] {r : ℕ}
    (hr : r ≤ 2) : genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1)
      (p1PowWeights_ne_zero 3) =
    frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1) := by
  let g0 : MvPolynomial (Fin 3 × Fin 2) k := MvPolynomial.monomial (p1CubeExp 1 0 1 0 1 0) 1
  let g1 : MvPolynomial (Fin 3 × Fin 2) k := MvPolynomial.monomial (p1CubeExp 0 1 0 1 0 1) 1
  have hg0_h : IsWeightedHomogeneous (p1PowWeights 3) g0 (trideg 1 1 1) :=
    isWeightedHomogeneous_monomial (p1PowWeights 3) (p1CubeExp 1 0 1 0 1 0) (1 : k) (by simp)
  have hg0_r : IsSMulRegular (MvPolynomial (Fin 3 × Fin 2) k) g0 := fun _ _ h ↦
    mul_left_cancel₀ (MvPolynomial.monomial_eq_zero.not.2 one_ne_zero) h
  rcases Nat.le_succ_iff.1 hr with hr1 | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hr1 with rfl | rfl
    · refine genericHilbertSeries_eq_frobergSeries_of_exists_isWeaklyRegular
        (p1PowWeights_single 3) Fin.elim0 (by rw [List.ofFn_zero]; exact .nil _ _)
    · exact genericHilbertSeries_eq_frobergSeries_of_exists_isWeaklyRegular
        (p1PowWeights_single 3) (fun _ : Fin 1 ↦ ⟨g0, hg0_h⟩)
        ((RingTheory.Sequence.isWeaklyRegular_singleton_iff _ g0).2 hg0_r)
  · let f₀ : WeightedFormTuple k (p1PowWeights 3) (fun _ : Fin 2 ↦ trideg 1 1 1) :=
      fun l ↦ if l = 0 then ⟨g0, hg0_h⟩ else ⟨g1, isWeightedHomogeneous_monomial _ _ _ (by simp)⟩
    refine genericHilbertSeries_eq_frobergSeries_of_exists_isWeaklyRegular
      (p1PowWeights_single 3) f₀ ?_
    rw [show (List.ofFn fun l : Fin 2 ↦ (f₀ l : MvPolynomial (Fin 3 × Fin 2) k)) = [g0, g1] by
        simp [f₀, List.ofFn_succ], RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨hg0_r, ?_⟩
    rw [show g1 = MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 1) by
      simp [g1, MvPolynomial.X, p1CubeExp_def, Finsupp.single_zero]]
    let rX {v : Fin 3 × Fin 2} (hv : p1CubeExp 1 0 1 0 1 0 v = 0) :=
      isSMulRegular_X_quot_monomial_cube (k := k) hv
    exact ((rX (by simp [p1CubeExp_def])).mul (rX (by simp [p1CubeExp_def]))).mul
      (rX (by simp [p1CubeExp_def]))

private theorem finrank_p1Cube_eq_zero_of_le {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin 3 × Fin 2) k)} {a₀ b₀ c₀ a b c : ℕ}
    (hle : Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3))
      I (trideg a₀ b₀ c₀)) ≤ 0) (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c) : Module.finrank k
      (quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3)) I (trideg a b c)) = 0 := by
  have _ := moduleFinite_weightedHomogeneousSubmodule_of_ne_zero (k := k)
    (p1PowWeights_ne_zero 3) (trideg a₀ b₀ c₀)
  have _ : Module.Finite k (quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3)) I
      (trideg a₀ b₀ c₀)) := by rw [quotientPiece_def]; exact Module.Finite.map _ _
  rw [quotientPiece_eq_bot_of_le_of_weights_single (p1PowWeights_single 3)
    (Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero hle))
    ((trideg_le_iff a₀ b₀ c₀ a b c).2 ⟨ha, hb, hc⟩), finrank_bot]

private theorem eq_frobergSeries_p1Cube_of_bound {k : Type*} [Field k] [Infinite k] {r : ℕ}
    (f₀ : WeightedFormTuple k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1))
    (hbound : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → (Module.finrank k (quotientPiece
      (weightedHomogeneousSubmodule k (p1PowWeights 3)) (idealOfTuple f₀) (trideg a b c)) : ℤ) ≤
      MvPowerSeries.coeff (trideg a b c) (frobergSeries k (p1PowWeights 3)
        (fun _ : Fin r ↦ trideg 1 1 1))) : genericHilbertSeries k (p1PowWeights 3)
      (fun _ : Fin r ↦ trideg 1 1 1) (p1PowWeights_ne_zero 3) =
    frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1) := by
  refine genericHilbertSeries_eq_frobergSeries_of_exists_termwiseLE (p1PowWeights_ne_zero 3) f₀
    ((termwiseLE_iff _ _).2 fun α ↦ ?_)
  rw [eq_trideg α]; by_cases hlt : α 0 = 0 ∨ α 1 = 0 ∨ α 2 = 0
  · rw [coeff_hilbertSeriesOfTuple_of_forall_not_le f₀ (fun _ hle ↦ by
        rw [trideg_le_iff] at hle; omega), coeff_multiHilbertSeries_p1Cube,
      coeff_p1CubeFrobergSeries_one_one_one_of_zero k r hlt]
  · rw [coeff_hilbertSeriesOfTuple]; exact hbound _ _ _ (by omega) (by omega) (by omega)

private theorem eq_frobergSeries_of_deg_tuple {k : Type*} [Field k] [Infinite k] {α : Type}
    {r : ℕ} (fs : List α) (deg : α → ℕ × ℕ × ℕ) (hlen : fs.length = r)
    (g : WeightedFormTuple k (p1PowWeights 3)
      (fun l : Fin fs.length ↦ trideg (deg fs[l]).1 (deg fs[l]).2.1 (deg fs[l]).2.2))
    (hdeg : ∀ l : Fin fs.length, (deg fs[l]).1 = 1 ∧ (deg fs[l]).2.1 = 1 ∧ (deg fs[l]).2.2 = 1)
    (hbound : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → (Module.finrank k (quotientPiece
      (weightedHomogeneousSubmodule k (p1PowWeights 3)) (idealOfTuple g) (trideg a b c)) : ℤ) ≤
      MvPowerSeries.coeff (trideg a b c) (frobergSeries k (p1PowWeights 3)
        (fun _ : Fin r ↦ trideg 1 1 1))) : genericHilbertSeries k (p1PowWeights 3)
      (fun _ : Fin r ↦ trideg 1 1 1) (p1PowWeights_ne_zero 3) =
    frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1) := by
  let f₀ : WeightedFormTuple k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1) := fun l ↦
    let l' : Fin fs.length := ⟨l.1, hlen.symm ▸ l.2⟩
    ⟨(g l' : MvPolynomial (Fin 3 × Fin 2) k), (show trideg (deg fs[l']).1 (deg fs[l']).2.1
      (deg fs[l']).2.2 = trideg 1 1 1 by rw [(hdeg l').1, (hdeg l').2.1, (hdeg l').2.2]) ▸
      (g l').2⟩
  refine eq_frobergSeries_p1Cube_of_bound f₀ fun a b c ha hb hc ↦ ?_
  rw [show idealOfTuple f₀ = idealOfTuple g by
    rw [idealOfTuple_def, idealOfTuple_def]; congr 1; ext p; simp only [Set.mem_range]
    exact ⟨fun ⟨l, h⟩ ↦ ⟨⟨l.1, hlen.symm ▸ l.2⟩, h⟩, fun ⟨l', h⟩ ↦ ⟨⟨l'.1, hlen ▸ l'.2⟩, h⟩⟩]
  exact hbound a b c ha hb hc

private theorem p1Cube_one_one_one_ge_eight (k : Type*) [Field k] [Infinite k] {r : ℕ}
    (hr : 8 ≤ r) : genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1)
      (p1PowWeights_ne_zero 3) =
    frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1) := by
  let mons (idx : Fin 8) := p1CubeExp (idx.1 / 4) (1 - idx.1 / 4) ((idx.1 / 2) % 2)
    (1 - (idx.1 / 2) % 2) (idx.1 % 2) (1 - idx.1 % 2)
  let f₀ : WeightedFormTuple k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1) := fun l ↦
    if hl : l.1 < 8 then ⟨MvPolynomial.monomial (mons ⟨l.1, hl⟩) 1,
      isWeightedHomogeneous_monomial _ _ _
        (by dsimp [mons]; rw [p1CubeExp_weight, trideg_eq_iff]; omega)⟩
    else ⟨0, isWeightedHomogeneous_zero _ _ _⟩
  refine eq_frobergSeries_p1Cube_of_bound f₀ fun a b c ha hb hc ↦ ?_
  rw [coeff_p1CubeFroberg_eq_zero_of_raw_nonpos k ha hb hc
    (by rw [p1CubeRawCoeff_ge_eight]; omega)]
  have hbot111 : quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3))
      (idealOfTuple f₀) (trideg 1 1 1) = ⊥ := by
    refine quotientPiece_eq_bot_of_forall_mem fun e he ↦ ?_
    obtain ⟨i, hi, j, hj, m, hm, rfl⟩ := eq_p1CubeExp_of_weight he
    have hidx : i * 4 + j * 2 + m < 8 := by omega
    rw [show p1CubeExp i (1 - i) j (1 - j) m (1 - m) = mons ⟨i * 4 + j * 2 + m, hidx⟩ by
      simp only [mons, show (i * 4 + j * 2 + m) / 4 = i by omega,
        show ((i * 4 + j * 2 + m) / 2) % 2 = j by omega,
        show (i * 4 + j * 2 + m) % 2 = m by omega], idealOfTuple_def]
    exact Ideal.subset_span ⟨⟨i * 4 + j * 2 + m, lt_of_lt_of_le hidx hr⟩, by simp [f₀, hidx]⟩
  rw [quotientPiece_eq_bot_of_le_of_weights_single (p1PowWeights_single 3) hbot111
    ((trideg_le_iff 1 1 1 a b c).2 ⟨ha, hb, hc⟩), finrank_bot]; rfl

end SmallAndLargeR

/-! ### 4. Witness and ray proofs for `r = 4` -/

section R4Witness

private noncomputable abbrev p1CubeFinrank {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin 3 × Fin 2) k)) (a b c : ℕ) : ℕ :=
  Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k (p1PowWeights 3))
    I (trideg a b c))

private noncomputable abbrev mkMon {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin 3 × Fin 2) k)) (e : (Fin 3 × Fin 2) →₀ ℕ) :
    MvPolynomial (Fin 3 × Fin 2) k ⧸ I :=
  Ideal.Quotient.mk I (MvPolynomial.monomial e (1 : k))

private def sparseToDensePolyRow : ℕ → List (ℕ × PolyZ) → List PolyZ
  | _, [] => []
  | c, (j, p) :: rest => if j < c then sparseToDensePolyRow c rest
      else List.replicate (j - c) [] ++ p :: sparseToDensePolyRow (j + 1) rest

private def sparseToDensePoly (rows : List (List (ℕ × PolyZ))) : List (List PolyZ) :=
  rows.map (sparseToDensePolyRow 0)

private def cube_r4Forms : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × PolyZ)) :=
  [(1,1,1,[((1,1,1),[1])]),(1,1,1,[((0,0,0),[1])]),(1,1,1,[((0,1,1),[0,0,1]),((1,0,1),[0,1]),
   ((1,1,0),[1])]),(1,1,1,[((0,0,1),[1]),((0,1,0),[1]),((1,0,0),[1])])]

private noncomputable def cube_r4Gen0 (k : Type*) [Field k] : MvPolynomial (Fin 3 × Fin 2) k :=
  MvPolynomial.monomial (p1CubeExp 1 0 1 0 1 0) 1
private noncomputable def cube_r4Gen1 (k : Type*) [Field k] : MvPolynomial (Fin 3 × Fin 2) k :=
  MvPolynomial.monomial (p1CubeExp 0 1 0 1 0 1) 1
private noncomputable def cube_r4Gen2 {k : Type*} [Field k] (t : k) :
    MvPolynomial (Fin 3 × Fin 2) k :=
  MvPolynomial.monomial (p1CubeExp 0 1 1 0 1 0) (t ^ 2) + MvPolynomial.monomial
    (p1CubeExp 1 0 0 1 1 0) t + MvPolynomial.monomial (p1CubeExp 1 0 1 0 0 1) 1
private noncomputable def cube_r4Gen3 (k : Type*) [Field k] : MvPolynomial (Fin 3 × Fin 2) k :=
  MvPolynomial.monomial (p1CubeExp 0 1 0 1 1 0) 1 + MvPolynomial.monomial
    (p1CubeExp 0 1 1 0 0 1) 1 + MvPolynomial.monomial (p1CubeExp 1 0 0 1 0 1) 1

private noncomputable def cube_r4Tuple (k : Type*) [Field k] (t : k) :
    WeightedFormTuple k (p1PowWeights 3) (fun _ : Fin 4 ↦ trideg 1 1 1) :=
  let m := isWeightedHomogeneous_monomial (R := k) (w := p1PowWeights 3)
  fun
    | ⟨0, _⟩ => ⟨cube_r4Gen0 k, m _ _ (by simp)⟩ | ⟨1, _⟩ => ⟨cube_r4Gen1 k, m _ _ (by simp)⟩
    | ⟨2, _⟩ => ⟨cube_r4Gen2 t, ((m _ _ (by simp)).add (m _ _ (by simp))).add (m _ _ (by simp))⟩
    | ⟨3, _⟩ => ⟨cube_r4Gen3 k, ((m _ _ (by simp)).add (m _ _ (by simp))).add (m _ _ (by simp))⟩

private noncomputable abbrev r4I (k : Type*) [Field k] (t : k) := idealOfTuple (cube_r4Tuple k t)

private theorem p1CubeExp_le_of {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (hd : d₁ ≤ d₂) (he : e₁ ≤ e₂) (hf : f₁ ≤ f₂) :
    p1CubeExp a₁ b₁ c₁ d₁ e₁ f₁ ≤ p1CubeExp a₂ b₂ c₂ d₂ e₂ f₂ := by
  intro ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp [p1CubeExp_def] <;> omega

private theorem cube_r4Gen_mem (k : Type*) [Field k] (t : k) :
    cube_r4Gen0 k ∈ r4I k t ∧ cube_r4Gen1 k ∈ r4I k t ∧
      cube_r4Gen2 t ∈ r4I k t ∧ cube_r4Gen3 k ∈ r4I k t := by
  rw [r4I, idealOfTuple_def]; exact ⟨Ideal.subset_span ⟨0, rfl⟩, Ideal.subset_span ⟨1, rfl⟩,
    Ideal.subset_span ⟨2, rfl⟩, Ideal.subset_span ⟨3, rfl⟩⟩

private theorem range_flatMap_getElem {α : Type} (n k : ℕ) (g : ℕ → List α)
    (hg : ∀ i', (g i').length = k) (i₀ r : ℕ) (hi₀ : i₀ < n) (hr : r < k) :
    ((List.range n).flatMap g)[i₀ * k + r]'(by simp [List.length_flatMap, hg]; nlinarith) =
      (g i₀)[r]'(by rw [hg]; exact hr) := by
  induction n with
  | zero => simp at hi₀
  | succ n ih =>
    have hlen : ((List.range n).flatMap g).length = n * k := by simp [List.length_flatMap, hg]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi₀) with hlt | rfl
    · rw [List.getElem_append_left (by rw [hlen]; nlinarith)]; exact ih hlt
    · simp [hlen]

private theorem p1CubeExpsList_getElem (a b c i j m : ℕ) (hi : i ≤ a) (hj : j ≤ b)
    (hm : m ≤ c) : (p1CubeExpsList a b c)[i * ((b + 1) * (c + 1)) + j * (c + 1) + m]'(by
      have hlen : (p1CubeExpsList a b c).length = (a + 1) * ((b + 1) * (c + 1)) := by
        simp [p1CubeExpsList_def, List.length_flatMap]
      have : j * (c + 1) + m < (b + 1) * (c + 1) := by nlinarith
      have := Nat.mul_le_mul_right ((b + 1) * (c + 1)) hi; rw [hlen]; nlinarith) = (i, j, m) := by
  have h1 := range_flatMap_getElem (a + 1) ((b + 1) * (c + 1))
    (fun i' ↦ (List.range (b + 1)).flatMap fun j' ↦ (List.range (c + 1)).map (i', j', ·))
    (fun _ ↦ by simp [List.length_flatMap]) i (j * (c + 1) + m) (by omega) (by nlinarith)
  have h2 := range_flatMap_getElem (b + 1) (c + 1) (fun j' ↦ (List.range (c + 1)).map (i, j', ·))
    (fun _ ↦ by simp) j m (by omega) (by omega)
  simp only [p1CubeExpsList_def]; convert h1.trans (by simpa using h2) using 2; ring

private theorem foldl_addPolyZ_eval {k : Type*} [CommRing k] (t : k) (acc : PolyZ)
    (ps : List ((ℕ × ℕ × ℕ) × PolyZ)) : evalPolyZ t (ps.foldl (fun s p ↦ addPolyZ s p.2) acc) =
      evalPolyZ t acc + (ps.map fun p ↦ evalPolyZ t p.2).sum := by
  induction ps generalizing acc with | nil => simp | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalPolyZ_addPolyZ]; ring

private theorem evalPolyZ_foldl_filter_cons {k : Type*} [CommRing k] (t : k)
    (P : ((ℕ × ℕ × ℕ) × PolyZ) → Bool) (p : (ℕ × ℕ × ℕ) × PolyZ)
    (ps : List ((ℕ × ℕ × ℕ) × PolyZ)) :
    evalPolyZ t (((p :: ps).filter P).foldl (fun acc q ↦ addPolyZ acc q.2) []) =
      (if P p then evalPolyZ t p.2 else 0) +
        evalPolyZ t ((ps.filter P).foldl (fun acc q ↦ addPolyZ acc q.2) []) := by
  rw [List.filter_cons]; split_ifs with hp
  · simp only [List.foldl_cons, foldl_addPolyZ_eval, evalPolyZ_addPolyZ, evalPolyZ_nil, zero_add]
  · simp only [zero_add]

private noncomputable def r4FormOf {k : Type*} [Field k] (t : k)
    (terms : List ((ℕ × ℕ × ℕ) × PolyZ)) : MvPolynomial (Fin 3 × Fin 2) k :=
  (terms.map fun p ↦ MvPolynomial.monomial
    (p1CubeExp p.1.1 (1 - p.1.1) p.1.2.1 (1 - p.1.2.1) p.1.2.2 (1 - p.1.2.2))
    (evalPolyZ t p.2)).sum

private theorem r4PolyRels_row_sum {k : Type*} [Field k] (t : k)
    (I : Ideal (MvPolynomial (Fin 3 × Fin 2) k)) (a b c i₀ j₀ m₀ : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi₀ : i₀ < a - 1 + 1) (hj₀ : j₀ < b - 1 + 1)
    (hm₀ : m₀ < c - 1 + 1) (terms : List ((ℕ × ℕ × ℕ) × PolyZ))
    (hterms : ∀ p ∈ terms, p.1.1 ≤ 1 ∧ p.1.2.1 ≤ 1 ∧ p.1.2.2 ≤ 1) :
    let surv := (p1CubeExpsList a b c).map fun p ↦
      p1CubeExp p.1 (a - p.1) p.2.1 (b - p.2.1) p.2.2 (c - p.2.2)
    let mkRow (ts : List ((ℕ × ℕ × ℕ) × PolyZ)) :=
      (List.range ((a + 1) * (b + 1) * (c + 1))).map fun col ↦
        (ts.filter fun p ↦ p.1.1 ≤ 1 ∧ p.1.2.1 ≤ 1 ∧ p.1.2.2 ≤ 1 ∧
          (i₀ + p.1.1) * ((b + 1) * (c + 1)) + (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2) ==
            col).foldl (fun acc p ↦ addPolyZ acc p.2) []
    (∑ j : Fin surv.length, evalPolyZ t ((mkRow terms).getD j.1 []) • mkMon I (surv[j])) =
      Ideal.Quotient.mk I (MvPolynomial.monomial
        (p1CubeExp i₀ (a - 1 - i₀) j₀ (b - 1 - j₀) m₀ (c - 1 - m₀)) 1 * r4FormOf t terms) := by
  intro surv mkRow; induction terms with
  | nil => simp [mkRow, r4FormOf]
  | cons p ps ih =>
    have hp := hterms p (by simp); have ih' := ih fun q hq ↦ hterms q (by simp [hq])
    simp only [r4FormOf, List.map_cons, List.sum_cons, mul_add, map_add] at ih' ⊢; rw [← ih']
    let col₀ := (i₀ + p.1.1) * ((b + 1) * (c + 1)) + (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2)
    have hsurv_len : surv.length = (a + 1) * (b + 1) * (c + 1) := by
      simp [surv, p1CubeExpsList_def, List.length_flatMap]; ring
    have hcol₀_lt : col₀ < surv.length := by
      have h0 : m₀ + p.1.2.2 < c + 1 := by omega
      have h1 : (j₀ + p.1.2.1) * (c + 1) + (m₀ + p.1.2.2) < (b + 1) * (c + 1) := by
        have := Nat.mul_le_mul_right (c + 1) (by omega : j₀ + p.1.2.1 + 1 ≤ b + 1); nlinarith
      have h2 := Nat.mul_le_mul_right ((b + 1) * (c + 1)) (by omega : i₀ + p.1.1 + 1 ≤ a + 1)
      rw [add_mul, one_mul] at h2; rw [hsurv_len, mul_assoc (a + 1)]; dsimp only [col₀]; omega
    have hterm_eq (j : Fin surv.length) : evalPolyZ t ((mkRow (p :: ps)).getD j.1 []) =
        (if j.1 = col₀ then evalPolyZ t p.2 else 0) + evalPolyZ t ((mkRow ps).getD j.1 []) := by
      simp only [mkRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
        (j.2.trans_eq hsurv_len), Option.map_some, Option.getD_some, evalPolyZ_foldl_filter_cons]
      congr 1; by_cases hjc : j.1 = col₀ <;> simp [col₀, hp, hjc, Ne.symm]
    simp_rw [hterm_eq, add_smul, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single ⟨col₀, hcol₀_lt⟩ (fun j _ hj ↦ by simp [Fin.val_ne_of_ne hj])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp only [↓reduceIte]
    have hexp : p1CubeExp i₀ (a - 1 - i₀) j₀ (b - 1 - j₀) m₀ (c - 1 - m₀) +
        p1CubeExp p.1.1 (1 - p.1.1) p.1.2.1 (1 - p.1.2.1) p.1.2.2 (1 - p.1.2.2) =
        surv[col₀]'hcol₀_lt := by
      simp only [surv, col₀, List.getElem_map]
      rw [p1CubeExpsList_getElem a b c (i₀ + p.1.1) (j₀ + p.1.2.1) (m₀ + p.1.2.2)
        (by omega) (by omega) (by omega), p1CubeExp_add]; dsimp only; congr 1 <;> omega
    rw [MvPolynomial.monomial_mul_monomial, one_mul, hexp, show MvPolynomial.monomial
      (surv[col₀]'hcol₀_lt) (evalPolyZ t p.2) = evalPolyZ t p.2 • MvPolynomial.monomial _ 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact (map_smul (Ideal.Quotient.mkₐ k I) (evalPolyZ t p.2) _).symm

private def checkPolyCert (a b c : ℕ) (fs : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × PolyZ)))
    (freeIdxs pivIdxs : List ℕ) (B : List (List PolyZ)) (d : PolyZ) : Bool :=
  let n := (a + 1) * (b + 1) * (c + 1); let rels := p1CubePolyRels a b c fs
  freeIdxs.all (fun i ↦ decide (i < n)) && pivIdxs.all (fun i ↦ decide (i < n)) &&
  (List.range n).all (fun i ↦ freeIdxs.contains i || pivIdxs.contains i) &&
  B.all (fun row ↦ decide (row.length ≤ rels.length)) &&
  checkPolyZLeftInv B (pivIdxs.map fun col ↦ rels.map fun row ↦ row.getD col []) d

private theorem checkPolyCert_spec {a b c : ℕ}
    {fs : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × PolyZ))}
    {freeIdxs pivIdxs : List ℕ} {B : List (List PolyZ)} {d : PolyZ}
    (hcert : checkPolyCert a b c fs freeIdxs pivIdxs B d = true) :
    (∀ i ∈ freeIdxs, i < (a + 1) * (b + 1) * (c + 1)) ∧
    (∀ i ∈ pivIdxs, i < (a + 1) * (b + 1) * (c + 1)) ∧
    (∀ i < (a + 1) * (b + 1) * (c + 1), i ∈ freeIdxs ∨ i ∈ pivIdxs) ∧
    (∀ row ∈ B, row.length ≤ (p1CubePolyRels a b c fs).length) ∧ checkPolyZLeftInv B
      (pivIdxs.map fun col ↦ (p1CubePolyRels a b c fs).map fun row ↦ row.getD col [])
      d = true := by
  dsimp only [checkPolyCert] at hcert; repeat rw [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨fun i hi ↦ of_decide_eq_true (List.all_eq_true.1 h1 i hi),
    fun i hi ↦ of_decide_eq_true (List.all_eq_true.1 h2 i hi),
    fun i hi ↦ by simpa [Bool.or_eq_true] using List.all_eq_true.1 h3 i (List.mem_range.2 hi),
    fun r hr ↦ of_decide_eq_true (List.all_eq_true.1 h4 r hr), h5⟩

private theorem finrank_cube_r4_le_of_polyCert {k : Type*} [Field k] (t : k) (a b c : ℕ)
    (freeIdxs pivIdxs : List ℕ) (B : List (List PolyZ)) {d : PolyZ} (hd : evalPolyZ t d ≠ 0)
    (hcert : checkPolyCert a b c cube_r4Forms freeIdxs pivIdxs B d = true) :
    p1CubeFinrank (r4I k t) a b c ≤ freeIdxs.length := by
  obtain ⟨hfree_lt, hpiv_lt, hcov, hB_len, hinv⟩ := checkPolyCert_spec hcert
  let surv := (p1CubeExpsList a b c).map fun p ↦
    p1CubeExp p.1 (a - p.1) p.2.1 (b - p.2.1) p.2.2 (c - p.2.2)
  have hsurv_len : surv.length = (a + 1) * (b + 1) * (c + 1) := by
    simp [surv, p1CubeExpsList_def, List.length_flatMap]; ring
  refine finrank_quotientPiece_le_of_polyCert t surv ?_ freeIdxs pivIdxs (hsurv_len ▸ hfree_lt)
    (hsurv_len ▸ hpiv_lt) (hsurv_len ▸ hcov) ?_ (p1CubePolyRels a b c cube_r4Forms) ?_
    B hB_len hd hinv
  · intro e he; simp only [surv, p1CubeExpsList_def, List.mem_map, List.mem_flatMap,
      List.mem_range] at he; rcases he with ⟨p, ⟨i₀, hi₀, j₀, hj₀, m₀, hm₀, rfl⟩, rfl⟩
    simp only [p1CubeExp_weight, Nat.add_sub_cancel' (by omega : i₀ ≤ a),
      Nat.add_sub_cancel' (by omega : j₀ ≤ b), Nat.add_sub_cancel' (by omega : m₀ ≤ c)]
  · intro e he; right; obtain ⟨i, hi, j, hj, m, hm, rfl⟩ := eq_p1CubeExp_of_weight he
    simp only [surv, p1CubeExpsList_def, List.mem_map]
    refine ⟨(i, j, m), List.mem_flatMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
      List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj),
        List.mem_map.2 ⟨m, List.mem_range.2 (Nat.lt_succ_of_le hm), rfl⟩⟩⟩, rfl⟩
  · intro r; have hmem : (p1CubePolyRels a b c cube_r4Forms)[r] ∈ cube_r4Forms.flatMap fun f ↦
        if f.1 ≤ a ∧ f.2.1 ≤ b ∧ f.2.2.1 ≤ c then (List.range (a - f.1 + 1)).flatMap fun i₀ ↦
          (List.range (b - f.2.1 + 1)).flatMap fun j₀ ↦ (List.range (c - f.2.2.1 + 1)).map
            fun m₀ ↦ (List.range ((a + 1) * (b + 1) * (c + 1))).map fun col ↦
              (f.2.2.2.filter fun p ↦ p.1.1 ≤ f.1 ∧ p.1.2.1 ≤ f.2.1 ∧ p.1.2.2 ≤ f.2.2.1 ∧
                (i₀ + p.1.1) * ((b + 1) * (c + 1)) + (j₀ + p.1.2.1) * (c + 1) +
                  (m₀ + p.1.2.2) == col).foldl (fun acc p ↦ addPolyZ acc p.2) []
        else [] := List.getElem_mem r.2
    rw [List.mem_flatMap] at hmem; rcases hmem with ⟨f, hf, hrow⟩; split_ifs at hrow with hdeg
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hrow
      rcases hrow with ⟨i₀, hi₀, j₀, hj₀, m₀, hm₀, hrow_eq⟩
      simp only [cube_r4Forms, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;>
        · rw [← hrow_eq, r4PolyRels_row_sum t (r4I k t) a b c i₀ j₀ m₀ hdeg.1 hdeg.2.1 hdeg.2.2
            hi₀ hj₀ hm₀ _ (by decide), Ideal.Quotient.eq_zero_iff_mem]
          refine (r4I k t).mul_mem_left _ ?_
          first
          | simpa [r4FormOf, cube_r4Gen0] using (cube_r4Gen_mem k t).1
          | simpa [r4FormOf, cube_r4Gen1] using (cube_r4Gen_mem k t).2.1
          | simpa [r4FormOf, cube_r4Gen2, sq, add_assoc] using (cube_r4Gen_mem k t).2.2.1
          | simpa [r4FormOf, cube_r4Gen3, add_assoc] using (cube_r4Gen_mem k t).2.2.2
    · simp at hrow

private theorem gen0_mul_mk {k : Type*} [Field k] (t : k) (a₀ a₁ b₀ b₁ c₀ c₁ : ℕ)
    (ha : 1 ≤ a₀) (hb : 1 ≤ b₀) (hc : 1 ≤ c₀) :
    mkMon (r4I k t) (p1CubeExp a₀ a₁ b₀ b₁ c₀ c₁) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (monomial_mem_of_le (cube_r4Gen_mem k t).1
    (p1CubeExp_le_of ha (Nat.zero_le _) hb (Nat.zero_le _) hc (Nat.zero_le _)))

private theorem gen1_mul_mk {k : Type*} [Field k] (t : k) (a₀ a₁ b₀ b₁ c₀ c₁ : ℕ)
    (ha : 1 ≤ a₁) (hb : 1 ≤ b₁) (hc : 1 ≤ c₁) :
    mkMon (r4I k t) (p1CubeExp a₀ a₁ b₀ b₁ c₀ c₁) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (monomial_mem_of_le (cube_r4Gen_mem k t).2.1
    (p1CubeExp_le_of (Nat.zero_le _) ha (Nat.zero_le _) hb (Nat.zero_le _) hc))

private theorem gen2_mul_mk {k : Type*} [Field k] (t : k) (a₀ a₁ b₀ b₁ c₀ c₁ : ℕ) :
    (t ^ 2) • mkMon (r4I k t) (p1CubeExp a₀ (a₁ + 1) (b₀ + 1) b₁ (c₀ + 1) c₁) +
      t • mkMon (r4I k t) (p1CubeExp (a₀ + 1) a₁ b₀ (b₁ + 1) (c₀ + 1) c₁) +
      mkMon (r4I k t) (p1CubeExp (a₀ + 1) a₁ (b₀ + 1) b₁ c₀ (c₁ + 1)) = 0 := by
  have hm := Ideal.Quotient.eq_zero_iff_mem.2 ((r4I k t).mul_mem_left
    (MvPolynomial.monomial (p1CubeExp a₀ a₁ b₀ b₁ c₀ c₁) (1 : k)) (cube_r4Gen_mem k t).2.2.1)
  have hsm (r : k) (e) : Ideal.Quotient.mk (r4I k t) (MvPolynomial.monomial e r) =
      r • mkMon (r4I k t) e := by
    rw [show MvPolynomial.monomial e r = r • MvPolynomial.monomial e 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact map_smul (Ideal.Quotient.mkₐ k (r4I k t)) r _
  simp only [cube_r4Gen2, mul_add, MvPolynomial.monomial_mul_monomial, one_mul, p1CubeExp_add,
    add_zero, map_add] at hm; rw [hsm (t ^ 2), hsm t] at hm; exact hm

private theorem gen3_mul_mk {k : Type*} [Field k] (t : k) (a₀ a₁ b₀ b₁ c₀ c₁ : ℕ) :
    mkMon (r4I k t) (p1CubeExp a₀ (a₁ + 1) b₀ (b₁ + 1) (c₀ + 1) c₁) +
      mkMon (r4I k t) (p1CubeExp a₀ (a₁ + 1) (b₀ + 1) b₁ c₀ (c₁ + 1)) +
      mkMon (r4I k t) (p1CubeExp (a₀ + 1) a₁ b₀ (b₁ + 1) c₀ (c₁ + 1)) = 0 :=
  by simpa only [cube_r4Gen3, mul_add, MvPolynomial.monomial_mul_monomial, one_mul, p1CubeExp_add,
    add_zero, zero_add, map_add] using Ideal.Quotient.eq_zero_iff_mem.2 ((r4I k t).mul_mem_left
    (MvPolynomial.monomial (p1CubeExp a₀ a₁ b₀ b₁ c₀ c₁) (1 : k)) (cube_r4Gen_mem k t).2.2.2)

private theorem finrank_le_four_of_ray_rels {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin 3 × Fin 2) k)) (a b c n : ℕ) (hn : 2 ≤ n)
    (u v : ℕ → (Fin 3 × Fin 2) →₀ ℕ)
    (hu_w : ∀ m ≤ n, Finsupp.weight (p1PowWeights 3) (u m) = trideg a b c)
    (hv_w : ∀ m ≤ n, Finsupp.weight (p1PowWeights 3) (v m) = trideg a b c)
    (coeff : k) (hc1 : coeff - 1 ≠ 0)
    (hf2 : ∀ m, 2 ≤ m → m ≤ n → mkMon I (u m) = (-coeff) • mkMon I (v m))
    (hf3 : ∀ m, m ≤ n - 2 → mkMon I (u m) = -mkMon I (v m))
    (hother : ∀ e, Finsupp.weight (p1PowWeights 3) e = trideg a b c →
      (∃ m ≤ n, e = u m ∨ e = v m) ∨ mkMon I e = 0 ∨
      mkMon I e + mkMon I (v (n - 1)) + mkMon I (u (n - 1)) = 0 ∨
      ∃ c₀ c₁ c₂ : k, c₀ ≠ 0 ∧ c₀ • mkMon I e + c₁ • mkMon I (v 1) + c₂ • mkMon I (u 1) = 0) :
    p1CubeFinrank I a b c ≤ 4 := by
  let bExps := if n = 2 then [v 0, u 1, v 1, v 2] else [v 0, v 1, v (n - 1), v n]
  refine (finrank_quotientPiece_le_of_span bExps ?_ ?_).trans_eq
    (by dsimp [bExps]; split_ifs <;> rfl)
  · intro e he; dsimp only [bExps] at he; split_ifs at he <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl <;>
      first | exact hv_w _ (by omega) | exact hu_w _ (by omega)
  · let S := Submodule.span k (Set.range fun j : Fin bExps.length ↦ mkMon I (bExps[j]))
    have hmem_of (x) (hx : x ∈ bExps) : mkMon I x ∈ S := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact Submodule.subset_span (Set.mem_range.2 ⟨⟨j, hj⟩, rfl⟩)
    have hv_mem (m : ℕ) (hm : m ≤ n) : mkMon I (v m) ∈ S := by
      if hb : m = 0 ∨ m = 1 ∨ m = n - 1 ∨ m = n then
        exact hmem_of _ (by dsimp [bExps]; split_ifs <;> rcases hb with rfl | rfl | rfl | rfl <;>
          simp_all)
      else
        have htu := hf2 m (by omega) hm; rw [hf3 m (by omega)] at htu
        have h1 : (coeff - 1) • mkMon I (v m) = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero]; exact (neg_inj.1 (by simpa using htu)).symm
        rw [(smul_eq_zero.1 h1).resolve_left hc1]; exact S.zero_mem
    have hu_mem (m : ℕ) (hm : m ≤ n) : mkMon I (u m) ∈ S :=
      if hmn2 : m ≤ n - 2 then (hf3 m hmn2).symm ▸ S.neg_mem (hv_mem m hm)
      else if hm2 : 2 ≤ m then (hf2 m hm2 hm).symm ▸ S.smul_mem _ (hv_mem m hm)
      else (by omega : 1 = m) ▸ hmem_of (u 1) (by simp [bExps, show n = 2 by omega])
    intro e he; change mkMon I e ∈ S
    rcases hother e he with ⟨m, hm, rfl | rfl⟩ | h0 | hhi | ⟨c₀, c₁, c₂, hc0, hlo⟩
    · exact hu_mem m hm
    · exact hv_mem m hm
    · exact h0.symm ▸ S.zero_mem
    · exact (eq_neg_of_add_eq_zero_left (by rw [add_assoc] at hhi; exact hhi)).symm ▸
        S.neg_mem (S.add_mem (hv_mem _ (by omega)) (hu_mem _ (by omega)))
    · have hs : c₀ • mkMon I e = -(c₁ • mkMon I (v 1) + c₂ • mkMon I (u 1)) :=
        eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hlo)
      have hsm := S.smul_mem c₀⁻¹ (hs ▸ S.neg_mem (S.add_mem
        (S.smul_mem _ (hv_mem 1 (by omega))) (S.smul_mem _ (hu_mem 1 (by omega)))))
      rwa [inv_smul_smul₀ hc0] at hsm

private theorem cube_r4_dim_ray_z {k : Type*} [Field k] (t : k) (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (c : ℕ) (hc : 2 ≤ c) : p1CubeFinrank (r4I k t) 1 1 c ≤ 4 := by
  let u (m : ℕ) := p1CubeExp 1 0 0 1 m (c - m); let v (m : ℕ) := p1CubeExp 0 1 1 0 m (c - m)
  refine finrank_le_four_of_ray_rels (r4I k t) 1 1 c c hc u v
    (fun m hm ↦ by simp [u, Nat.add_sub_cancel' hm])
    (fun m hm ↦ by simp [v, Nat.add_sub_cancel' hm]) t ht1 ?_ ?_ ?_
  · intro m hm2 hmc; have hm := gen2_mul_mk t 0 0 0 0 (m - 1) (c - m)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), gen0_mul_mk t 1 0 1 0 (m - 1) (c - m + 1)
      le_rfl le_rfl (by omega), add_zero] at hm
    rw [eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 (show t • (t • mkMon (r4I k t) (v m) +
      mkMon (r4I k t) (u m)) = 0 by rw [smul_add, smul_smul, ← sq]; exact hm)).resolve_left ht0),
      neg_smul]
  · intro m hmc; have hm := gen3_mul_mk t 0 0 0 0 m (c - 1 - m)
    rw [show c - 1 - m + 1 = c - m by omega, gen1_mul_mk t 0 1 0 1 (m + 1) (c - 1 - m)
      le_rfl le_rfl (by omega), zero_add] at hm; exact eq_neg_of_add_eq_zero_right hm
  · intro e he; obtain ⟨i, hi, j, hj, m, hm, rfl⟩ := eq_p1CubeExp_of_weight he
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · if hmc : m = c then
        have h := gen3_mul_mk t 0 0 0 0 (c - 1) 0; rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at h
        exact .inr <| .inr <| .inl <| by simpa [hmc, v, u, show c - (c - 1) = 1 by omega] using h
      else exact .inr (.inl (gen1_mul_mk t 0 1 0 1 m (c - m) le_rfl le_rfl (by omega)))
    · exact .inl ⟨m, hm, .inr rfl⟩
    · exact .inl ⟨m, hm, .inl rfl⟩
    · if hm0 : m = 0 then
        refine .inr <| .inr <| .inr ⟨1, t ^ 2, t, one_ne_zero, ?_⟩
        have h := gen2_mul_mk t 0 0 0 0 0 (c - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at h
        rw [hm0, one_smul, ← h]; simp [v, u]; abel
      else exact .inr (.inl (gen0_mul_mk t 1 0 1 0 m (c - m) le_rfl le_rfl (by omega)))

private theorem cube_r4_dim_ray_y {k : Type*} [Field k] (t : k) (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (ht2 : t + 1 ≠ 0) (b : ℕ) (hb : 2 ≤ b) : p1CubeFinrank (r4I k t) 1 b 1 ≤ 4 := by
  let u (j : ℕ) := p1CubeExp 1 0 j (b - j) 0 1; let v (j : ℕ) := p1CubeExp 0 1 j (b - j) 1 0
  refine finrank_le_four_of_ray_rels (r4I k t) 1 b 1 b hb u v
    (fun j hj ↦ by simp [u, Nat.add_sub_cancel' hj])
    (fun j hj ↦ by simp [v, Nat.add_sub_cancel' hj]) (t ^ 2)
    (by rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]; exact mul_ne_zero ht1 ht2) ?_ ?_ ?_
  · intro j hj2 hjb; have hm := gen2_mul_mk t 0 0 (j - 1) (b - j) 0 0
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j), gen0_mul_mk t 1 0 (j - 1) (b - j + 1) 1 0
      le_rfl (by omega) le_rfl, smul_zero, add_zero] at hm
    rw [eq_neg_of_add_eq_zero_right hm, neg_smul]
  · intro j hjb; have hm := gen3_mul_mk t 0 0 j (b - 1 - j) 0 0
    rw [show b - 1 - j + 1 = b - j by omega, gen1_mul_mk t 0 1 (j + 1) (b - 1 - j) 0 1
      le_rfl (by omega) le_rfl, add_zero] at hm; exact eq_neg_of_add_eq_zero_right hm
  · intro e he; obtain ⟨i, hi, j, hj, m, hm, rfl⟩ := eq_p1CubeExp_of_weight he
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · if hjb : j = b then
        have h := gen3_mul_mk t 0 0 (b - 1) 0 0 0; rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
        exact .inr <| .inr <| .inl <| by
          dsimp only [v, u]; rw [hjb, show b - (b - 1) = 1 by omega, ← h]; simp; abel
      else exact .inr (.inl (gen1_mul_mk t 0 1 j (b - j) 0 1 le_rfl (by omega) le_rfl))
    · exact .inl ⟨j, hj, .inr rfl⟩
    · exact .inl ⟨j, hj, .inl rfl⟩
    · if hj0 : j = 0 then
        refine .inr <| .inr <| .inr ⟨t, t ^ 2, 1, ht0, ?_⟩
        have h := gen2_mul_mk t 0 0 0 (b - 1) 0 0; rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
        rw [hj0, one_smul, ← h]; simp [v, u]; abel
      else exact .inr (.inl (gen0_mul_mk t 1 0 j (b - j) 1 0 le_rfl (by omega) le_rfl))

private theorem cube_r4_dim_ray_x {k : Type*} [Field k] (t : k) (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (a : ℕ) (ha : 2 ≤ a) : p1CubeFinrank (r4I k t) a 1 1 ≤ 4 := by
  let u (i : ℕ) := p1CubeExp i (a - i) 1 0 0 1; let v (i : ℕ) := p1CubeExp i (a - i) 0 1 1 0
  refine finrank_le_four_of_ray_rels (r4I k t) a 1 1 a ha u v
    (fun i hi ↦ by simp [u, Nat.add_sub_cancel' hi])
    (fun i hi ↦ by simp [v, Nat.add_sub_cancel' hi]) t ht1 ?_ ?_ ?_
  · intro i hi2 hia; have hm := gen2_mul_mk t (i - 1) (a - i) 0 0 0 0
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i), gen0_mul_mk t (i - 1) (a - i + 1) 1 0 1 0
      (by omega) le_rfl le_rfl, smul_zero, zero_add] at hm
    rw [eq_neg_of_add_eq_zero_right hm, neg_smul]
  · intro i hia; have hm := gen3_mul_mk t i (a - 1 - i) 0 0 0 0
    rw [show a - 1 - i + 1 = a - i by omega, gen1_mul_mk t (i + 1) (a - 1 - i) 0 1 0 1
      (by omega) le_rfl le_rfl, add_zero] at hm; exact eq_neg_of_add_eq_zero_right hm
  · intro e he; obtain ⟨i, hi, j, hj, m, hm, rfl⟩ := eq_p1CubeExp_of_weight he
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · if hia : i = a then
        have h := gen3_mul_mk t (a - 1) 0 0 0 0 0; rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h
        exact .inr <| .inr <| .inl <| by
          dsimp only [v, u]; rw [hia, show a - (a - 1) = 1 by omega, ← h]; simp; abel
      else exact .inr (.inl (gen1_mul_mk t i (a - i) 0 1 0 1 (by omega) le_rfl le_rfl))
    · exact .inl ⟨i, hi, .inr rfl⟩
    · exact .inl ⟨i, hi, .inl rfl⟩
    · if hi0 : i = 0 then
        refine .inr <| .inr <| .inr ⟨t ^ 2, t, 1, pow_ne_zero 2 ht0, ?_⟩
        have h := gen2_mul_mk t 0 (a - 1) 0 0 0 0; rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h
        rw [hi0, one_smul, ← h]; simp [v, u]
      else exact .inr (.inl (gen0_mul_mk t i (a - i) 1 0 1 0 (by omega) le_rfl le_rfl))

end R4Witness

/-! ### 5. Embedded `PolyZ` and sparse `ℤ` certificates (`r = 4, 5, 6, 7`) -/

section EmbeddedCerts

private theorem r4Cert {k : Type*} [Field k] (t : k) (a b c : ℕ) (free piv : List ℕ)
    (rows : List (List (ℕ × PolyZ))) {d : PolyZ} (hd : evalPolyZ t d ≠ 0)
    (h : checkPolyCert a b c cube_r4Forms free piv (sparseToDensePoly rows) d = true) :
    p1CubeFinrank (r4I k t) a b c ≤ free.length :=
  finrank_cube_r4_le_of_polyCert t a b c free piv (sparseToDensePoly rows) hd h
private theorem cube_r4_dim_1_1_1 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 1 1 1 ≤ 4 :=
  r4Cert t 1 1 1 [2,4,5,6] [0,1,3,7] [[(1,[0,0,1])],[(3,[0,0,1])],[(2,[1])],[(0,[0,0,1])]] hd (by
  decide)
private theorem cube_r4_dim_1_2_2 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 1 2 2 ≤ 2 :=
  r4Cert t 1 2 2 [12,15] [0,1,2,3,4,5,6,7,8,9,10,11,13,14,16,17] [[(4,[0,0,1])],[(5,[0,0,1])],[(7,
  [0,0,-1,1]),(8,[0,-1]),(13,[0,0,1])],[(6,[0,0,1])],[(7,[0,0,1])],[(0,[0,1,-1]),(10,[-1]),(15,[0,
  0,1])],[(7,[0,0,-1]),(14,[0,0,1])],[(0,[0,-1]),(10,[1])],[(1,[0,-1]),(2,[-1]),(11,[1])],[(5,[0,
  0,-1]),(6,[0,0,-1]),(12,[0,0,1])],[(7,[0,0,0,-1]),(8,[0,1])],[(0,[0,-1,-1,1]),(9,[0,1]),(10,[0,
  1]),(15,[0,0,0,-1])],[(0,[0,0,1])],[(1,[0,0,1])],[(2,[0,0,1])],[(3,[0,0,1])]] hd (by decide)
private theorem cube_r4_dim_2_1_2 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 2 1 2 ≤ 2 :=
  r4Cert t 2 1 2 [12,15] [0,1,2,3,4,5,6,7,8,9,10,11,13,14,16,17] [[(4,[0,0,1])],[(5,[0,0,1])],[(7,
  [-1,1,-1]),(8,[-1]),(13,[0,0,1]),(14,[1])],[(5,[0,0,-1]),(6,[0,0,-1]),(12,[0,0,1])],[(7,[1,-1]),
  (8,[1]),(14,[-1])],[(0,[-1,1,-1]),(9,[1]),(10,[1]),(15,[0,-1])],[(6,[0,0,1])],[(7,[0,0,1])],[(0,
  [0,0,-1,1]),(10,[0,-1]),(15,[0,0,1])],[(7,[0,0,-1]),(14,[0,0,1])],[(0,[0,0,1])],[(1,[0,0,1])],
  [(0,[0,0,0,-1]),(10,[0,1])],[(1,[0,0,0,-1]),(2,[0,-1]),(11,[0,1])],[(2,[0,0,1])],[(3,[0,0,1])]]
  hd (by decide)
private theorem cube_r4_dim_2_2_1 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 2 2 1 ≤ 2 :=
  r4Cert t 2 2 1 [12,14] [0,1,2,3,4,5,6,7,8,9,10,11,13,15,16,17] [[(4,[0,0,1])],[(5,[0,0,-1]),(6,
  [0,0,-1]),(12,[0,0,1])],[(5,[0,0,1])],[(7,[-1,1]),(8,[1]),(14,[0,-1])],[(7,[1,-1,-1]),(8,[-1]),
  (13,[0,0,1]),(14,[0,1])],[(0,[1,-1]),(9,[1]),(15,[-1])],[(6,[0,0,1])],[(7,[0,0,-1]),(14,[0,0,
  1])],[(7,[0,0,1])],[(0,[0,0,1])],[(0,[0,0,-1]),(15,[0,0,1])],[(1,[0,0,1])],[(0,[0,0,0,-1]),(10,
  [0,1])],[(2,[0,0,1])],[(1,[0,0,0,0,-1]),(2,[0,0,0,-1]),(11,[0,0,1])],[(3,[0,0,1])]] hd (by
  decide)
private theorem cube_r4_dim_2_2_2 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 2 2 2 ≤ 1 :=
  r4Cert t 2 2 2 [21] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,23,24,25,26] [[(8,
  [0,0,1])],[(9,[0,0,1])],[(11,[0,0,-1]),(13,[0,0,-1]),(25,[0,0,1])],[(10,[0,0,1])],[(11,[0,0,
  1])],[(0,[-1,1,-1]),(17,[1]),(20,[1]),(29,[0,-1])],[(11,[0,0,-1]),(14,[0,0,-1]),(26,[0,0,1])],
  [(0,[1,-1]),(17,[-1]),(20,[-1]),(27,[0,0,1]),(29,[0,1])],[(1,[0,-1]),(2,[-1]),(19,[1])],[(12,[0,
  0,1])],[(13,[0,0,1])],[(0,[0,0,-1,1]),(20,[0,-1]),(29,[0,0,1])],[(14,[0,0,1])],[(0,[0,0,1])],
  [(1,[0,0,1])],[(0,[0,0,-1]),(17,[0,0,1]),(18,[0,0,1]),(20,[0,0,1]),(27,[0,0,0,0,-1]),(29,[0,0,0,
  -1])],[(2,[0,0,1])],[(3,[0,0,1])],[(13,[0,0,-1]),(14,[0,0,-1]),(28,[0,0,1])],[(0,[0,0,0,-1]),
  (20,[0,1])],[(1,[0,0,0,-1]),(4,[0,-1]),(21,[0,1])],[(4,[0,0,1])],[(5,[0,0,1])],[(2,[0,0,0,0,
  -1]),(4,[0,0,0,-1]),(22,[0,0,1])],[(6,[0,0,1])],[(7,[0,0,1])]] hd (by decide)
private theorem cube_r4_dim_1_2_3 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 1 2 3 ≤ 0 :=
  r4Cert t 1 2 3 [] (List.range 24) [[(6,[0,0,1])],[(7,[0,0,1])],[(8,[0,0,1])],[(0,[0,1]),(11,[0,
  0,-1,1]),(13,[0,-1]),(20,[0,0,1])],[(9,[0,0,1])],[(10,[0,0,1])],[(11,[0,0,1])],[(1,[0,1,-1]),(3,
  [1]),(16,[-1]),(23,[0,0,1])],[(8,[0,0,0,-1]),(10,[0,0,-1,-1,1]),(12,[0,0,-1]),(19,[0,0,0,1]),
  (21,[0,0,1])],[(0,[0,0,-1]),(11,[0,0,-1]),(22,[0,0,1])],[(1,[0,-1]),(3,[-1]),(16,[1])],[(2,[0,
  -1]),(4,[-1]),(17,[1])],[(7,[0,0,-1]),(9,[0,0,-1]),(18,[0,0,1])],[(8,[0,0,-1]),(10,[0,0,-1]),
  (19,[0,0,1])],[(0,[0,-1]),(11,[0,0,0,-1]),(13,[0,1])],[(1,[0,-1,-1,1]),(3,[0,-1]),(14,[0,1]),
  (16,[0,1]),(23,[0,0,0,-1])],[(8,[0,0,0,1]),(10,[0,0,0,1,-1]),(12,[0,0,1]),(19,[0,0,0,-1])],[(0,
  [0,0,1])],[(1,[0,0,1])],[(2,[0,0,1])],[(0,[0,0,0,-1,1]),(11,[0,0,0,0,1]),(15,[0,0,1]),(22,[0,0,
  0,0,-1])],[(3,[0,0,1])],[(4,[0,0,1])],[(5,[0,0,1])]] hd (by decide)
private theorem cube_r4_dim_1_3_2 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 1 3 2 ≤ 0 :=
  r4Cert t 1 3 2 [] (List.range 24) [[(6,[0,0,1])],[(7,[0,0,1])],[(9,[0,-1,-1,1]),(10,[0,-1]),(12,
  [0,-1]),(19,[0,0,1]),(20,[0,1])],[(8,[0,0,1])],[(9,[0,0,1])],[(0,[0,0,-1]),(11,[0,0,-1]),(21,[0,
  0,1])],[(10,[0,0,1])],[(11,[0,0,1])],[(1,[0,-1]),(2,[-1]),(15,[1])],[(0,[0,0,0,1]),(11,[0,0,-1,
  0,1]),(14,[0,0,-1]),(22,[0,0,1])],[(1,[0,1]),(2,[1,0,-1]),(15,[-1]),(23,[0,0,1])],[(3,[0,-1]),
  (4,[-1]),(17,[1])],[(7,[0,0,-1]),(8,[0,0,-1]),(18,[0,0,1])],[(9,[0,1,0,-1]),(10,[0,1]),(12,[0,
  1]),(20,[0,-1])],[(0,[0,-1,0,1]),(11,[0,0,0,1]),(13,[0,1]),(21,[0,0,0,-1])],[(9,[0,0,-1]),(10,
  [0,0,-1]),(20,[0,0,1])],[(0,[0,0,1])],[(1,[0,0,1])],[(0,[0,0,0,-1]),(11,[0,0,0,0,-1]),(14,[0,0,
  1])],[(2,[0,0,1])],[(3,[0,0,1])],[(1,[0,0,0,-1]),(2,[0,0,-1,-1,1]),(15,[0,0,1]),(16,[0,0,1]),
  (23,[0,0,0,0,-1])],[(4,[0,0,1])],[(5,[0,0,1])]] hd (by decide)
private theorem cube_r4_dim_2_1_3 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 2 1 3 ≤ 0 :=
  r4Cert t 2 1 3 [] (List.range 24) [[(6,[0,0,1])],[(7,[0,0,1])],[(8,[0,0,1])],[(0,[1]),(11,[0,1,
  -1]),(13,[-1]),(20,[0,0,1])],[(7,[0,0,-1]),(9,[0,0,-1]),(18,[0,0,1])],[(8,[0,0,-1]),(10,[0,0,
  -1]),(19,[0,0,1])],[(0,[-1]),(11,[0,-1]),(13,[1])],[(1,[-1,1,-1]),(3,[-1]),(14,[1]),(16,[1]),
  (23,[0,-1])],[(9,[0,0,1])],[(10,[0,0,1])],[(11,[0,0,1])],[(1,[0,0,-1,1]),(3,[0,1]),(16,[0,-1]),
  (23,[0,0,1])],[(8,[0,0,0,0,1]),(10,[0,0,0,-1,1]),(12,[0,0,1]),(19,[0,0,0,0,-1])],[(0,[0,0,1])],
  [(1,[0,0,1])],[(2,[0,0,1])],[(8,[0,0,0,0,-1]),(10,[0,0,-1,1,-1]),(12,[0,0,-1]),(19,[0,0,0,0,1]),
  (21,[0,0,1])],[(0,[0,0,-1]),(11,[0,0,-1]),(22,[0,0,1])],[(1,[0,0,0,-1]),(3,[0,-1]),(16,[0,1])],
  [(2,[0,0,0,-1]),(4,[0,-1]),(17,[0,1])],[(0,[0,0,0,1,-1]),(11,[0,0,0,1]),(15,[0,0,1]),(22,[0,0,0,
  -1])],[(3,[0,0,1])],[(4,[0,0,1])],[(5,[0,0,1])]] hd (by decide)
private theorem cube_r4_dim_2_3_1 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 2 3 1 ≤ 0 :=
  r4Cert t 2 3 1 [] (List.range 24) [[(6,[0,0,1])],[(7,[0,0,-1]),(9,[0,0,-1]),(18,[0,0,1])],[(7,
  [0,0,1])],[(8,[0,0,-1]),(10,[0,0,-1]),(19,[0,0,1])],[(8,[0,0,1])],[(0,[0,-1]),(11,[-1]),(13,
  [1])],[(0,[0,1]),(11,[1,0,-1]),(13,[-1]),(20,[0,0,1])],[(1,[1,-1,-1]),(3,[0,-1]),(14,[1]),(16,
  [1]),(23,[-1])],[(9,[0,0,1])],[(8,[0,0,0,1]),(10,[0,-1,0,1]),(12,[0,1]),(19,[0,0,0,-1])],[(10,
  [0,0,1])],[(0,[0,0,1])],[(11,[0,0,1])],[(1,[0,0,1])],[(1,[0,0,-1,0,1]),(3,[0,0,0,1]),(16,[0,0,
  -1]),(23,[0,0,1])],[(2,[0,0,1])],[(8,[0,0,0,-1]),(10,[0,1,-1,-1]),(12,[0,-1]),(19,[0,0,0,1]),
  (21,[0,0,1])],[(0,[0,1,0,-1]),(11,[0,1]),(15,[0,1]),(22,[0,-1])],[(0,[0,0,-1]),(11,[0,0,-1]),
  (22,[0,0,1])],[(3,[0,0,1])],[(1,[0,0,0,0,-1]),(3,[0,0,0,-1]),(16,[0,0,1])],[(4,[0,0,1])],[(2,[0,
  0,0,0,-1]),(4,[0,0,0,-1]),(17,[0,0,1])],[(5,[0,0,1])]] hd (by decide)
private theorem cube_r4_dim_3_1_2 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 3 1 2 ≤ 0 :=
  r4Cert t 3 1 2 [] (List.range 24) [[(6,[0,0,1])],[(7,[0,0,1])],[(9,[-1,1,-1]),(10,[-1]),(12,
  [-1]),(19,[0,0,1]),(20,[1])],[(7,[0,0,-1]),(8,[0,0,-1]),(18,[0,0,1])],[(9,[1,-1]),(10,[1]),(12,
  [1]),(20,[-1])],[(0,[-1,1]),(11,[0,1]),(13,[1]),(21,[0,-1])],[(8,[0,0,1])],[(9,[0,0,1])],[(0,[0,
  0,-1]),(11,[0,0,-1]),(21,[0,0,1])],[(9,[0,0,-1]),(10,[0,0,-1]),(20,[0,0,1])],[(0,[0,0,1])],[(1,
  [0,0,1])],[(10,[0,0,1])],[(11,[0,0,1])],[(1,[0,0,0,-1]),(2,[0,-1]),(15,[0,1])],[(0,[0,0,0,0,
  -1]),(11,[0,0,0,-1]),(14,[0,0,1])],[(2,[0,0,1])],[(3,[0,0,1])],[(0,[0,0,0,0,1]),(11,[0,0,-1,1]),
  (14,[0,0,-1]),(22,[0,0,1])],[(1,[0,0,0,1]),(2,[0,1,-1]),(15,[0,-1]),(23,[0,0,1])],[(3,[0,0,0,
  -1]),(4,[0,-1]),(17,[0,1])],[(1,[0,0,0,0,-1]),(2,[0,0,-1,1,-1]),(15,[0,0,1]),(16,[0,0,1]),(23,
  [0,0,0,-1])],[(4,[0,0,1])],[(5,[0,0,1])]] hd (by decide)
private theorem cube_r4_dim_3_2_1 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [0, 0, 1] ≠ 0) :
    p1CubeFinrank (r4I k t) 3 2 1 ≤ 0 :=
  r4Cert t 3 2 1 [] (List.range 24) [[(6,[0,0,1])],[(7,[0,0,-1]),(8,[0,0,-1]),(18,[0,0,1])],[(7,
  [0,0,1])],[(9,[-1,1]),(10,[0,1]),(12,[1]),(20,[0,-1])],[(9,[1,-1,-1]),(10,[0,-1]),(12,[-1]),(19,
  [0,0,1]),(20,[0,1])],[(0,[1,-1]),(11,[1]),(13,[1]),(21,[-1])],[(8,[0,0,1])],[(9,[0,0,-1]),(10,
  [0,0,-1]),(20,[0,0,1])],[(9,[0,0,1])],[(0,[0,0,1])],[(0,[0,0,-1]),(11,[0,0,-1]),(21,[0,0,1])],
  [(1,[0,0,1])],[(10,[0,0,1])],[(0,[0,0,0,-1]),(11,[0,-1]),(14,[0,1])],[(11,[0,0,1])],[(2,[0,0,
  1])],[(1,[0,0,0,0,-1]),(2,[0,0,0,-1]),(15,[0,0,1])],[(3,[0,0,1])],[(0,[0,0,0,1]),(11,[0,1,-1]),
  (14,[0,-1]),(22,[0,0,1])],[(1,[0,0,0,-1]),(2,[0,1,-1,-1]),(15,[0,1]),(16,[0,1]),(23,[0,-1])],
  [(1,[0,0,0,0,1]),(2,[0,0,-1,1]),(15,[0,0,-1]),(23,[0,0,1])],[(4,[0,0,1])],[(3,[0,0,0,0,-1]),(4,
  [0,0,0,-1]),(17,[0,0,1])],[(5,[0,0,1])]] hd (by decide)
private def cube_r5Forms : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × ℤ)) :=
  [(1,1,1,[((0,0,0),1),((0,0,1),1),((0,1,1),1),((1,1,1),1)]),(1,1,1,[((0,0,0),1),((0,1,0),1),((0,
  1,1),1),((1,0,0),1)]),(1,1,1,[((0,0,0),1),((0,0,1),1),((1,0,1),1),((1,1,0),1),((1,1,1),1)]),(1,
  1,1,[((0,1,0),1),((1,1,0),1)]),(1,1,1,[((0,0,0),1),((1,0,1),1),((1,1,1),1)])]
private noncomputable abbrev r5I (k : Type*) [Field k] :=
  idealOfTuple (p1CubeTupleOfList k cube_r5Forms)

private theorem r5Cert {k : Type*} [Field k] (a b c : ℕ) (free piv : List ℕ)
    (B : List (List (ℕ × ℤ)))
    (h : checkSparseIntCert ((a + 1) * (b + 1) * (c + 1)) free piv
      (p1CubeRelsCore a b c cube_r5Forms) B 1 = true) :
    p1CubeFinrank (r5I k) a b c ≤ free.length :=
  finrank_p1Cube_quotientPiece_le_of_sparseCert a b c cube_r5Forms free piv B (by simp) h
private theorem cube_r5_dim_1_1_1 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 1 1 1 ≤ 3 :=
  r5Cert 1 1 1 [5,6,7] (List.range 5) [[(4,1)],[(2,1),(4,-1)],[(3,1)],[(0,1),(2,-1)],[(0,-1),(1,
  1),(2,1),(3,-1),(4,-1)]] (by decide)
private theorem cube_r5_dim_1_1_2 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 1 1 2 ≤ 2 :=
  r5Cert 1 1 2 [10,11] (List.range 10) [[(1,1),(3,-1),(5,-1),(7,1),(8,1),(9,1)],[(0,1),(1,-1),(3,
  1),(5,1),(7,-2),(8,-1),(9,-1)],[(5,1),(9,-1)],[(0,1),(1,-1),(3,1),(4,-1),(5,1),(6,1),(7,-2),(9,
  -1)],[(7,1)],[(0,-1),(1,2),(3,-1),(5,-2),(7,2),(8,1),(9,2)],[(0,-1),(2,1),(4,1),(6,-1),(8,-1)],
  [(1,-1),(3,1),(5,1),(7,-1),(9,-1)],[(0,-1),(1,1),(3,-1),(5,-1),(7,2),(8,1),(9,2)],[(0,-1),(1,1),
  (3,-1),(4,1),(5,-1),(7,2),(9,1)]] (by decide)
private theorem cube_r5_dim_1_1_3 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 1 1 3 ≤ 1 :=
  r5Cert 1 1 3 [15] (List.range 15) [[(1,2),(2,-1),(4,-1),(5,1),(7,-2),(8,1),(10,1),(11,-2),(12,
  1),(13,1),(14,-1)],[(0,1),(1,-2),(2,1),(4,1),(5,-1),(7,2),(8,-1),(10,-2),(11,2),(12,-1),(13,-1),
  (14,1)],[(0,-1),(1,3),(2,-1),(4,-1),(5,1),(7,-2),(8,1),(10,2),(11,-3),(12,1),(13,1),(14,-1)],
  [(0,1),(1,-2),(4,1),(7,2),(8,1),(10,-2),(11,1),(12,-1),(13,-2),(14,-1)],[(0,1),(1,-2),(2,1),(4,
  1),(5,-1),(6,-1),(7,2),(8,-1),(9,1),(10,-2),(11,2),(13,-1),(14,1)],[(0,-1),(1,3),(2,-1),(4,-1),
  (5,1),(7,-3),(8,1),(10,3),(11,-3),(12,1),(13,2),(14,-1)],[(0,1),(1,-2),(4,1),(7,2),(10,-2),(11,
  2),(12,-1),(13,-2)],[(1,-1),(2,2),(5,-1),(8,-2),(11,2),(13,1),(14,2)],[(1,-3),(2,1),(3,1),(4,1),
  (5,-1),(6,1),(7,3),(8,-1),(9,-1),(10,-2),(11,3),(12,-2),(13,-2),(14,1)],[(0,-1),(1,1),(7,-1),
  (10,1),(11,-1),(12,1),(13,1)],[(2,-1),(5,1),(8,1),(11,-1),(14,-1)],[(0,1),(1,-3),(2,1),(4,1),(5,
  -1),(7,2),(8,-1),(10,-2),(11,3),(12,-1),(13,-1),(14,2)],[(0,-1),(1,2),(2,-1),(4,-1),(5,1),(6,1),
  (7,-2),(8,1),(10,2),(11,-2),(13,1),(14,-1)],[(0,1),(1,-3),(2,1),(4,1),(5,-1),(7,3),(8,-1),(10,
  -2),(11,3),(12,-1),(13,-2),(14,1)],[(0,-1),(1,2),(4,-1),(7,-2),(10,2),(11,-1),(12,1),(13,2)]]
  (by decide)
private theorem cube_r5_dim_1_1_4 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 1 1 4 ≤ 0 :=
  r5Cert 1 1 4 [] (List.range 20) [[(1,1),(2,1),(5,-1),(9,-2),(10,-1),(13,1),(15,-1),(16,1),(17,
  2),(18,1)],[(0,1),(1,-1),(2,-1),(5,1),(9,2),(10,1),(13,-2),(15,1),(16,-1),(17,-2),(18,-1)],[(0,
  -1),(1,2),(2,1),(5,-1),(9,-2),(10,-1),(13,2),(14,-1),(15,-1),(16,1),(17,2),(18,1)],[(0,1),(1,
  -2),(5,1),(9,2),(10,1),(13,-2),(14,1),(16,-1),(17,-2),(18,-1)],[(1,1),(2,-2),(6,1),(10,2),(11,
  1),(14,-2),(15,1),(17,-1),(18,-2),(19,-1)],[(0,1),(1,-1),(2,-1),(5,1),(8,-1),(9,2),(10,1),(12,
  1),(13,-2),(15,1),(17,-2),(18,-1)],[(0,-1),(1,2),(2,1),(5,-1),(9,-3),(10,-1),(13,3),(14,-1),(15,
  -1),(16,1),(17,3),(18,1)],[(0,1),(1,-2),(5,1),(9,2),(13,-2),(14,2),(16,-1),(17,-2)],[(1,1),(2,
  -2),(6,1),(10,2),(14,-2),(15,2),(17,-1),(18,-2)],[(0,-2),(1,2),(2,5),(5,-2),(6,-2),(7,1),(9,-4),
  (10,-6),(13,4),(14,2),(15,-4),(16,2),(17,6),(18,5)],[(1,-2),(2,-1),(4,1),(5,1),(8,1),(9,3),(10,
  1),(12,-1),(13,-2),(14,1),(15,1),(16,-2),(17,-3),(18,-1)],[(0,-1),(1,1),(9,-1),(13,1),(14,-1),
  (16,1),(17,1)],[(1,-1),(2,1),(10,-1),(14,1),(15,-1),(17,1),(18,1)],[(0,1),(1,-1),(2,-3),(5,1),
  (6,1),(9,2),(10,3),(13,-2),(14,-1),(15,2),(16,-1),(17,-3),(18,-2)],[(0,-2),(1,3),(2,3),(3,-1),
  (5,-2),(6,-1),(7,1),(9,-4),(10,-4),(11,1),(13,4),(15,-3),(16,2),(17,5),(18,3)],[(0,-1),(1,1),(2,
  1),(5,-1),(8,1),(9,-2),(10,-1),(13,2),(15,-1),(17,2),(18,1)],[(0,1),(1,-2),(2,-1),(5,1),(9,3),
  (10,1),(13,-2),(14,1),(15,1),(16,-1),(17,-3),(18,-1)],[(0,-1),(1,2),(5,-1),(9,-2),(13,2),(14,
  -1),(16,1),(17,2)],[(1,-1),(2,2),(6,-1),(10,-2),(14,2),(15,-1),(17,1),(18,2)],[(0,1),(1,-1),(2,
  -3),(3,1),(5,1),(6,1),(7,-1),(9,2),(10,3),(11,-1),(13,-2),(14,-1),(15,3),(16,-1),(17,-3),(18,
  -2),(19,1)]] (by decide)
private theorem cube_r5_dim_1_2_1 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 1 2 1 ≤ 2 :=
  r5Cert 1 2 1 [10,11] (List.range 10) [[(0,1),(4,-1),(5,-1),(6,1),(8,1)],[(1,1),(3,-1),(4,1),
  (5,-1),(7,1),(8,-1),(9,1)],[(1,1),(3,-1),(5,-1),(6,1),(7,1),(9,1)],[(5,1),(9,-1)],[(7,1)],
  [(3,1),(6,-1),(7,-1)],[(0,-1),(1,-1),(2,1),(3,1),(4,1),(5,1),(6,-2),(7,-1),(8,-1)],[(0,-1),
  (1,1),(3,-1),(4,1),(7,1)],[(1,-1),(3,1),(5,1),(7,-1),(9,-1)],
  [(1,-1),(3,1),(5,1),(6,-1),(7,-1)]] (by decide)
private theorem cube_r5_dim_1_2_2 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 1 2 2 ≤ 0 :=
  r5Cert 1 2 2 [] (List.range 18) [[(0,1),(6,-1),(8,-1),(10,-1),(12,2),(14,1),(15,1),(16,1)],[(6,
  1),(8,1),(10,1),(12,-2),(13,-1),(14,-1),(15,-1),(16,-1)],[(0,-1),(1,1),(2,2),(3,1),(5,-1),(6,
  -1),(7,-1),(8,1),(10,-1),(11,-1),(13,2),(14,1)],[(6,1),(10,1),(12,-1),(13,-1),(14,-1),(15,-1)],
  [(2,1),(6,-1),(10,-1),(12,1),(13,1),(14,1)],[(0,1),(2,-2),(5,1),(8,-2),(12,2),(15,2),(16,1)],
  [(2,1),(6,-1),(10,-2),(12,1),(13,1),(14,2),(18,1)],[(2,-1),(6,2),(10,2),(12,-2),(13,-1),(14,-2),
  (18,-1)],[(2,1),(6,-2),(7,1),(10,-2),(12,2),(14,2),(18,1)],[(0,-1),(2,-1),(4,1),(6,1),(8,1),(10,
  1),(12,-2),(14,-1),(16,-1)],[(0,-1),(2,1),(8,1),(12,-1),(15,-1)],[(0,1),(1,-1),(2,-1),(5,1),(6,
  -1),(8,-2),(9,1),(10,-1),(12,3),(14,1),(15,2),(16,1)],[(6,-1),(10,-1),(12,2),(13,1),(14,1),(15,
  1)],[(2,-1),(6,1),(10,1),(12,-1),(14,-1)],[(3,-1),(7,1),(11,1),(13,-1),(15,-1)],[(2,-1),(6,1),
  (10,2),(12,-1),(13,-1),(14,-1),(18,-1)],[(2,1),(6,-2),(10,-2),(12,2),(13,1),(14,2),(15,1),(18,
  1)],[(0,-1),(3,1),(5,-1),(6,3),(7,-1),(8,2),(10,3),(12,-5),(13,-1),(14,-3),(15,-2),(16,-1),(18,
  -1)]] (by decide)
private theorem cube_r5_dim_1_3_1 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 1 3 1 ≤ 1 :=
  r5Cert 1 3 1 [15] (List.range 15) [[(0,1),(2,-2),(5,2),(6,-1),(7,-1),(8,2),(9,1),(10,-1),(11,
  -2),(12,1),(14,-1)],[(1,1),(2,1),(4,-1),(5,-1),(6,1),(7,-1),(8,-1),(10,2),(11,1),(12,-1),(13,
  1)],[(1,1),(2,1),(4,-1),(5,-1),(7,-1),(8,-1),(9,1),(10,2),(11,1),(13,1)],[(2,1),(5,-1),(7,1),(8,
  -1),(11,1),(13,-1),(14,1)],[(2,1),(5,-1),(8,-1),(10,1),(11,1),(14,1)],[(2,-1),(4,1),(5,1),(8,1),
  (9,-1),(10,-1),(11,-1),(14,-1)],[(2,-1),(4,1),(5,1),(9,-1),(10,-1)],[(2,1),(4,-1),(9,1)],[(0,
  -1),(1,-1),(3,1),(4,1),(6,1),(7,1),(9,-2),(10,-1),(12,-1)],[(0,-1),(1,1),(2,2),(4,-1),(5,-2),(6,
  1),(8,-2),(10,2),(11,2),(14,1)],[(1,-1),(2,-1),(4,1),(5,1),(7,1),(8,1),(10,-2),(11,-1),(13,-1)],
  [(1,-1),(4,1),(7,1),(9,-1),(10,-1)],[(2,-1),(5,1),(8,1),(11,-1),(14,-1)],[(2,-1),(5,1),(8,1),
  (10,-1),(11,-1)],[(2,1),(4,-1),(5,-1),(9,1),(10,1),(11,1)]] (by decide)
private theorem cube_r5_dim_1_4_1 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 1 4 1 ≤ 0 :=
  r5Cert 1 4 1 [] (List.range 20) [[(0,1),(2,-2),(3,-1),(6,2),(7,1),(8,-1),(9,-1),(10,2),(11,1),
  (12,1),(13,-1),(14,-3),(15,-1),(16,1),(18,-1)],[(1,1),(2,1),(5,-1),(6,-1),(8,1),(9,-1),(10,-1),
  (13,2),(14,1),(16,-1),(17,1)],[(1,1),(2,1),(5,-1),(6,-1),(9,-1),(10,-1),(12,1),(13,2),(14,1),
  (17,1)],[(2,1),(3,1),(6,-1),(7,-1),(9,1),(10,-1),(11,-1),(14,2),(15,1),(17,-1),(18,1)],[(2,1),
  (3,1),(6,-1),(7,-1),(10,-1),(11,-1),(13,1),(14,2),(15,1),(18,1)],[(2,-1),(3,-1),(5,1),(6,1),(7,
  1),(10,1),(11,1),(12,-1),(13,-1),(14,-2),(15,-1),(18,-1)],[(2,-1),(3,-1),(5,1),(6,1),(7,1),(11,
  1),(12,-1),(13,-1),(14,-1),(15,-1)],[(2,1),(3,1),(5,-1),(7,-1),(11,-1),(12,1),(14,1),(15,1)],
  [(2,1),(3,1),(5,-1),(7,-1),(11,-2),(12,1),(14,1),(15,2),(19,1)],[(2,-1),(3,-1),(5,1),(7,2),(11,
  2),(12,-1),(14,-2),(15,-2),(19,-1)],[(0,-1),(1,-1),(4,1),(5,1),(8,1),(9,1),(12,-2),(13,-1),(16,
  -1)],[(0,-1),(1,1),(2,2),(3,1),(5,-1),(6,-2),(7,-1),(8,1),(10,-2),(11,-1),(13,2),(14,3),(15,1),
  (18,1)],[(1,-1),(2,-1),(5,1),(6,1),(9,1),(10,1),(13,-2),(14,-1),(17,-1)],[(1,-1),(5,1),(9,1),
  (12,-1),(13,-1)],[(2,-1),(3,-1),(6,1),(7,1),(10,1),(11,1),(14,-2),(15,-1),(18,-1)],[(2,-1),(6,
  1),(10,1),(13,-1),(14,-1)],[(2,1),(3,1),(5,-1),(6,-1),(7,-1),(11,-1),(12,1),(13,1),(14,2),(15,
  1)],[(3,-1),(7,1),(11,1),(14,-1),(15,-1)],[(2,-1),(3,-1),(5,1),(7,1),(11,2),(12,-1),(14,-1),(15,
  -1),(19,-1)],[(2,1),(3,2),(5,-1),(6,-1),(7,-2),(11,-2),(12,1),(13,1),(14,2),(15,2),(19,1)]] (by
  decide)
private theorem cube_r5_dim_2_1_1 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 2 1 1 ≤ 2 :=
  r5Cert 2 1 1 [1,9] [0,2,3,4,5,6,7,8,10,11] [[(1,-1),(8,1),(9,1)],[(4,-1),(6,1),(8,1)],[(0,1),(4,
  1),(5,1),(7,-1),(8,-2),(9,-1)],[(0,-1),(1,1),(2,1),(5,-1),(6,-1),(7,1)],[(4,1),(5,1),(7,-1),(8,
  -1),(9,-1)],[(4,1),(8,-1)],[(1,1),(4,-1),(5,-1),(7,1),(8,1)],[(0,1),(1,-2),(2,-1),(3,1),(5,2),
  (6,1),(7,-2)],[(4,-1),(7,1),(8,1)],[(0,1),(1,-1),(2,-1),(5,1),(6,1),(7,-1),(9,1)]] (by decide)
private theorem cube_r5_dim_2_1_2 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 2 1 2 ≤ 0 :=
  r5Cert 2 1 2 [] (List.range 18) [[(0,-1),(2,-1),(4,1),(8,1),(12,-1),(15,1)],[(0,2),(2,1),(4,-1),
  (8,-1),(12,1),(13,-1),(15,-1)],[(0,-3),(1,1),(2,-2),(4,1),(5,-1),(7,-1),(8,3),(10,2),(12,-1),
  (13,3),(14,-2),(15,1),(16,-1),(18,-1)],[(0,2),(2,1),(4,-1),(8,-2),(12,2),(13,-1),(15,-1),(16,
  1)],[(0,-3),(2,-2),(4,2),(8,3),(10,1),(12,-2),(13,2),(14,-1),(15,2),(16,-2),(18,-1)],[(0,3),(2,
  2),(4,-2),(5,1),(8,-4),(10,-2),(12,2),(13,-2),(14,2),(15,-2),(16,3),(18,2)],[(0,2),(2,2),(4,-1),
  (8,-2),(10,-1),(12,1),(13,-1),(14,1),(15,-2),(16,1),(18,1)],[(0,-2),(2,-1),(4,1),(8,2),(10,1),
  (12,-1),(13,1),(14,-1),(15,1),(16,-1),(18,-1)],[(1,-1),(5,1),(8,-1),(9,1),(10,-1),(13,-1),(14,
  1),(16,1),(18,1)],[(0,-2),(2,-1),(4,1),(8,2),(12,-1),(13,1),(15,1),(16,-1)],[(0,3),(2,2),(4,-2),
  (8,-3),(10,-1),(12,2),(13,-1),(14,1),(15,-2),(16,2),(18,1)],[(0,-2),(2,-1),(4,2),(7,1),(8,2),
  (12,-2),(15,2),(16,-2),(18,-1)],[(0,-3),(2,-3),(4,2),(6,1),(8,3),(10,2),(12,-2),(13,1),(14,-2),
  (15,3),(16,-2),(18,-2)],[(0,1),(4,-1),(8,-1),(12,1),(15,-1),(16,1),(18,1)],[(0,1),(2,1),(3,-1),
  (7,1),(8,-1),(10,-1),(11,1),(13,-1),(14,1),(15,-1)],[(0,2),(2,1),(4,-1),(8,-2),(12,1),(13,-1),
  (14,1),(15,-1),(16,1)],[(0,-3),(2,-2),(4,2),(8,3),(10,1),(12,-2),(13,1),(14,-1),(15,3),(16,-2),
  (18,-1)],[(0,4),(1,1),(2,2),(3,1),(4,-3),(5,-1),(7,-1),(8,-3),(9,-1),(12,3),(15,-3),(16,2),(18,
  1)]] (by decide)
private theorem cube_r5_dim_2_2_1 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 2 2 1 ≤ 0 :=
  r5Cert 2 2 1 [] (List.range 18) [[(0,-1),(1,-1),(2,-1),(3,-1),(4,1),(5,1),(7,1),(8,1),(9,1),(11,
  1),(12,-2),(13,-1),(14,-1),(15,-1)],[(0,3),(2,1),(3,1),(4,-1),(7,1),(8,-2),(9,-2),(10,1),(11,
  -1),(12,3),(14,-2),(15,1),(18,-1)],[(0,1),(1,-1),(5,1),(7,1),(8,-1),(10,1),(12,1),(13,-1),(14,
  -2),(18,-1)],[(0,-1),(1,2),(5,-2),(7,-2),(8,1),(10,-1),(13,2),(14,3),(18,1)],[(0,-1),(1,2),(5,
  -2),(7,-2),(8,1),(9,-1),(10,-1),(13,3),(14,3),(17,1),(18,1)],[(0,1),(1,-2),(5,3),(7,2),(8,-1),
  (9,1),(10,1),(12,-1),(13,-3),(14,-3),(17,-1),(18,-1)],[(0,1),(2,1),(3,1),(8,-1),(9,-1),(11,-1),
  (12,1),(15,1)],[(0,-1),(1,1),(5,-1),(7,-1),(8,1),(13,1),(14,1)],[(0,-1),(1,1),(5,-1),(7,-1),(8,
  1),(10,-1),(13,1),(14,2),(18,1)],[(1,-1),(5,1),(9,1),(12,-1),(13,-1)],[(0,1),(1,-2),(5,2),(7,2),
  (8,-1),(9,1),(10,1),(13,-2),(14,-3),(17,-1),(18,-1)],[(0,-1),(1,2),(5,-2),(7,-1),(8,1),(9,-1),
  (10,-1),(13,2),(14,2),(17,1),(18,1)],[(2,-1),(3,-1),(6,1),(7,1),(10,1),(11,1),(14,-2),(15,-1),
  (18,-1)],[(0,-1),(2,-1),(7,-1),(8,1),(9,1),(12,-1),(14,1),(18,1)],[(0,1),(1,-1),(5,1),(7,1),(8,
  -1),(10,1),(13,-1),(14,-1),(18,-1)],[(3,-1),(7,1),(11,1),(14,-1),(15,-1)],[(0,-1),(1,2),(5,-2),
  (7,-2),(8,1),(9,-1),(10,-1),(13,2),(14,3),(15,1),(17,1),(18,1)],[(0,2),(1,-2),(3,1),(5,2),(7,2),
  (8,-2),(10,2),(12,1),(13,-2),(14,-4),(17,-1),(18,-2)]] (by decide)
private theorem cube_r5_dim_3_1_1 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 3 1 1 ≤ 1 :=
  r5Cert 3 1 1 [10] [0,1,2,3,4,5,6,7,8,9,11,12,13,14,15] [[(1,-1),(8,-1),(11,1),(12,1),(13,1),(14,
  1)],[(6,1),(10,-1),(12,-1)],[(9,1),(10,-1)],[(0,1),(6,-1),(7,1),(10,1),(13,-1)],[(0,-1),(1,1),
  (3,1),(6,1),(7,-1),(8,1),(9,-1),(11,-1),(12,-1),(14,-1)],[(7,1),(13,-1)],[(10,1)],[(1,1),(7,-1),
  (8,1),(11,-1),(14,-1)],[(0,1),(1,-2),(3,-1),(4,1),(6,-1),(7,2),(8,-2),(9,1),(10,-1),(11,2),(12,
  1),(14,2)],[(8,1),(11,-1),(14,-1)],[(0,1),(1,-1),(3,-1),(6,-1),(7,1),(8,-2),(9,1),(11,2),(12,1),
  (13,1),(14,2)],[(0,-2),(1,3),(3,2),(4,-1),(5,1),(6,2),(7,-3),(8,4),(9,-2),(10,1),(11,-4),(12,
  -2),(13,-1),(14,-4)],[(0,1),(1,-1),(2,-1),(3,-1),(6,-1),(7,1),(8,-1),(9,1),(11,1),(12,1),(13,1),
  (14,2)],[(11,1)],[(0,-2),(1,3),(2,1),(3,2),(4,-1),(6,2),(7,-3),(8,3),(9,-2),(10,1),(11,-3),(12,
  -2),(13,-1),(14,-3)]] (by decide)
private theorem cube_r5_dim_4_1_1 {k : Type*} [Field k] : p1CubeFinrank (r5I k) 4 1 1 ≤ 0 :=
  r5Cert 4 1 1 [] (List.range 20) [[(0,-1),(2,1),(4,1),(8,1),(9,-1),(11,1),(12,-1),(14,1),(15,-1),
  (18,-1),(19,-1)],[(0,1),(1,-1),(2,-1),(4,-1),(9,1),(10,-1),(11,-1),(12,1),(13,-1),(15,1),(17,1),
  (18,2),(19,1)],[(0,1),(1,-1),(2,-1),(4,-1),(8,-1),(9,1),(10,-1),(11,-1),(12,2),(13,-1),(15,1),
  (16,1),(17,1),(18,2),(19,1)],[(0,-1),(1,2),(2,2),(4,2),(8,1),(9,-1),(10,2),(11,2),(12,-2),(13,
  1),(15,-2),(16,-2),(17,-3),(18,-4),(19,-2)],[(0,1),(1,-1),(2,-2),(4,-1),(8,-1),(9,1),(10,-1),
  (11,-2),(12,1),(14,-1),(15,2),(16,1),(17,2),(18,3),(19,2)],[(0,-1),(1,1),(2,1),(4,1),(8,1),(10,
  1),(11,1),(12,-1),(15,-1),(16,-1),(17,-2),(18,-2),(19,-1)],[(0,-1),(1,1),(2,1),(4,1),(8,1),(9,
  -1),(10,1),(11,1),(12,-1),(13,1),(15,-1),(16,-1),(17,-1),(18,-2),(19,-1)],[(0,2),(1,-1),(2,-2),
  (4,-2),(8,-2),(9,1),(10,-1),(11,-2),(12,2),(14,-1),(15,2),(16,2),(17,2),(18,3),(19,2)],[(0,-2),
  (1,1),(2,3),(4,2),(5,1),(8,2),(9,-1),(10,1),(11,3),(12,-2),(13,-1),(14,2),(15,-3),(16,-2),(17,
  -3),(18,-4),(19,-3)],[(0,1),(1,-1),(2,-1),(4,-1),(8,-1),(9,1),(11,-1),(12,1),(14,-1),(15,1),(16,
  1),(17,1),(18,1),(19,1)],[(0,1),(1,-1),(2,-1),(4,-1),(8,-1),(9,1),(10,-1),(11,-1),(12,1),(15,1),
  (16,1),(17,1),(18,2),(19,1)],[(0,-2),(1,2),(2,3),(4,2),(8,2),(9,-2),(10,1),(11,3),(12,-2),(14,
  2),(15,-3),(16,-2),(17,-2),(18,-4),(19,-3)],[(0,3),(1,-2),(2,-5),(4,-3),(5,-1),(6,1),(8,-3),(9,
  2),(10,-1),(11,-5),(12,3),(13,1),(14,-4),(15,5),(16,3),(17,4),(18,6),(19,5)],[(0,-1),(1,1),(2,
  1),(4,1),(8,1),(9,-1),(10,1),(11,2),(12,-1),(14,1),(15,-2),(16,-1),(17,-1),(18,-2),(19,-2)],[(0,
  -1),(1,1),(2,1),(4,1),(8,1),(9,-1),(10,1),(11,1),(12,-1),(14,1),(15,-1),(16,-1),(17,-1),(18,-2),
  (19,-1)],[(0,3),(1,-2),(2,-4),(4,-3),(5,-1),(8,-3),(9,2),(10,-2),(11,-5),(12,3),(13,1),(14,-3),
  (15,5),(16,3),(17,4),(18,7),(19,5)],[(0,-5),(1,3),(2,8),(4,5),(5,2),(6,-1),(7,1),(8,5),(9,-3),
  (10,2),(11,9),(12,-5),(13,-2),(14,6),(15,-9),(16,-5),(17,-7),(18,-11),(19,-9)],[(0,2),(1,-1),(2,
  -3),(3,-1),(4,-2),(5,-1),(8,-2),(9,1),(10,-1),(11,-3),(12,2),(13,1),(14,-2),(15,3),(16,2),(17,
  3),(18,5),(19,4)],[(0,1),(1,-1),(2,-1),(4,-1),(8,-1),(9,1),(10,-1),(11,-1),(12,1),(14,-1),(15,
  2),(16,1),(17,1),(18,2),(19,1)],[(0,-5),(1,3),(2,8),(3,1),(4,5),(5,2),(6,-1),(8,5),(9,-3),(10,
  2),(11,8),(12,-5),(13,-2),(14,6),(15,-8),(16,-5),(17,-7),(18,-11),(19,-8)]] (by decide)
private def cube_r6Forms : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × PolyZ)) :=
  [(1,1,1,[((0,0,0),[1]),((1,0,0),[0,1]),((1,0,1),[1]),((1,1,0),[1]),((1,1,1),[1])]),(1,1,1,[((0,
  1,0),[0,1]),((1,0,0),[1]),((1,0,1),[1])]),(1,1,1,[((0,0,0),[1]),((0,0,1),[0,1]),((0,1,0),[1]),
  ((0,1,1),[1]),((1,1,1),[1])]),(1,1,1,[((0,0,0),[1]),((0,0,1),[1]),((1,0,1),[1]),((1,1,1),[1])]),
  (1,1,1,[((0,0,0),[1]),((1,0,0),[1]),((1,0,1),[1])]),(1,1,1,[((0,0,0),[1]),((0,0,1),[1]),((0,1,
  1),[1]),((1,0,1),[1]),((1,1,1),[1])])]
private noncomputable abbrev r6I (k : Type*) [Field k] (t : k) :=
  idealOfTuple (p1CubePolyTupleOfList k t cube_r6Forms)

private theorem r6Cert {k : Type*} [Field k] (t : k) (a b c : ℕ) (free piv : List ℕ)
    (B : List (List PolyZ)) {d : PolyZ} (hd : evalPolyZ t d ≠ 0)
    (h : checkPolyCert a b c cube_r6Forms free piv B d = true) :
    p1CubeFinrank (r6I k t) a b c ≤ free.length :=
  have s := checkPolyCert_spec h
  finrank_p1Cube_quotientPiece_le_of_polyCert t a b c _ free piv B hd s.1 s.2.1 s.2.2.1
    s.2.2.2.1 s.2.2.2.2
private theorem cube_r6_dim_1_1_1 {k : Type*} [Field k] (t : k)
    (hd : evalPolyZ t [-1, 0, 1] ≠ 0) : p1CubeFinrank (r6I k t) 1 1 1 ≤ 2 :=
  r6Cert t 1 1 1 [6,7] (List.range 6) [[[0,0,-1],[1,-1],[0,-1,1],[0,-1,2,-1],[-1,1,0,1],[0,1,-1]],
  [[1,1],[],[],[-1,0,1],[0,-1,-1],[]],[[0,-1],[-1,1],[-1,1],[-1,2,-1],[1,-1,1],[1,-1]],[[],[],[],
  [1,0,-1],[],[-1,0,1]],[[1,1],[],[],[],[-1,-1],[]],[[-1,-1,1],[-1,1],[0,1,-1],[0,1,-2,1],[1,0,1,
  -1],[0,-1,1]]] hd (by decide)
private theorem cube_r6_dim_1_1_2 {k : Type*} [Field k] (t : k) (hd : evalPolyZ t [-2, 1] ≠ 0) :
    p1CubeFinrank (r6I k t) 1 1 2 ≤ 0 :=
  r6Cert t 1 1 2 [] (List.range 12) [[[],[0,1,-1],[2,-2,1],[0,0,-3,3,-1],[0,-2,2,-1],[0,-1],[0,-2,
  1,-3,3,-1],[0,-1,1],[-2,2,-1],[0,-1,3,-3,1],[0,3,-2,4,-3,1],[0,1]],[[],[],[],[2,-1],[],[],[0,2,
  -1],[],[],[-2,1],[0,-2,1],[]],[[],[1],[-1],[0,-1,1],[0,1],[1],[0,0,-1,1],[-1],[1],[1,1,-1],[-1,
  -1,1,-1],[-1]],[[],[1,-1],[-1,1],[0,-3,3,-1],[-2,2,-1],[-1],[-2,1,-3,3,-1],[-1,1],[1,-1],[-1,3,
  -3,1],[3,-2,4,-3,1],[1]],[[],[],[],[],[],[],[2,-1],[],[],[],[-2,1],[]],[[],[],[],[],[],[],[],[2,
  -1],[],[],[],[-2,1]],[[],[-1,0,1],[-1,1,-1],[2,0,1,-2,1],[0,1,-1,1],[1,1],[2,3,-1,1,-2,1],[1,0,
  -1],[-1,0,1],[-1,1,-1,2,-1],[-1,-4,1,-2,2,-1],[-1,-1]],[[],[1,-1],[-1,1],[-2,0,2,-1],[0,1,-1],
  [-1],[-2,-1,0,2,-1],[-1,1],[1,-1],[1,0,-2,1],[1,1,1,-2,1],[1]],[[],[-1,1],[1,-1],[0,1,-2,1],[0,
  -1,1],[1],[2,-1,1,-2,1],[1,-1],[-1,1],[-1,0,2,-1],[-1,1,-2,2,-1],[-1]],[[-2,1],[0,1,0,-1],[0,1,
  -1,1],[2,-3,0,-1,2,-1],[0,0,-1,1,-1],[0,-1,-1],[2,-1,-4,1,-1,2,-1],[0,-1,0,1],[0,1,0,-1],[-2,2,
  -1,1,-2,1],[0,-1,5,-1,2,-2,1],[0,1,1]],[[],[-1,0,1],[-1,1,-1],[0,1,1,-2,1],[0,1,-1,1],[1,1],[0,
  2,0,1,-2,1],[1,0,-1],[1,-1,1],[1,0,-1,2,-1],[-1,-2,0,-2,2,-1],[-1,-1]],[[],[0,-1],[0,1],[-2,1,1,
  -1],[0,0,-1],[-2],[-2,-1,1,1,-1],[-2,2],[0,-1],[2,-2,-1,1],[2,2,0,-1,1],[2]]] hd (by decide)
private theorem cube_r6_dim_1_2_1 {k : Type*} [Field k] (t : k)
    (hd : evalPolyZ t [-1, 1, 0, 1] ≠ 0) : p1CubeFinrank (r6I k t) 1 2 1 ≤ 0 :=
  r6Cert t 1 2 1 [] (List.range 12) [[[0,0,0,-1],[],[1,-1,-1],[0,1,-2,1],[0,0,-1,1],[0,0,-1,2,-1],
  [0,0,0,-1,2,-1],[],[-1,1,1,0,1],[0,-1,2],[0,0,0,2,-3,1],[0,0,1,-2,1]],[[1,1,1],[],[1],[0,0,-1],
  [1],[0,0,0,1],[0,0,0,0,1],[],[-1,-1,-1,-1],[-1,-1],[-1,0,0,1,-1],[0,0,0,-1]],[[0,0,-1],[],[0,-1,
  1],[1,-2,1],[0,-1,1],[0,-1,2,-1],[0,0,-1,2,-1],[],[0,1,-1,1],[-1,2],[0,0,2,-3,1],[0,1,-2,1]],
  [[],[],[],[],[],[],[1,-1,0,-1],[],[],[],[-1,1,0,1],[]],[[0,-1],[],[-1,1],[-1,1,1],[-1,1],[-1,2,
  -1],[0,-1,2,-1],[],[1,-1,1],[1,0,-1],[0,2,-3,1],[1,-2,1]],[[],[],[],[],[],[],[],[1,-1,0,-1],[],
  [],[],[-1,1,0,1]],[[1,0,1],[],[0,1],[-1,1],[0,1],[0,1,-1],[0,0,1,-1],[],[-1,-1],[0,-1,-1],[0,0,
  -2,1],[0,-1,1]],[[-1,0,-1,1],[],[-1,0,1],[1,-2,2,-1],[0,-1,1,-1],[0,-1,2,-2,1],[0,0,-1,2,-2,1],
  [],[1,1,-1,1,-1],[0,2,-1],[0,0,2,-3,3,-1],[0,1,-2,2,-1]],[[0,1,1],[],[1,0,-1],[0,1,-2],[1,0,-1],
  [0,0,-1,2],[1,-1,0,-2,2],[],[-1,0,0,-1],[-1,-1,1,1],[-1,0,0,3,-2],[0,0,1,-2]],[[0,-1],[],[-1,1],
  [-1,1,1],[-1,1],[0,1,-1,-1],[-1,1,1,0,-1],[],[1,-1,1],[1,0,-1],[1,0,-2,0,1],[0,-1,1,1]],[[0,0,
  -1,-1],[-1,1,0,1],[0,-1,0,1],[0,0,-1,2],[0,-1,0,1],[0,0,0,1,-2],[1,-2,1,-1,2,-2],[1,-1,0,-1],[0,
  1,0,0,1],[0,1,1,-1,-1],[-1,2,0,1,-3,2],[0,0,0,-1,2]],[[0,1,1],[],[1,0,-1],[0,1,-2],[1,0,-1],[0,
  0,-1,2],[0,0,0,-1,2],[-1,1,0,1],[-1,0,0,-1],[0,-2,1],[0,-1,0,2,-2],[0,0,1,-2]]] hd (by decide)
private theorem cube_r6_dim_2_1_1 {k : Type*} [Field k] (t : k)
    (hd : evalPolyZ t [1, 0, 0, 1] ≠ 0) : p1CubeFinrank (r6I k t) 2 1 1 ≤ 0 :=
  r6Cert t 2 1 1 [] (List.range 12) [[[0,0,0,-1],[],[-1,1,-1],[0,0,1],[0,1,-1,1],[],[0,1,-2,2,-1],
  [0,1,-2,1,-1],[1,-1,2,0,1],[0,0,-1],[0,-1,1,-1],[0,-1,2,-1,1]],[[0,1,1],[],[],[-1,-1],[],[],[1,
  0,0,1],[1,1,1,1],[-1,-1,-1,-1],[1,1],[],[-1,-1,-1,-1]],[[0,0,-1],[],[1,-1,1],[0,1],[1,-1,1],[],
  [1,-2,2,-1],[1,-2,1,-1],[-1,2,-1,1],[0,-1],[-1,1,-1],[-1,2,-1,1]],[[],[],[],[],[],[],[-1,0,0,
  -1],[],[],[],[1,0,0,1],[]],[[0,1,1],[],[],[-1,-1],[],[],[],[0,1,1],[0,-1,-1],[1,1],[],[0,-1,
  -1]],[[0,-1,-1,1],[],[1,-1,1],[1,1,-1],[0,-1,1,-1],[],[0,-1,2,-2,1],[0,-2,1,-1,1],[0,2,-1,1,-1],
  [-1,-1,1],[0,1,-1,1],[0,2,-1,1,-1]],[[1,1],[],[],[-1,0,1],[],[],[],[1,1],[-1,-1],[1,0,-1],[],
  [-1,-1]],[[],[],[],[],[],[],[],[-1,0,0,-1],[],[],[],[1,0,0,1]],[[-1,-3,-1,2,-1],[],[1,-2,2,-1],
  [3,1,-3,1],[0,-1,2,-2,1],[1,0,0,1],[0,-1,3,-4,3,-1],[-1,-4,2,-2,2,-1],[1,4,-2,2,-2,1],[-2,-1,3],
  [0,1,-2,2,-1],[0,4,-2,1,-2,1]],[[1,2,0,-2,1],[],[-1,2,-2,1],[-2,0,3,-1],[0,1,-2,2,-1],[-1,0,0,
  -1],[0,1,-3,4,-3,1],[1,3,-3,2,-2,1],[-1,-3,3,-2,2,-1],[2,0,-3,1],[0,-1,2,-2,1],[0,-3,3,-1,2,
  -1]],[[0,0,2,2,-2,1],[1,0,0,1],[1,-2,3,-2,1],[1,-2,-2,3,-1],[0,-1,2,-3,2,-1],[0,-1,0,0,-1],[0,
  -1,3,-5,5,-3,1],[-1,-1,5,-4,3,-2,1],[0,1,-5,3,-3,2,-1],[-1,1,2,-3],[0,1,-2,3,-2,1],[0,2,-5,3,-2,
  2,-1]],[[-1,-2,0,1,-1],[],[0,-1,1,-1],[2,0,-2,1],[0,0,1,-1,1],[1,0,0,1],[0,0,1,-2,2,-1],[0,-2,1,
  0,1,-1],[1,2,-1,1,-1,1],[-2,0,2,-1],[0,0,-1,1,-1],[0,2,-1,0,-1,1]]] hd (by decide)
private def cube_r7Forms : List (ℕ × ℕ × ℕ × List ((ℕ × ℕ × ℕ) × ℤ)) :=
  [(1,1,1,[((0,1,1),1),((1,0,1),1)]),(1,1,1,[((0,0,0),1),((0,0,1),1),((1,0,1),1),((1,1,0),1)]),(1,
  1,1,[((0,0,0),1),((0,0,1),1),((1,0,1),1)]),(1,1,1,[((0,0,1),1),((0,1,0),1),((0,1,1),1),((1,0,1),
  1),((1,1,0),1)]),(1,1,1,[((0,0,0),1),((0,0,1),1),((0,1,0),1),((0,1,1),1),((1,0,0),1),((1,0,1),
  1),((1,1,0),1),((1,1,1),1)]),(1,1,1,[((0,1,1),1),((1,0,0),1),((1,0,1),1),((1,1,0),1)]),(1,1,1,
  [((0,1,1),1),((1,0,0),1),((1,1,0),1)])]
private noncomputable abbrev r7I (k : Type*) [Field k] :=
  idealOfTuple (p1CubeTupleOfList k cube_r7Forms)

private theorem r7Cert {k : Type*} [Field k] (a b c : ℕ) (free piv : List ℕ)
    (B : List (List (ℕ × ℤ)))
    (h : checkSparseIntCert ((a + 1) * (b + 1) * (c + 1)) free piv
      (p1CubeRelsCore a b c cube_r7Forms) B 1 = true) :
    p1CubeFinrank (r7I k) a b c ≤ free.length :=
  finrank_p1Cube_quotientPiece_le_of_sparseCert a b c cube_r7Forms free piv B (by simp) h
private theorem cube_r7_dim_1_1_1 {k : Type*} [Field k] : p1CubeFinrank (r7I k) 1 1 1 ≤ 1 :=
  r7Cert 1 1 1 [7] (List.range 7) [[(0,1),(1,1),(2,-1),(3,-1),(4,1),(5,-1)],[(0,-1),(1,-1),(2,2),
  (3,1),(4,-1),(6,1)],[(2,-1),(4,1),(6,-1)],[(0,1),(5,-1),(6,1)],[(0,-1),(1,-1),(2,1),(5,1)],[(5,
  1),(6,-1)],[(1,1),(2,-1)]] (by decide)
private theorem cube_r7_dim_1_1_2 {k : Type*} [Field k] : p1CubeFinrank (r7I k) 1 1 2 ≤ 0 :=
  r7Cert 1 1 2 [] (List.range 12) [[(0,1),(2,1),(3,-1),(4,-1),(5,1),(6,-1),(8,1),(10,-1)],[(0,-1),
  (1,1),(2,-1),(3,2),(4,2),(5,-2),(6,1),(8,-1),(10,1),(11,-1)],[(0,-1),(1,-2),(3,-2),(5,2),(7,1),
  (11,1)],[(1,-1),(3,-2),(4,-1),(5,2),(8,1),(10,-1),(11,1)],[(0,1),(1,1),(3,1),(5,-1),(11,-1)],
  [(0,-2),(2,-1),(4,2),(5,-1),(6,1),(7,1),(8,-1),(10,1)],[(0,-1),(2,-1),(4,1),(10,1)],[(1,-1),(3,
  -1),(5,1),(11,1)],[(0,2),(1,1),(2,1),(4,-2),(5,1),(6,-1),(7,-1),(8,1),(10,-1)],[(2,1),(4,-1)],
  [(3,1),(5,-1)],[(0,1),(2,1),(3,-1),(4,-2),(5,1),(6,-1),(7,-1),(8,1),(9,1),(10,-1)]] (by decide)
private theorem cube_r7_dim_1_2_1 {k : Type*} [Field k] : p1CubeFinrank (r7I k) 1 2 1 ≤ 0 :=
  r7Cert 1 2 1 [] (List.range 12) [[(1,-1),(3,-1),(4,1),(5,2),(6,-1),(13,1)],[(0,-1),(1,1),(3,1),
  (4,1),(5,-1),(6,1),(8,-1),(12,1),(13,-1)],[(1,-1),(2,-1),(3,-1),(5,1),(8,1),(12,-1),(13,1)],[(4,
  1),(5,1),(8,-1),(12,1)],[(1,-1),(3,-1),(4,-1),(7,1),(8,1),(12,-1)],[(2,-1),(3,-1),(4,1),(5,1),
  (13,1)],[(2,-1),(5,-1),(8,1)],[(0,1),(4,-1),(5,-1),(8,1),(12,-1)],[(2,1),(4,-1)],[(1,1),(2,1),
  (3,1),(4,-1),(5,-1),(13,-1)],[(3,1),(5,-1)],[(1,1),(3,1),(4,1),(5,-1),(7,-1),(8,-1),(9,1),(12,
  1),(13,-1)]] (by decide)
private theorem cube_r7_dim_2_1_1 {k : Type*} [Field k] : p1CubeFinrank (r7I k) 2 1 1 ≤ 0 :=
  r7Cert 2 1 1 [] (List.range 12) [[(0,2),(2,3),(3,1),(4,-3),(6,-1),(7,-1),(8,1),(10,-2)],[(0,-2),
  (1,1),(2,-2),(4,3),(5,-1),(6,1),(8,-1),(10,2)],[(0,1),(1,-1),(2,1),(4,-2),(5,1),(8,1),(10,-2)],
  [(0,1),(1,1),(2,1),(3,1),(4,-1),(5,-1),(7,-1)],[(0,-1),(2,-1),(4,1),(10,1)],[(1,-1),(2,-1),(3,
  -1),(4,1),(5,1),(7,1)],[(2,1),(4,-1)],[(0,-1),(2,-2),(3,-1),(4,2),(7,1),(10,1)],[(1,-1),(3,-1),
  (5,1),(11,1)],[(0,1),(1,1),(2,2),(3,1),(4,-2),(7,-1),(10,-1)],[(3,1),(5,-1)],[(0,1),(1,1),(2,1),
  (3,1),(4,-1),(5,-1),(7,-1),(9,1),(10,-1),(11,-1)]] (by decide)
end EmbeddedCerts

/-! ### 6. Assembly of `r = 4, 5, 6, 7` and main `(P¹)³` theorem for `r ≠ 3` -/

section MainCases

private theorem le_froberg_of_zero {k : Type*} [Field k] {r : ℕ}
    {I : Ideal (MvPolynomial (Fin 3 × Fin 2) k)} {a₀ b₀ c₀ a b c : ℕ}
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c) (hraw : p1CubeRawCoeff r a₀ b₀ c₀ ≤ 0)
    (hdim : p1CubeFinrank I a₀ b₀ c₀ ≤ 0) :
    (p1CubeFinrank I a b c : ℤ) ≤ MvPowerSeries.coeff (trideg a b c)
      (frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1)) := by
  rw [coeff_p1CubeFroberg_eq_zero_of_raw_nonpos k ha hb hc hraw, p1CubeFinrank,
    finrank_p1Cube_eq_zero_of_le hdim ha hb hc]; rfl

private theorem p1Cube_one_one_one_four (k : Type*) [Field k] [Infinite k] :
    genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin 4 ↦ trideg 1 1 1)
        (p1PowWeights_ne_zero 3) =
      frobergSeries k (p1PowWeights 3) (fun _ : Fin 4 ↦ trideg 1 1 1) := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have ht0 : t ≠ 0 := ht.1; have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 ht.2.1
  have ht2 : t + 1 ≠ 0 := fun h ↦ ht.2.2 (eq_neg_of_add_eq_zero_left h)
  have hdt2 : evalPolyZ t [0, 0, 1] ≠ 0 := by simp [mul_ne_zero ht0 ht0]
  refine eq_frobergSeries_p1Cube_of_bound (cube_r4Tuple k t) fun a b c ha hb hc ↦ ?_
  if hbc1 : b = 1 ∧ c = 1 then
    rcases hbc1 with ⟨rfl, rfl⟩; rw [coeff_p1CubeFroberg_r4_ray k (.inr (.inr ⟨ha, rfl, rfl⟩))]
    exact Int.ofNat_le.2 (ha.eq_or_lt.elim (fun h ↦ h ▸ cube_r4_dim_1_1_1 t hdt2)
      (cube_r4_dim_ray_x t ht0 ht1 a))
  else if hac1 : a = 1 ∧ c = 1 then
    rcases hac1 with ⟨rfl, rfl⟩; rw [coeff_p1CubeFroberg_r4_ray k (.inr (.inl ⟨rfl, hb, rfl⟩))]
    exact Int.ofNat_le.2 (cube_r4_dim_ray_y t ht0 ht1 ht2 b (by omega))
  else if hab1 : a = 1 ∧ b = 1 then
    rcases hab1 with ⟨rfl, rfl⟩; rw [coeff_p1CubeFroberg_r4_ray k (.inl ⟨rfl, rfl, hc⟩)]
    exact Int.ofNat_le.2 (cube_r4_dim_ray_z t ht0 ht1 c (by omega))
  else if hc3 : 3 ≤ c then
    if hb2 : 2 ≤ b then exact le_froberg_of_zero ha hb2 hc3 (by decide) (cube_r4_dim_1_2_3 t hdt2)
    else exact le_froberg_of_zero (by omega) hb hc3 (by decide) (cube_r4_dim_2_1_3 t hdt2)
  else if hb3 : 3 ≤ b then
    if hc2 : 2 ≤ c then exact le_froberg_of_zero ha hb3 hc2 (by decide) (cube_r4_dim_1_3_2 t hdt2)
    else exact le_froberg_of_zero (by omega) hb3 hc (by decide) (cube_r4_dim_2_3_1 t hdt2)
  else if ha3 : 3 ≤ a then
    if hc2 : 2 ≤ c then exact le_froberg_of_zero ha3 hb hc2 (by decide) (cube_r4_dim_3_1_2 t hdt2)
    else exact le_froberg_of_zero ha3 (by omega) hc (by decide) (cube_r4_dim_3_2_1 t hdt2)
  else
    interval_cases a <;> interval_cases b <;> interval_cases c <;> try omega
    all_goals (rw [coeff_p1CubeFroberg_of_pos k (by decide)]; exact Int.ofNat_le.2 (by first
      | exact cube_r4_dim_1_2_2 t hdt2 | exact cube_r4_dim_2_1_2 t hdt2
      | exact cube_r4_dim_2_2_1 t hdt2 | exact cube_r4_dim_2_2_2 t hdt2))

private theorem p1Cube_one_one_one_five (k : Type*) [Field k] [Infinite k] :
    genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin 5 ↦ trideg 1 1 1)
        (p1PowWeights_ne_zero 3) =
      frobergSeries k (p1PowWeights 3) (fun _ : Fin 5 ↦ trideg 1 1 1) := by
  refine eq_frobergSeries_of_deg_tuple cube_r5Forms (fun f ↦ (f.1, f.2.1, f.2.2.1)) rfl
    (p1CubeTupleOfList k cube_r5Forms) (fun l ↦ by fin_cases l <;> decide) fun a b c ha hb hc ↦ ?_
  if hab : 2 ≤ a ∧ 2 ≤ b then
    exact le_froberg_of_zero hab.1 hab.2 hc (by decide) cube_r5_dim_2_2_1
  else if hac : 2 ≤ a ∧ 2 ≤ c then
    exact le_froberg_of_zero hac.1 hb hac.2 (by decide) cube_r5_dim_2_1_2
  else if hbc : 2 ≤ b ∧ 2 ≤ c then
    exact le_froberg_of_zero ha hbc.1 hbc.2 (by decide) cube_r5_dim_1_2_2
  else if ha4 : 4 ≤ a then exact le_froberg_of_zero ha4 hb hc (by decide) cube_r5_dim_4_1_1
  else if hb4 : 4 ≤ b then exact le_froberg_of_zero ha hb4 hc (by decide) cube_r5_dim_1_4_1
  else if hc4 : 4 ≤ c then exact le_froberg_of_zero ha hb hc4 (by decide) cube_r5_dim_1_1_4
  else
    interval_cases a <;> interval_cases b <;> interval_cases c <;> try omega
    all_goals (rw [coeff_p1CubeFroberg_of_pos k (by decide)]; exact Int.ofNat_le.2 (by first
      | exact cube_r5_dim_1_1_1 | exact cube_r5_dim_1_1_2 | exact cube_r5_dim_1_1_3
      | exact cube_r5_dim_1_2_1 | exact cube_r5_dim_1_3_1 | exact cube_r5_dim_2_1_1
      | exact cube_r5_dim_3_1_1))

private theorem p1Cube_one_one_one_six (k : Type*) [Field k] [Infinite k] :
    genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin 6 ↦ trideg 1 1 1)
        (p1PowWeights_ne_zero 3) =
      frobergSeries k (p1PowWeights 3) (fun _ : Fin 6 ↦ trideg 1 1 1) := by
  let p₁ : Polynomial k := Polynomial.X ^ 2 - 1; let p₂ : Polynomial k := Polynomial.X - 2
  let p₃ : Polynomial k := Polynomial.X ^ 3 + Polynomial.X - 1
  let p₄ : Polynomial k := Polynomial.X ^ 3 + 1
  have hne : p₁ * p₂ * p₃ * p₄ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (fun h ↦ by simpa [p₁] using congrArg (Polynomial.eval 0) h)
    (fun h ↦ by simpa [p₂] using congrArg (fun p : Polynomial k ↦ p.coeff 1) h))
    (fun h ↦ by simpa [p₃] using congrArg (Polynomial.eval 0) h))
    (fun h ↦ by simpa [p₄] using congrArg (Polynomial.eval 0) h)
  obtain ⟨t, _, ht⟩ :=
    Set.infinite_univ.exists_notMem_finite (Polynomial.finite_setOfPred_isRoot hne)
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero,
    not_or] at ht
  have hd {d : PolyZ} {p : Polynomial k} (h1 : p.eval t ≠ 0)
      (h2 : evalPolyZ t d = p.eval t) : evalPolyZ t d ≠ 0 := h2 ▸ h1
  refine eq_frobergSeries_of_deg_tuple cube_r6Forms (fun f ↦ (f.1, f.2.1, f.2.2.1)) rfl
    (p1CubePolyTupleOfList k t cube_r6Forms) (fun l ↦ by fin_cases l <;> decide)
    fun a b c ha hb hc ↦ ?_
  if ha2 : 2 ≤ a then exact (le_froberg_of_zero ha2 hb hc (by decide)
    (cube_r6_dim_2_1_1 t (hd ht.2 (by simp [p₄]; ring))))
  else if hb2 : 2 ≤ b then exact (le_froberg_of_zero ha hb2 hc (by decide)
    (cube_r6_dim_1_2_1 t (hd ht.1.2 (by simp [p₃]; ring))))
  else if hc2 : 2 ≤ c then exact (le_froberg_of_zero ha hb hc2 (by decide)
    (cube_r6_dim_1_1_2 t (hd ht.1.1.2 (by simp [p₂]; ring))))
  else
    obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    rw [coeff_p1CubeFroberg_of_pos k (by decide)]
    exact Int.ofNat_le.2 (cube_r6_dim_1_1_1 t (hd ht.1.1.1 (by simp [p₁]; ring)))

private theorem p1Cube_one_one_one_seven (k : Type*) [Field k] [Infinite k] :
    genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin 7 ↦ trideg 1 1 1)
        (p1PowWeights_ne_zero 3) =
      frobergSeries k (p1PowWeights 3) (fun _ : Fin 7 ↦ trideg 1 1 1) := by
  refine eq_frobergSeries_of_deg_tuple cube_r7Forms (fun f ↦ (f.1, f.2.1, f.2.2.1)) rfl
    (p1CubeTupleOfList k cube_r7Forms) (fun l ↦ by fin_cases l <;> decide) fun a b c ha hb hc ↦ ?_
  if ha2 : 2 ≤ a then exact le_froberg_of_zero ha2 hb hc (by decide) cube_r7_dim_2_1_1
  else if hb2 : 2 ≤ b then exact le_froberg_of_zero ha hb2 hc (by decide) cube_r7_dim_1_2_1
  else if hc2 : 2 ≤ c then exact le_froberg_of_zero ha hb hc2 (by decide) cube_r7_dim_1_1_2
  else
    obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    rw [coeff_p1CubeFroberg_of_pos k (by decide)]; exact Int.ofNat_le.2 cube_r7_dim_1_1_1

/-- **Section 2 (`arXiv:2102.11516`, `main.tex:163–164`)**: for every `r ≠ 3` and every infinite
field `k`, the generic ideal generated by `r` forms of tridegree `(1, 1, 1)` on `(P¹)³` has
Hilbert series equal to the Fröberg series. -/
theorem p1Cube_one_one_one_ne_three (k : Type*) [Field k] [Infinite k]
    {r : ℕ} (hr : r ≠ 3) :
    genericHilbertSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1)
        (p1PowWeights_ne_zero 3) =
      frobergSeries k (p1PowWeights 3) (fun _ : Fin r ↦ trideg 1 1 1) := by
  if hr2 : r ≤ 2 then exact p1Cube_one_one_one_le_two k hr2
  else if hr8 : 8 ≤ r then exact p1Cube_one_one_one_ge_eight k hr8
  else
    interval_cases r
    · exact (hr rfl).elim
    · exact p1Cube_one_one_one_four k
    · exact p1Cube_one_one_one_five k
    · exact p1Cube_one_one_one_six k
    · exact p1Cube_one_one_one_seven k

end MainCases

end Papers.arxiv_2102_11516
