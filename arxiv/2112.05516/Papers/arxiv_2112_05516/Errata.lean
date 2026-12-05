module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Artamonov, Sucheta Chakrabarti,
   Sharwan K. Tiwari, V. T. Markov, "Algebraic Properties of Subquasigroups and Construction of
   Cryptographically Suitable Finite Quasigroups", arXiv:2112.05516v1,
   https://arxiv.org/abs/2112.05516v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.MinimalAxioms
public import Papers.arxiv_2112_05516.CryptoConstruction
public import Papers.arxiv_2112_05516.FiniteFieldConstruction
public import Papers.arxiv_2112_05516.Subquasigroups

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Compiled-Source Discrepancies and Formal Counterexamples (`arXiv:2112.05516`)

Formal disproofs on genuine mathematical carriers for the six statement discrepancies identified in
`ConstructionOfCryptographicallySuitableQuasigroups.tex`:

1. **Proposition `\label{sq11}` (lines 365–367)**: omits the properness hypothesis `W ≠ ⊤`
   (`wall_bound_false_without_proper`).
2. **Algorithm 1 `\label{subqgalgo}` (lines 439, 539–580)**: nonempty runs need not list every
   proper subquasigroup (`findSubquasigroupsAlgo_incomplete_order8`).
3. **Section 3 order-5 diagonal example (lines 595–615)**: the displayed 5×5 table is not a Latin
   square (`section3_order5_table_not_quasigroup`).
4. **Theorem `\label{sqpc4}` (lines 711–715, 792–802)**: sufficiency of `m * d⁻¹ ≡ p ^ l` fails
   when `d` is not itself a power of `p` modulo `q - 1` (`sqpc4_sufficiency_counterexample`).
5. **Theorems `\label{sqpc}`, `\label{l3}`, `\label{tn1}` (lines 811–896)**: simplicity, equation
   `\eqref{ng}`, and two-generation fail for `d > 1` (`powerMulQ_d_gt_one_counterexample`).
6. **Section 4 Example 2 (lines 1029–1037)**: the printed left-circulant first row copies the
   `m = 3` entry `1` at index `3` instead of index `5` (`exConst2_matrix_row0_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2112_05516

open Quasigroup (Subquasigroup)

/-! ### 1. Wall's Bound Without Properness (`\label{sq11}`) -/

/-- Counterexample showing Proposition `\label{sq11}` (`|W| ≤ |Q| / 2`) fails when `W ≠ ⊤` is
omitted: on the 4-element simple quasigroup `Quasigroup.SimpleQuasigroup4`, `W = ⊤` has
`2 * (W : Set _).ncard = 8 > 4`. -/
theorem wall_bound_false_without_proper :
    ∃ (W : Subquasigroup Quasigroup.SimpleQuasigroup4),
      ¬ (2 * (W : Set Quasigroup.SimpleQuasigroup4).ncard ≤
        Fintype.card Quasigroup.SimpleQuasigroup4) := by
  refine ⟨⊤, ?_⟩
  simp only [Subquasigroup.coe_top, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcard : Fintype.card Quasigroup.SimpleQuasigroup4 = 4 := Fintype.card_fin 4
  omega

/-! ### 2. Incompleteness of Nonempty Runs of Algorithm 1 (`\label{subqgalgo}`) -/

/-- Order-8 quasigroup structure on `Fin 8` where `{0, 1, 2, 3}` and `{4, 5, 6, 7}` are each
4-element subquasigroups (`(x + y + 1) mod 4` shifted by block) and `{3, 7}` is an order-2
subquasigroup straddling both blocks. -/
@[instance_reducible] def algoIncompleteQuasigroup8 : Quasigroup (Fin 8) where
  mul x y :=
    ⟨(if (x.1 < 4) = (y.1 < 4) then 0 else 4) + (x.1 + y.1 + 1) % 4, by
      split_ifs <;> omega⟩
  ldiv x y :=
    ⟨(if (x.1 < 4) = (y.1 < 4) then 0 else 4) + (y.1 + 7 - x.1 % 4) % 4, by
      split_ifs <;> omega⟩
  rdiv x y :=
    ⟨(if (x.1 < 4) = (y.1 < 4) then 0 else 4) + (x.1 + 7 - y.1 % 4) % 4, by
      split_ifs <;> omega⟩
  mul_ldiv_cancel := by decide
  ldiv_mul_cancel := by decide
  rdiv_mul_cancel := by decide
  mul_rdiv_cancel := by decide

/-- On `(Fin 8, algoIncompleteQuasigroup8)`, `findSubquasigroupsAlgo` returns a nonempty list
yet omits the genuine proper nonempty subquasigroup `{3, 7}` (since `3` enters `Sigma` during
`i = 0`'s inner scan and `7` enters `Sigma` during `i = 4`'s inner scan). -/
theorem findSubquasigroupsAlgo_incomplete_order8 :
    let _ : Quasigroup (Fin 8) := algoIncompleteQuasigroup8
    (findSubquasigroupsAlgo (Fin 8)).Nonempty ∧
    ∃ W : Finset (Fin 8),
      Quasigroup.IsSubquasigroup₀ (W : Set (Fin 8)) ∧
      W.Nonempty ∧
      (W : Set (Fin 8)) ≠ Set.univ ∧
      W ∉ findSubquasigroupsAlgo (Fin 8) := by
  dsimp only
  let _ : Quasigroup (Fin 8) := algoIncompleteQuasigroup8
  let W37 : Finset (Fin 8) := {3, 7}
  let W0123 : Finset (Fin 8) := {0, 1, 2, 3}
  refine ⟨⟨W0123, by decide⟩, W37, ?_, ⟨3, by decide⟩, ?_, by decide⟩
  · refine Quasigroup.isSubquasigroup₀_of_finite_mul_mem ?_
    intro x y hx hy
    simp only [W37, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · intro huniv
    have hmem : (0 : Fin 8) ∈ (W37 : Set (Fin 8)) := huniv ▸ Set.mem_univ (0 : Fin 8)
    revert hmem; decide

/-! ### 3. Section 3 Order-5 Diagonal Table Is Not a Latin Square -/

/-- The 5×5 multiplication table displayed in Section 3 (lines 598–608, 0-indexed on `Fin 5`). -/
def section3Order5Table : Fin 5 → Fin 5 → Fin 5 := ![
  ![1, 2, 0, 3, 4],
  ![3, 4, 2, 1, 0],
  ![4, 0, 3, 1, 2],
  ![0, 1, 4, 2, 3],
  ![2, 3, 1, 4, 0]]

/-- Column 3 (`4` in 1-based indexing) and column 4 (`5` in 1-based indexing) of
`section3Order5Table` repeat entries, so it is not a Latin square or quasigroup. -/
theorem section3_order5_table_not_quasigroup :
    ¬ Function.Injective (fun i : Fin 5 ↦ section3Order5Table i 3) ∧
    ¬ Function.Injective (fun i : Fin 5 ↦ section3Order5Table i 4) ∧
    ¬ ∃ inst : Quasigroup (Fin 5),
      ∀ i j : Fin 5, @Mul.mul _ inst.toMul i j = section3Order5Table i j := by
  refine ⟨(fun h ↦ by
      have heq : (1 : Fin 5) = 2 := h (rfl : section3Order5Table 1 3 = section3Order5Table 2 3)
      exact absurd heq (by decide)),
    (fun h ↦ by
      have heq : (1 : Fin 5) = 4 := h (rfl : section3Order5Table 1 4 = section3Order5Table 4 4)
      exact absurd heq (by decide)), ?_⟩
  rintro ⟨inst, htab⟩
  have h1 := htab 1 3; have h2 := htab 2 3
  have heq : (1 : Fin 5) = 2 := @Quasigroup.mul_right_cancel _ inst _ _ _ (h1.trans h2.symm)
  exact absurd heq (by decide)

/-! ### 4. Sufficiency Counterexample to Theorem `\label{sqpc4}` -/

/-- Over `ZMod 5` (`p = 5, r = 1`), `m = 3` and `d = 3` satisfy `m ≡ d * 5 ^ 0 [MOD 4]` with
`Nat.Coprime m 4` and `Nat.Coprime d 4`, yet `PowerMulQ (ZMod 5) 1 2 1 3 3` is not affine (`d` is
not congruent to a power of `5` modulo `4`). -/
theorem sqpc4_sufficiency_counterexample :
    Nat.Coprime 3 (Fintype.card (ZMod 5) - 1) ∧
    (∃ l < 1, 3 ≡ 3 * 5 ^ l [MOD Fintype.card (ZMod 5) - 1]) ∧
    ¬ Quasigroup.IsTQuasigroup (PowerMulQ (ZMod 5) 1 2 1 3 3) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [ZMod.card 5]
  refine ⟨by decide, ⟨0, Nat.one_pos, by decide⟩, fun hT ↦ ?_⟩
  obtain ⟨_, ⟨l₂, hl₂, hd⟩⟩ := PowerMulQ.isTQuasigroup_imp_pow_p_both (K := ZMod 5)
    (α := (1 : ZMod 5)) (β := (2 : ZMod 5)) (c := (1 : ZMod 5)) (m := 3) (d := 3)
    5 1 (ZMod.card 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hT
  rw [ZMod.card 5] at hd
  interval_cases l₂
  revert hd; decide

/-! ### 5. Counterexample to `\label{sqpc}`, `\label{l3}`, and `\label{tn1}` for `d > 1` -/

/-- Concrete 4-element field `𝔽₄ = 𝔽₂[a] / (a^2 + a + 1)` represented by `Bool` coordinates
`(c₀, c₁)`. -/
@[ext] structure F4 where
  /-- Constant coefficient in `𝔽₂`. -/
  c₀ : Bool
  /-- Linear coefficient of `a` in `𝔽₂`. -/
  c₁ : Bool
  deriving DecidableEq

namespace F4

instance : Fintype F4 :=
  Fintype.ofEquiv (Bool × Bool)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.c₀, x.c₁), fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem card_eq_four : Fintype.card F4 = 4 :=
  (Fintype.card_congr ⟨fun x ↦ (x.c₀, x.c₁), fun p ↦ ⟨p.1, p.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (by decide)

/-- Distinguished generator `a` of `𝔽₄ˣ` satisfying `a ^ 2 + a + 1 = 0`. -/
def a : F4 := ⟨false, true⟩

instance : Zero F4 := ⟨⟨false, false⟩⟩
instance : One F4 := ⟨⟨true, false⟩⟩
instance : Add F4 := ⟨fun x y ↦ ⟨x.c₀ ^^ y.c₀, x.c₁ ^^ y.c₁⟩⟩
instance : Neg F4 := ⟨fun x ↦ x⟩
instance : Mul F4 := ⟨fun x y ↦
  ⟨(x.c₀ && y.c₀) ^^ (x.c₁ && y.c₁),
   (x.c₀ && y.c₁) ^^ (x.c₁ && y.c₀) ^^ (x.c₁ && y.c₁)⟩⟩
instance : Inv F4 := ⟨fun x ↦
  if x = ⟨false, false⟩ then ⟨false, false⟩
  else if x = ⟨true, false⟩ then ⟨true, false⟩
  else if x = ⟨false, true⟩ then ⟨true, true⟩
  else ⟨false, true⟩⟩

instance instField : Field F4 :=
  Field.ofMinimalAxioms F4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ⟨⟨false, false⟩, ⟨true, false⟩, by decide⟩

theorem a_ne_zero : a ≠ 0 := by decide

theorem a_generates_units : Subgroup.zpowers (Units.mk0 a a_ne_zero) = ⊤ := by
  rw [eq_top_iff]; intro u _
  rcases u with ⟨⟨c₀, c₁⟩, inv, hval_inv, hinv_val⟩
  cases c₀ <;> cases c₁
  · cases hval_inv
  · exact ⟨1, Units.ext
      (show ((Units.mk0 a a_ne_zero ^ (1 : ℤ) : F4ˣ) : F4) = ⟨false, true⟩ from by decide)⟩
  · exact ⟨0, Units.ext
      (show ((Units.mk0 a a_ne_zero ^ (0 : ℤ) : F4ˣ) : F4) = ⟨true, false⟩ from by decide)⟩
  · exact ⟨2, Units.ext
      (show ((Units.mk0 a a_ne_zero ^ (2 : ℤ) : F4ˣ) : F4) = ⟨true, true⟩ from by decide)⟩

end F4

/-- Counterexample showing Theorems `\label{sqpc}`, `\label{l3}` (`\eqref{ng}`), and `\label{tn1}`
fail when `d > 1`: on `PowerMulQ F4 F4.a F4.a 1 2 2` (`x * y = a * x ^ 2 + a * y ^ 2 + 1`),
`β = a` generates `𝔽₄ˣ` and `0 < m, d < 3` are coprime to `3`, yet `{⟨1⟩, ⟨a⟩}` is a proper
subquasigroup of cardinality `2` (so `Q` is neither simple nor 2-generated) and `\eqref{ng}` fails
for `x = ⟨1⟩, y = ⟨a⟩`. -/
theorem powerMulQ_d_gt_one_counterexample :
    let _ : Quasigroup (PowerMulQ F4 F4.a F4.a 1 2 2) :=
      PowerMulQ.toQuasigroup F4.a_ne_zero F4.a_ne_zero (by decide) (by decide)
        (by rw [F4.card_eq_four]; decide) (by rw [F4.card_eq_four]; decide)
    Subgroup.zpowers (Units.mk0 F4.a F4.a_ne_zero) = ⊤ ∧
    ¬ Quasigroup.IsSimple (PowerMulQ F4 F4.a F4.a 1 2 2) ∧
    Subquasigroup.subquasigroupClosure ({PowerMulQ.of 1, PowerMulQ.of F4.a} :
      Set (PowerMulQ F4 F4.a F4.a 1 2 2)) ≠ ⊤ ∧
    F4.a * (1 : F4) ^ 2 + (F4.a - 1) * F4.a ^ 2 + 1 ≠ 0 := by
  dsimp only
  let _ : Quasigroup (PowerMulQ F4 F4.a F4.a 1 2 2) :=
    PowerMulQ.toQuasigroup F4.a_ne_zero F4.a_ne_zero (by decide) (by decide)
      (by rw [F4.card_eq_four]; decide) (by rw [F4.card_eq_four]; decide)
  let S : Set (PowerMulQ F4 F4.a F4.a 1 2 2) := {PowerMulQ.of 1, PowerMulQ.of F4.a}
  have hmul : ∀ ⦃x y : PowerMulQ F4 F4.a F4.a 1 2 2⦄, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      [exact Or.inl (by decide); exact Or.inr (by decide);
       exact Or.inr (by decide); exact Or.inl (by decide)]
  let W : Subquasigroup (PowerMulQ F4 F4.a F4.a 1 2 2) := Subquasigroup.ofFiniteMulMem hmul
  have hW_ncard : (W : Set (PowerMulQ F4 F4.a F4.a 1 2 2)).ncard = 2 := by
    rw [Subquasigroup.coe_ofFiniteMulMem]
    exact Set.ncard_pair (by decide)
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
    have hmem : (PowerMulQ.of 0 : PowerMulQ F4 F4.a F4.a 1 2 2) ∈ S := by
      have hW0 : (PowerMulQ.of 0 : PowerMulQ F4 F4.a F4.a 1 2 2) ∈ (W : Set _) := by
        rw [htop]; exact Subquasigroup.mem_top _
      rwa [Subquasigroup.coe_ofFiniteMulMem] at hW0
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h01 | h0a
    · exact absurd h01 (by decide)
    · exact absurd h0a (by decide)
  refine ⟨F4.a_generates_units, ?_, fun hcl ↦ hW_ne_top (top_unique ?_), by decide⟩
  · exact (Quasigroup.exists_subquasigroup_card_four_iff_not_isSimple
      (by simp)).mp ⟨W, by omega, by omega⟩
  · exact hcl ▸ Subquasigroup.subquasigroupClosure_minimal (by
      change S ⊆ (W : Set _); rw [Subquasigroup.coe_ofFiniteMulMem])

/-! ### 6. Section 4 Example 2 Left-Circulant First Row Typo -/

/-- Re-export of the Example 2 (`m = 5, c = a ^ 2, β = a`) left-circulant matrix discrepancy:
the true `(0, 5)` entry for `X ^ 5 - X + a ^ 2 + 1` is `1` rather than `0`. -/
theorem exConst2_matrix_row0_discrepancy :
    Matrix.leftCirculant (Polynomial.circulantCoeffMod 7
      (Polynomial.X ^ 5 - Polynomial.X + Polynomial.C ((F8.a ^ 2) / (1 - F8.a)))) 0 5 ≠
      ![F8.a ^ 2 + 1, 1, 0, 1, 0, 0, 0] 5 :=
  exConst2_properties.2.2.2.1

end Papers.arxiv_2112_05516
