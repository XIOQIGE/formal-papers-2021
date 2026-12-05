module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "Zero-sum constants related to the Jacobi symbol", arXiv:2111.14477,
   https://arxiv.org/abs/2111.14477. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14477.ConsecAlt

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Section 1 Remark and Section 6 Concluding Remarks (`arXiv:2111.14477v3`)

This module formalizes the Section 1 coincidence remark comparing `S(n)`, `L(n; p)`, and `U(n)`,
together with the Section 6 concluding remarks of `arXiv:2111.14477v3`: small-prime sharpness at
`n = 15` showing that `7 ≤ p` cannot be dropped in `dsn`, and the coincidence of weighted constants
for intermediate weight sets `A` sandwiched between `S(n)` or `L(n; p)` and `U(n)`, under standard
Lean axioms.

## Main declarations

- **Section 1 coincidence remark (`main.tex:99-101`)**: `intro_coincidence_remark`.
- **Small-prime sharpness at `n = 15` (`main.tex:596`)**: `n15_sharpness`.
- **Sandwiched weight-set coincidence (`main.tex:598`)**: `sandwiched_weight_coincidence`.
- **Non-vacuity witness**: `concluding_remarks_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Section 1 Remark (`main.tex:99-101`): `intro_coincidence_remark`.
- Section 6 (`main.tex:596`): `n15_sharpness`.
- Section 6 (`main.tex:598`): `sandwiched_weight_coincidence`.
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators ArithmeticFunction.Omega NumberTheorySymbols

/-! ### 1. Coincidence of `S(n)`, `L(n; p)`, and `U(n)` Constants (`main.tex:99-101`) -/

/-- Coincidence remark (`main.tex:99-101`): for odd squarefree `n` whose prime divisors are all
`≥ 7`, `S(n)` (when `n` is not prime) and `L(n; p)` (when `Ω(n) ≠ 2`) have the same weighted
Davenport and consecutive zero-sum constants as `U(n)`. -/
theorem intro_coincidence_remark {n : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) :
    (¬ n.Prime →
      Module.weightedDavenport (ZMod n) (ZMod n) (jacobiKernel n) =
        Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiKernel n) =
        Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1)) ∧
    (∀ p ∈ n.primeFactors, Ω n ≠ 2 →
      Module.weightedDavenport (ZMod n) (ZMod n) (jacobiAltKernel n p) =
        Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) (jacobiAltKernel n p) =
        Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1)) := by
  refine ⟨fun hnp ↦ ?_, fun p hp hΩ ↦ ?_⟩
  · exact ⟨((dsn hn hsq).2 hnp hp7).trans (un hn).1.symm,
      ((csn hn hsq).2 hnp hp7).trans (un hn).2.symm⟩
  · exact ⟨(ld hsq hp hp7 hΩ).trans (un hn).1.symm,
      (lc hsq hp hp7 hΩ).trans (un hn).2.symm⟩

/-! ### 2. Small-Prime Sharpness at `n = 15` (`main.tex:596`) -/

private lemma zmod3_unitPowSet_two_eq :
    ∀ u : (ZMod 3)ˣ, (u : ZMod 3) ∈ ZMod.unitPowSet 3 2 ↔ (u : ZMod 3) = 1 := fun u ↦ by
  have h1 : ∀ x : ZMod 3, (x = 1 ∨ x = 2) → (x = 1 ↔ ∃ y : ZMod 3, y ≠ 0 ∧ y ^ 2 = x) := by
    decide
  have hne0 : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 :=
    (by decide : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2) u u.ne_zero
  constructor
  · rintro ⟨v, hv⟩
    exact (h1 _ hne0).mp (by exact (h1 _ hne0).mpr ⟨v, v.ne_zero, hv⟩) |> fun _ ↦
      (h1 _ hne0).mpr ⟨v, v.ne_zero, hv⟩
  · intro heq
    rw [heq]; exact ZMod.one_mem_unitPowSet 3 2

private lemma zmod5_unitPowSet_two_eq :
    ∀ u : (ZMod 5)ˣ, (u : ZMod 5) ∈ ZMod.unitPowSet 5 2 ↔
      (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4 := fun u ↦ by
  have h1 : ∀ x : ZMod 5, x ≠ 0 →
      (x = 1 ∨ x = 4 ↔ ∃ y : ZMod 5, y ≠ 0 ∧ y ^ 2 = x) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · rintro ⟨v, hv⟩
    exact (h1 _ u.ne_zero).mpr ⟨v, v.ne_zero, hv⟩
  · intro heq
    rcases (h1 _ u.ne_zero).mp heq with ⟨y, hy, hy2⟩
    exact ⟨(isUnit_iff_ne_zero.mpr hy).unit, by simpa [IsUnit.unit_spec] using hy2⟩

/-- Sharpness remark at `n = 15` (`main.tex:596`): `S(15) = {1, 2, 4, 8}`, the sequence `[1, 1, 1]`
over `ZMod 15` has no `S(15)`-weighted zero-sum subsequence, `4 ≤ D_{S(15)}(15)`, and
`Ω 15 + 1 < D_{S(15)}(15)`. -/
theorem n15_sharpness :
    jacobiKernel 15 = ({(1 : ZMod 15), 2, 4, 8} : Set (ZMod 15)) ∧
      ¬ ([1, 1, 1] : List (ZMod 15)).HasWeightedZeroSumSubseq (jacobiKernel 15) ∧
      4 ≤ Module.weightedDavenport (ZMod 15) (ZMod 15) (jacobiKernel 15) ∧
      Ω 15 + 1 < Module.weightedDavenport (ZMod 15) (ZMod 15) (jacobiKernel 15) := by
  have hker : jacobiKernel 15 = ({(1 : ZMod 15), 2, 4, 8} : Set (ZMod 15)) := by
    have h3 : Nat.Prime 3 := by decide
    have h5 : Nat.Prime 5 := by decide
    have h15_3 : ∀ u : (ZMod 15)ˣ,
        J((u : ZMod 15).val | 3) = 1 ∨ J((u : ZMod 15).val | 3) = -1 := fun u ↦ by
      have hcop : ((u : ZMod 15).val : ℤ).gcd ((3 : ℕ) : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right (by decide)
      exact jacobiSym.eq_one_or_neg_one hcop
    have h15_5 : ∀ u : (ZMod 15)ˣ,
        J((u : ZMod 15).val | 5) = 1 ∨ J((u : ZMod 15).val | 5) = -1 := fun u ↦ by
      have hcop : ((u : ZMod 15).val : ℤ).gcd ((5 : ℕ) : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right (by decide)
      exact jacobiSym.eq_one_or_neg_one hcop
    have h3_iff : ∀ u : (ZMod 15)ˣ,
        J((u : ZMod 15).val | 3) = 1 ↔
          ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) (u : ZMod 15) = 1 :=
      fun u ↦ by
        let u₃ : (ZMod 3)ˣ := ZMod.unitsMap (by decide : 3 ∣ 15) u
        have hu₃ :
            (u₃ : ZMod 3) = ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) (u : ZMod 15) := by
          simp [u₃, ZMod.unitsMap_def]
        rw [← jacobiSym_castHom_eq (by decide : 3 ∣ 15) (u : ZMod 15), ← hu₃,
          ← coe_mem_jacobiKernel_iff u₃, jacobiKernel_prime h3]
        exact zmod3_unitPowSet_two_eq u₃
    have h5_iff : ∀ u : (ZMod 15)ˣ,
        J((u : ZMod 15).val | 5) = 1 ↔
          ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) (u : ZMod 15) = 1 ∨
          ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) (u : ZMod 15) = 4 := fun u ↦ by
      let u₅ : (ZMod 5)ˣ := ZMod.unitsMap (by decide : 5 ∣ 15) u
      have hu₅ : (u₅ : ZMod 5) = ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) (u : ZMod 15) := by
        simp [u₅, ZMod.unitsMap_def]
      rw [← jacobiSym_castHom_eq (by decide : 5 ∣ 15) (u : ZMod 15), ← hu₅,
        ← coe_mem_jacobiKernel_iff u₅, jacobiKernel_prime h5]
      exact zmod5_unitPowSet_two_eq u₅
    have hdec : ∀ x : ZMod 15, (x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8) ↔
        (IsUnit x ∧ ((ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) x = 1) ↔
          (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) x = 1 ∨
            ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) x = 4))) := by
      decide
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases mem_jacobiKernel_iff.mp hx with ⟨u, rfl, hu⟩
      have hmul :=
        jacobiSym_mul_of_eq (rfl : 3 * 5 = 15) (by decide) (by decide) (u : ZMod 15).val
      rw [hu] at hmul
      have heq_sign : J((u : ZMod 15).val | 3) = 1 ↔ J((u : ZMod 15).val | 5) = 1 := by
        rcases h15_3 u with h3p | h3n <;> rcases h15_5 u with h5p | h5n
        · rw [h3p, h5p]
        · rw [h3p, h5n] at hmul; norm_num at hmul
        · rw [h3n, h5p] at hmul; norm_num at hmul
        · rw [h3n, h5n]
      rw [h3_iff, h5_iff] at heq_sign
      exact (hdec (u : ZMod 15)).mpr ⟨u.isUnit, heq_sign⟩
    · intro hx
      rcases (hdec x).mp hx with ⟨⟨u, rfl⟩, heq_sign⟩
      rw [coe_mem_jacobiKernel_iff,
        jacobiSym_mul_of_eq (rfl : 3 * 5 = 15) (by decide) (by decide) (u : ZMod 15).val]
      rw [← h3_iff, ← h5_iff] at heq_sign
      rcases h15_3 u with h3p | h3n <;> rcases h15_5 u with h5p | h5n
      · rw [h3p, h5p, mul_one]
      · exact absurd (heq_sign.mp h3p) (by rw [h5n]; omega)
      · exact absurd (heq_sign.mpr h5p) (by rw [h3n]; omega)
      · rw [h3n, h5n]; norm_num
  have hno : ¬ ([1, 1, 1] : List (ZMod 15)).HasWeightedZeroSumSubseq (jacobiKernel 15) := by
    rw [hker]
    rintro ⟨T, hTne, hTsub, hTwzs⟩
    have hlen_le : T.length ≤ 3 := hTsub.length_le
    have hlen_pos : 0 < T.length := List.length_pos_of_ne_nil hTne
    have hT_eq : ∀ x ∈ T, x = (1 : ZMod 15) := fun x hx ↦ by
      have hm := hTsub.subset hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> rfl
    have h1 : ∀ a ∈ ({(1 : ZMod 15), 2, 4, 8} : Set (ZMod 15)), a ≠ 0 := by decide
    have h2 : ∀ a ∈ ({(1 : ZMod 15), 2, 4, 8} : Set (ZMod 15)),
        ∀ b ∈ ({(1 : ZMod 15), 2, 4, 8} : Set (ZMod 15)), a + b ≠ 0 := by decide
    have h3 : ∀ a ∈ ({(1 : ZMod 15), 2, 4, 8} : Set (ZMod 15)),
        ∀ b ∈ ({(1 : ZMod 15), 2, 4, 8} : Set (ZMod 15)),
        ∀ c ∈ ({(1 : ZMod 15), 2, 4, 8} : Set (ZMod 15)), a + b + c ≠ 0 := by decide
    rcases T with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩
    · exact hTne rfl
    · rw [List.isWeightedZeroSum_singleton] at hTwzs
      rcases hTwzs with ⟨a, ha, hsum⟩
      have hx1 : x₁ = 1 := hT_eq x₁ (by simp)
      rw [hx1, smul_eq_mul, mul_one] at hsum
      exact h1 a ha hsum
    · rw [List.isWeightedZeroSum_pair] at hTwzs
      rcases hTwzs with ⟨a, ha, b, hb, hsum⟩
      have hx1 : x₁ = 1 := hT_eq x₁ (by simp)
      have hx2 : x₂ = 1 := hT_eq x₂ (by simp)
      rw [hx1, hx2, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hsum
      exact h2 a ha b hb hsum
    · rw [List.isWeightedZeroSum_triple] at hTwzs
      rcases hTwzs with ⟨a, ha, b, hb, c, hc, hsum⟩
      have hx1 : x₁ = 1 := hT_eq x₁ (by simp)
      have hx2 : x₂ = 1 := hT_eq x₂ (by simp)
      have hx3 : x₃ = 1 := hT_eq x₃ (by simp)
      rw [hx1, hx2, hx3, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        mul_one] at hsum
      exact h3 a ha b hb c hc hsum
    · simp only [List.length_cons] at hlen_le; omega
  have h4 : 4 ≤ Module.weightedDavenport (ZMod 15) (ZMod 15) (jacobiKernel 15) := by
    have hlt := (Module.lt_weightedDavenport_iff (R := ZMod 15) (M := ZMod 15)
      (jacobiKernel_nonempty 15)).mpr ⟨[1, 1, 1], rfl, hno⟩
    simp only [List.length_cons, List.length_nil] at hlt
    omega
  have hΩ15 : Ω 15 = 2 := by
    have h15 : (15 : ℕ) = 3 * 5 := rfl
    rw [h15, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide)]
  exact ⟨hker, hno, h4, by omega⟩

/-! ### 3. Sandwiched Weight-Set Coincidence (`main.tex:598`) -/

/-- Sandwiched weight-set remark (`main.tex:598`): for odd squarefree `n` whose prime divisors are
all `≥ 7`, any weight set `A` with `S(n) ⊆ A ⊆ U(n)` (for non-prime `n`) or `L(n; p) ⊆ A ⊆ U(n)`
(for `Ω(n) ≠ 2`) has the same weighted Davenport and consecutive zero-sum constants as `U(n)`. -/
theorem sandwiched_weight_coincidence {n : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) {A : Set (ZMod n)} :
    (¬ n.Prime → jacobiKernel n ⊆ A → A ⊆ ZMod.unitPowSet n 1 →
      Module.weightedDavenport (ZMod n) (ZMod n) A =
        Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) A =
        Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1)) ∧
    (∀ p ∈ n.primeFactors, Ω n ≠ 2 → jacobiAltKernel n p ⊆ A → A ⊆ ZMod.unitPowSet n 1 →
      Module.weightedDavenport (ZMod n) (ZMod n) A =
        Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) A =
        Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1)) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  refine ⟨fun hnp hSA hAU ↦ ?_, fun p hp hΩ hLA hAU ↦ ?_⟩
  · have hA : A.Nonempty := (jacobiKernel_nonempty n).mono hSA
    obtain ⟨hD, hC⟩ := (intro_coincidence_remark hn hsq hp7).1 hnp
    exact ⟨le_antisymm
      ((Module.weightedDavenport_antitone (ZMod n) (ZMod n)
        (jacobiKernel_nonempty n) hSA).trans_eq hD)
      (Module.weightedDavenport_antitone (ZMod n) (ZMod n) hA hAU),
      le_antisymm
      ((Module.weightedConsecZeroSum_antitone (ZMod n) (ZMod n)
        (jacobiKernel_nonempty n) hSA).trans_eq hC)
      (Module.weightedConsecZeroSum_antitone (ZMod n) (ZMod n) hA hAU)⟩
  · have hL : (jacobiAltKernel n p).Nonempty :=
      jacobiAltKernel_nonempty (Nat.dvd_of_mem_primeFactors hp)
    have hA : A.Nonempty := hL.mono hLA
    obtain ⟨hD, hC⟩ := (intro_coincidence_remark hn hsq hp7).2 p hp hΩ
    exact ⟨le_antisymm
      ((Module.weightedDavenport_antitone (ZMod n) (ZMod n) hL hLA).trans_eq hD)
      (Module.weightedDavenport_antitone (ZMod n) (ZMod n) hA hAU),
      le_antisymm
      ((Module.weightedConsecZeroSum_antitone (ZMod n) (ZMod n) hL hLA).trans_eq hC)
      (Module.weightedConsecZeroSum_antitone (ZMod n) (ZMod n) hA hAU)⟩

/-! ### 4. Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness inhabiting `intro_coincidence_remark` and
`sandwiched_weight_coincidence` at `n = 1001`, `p = 7`, and `A = S(1001) ∪ L(1001; 7)`. -/
theorem concluding_remarks_nonvacuity_witness :
    let A : Set (ZMod 1001) := jacobiKernel 1001 ∪ jacobiAltKernel 1001 7
    Odd 1001 ∧ Squarefree 1001 ∧ ¬ (1001 : ℕ).Prime ∧
      (∀ p ∈ (1001 : ℕ).primeFactors, 7 ≤ p) ∧ 7 ∈ (1001 : ℕ).primeFactors ∧
      Ω (1001 : ℕ) ≠ 2 ∧ jacobiKernel 1001 ⊆ A ∧ jacobiAltKernel 1001 7 ⊆ A ∧
      A ⊆ ZMod.unitPowSet 1001 1 ∧
      Module.weightedDavenport (ZMod 1001) (ZMod 1001) A = 4 ∧
      Module.weightedConsecZeroSum (ZMod 1001) (ZMod 1001) A = 8 := by
  intro A
  obtain ⟨hsq, h7_mem, hp7, hΩne2, hD, hC⟩ := ld_lc_nonvacuity_witness.2.1
  have hodd : Odd 1001 := by decide
  have hnp : ¬ (1001 : ℕ).Prime :=
    fun h ↦ absurd (h.eq_one_or_self_of_dvd 7 (by decide)) (by decide)
  have hAU : A ⊆ ZMod.unitPowSet 1001 1 := Set.union_subset
    (jacobiKernel_subset_unitPowSet_one 1001) (jacobiAltKernel_subset_unitPowSet_one 1001 7)
  have hcoin := (sandwiched_weight_coincidence hodd hsq hp7).2 7 h7_mem hΩne2
    Set.subset_union_right hAU
  have hL := (intro_coincidence_remark hodd hsq hp7).2 7 h7_mem hΩne2
  exact ⟨hodd, hsq, hnp, hp7, h7_mem, hΩne2, Set.subset_union_left, Set.subset_union_right,
    hAU, hcoin.1.trans (hL.1.symm.trans hD), hcoin.2.trans (hL.2.symm.trans hC)⟩

end Papers.arxiv_2111_14477

end
