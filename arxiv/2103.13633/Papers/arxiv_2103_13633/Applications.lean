module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziling Heng, Dexiang Li, Jiao Du, Fuling
   Chen, "A family of projective two-weight linear codes", arXiv:2103.13633 (v1),
   https://arxiv.org/abs/2103.13633. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TwoWeightGraph
public import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme
public import Papers.arxiv_2103_13633.Defs

import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2103_13633.CharacterSums
import Papers.arxiv_2103_13633.CodeWeights
import Papers.arxiv_2103_13633.WeightDistribution
import Papers.arxiv_2103_13633.DualParameters

/-!
# Strongly Regular Graphs, Minimality, and Table 1 Parameter Realizations

Formalizes Sections 4 and 5 and Table 1 of Heng, Li, Du, and Chen (`arXiv:2103.13633v1`):

1. **Strongly regular code graphs (Section 4, `main.tex:585-598`)**:
   for `ringChar K = 2`, `0 < s`, `Module.finrank K E = 2 * s`, and `c ≠ 0`, `traceCode K E s c`
   is a projective `[q^{s-1}(q^s + 1), 2s]` code (two-weight for `1 < s`,
   one-weight `[q + 1, 2, q]_q` for `s = 1`) whose Calderbank–Kantor code graph
   `(traceCodeGenMatrix K E hm c).codeGraph` is strongly regular with parameters
   `N = q^{2s}`, `K = q^{s-1}(q^s + 1)(q - 1)`, `λ = q^{s-1}(2q - 3 + q^{s-1}(q - 1)^2)`,
   `μ = (q - 1)q^{s-1}(q^s - q^{s-1} + 1)`, and connected.
2. **Minimality and Massey secret-sharing access structures (Section 5)**:
   verifies the Ashikhmin–Barg condition `(q - 1) * w_max < q * w_min` for `3 ≤ s` in all three
   parameter regimes (`c = 0`, `c ≠ 0` with even `q`, and `c ≠ 0` with odd `q`), establishing
   `(traceCode K E s c).IsMinimalCode 1` via
   `TauCeti.LinearCode.isMinimalCode_one_of_card_mul_minDist_gt`.
3. **Table 1 concrete parameter witnesses (`main.tex:536-552`)**:
   constructs explicit finite-field extension witnesses `E / K` via `GaloisField` and
   `IntermediateField.frobeniusPow` realizing all eight parameter rows `[n, k, d]_q` of Table 1
   (noting that Row 5 has length `4^(2-1)(4^2 + 1) = 68 ≠ 64`, proved in
   `table1_row5_quaternary_length_ne_64` and `table1_row5_quaternary_68_4_48`):
   `[5, 4, 2]_2`, `[27, 6, 12]_2`, `[51, 4, 36]_4`, `[5, 2, 4]_4`, `[68, 4, 48]_4`, `[9, 2, 8]_8`,
   `[10, 2, 8]_9`, and `[30, 4, 18]_3`.

## Main declarations

* `Papers.arxiv_2103_13633.isSRGWith_codeGraph_traceCode`,
  `Papers.arxiv_2103_13633.connected_codeGraph_traceCode`.
* `Papers.arxiv_2103_13633.isMinimalCode_traceCode_of_zero`,
  `Papers.arxiv_2103_13633.isMinimalCode_traceCode_of_ne_zero_of_charTwo`,
  `Papers.arxiv_2103_13633.isMinimalCode_traceCode_of_ne_zero_of_odd`,
  `Papers.arxiv_2103_13633.isMinimalCode_traceCode`.
* `Papers.arxiv_2103_13633.table1_row1_binary_5_4_2`,
  `Papers.arxiv_2103_13633.table1_row2_binary_27_6_12`,
  `Papers.arxiv_2103_13633.table1_row3_quaternary_51_4_36`,
  `Papers.arxiv_2103_13633.table1_row4_quaternary_5_2_4`,
  `Papers.arxiv_2103_13633.table1_row5_quaternary_length_ne_64`,
  `Papers.arxiv_2103_13633.table1_row5_quaternary_68_4_48`,
  `Papers.arxiv_2103_13633.table1_row6_octonary_9_2_8`,
  `Papers.arxiv_2103_13633.table1_row7_nonary_10_2_8`,
  `Papers.arxiv_2103_13633.table1_row8_ternary_30_4_18`.

## Source correspondence

* `main.tex` (`arXiv:2103.13633v1`):
  * Section 4 (`main.tex:585-598`): `isSRGWith_codeGraph_traceCode`,
    `connected_codeGraph_traceCode`.
  * Section 5 (`Summary and concluding remarks`): `isMinimalCode_traceCode_of_zero`,
    `isMinimalCode_traceCode_of_ne_zero_of_charTwo`, `isMinimalCode_traceCode_of_ne_zero_of_odd`,
    `isMinimalCode_traceCode`.
  * Table 1 (`main.tex:536-552`): `table1_row1_binary_5_4_2` through
    `table1_row8_ternary_30_4_18`.
-/

public section

namespace Papers.arxiv_2103_13633

open Finset Matrix PaperLib.InformationTheory.Cryptography TauCeti
open scoped BigOperators

/-! ### 1. Strongly Regular Graphs from Projective Two-Weight Codes (Section 4) -/

section StronglyRegular

private lemma mem_traceCode_hammingNorm_eq_of_ne_zero_of_charTwo {K E : Type*} [Field K]
    [Fintype K] [DecidableEq K] [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) [Fintype (DefiningCoord K E s c)]
    {x : DefiningCoord K E s c → K} (hx : x ∈ traceCode K E s c) (hx0 : x ≠ 0) :
    hammingNorm x = Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) ∨
      hammingNorm x =
        Fintype.card K ^ (2 * s - 2) * (Fintype.card K - 1) + Fintype.card K ^ (s - 1) := by
  have := Fintype.ofFinite E
  rw [mem_traceCode_iff] at hx
  obtain ⟨b, rfl⟩ := hx
  have hb0 : b ≠ 0 := fun h ↦ hx0 (by simp [h])
  have hwt := hammingNorm_traceCodeMap_of_ne_zero_of_charTwo hm hs hchar2 hc hb0
  split_ifs at hwt
  · exact Or.inl hwt
  · exact Or.inr hwt

/-- **Section 4**: for `ringChar K = 2`, `0 < s`, `Module.finrank K E = 2 * s`, and `c ≠ 0`,
the Calderbank–Kantor code graph of `traceCodeGenMatrix K E hm c` is strongly regular with
parameters
`N = q^{2s}`,
`K = q^{s-1}(q^s + 1)(q - 1)`,
`λ = q^{s-1}(2q - 3 + q^{s-1}(q - 1)^2)`,
`μ = (q - 1)q^{s-1}(q^s - q^{s-1} + 1)`. -/
theorem isSRGWith_codeGraph_traceCode {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0)
    [DecidableRel (traceCodeGenMatrix K E hm c).codeGraph.Adj] :
    let q := Fintype.card K
    (traceCodeGenMatrix K E hm c).codeGraph.IsSRGWith
      (q ^ (2 * s))
      (q ^ (s - 1) * (q ^ s + 1) * (q - 1))
      (q ^ (s - 1) * (2 * q - 3 + q ^ (s - 1) * (q - 1) ^ 2))
      ((q - 1) * q ^ (s - 1) * (q ^ s - q ^ (s - 1) + 1)) := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite (DefiningCoord K E s c)
  dsimp only
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have : Nonempty (DefiningCoord K E s c) :=
    Fintype.card_pos_iff.mp (by rw [card_definingCoord_of_ne_zero hm hs hc]; positivity)
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)
  have hw : ∀ x ∈ traceCode K E s c, x ≠ 0 → hammingNorm x = w₁ ∨ hammingNorm x = w₂ :=
    fun _ hx hx0 ↦ mem_traceCode_hammingNorm_eq_of_ne_zero_of_charTwo hm hs hchar2 hc hx hx0
  have hG := isGeneratorMatrix_traceCodeGenMatrix hm c
  have hli := linearIndependent_row_traceCodeGenMatrix_of_injective hm
    (traceCodeMap_injective_of_ne_zero hm hs hc)
  have hproj := isProjective_traceCode_of_ne_zero_of_charTwo hm hs hchar2 hc
  have hsrg := Matrix.isSRGWith_codeGraph hG hli hproj hw
  have hN : q ^ Fintype.card (Fin (2 * s)) = q ^ (2 * s) := by simp
  have hK : Fintype.card (DefiningCoord K E s c) * (q - 1) =
      q ^ (s - 1) * (q ^ s + 1) * (q - 1) := by
    rw [card_definingCoord_of_ne_zero hm hs hc]
  have hq2 : (2 : ℤ) ≤ (q : ℤ) := by omega
  have hqs_le : q ^ (s - 1) ≤ q ^ s := Nat.pow_le_pow_right hq.le (by omega)
  have hlam : Matrix.calderbankKantorLambda q (Fintype.card (DefiningCoord K E s c)) w₁ w₂ =
      q ^ (s - 1) * (2 * q - 3 + q ^ (s - 1) * (q - 1) ^ 2) := by
    have hcast := Matrix.coe_calderbankKantorLambda_of_twoWeight hG hli hproj hw
    rw [Matrix.calderbankKantorLambdaInt_def, card_definingCoord_of_ne_zero hm hs hc] at hcast
    change (Matrix.calderbankKantorLambda q (q ^ (s - 1) * (q ^ s + 1)) w₁ w₂ : ℤ) =
      ((q ^ (s - 1) * (q ^ s + 1) : ℕ) * ((q : ℤ) - 1)) ^ 2 +
        3 * ((q ^ (s - 1) * (q ^ s + 1) : ℕ) * ((q : ℤ) - 1)) -
        (q : ℤ) * ((q ^ (2 * s - 2) * (q - 1) : ℕ) +
          (q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) : ℕ)) -
        ((q ^ (s - 1) * (q ^ s + 1) : ℕ) * ((q : ℤ) - 1)) * (q : ℤ) *
          ((q ^ (2 * s - 2) * (q - 1) : ℕ) +
            (q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) : ℕ)) +
        (q : ℤ) ^ 2 * (q ^ (2 * s - 2) * (q - 1) : ℕ) *
          (q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) : ℕ) at hcast
    have hint : ((Matrix.calderbankKantorLambda q (q ^ (s - 1) * (q ^ s + 1)) w₁ w₂ : ℕ) : ℤ) =
        ((q ^ (s - 1) * (2 * q - 3 + q ^ (s - 1) * (q - 1) ^ 2) : ℕ) : ℤ) := by
      rw [hcast]
      zify [hq.le, (by omega : 3 ≤ 2 * q)]
      have hc_eq : (q : ℤ) ^ (2 * s - 2) = (q : ℤ) ^ (s - 1) * (q : ℤ) ^ (s - 1) := by
        rw [← pow_add]; congr 1; omega
      have hqs : (q : ℤ) * (q : ℤ) ^ (s - 1) = (q : ℤ) ^ s := by
        rw [← pow_succ']; congr 1; omega
      rw [hc_eq, ← hqs]
      ring
    rw [card_definingCoord_of_ne_zero hm hs hc]
    exact Nat.cast_injective hint
  have hmu : Matrix.calderbankKantorMu q (Fintype.card (DefiningCoord K E s c)) w₁ w₂ =
      (q - 1) * q ^ (s - 1) * (q ^ s - q ^ (s - 1) + 1) := by
    have hcast := Matrix.coe_calderbankKantorMu_of_twoWeight hG hli hproj hw
    rw [Matrix.calderbankKantorMuInt_def, card_definingCoord_of_ne_zero hm hs hc] at hcast
    change (Matrix.calderbankKantorMu q (q ^ (s - 1) * (q ^ s + 1)) w₁ w₂ : ℤ) =
      ((q ^ (s - 1) * (q ^ s + 1) : ℕ) * ((q : ℤ) - 1)) ^ 2 +
        (q ^ (s - 1) * (q ^ s + 1) : ℕ) * ((q : ℤ) - 1) -
        (q ^ (s - 1) * (q ^ s + 1) : ℕ) * ((q : ℤ) - 1) * (q : ℤ) *
          ((q ^ (2 * s - 2) * (q - 1) : ℕ) +
            (q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) : ℕ)) +
        (q : ℤ) ^ 2 * (q ^ (2 * s - 2) * (q - 1) : ℕ) *
          (q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) : ℕ) at hcast
    have hint : ((Matrix.calderbankKantorMu q (q ^ (s - 1) * (q ^ s + 1)) w₁ w₂ : ℕ) : ℤ) =
        (((q - 1) * q ^ (s - 1) * (q ^ s - q ^ (s - 1) + 1) : ℕ) : ℤ) := by
      rw [hcast]
      zify [hq.le, hqs_le]
      have hc_eq : (q : ℤ) ^ (2 * s - 2) = (q : ℤ) ^ (s - 1) * (q : ℤ) ^ (s - 1) := by
        rw [← pow_add]; congr 1; omega
      have hqs : (q : ℤ) * (q : ℤ) ^ (s - 1) = (q : ℤ) ^ s := by
        rw [← pow_succ']; congr 1; omega
      rw [hc_eq, ← hqs]
      ring
    rw [card_definingCoord_of_ne_zero hm hs hc]
    exact Nat.cast_injective hint
  rw [hN, hK, hlam, hmu] at hsrg
  exact hsrg

/-- **Section 4 (Connectedness)**: for `ringChar K = 2`, `0 < s`, `Module.finrank K E = 2 * s`,
and `c ≠ 0`, the strongly regular code graph `(traceCodeGenMatrix K E hm c).codeGraph` is
connected. -/
theorem connected_codeGraph_traceCode {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 0 < s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) :
    (traceCodeGenMatrix K E hm c).codeGraph.Connected := by
  classical
  have := Fintype.ofFinite K
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hsrg := isSRGWith_codeGraph_traceCode hm hs hchar2 hc
  dsimp only at hsrg
  have hμ_pos : 0 < (q - 1) * q ^ (s - 1) * (q ^ s - q ^ (s - 1) + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hq) (Nat.pow_pos (by omega))) (Nat.succ_pos _)
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · by_cases hadj : (traceCodeGenMatrix K E hm c).codeGraph.Adj u v
    · exact hadj.reachable
    · have hcard := hsrg.of_not_adj huv hadj
      obtain ⟨w, hw⟩ := Fintype.card_pos_iff.mp (hcard ▸ hμ_pos)
      rw [SimpleGraph.mem_commonNeighbors] at hw
      exact hw.1.reachable.trans hw.2.symm.reachable

end StronglyRegular

/-! ### 2. Minimality of `\mathcal{C}_D` for `s ≥ 3` (Section 5) -/

section Minimality

/-- **Section 5 (Case `c = 0`, `s ≥ 3`)**: `traceCode K E s 0` satisfies the Ashikhmin–Barg
condition and is a minimal linear code (`IsMinimalCode C 1`). -/
theorem isMinimalCode_traceCode_of_zero {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) :
    (traceCode K E s 0).IsMinimalCode 1 := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite E
  have := Fintype.ofFinite (DefiningCoord K E s 0)
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := (q ^ (2 * s - 2) - q ^ (s - 1)) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1)
  have hmax : maxNonzeroWeight (traceCode K E s 0) ≤ w₂ := by
    rw [maxNonzeroWeight_le_iff]
    intro x hx hx0
    rw [mem_traceCode_iff] at hx
    obtain ⟨b, rfl⟩ := hx
    have hb0 : b ≠ 0 := fun h ↦ hx0 (by simp [h])
    have hwt := hammingNorm_traceCodeMap_of_zero_of_ne_zero hm (by omega) hb0
    split_ifs at hwt
    · exact hwt.le
    · exact hwt ▸ Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hmin : ((traceCode K E s 0 : Set (DefiningCoord K E s 0 → K)).hammingMinDist) = w₁ :=
    hammingMinDist_traceCode_of_zero hm (by omega)
  refine LinearCode.isMinimalCode_one_of_card_mul_minDist_gt ?_
  rw [hmin]
  have hle_max : (q - 1) * maxNonzeroWeight (traceCode K E s 0) ≤ (q - 1) * w₂ :=
    Nat.mul_le_mul_left _ hmax
  suffices hstrict : (q - 1) * w₂ < q * w₁ from lt_of_le_of_lt hle_max hstrict
  have hsub : q ^ (s - 1) ≤ q ^ (2 * s - 2) := Nat.pow_le_pow_right hq.le (by omega)
  zify [hq.le, hsub]
  dsimp only [w₁, w₂]
  push_cast [hq.le, hsub]
  have hqs : (q : ℤ) * (q : ℤ) ^ (s - 1) = (q : ℤ) ^ s := by
    rw [← pow_succ']; congr 1; omega
  have hpow_lt : (q : ℤ) ^ s < (q : ℤ) ^ (2 * s - 2) :=
    pow_lt_pow_right₀ (by omega) (by omega)
  have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
  nlinarith

/-- **Section 5 (Case `c ≠ 0`, even `q`, `s ≥ 3`)**: `traceCode K E s c` is a minimal linear
code (`IsMinimalCode C 1`). -/
theorem isMinimalCode_traceCode_of_ne_zero_of_charTwo {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) (hchar2 : ringChar K = 2)
    {c : K} (hc : c ≠ 0) :
    (traceCode K E s c).IsMinimalCode 1 := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (DefiningCoord K E s c)
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hmax : maxNonzeroWeight (traceCode K E s c) ≤ q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1) := by
    rw [maxNonzeroWeight_le_iff]
    intro x hx hx0
    rcases mem_traceCode_hammingNorm_eq_of_ne_zero_of_charTwo hm (by omega) hchar2 hc hx hx0 with
      h1 | h2
    · exact h1 ▸ Nat.le_add_right _ _
    · exact h2.le
  have hmin : ((traceCode K E s c : Set (DefiningCoord K E s c → K)).hammingMinDist) =
      q ^ (2 * s - 2) * (q - 1) :=
    hammingMinDist_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 hc
  refine LinearCode.isMinimalCode_one_of_card_mul_minDist_gt ?_
  rw [hmin]
  have hle_max : (q - 1) * maxNonzeroWeight (traceCode K E s c) ≤
      (q - 1) * (q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)) :=
    Nat.mul_le_mul_left _ hmax
  suffices hstrict :
      (q - 1) * (q ^ (2 * s - 2) * (q - 1) + q ^ (s - 1)) < q * (q ^ (2 * s - 2) * (q - 1)) from
    lt_of_le_of_lt hle_max hstrict
  zify [hq.le]
  have hpow_lt : (q : ℤ) ^ (s - 1) < (q : ℤ) ^ (2 * s - 2) :=
    pow_lt_pow_right₀ (by omega) (by omega)
  have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
  nlinarith

/-- **Section 5 (Case `c ≠ 0`, odd `q`, `s ≥ 3`)**: `traceCode K E s c` is a minimal linear
code (`IsMinimalCode C 1`). -/
theorem isMinimalCode_traceCode_of_ne_zero_of_odd {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) (hchar : ringChar K ≠ 2)
    {c : K} (hc : c ≠ 0) :
    (traceCode K E s c).IsMinimalCode 1 := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite E
  have := Fintype.ofFinite (DefiningCoord K E s c)
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let w₁ := q ^ (2 * s - 2) * (q - 1)
  let w₂ := q ^ (2 * s - 2) * (q - 1) + 2 * q ^ (s - 1)
  have hmax : maxNonzeroWeight (traceCode K E s c) ≤ w₂ := by
    rw [maxNonzeroWeight_le_iff]
    intro x hx hx0
    rw [mem_traceCode_iff] at hx
    obtain ⟨b, rfl⟩ := hx
    have hb0 : b ≠ 0 := fun h ↦ hx0 (by simp [h])
    have hwt := hammingNorm_traceCodeMap_of_ne_zero_of_odd hm (by omega) hchar hc hb0
    split_ifs at hwt
    · exact hwt ▸ Nat.le_add_right _ _
    · rcases hwt with h1 | h2
      · exact h1 ▸ Nat.le_add_right _ _
      · exact h2.le
  have hmin : ((traceCode K E s c : Set (DefiningCoord K E s c → K)).hammingMinDist) = w₁ :=
    hammingMinDist_traceCode_of_ne_zero_of_odd hm (by omega) hchar hc
  refine LinearCode.isMinimalCode_one_of_card_mul_minDist_gt ?_
  rw [hmin]
  have hle_max : (q - 1) * maxNonzeroWeight (traceCode K E s c) ≤ (q - 1) * w₂ :=
    Nat.mul_le_mul_left _ hmax
  suffices hstrict : (q - 1) * w₂ < q * w₁ from lt_of_le_of_lt hle_max hstrict
  have hq3 : (3 : ℤ) ≤ (q : ℤ) := by
    have hq_ne2 : q ≠ 2 := fun h2' ↦ hchar (by
      have hdvd : ringChar K ∣ q :=
        (CharP.cast_eq_zero_iff K (ringChar K) q).mp (by simp [q])
      rw [h2'] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime K (ringChar K))
        Nat.prime_two).mp hdvd)
    omega
  zify [hq.le]
  dsimp only [w₁, w₂]
  push_cast [hq.le]
  have hqs_ge3 : (3 : ℤ) ≤ (q : ℤ) ^ (s - 1) :=
    le_trans hq3 (le_self_pow₀ (by omega) (by omega))
  have h2s2 : (q : ℤ) ^ (2 * s - 2) = (q : ℤ) ^ (s - 1) * (q : ℤ) ^ (s - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h2s2]
  have hq1 : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hsq_ge : 3 * (q : ℤ) ^ (s - 1) ≤ (q : ℤ) ^ (s - 1) * (q : ℤ) ^ (s - 1) :=
    mul_le_mul_of_nonneg_right hqs_ge3 (by positivity)
  have hcube_ge : 6 * (q : ℤ) ^ (s - 1) ≤
      (q : ℤ) ^ (s - 1) * (q : ℤ) ^ (s - 1) * ((q : ℤ) - 1) := by
    nlinarith
  nlinarith

/-- **Section 5 (Unified minimality for `s ≥ 3`)**: for every finite field `K`, every degree-`2s`
extension `E / K` with `3 ≤ s`, and every `c : K`, `traceCode K E s c` is a minimal linear code
(`IsMinimalCode C 1`). -/
theorem isMinimalCode_traceCode {K E : Type*} [Field K] [Finite K]
    [Field E] [Finite E] [Algebra K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (hs : 3 ≤ s) (c : K) :
    (traceCode K E s c).IsMinimalCode 1 := by
  by_cases hc : c = 0
  · subst hc; exact isMinimalCode_traceCode_of_zero hm hs
  · by_cases hchar2 : ringChar K = 2
    · exact isMinimalCode_traceCode_of_ne_zero_of_charTwo hm hs hchar2 hc
    · exact isMinimalCode_traceCode_of_ne_zero_of_odd hm hs hchar2 hc

end Minimality

/-! ### 3. Concrete Finite-Field Realizations for Table 1 -/

section TableOne

/-- Helper constructing a concrete finite-field extension `E / K` of degree `m = 2 * s` with
`|K| = p ^ e` from `GaloisField p (e * (2 * s))` and `IntermediateField.frobeniusPow`. -/
private lemma exists_extension_params (p e s : ℕ) [Fact p.Prime] (he : 0 < e) (hs : 0 < s) :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E),
      Fintype.card K = p ^ e ∧ Module.finrank K E = 2 * s := by
  classical
  let E := GaloisField p (e * (2 * s))
  have hem : 0 < e * (2 * s) := Nat.mul_pos he (by omega)
  have : NeZero (e * (2 * s)) := ⟨hem.ne'⟩
  let K : IntermediateField (ZMod p) E := IntermediateField.frobeniusPow (ZMod p) E e
  have : Fintype E := Fintype.ofFinite E
  have : Fintype K := Fintype.ofFinite K
  have hE_fin : Module.finrank (ZMod p) E = e * (2 * s) :=
    GaloisField.finrank p hem.ne'
  have hdiv : e ∣ Module.finrank (ZMod p) E := ⟨2 * s, hE_fin⟩
  have hK_fin : Module.finrank (ZMod p) K = e :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdiv
  have hK_card : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := K),
      Nat.card_zmod, hK_fin]
  have hKE_fin : Module.finrank K E = 2 * s := by
    have hmul := Module.finrank_mul_finrank (ZMod p) K E
    rw [hK_fin, hE_fin] at hmul
    exact Nat.mul_left_cancel he hmul
  exact ⟨K, E, inferInstance, inferInstance, Classical.decEq K,
    inferInstance, inferInstance, Classical.decEq E, inferInstance, hK_card, hKE_fin⟩

/-- **Table 1, Row 1**: binary `[5, 4, 2]_2` trace code (`c = 0`, `m = 4`, `q = 2`). -/
theorem table1_row1_binary_5_4_2 :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 2 0)),
      Fintype.card K = 2 ∧
      Module.finrank K E = 4 ∧
      Fintype.card (DefiningCoord K E 2 0) = 5 ∧
      Module.finrank K (traceCode K E 2 0) = 4 ∧
      (traceCode K E 2 0 : Set (DefiningCoord K E 2 0 → K)).hammingMinDist = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, hq, hm⟩ :=
    exists_extension_params 2 1 2 (by omega) (by omega)
  have instFinD : Fintype (DefiningCoord K E 2 0) := Fintype.ofFinite _
  refine ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, instFinD,
    ?_, hm, ?_, ?_, ?_⟩
  · simpa using hq
  · rw [card_definingCoord_of_zero hm (by omega), hq]; norm_num
  · exact finrank_traceCode_of_zero hm (by omega)
  · rw [hammingMinDist_traceCode_of_zero hm (by omega), hq]; norm_num

/-- **Table 1, Row 2**: binary `[27, 6, 12]_2` trace code (`c = 0`, `m = 6`, `q = 2`). -/
theorem table1_row2_binary_27_6_12 :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 3 0)),
      Fintype.card K = 2 ∧
      Module.finrank K E = 6 ∧
      Fintype.card (DefiningCoord K E 3 0) = 27 ∧
      Module.finrank K (traceCode K E 3 0) = 6 ∧
      (traceCode K E 3 0 : Set (DefiningCoord K E 3 0 → K)).hammingMinDist = 12 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, hq, hm⟩ :=
    exists_extension_params 2 1 3 (by omega) (by omega)
  have instFinD : Fintype (DefiningCoord K E 3 0) := Fintype.ofFinite _
  refine ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, instFinD,
    ?_, hm, ?_, ?_, ?_⟩
  · simpa using hq
  · rw [card_definingCoord_of_zero hm (by omega), hq]; norm_num
  · exact finrank_traceCode_of_zero hm (by omega)
  · rw [hammingMinDist_traceCode_of_zero hm (by omega), hq]; norm_num

/-- **Table 1, Row 3**: quaternary `[51, 4, 36]_4` trace code (`c = 0`, `m = 4`, `q = 4`). -/
theorem table1_row3_quaternary_51_4_36 :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 2 0)),
      Fintype.card K = 4 ∧
      Module.finrank K E = 4 ∧
      Fintype.card (DefiningCoord K E 2 0) = 51 ∧
      Module.finrank K (traceCode K E 2 0) = 4 ∧
      (traceCode K E 2 0 : Set (DefiningCoord K E 2 0 → K)).hammingMinDist = 36 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, hq, hm⟩ :=
    exists_extension_params 2 2 2 (by omega) (by omega)
  have instFinD : Fintype (DefiningCoord K E 2 0) := Fintype.ofFinite _
  refine ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, instFinD,
    ?_, hm, ?_, ?_, ?_⟩
  · simpa using hq
  · rw [card_definingCoord_of_zero hm (by omega), hq]; norm_num
  · exact finrank_traceCode_of_zero hm (by omega)
  · rw [hammingMinDist_traceCode_of_zero hm (by omega), hq]; norm_num

/-- **Table 1, Row 4**: quaternary `[5, 2, 4]_4` trace code (`c = 1`, `m = 2`, `q = 4`). -/
theorem table1_row4_quaternary_5_2_4 :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 1 (1 : K))),
      Fintype.card K = 4 ∧
      Module.finrank K E = 2 ∧
      Fintype.card (DefiningCoord K E 1 (1 : K)) = 5 ∧
      Module.finrank K (traceCode K E 1 (1 : K)) = 2 ∧
      (traceCode K E 1 (1 : K) : Set (DefiningCoord K E 1 (1 : K) → K)).hammingMinDist = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, hq, hm⟩ :=
    exists_extension_params 2 2 1 (by omega) (by omega)
  have instFinD : Fintype (DefiningCoord K E 1 (1 : K)) := Fintype.ofFinite _
  have hchar2 : ringChar K = 2 := by
    have hdvd : ringChar K ∣ 4 := (CharP.cast_eq_zero_iff K (ringChar K) 4).mp (by
      have : (Fintype.card K : K) = 0 := Nat.cast_card_eq_zero K
      rw [hq] at this; exact_mod_cast this)
    have hp := CharP.char_is_prime K (ringChar K)
    have : ringChar K ∣ 2 ^ 2 := hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
  refine ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, instFinD,
    ?_, hm, ?_, ?_, ?_⟩
  · simpa using hq
  · rw [card_definingCoord_of_ne_zero hm (by omega) one_ne_zero, hq]; norm_num
  · exact finrank_traceCode_of_ne_zero hm (by omega) one_ne_zero
  · erw [Set.hammingMinDist_eq_sInf_weightDistribution
      (E := (traceCode K E 1 (1 : K)).toAddSubgroup) (Set.toFinite _)]
    have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 one_ne_zero
    dsimp only at hwd
    rw [hq] at hwd
    norm_num at hwd
    have hmem4 : 4 ∈ {d : ℕ | 0 < d ∧
        (traceCode K E 1 (1 : K) : Set (DefiningCoord K E 1 (1 : K) → K)).weightDistribution d ≠
          0} :=
      ⟨by omega, by rw [hwd.2.1]; omega⟩
    refine le_antisymm (Nat.sInf_le hmem4) (le_csInf ⟨4, hmem4⟩ ?_)
    rintro d ⟨hd0, hdne⟩
    by_contra hlt
    by_cases hd3 : d = 3
    · subst hd3; exact hdne hwd.1
    · exact hdne (hwd.2.2 d hd0.ne' hd3 (by omega))

/-- **Table 1, Row 5 (counterexample to length `64`)**: for `q = 4`, `m = 4` (`s = 2`), and
`c = 1`, Lemma 5 (`card_definingCoord_of_ne_zero`) gives `|D| = 4^{2-1}(4^2 + 1) = 68 ≠ 64`. -/
theorem table1_row5_quaternary_length_ne_64 {K E : Type*} [Field K] [Fintype K]
    [Field E] [Finite E] [Algebra K E] (instFinD : Fintype (DefiningCoord K E 2 (1 : K)))
    (hq : Fintype.card K = 4) (hm : Module.finrank K E = 4) :
    Fintype.card (DefiningCoord K E 2 (1 : K)) ≠ 64 := by
  have hc1 : (1 : K) ≠ 0 := one_ne_zero
  rw [card_definingCoord_of_ne_zero (s := 2) hm (by omega) hc1, hq]
  norm_num

/-- **Table 1, Row 5 (repaired `[68, 4, 48]_4` realization)**: quaternary `[68, 4, 48]_4` trace
code (`c = 1`, `m = 4`, `q = 4`). -/
theorem table1_row5_quaternary_68_4_48 :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 2 (1 : K))),
      Fintype.card K = 4 ∧
      Module.finrank K E = 4 ∧
      Fintype.card (DefiningCoord K E 2 (1 : K)) = 68 ∧
      Module.finrank K (traceCode K E 2 (1 : K)) = 4 ∧
      (traceCode K E 2 (1 : K) : Set (DefiningCoord K E 2 (1 : K) → K)).hammingMinDist = 48 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, hq, hm⟩ :=
    exists_extension_params 2 2 2 (by omega) (by omega)
  have instFinD : Fintype (DefiningCoord K E 2 (1 : K)) := Fintype.ofFinite _
  have hchar2 : ringChar K = 2 := by
    have hdvd : ringChar K ∣ 4 := (CharP.cast_eq_zero_iff K (ringChar K) 4).mp (by
      have : (Fintype.card K : K) = 0 := Nat.cast_card_eq_zero K
      rw [hq] at this; exact_mod_cast this)
    have hp := CharP.char_is_prime K (ringChar K)
    have : ringChar K ∣ 2 ^ 2 := hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
  have hc1 : (1 : K) ≠ 0 := one_ne_zero
  have hcard := card_definingCoord_of_ne_zero (s := 2) hm (by omega) hc1
  have hmin := hammingMinDist_traceCode_of_ne_zero_of_charTwo (s := 2) hm (by omega) hchar2 hc1
  refine ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, instFinD,
    ?_, hm, ?_, ?_, ?_⟩
  · simpa using hq
  · rw [hcard, hq]; norm_num
  · exact finrank_traceCode_of_ne_zero (s := 2) hm (by omega) hc1
  · rw [hmin, hq]; norm_num

/-- **Table 1, Row 6**: octonary `[9, 2, 8]_8` trace code (`c = 1`, `m = 2`, `q = 8`). -/
theorem table1_row6_octonary_9_2_8 :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 1 (1 : K))),
      Fintype.card K = 8 ∧
      Module.finrank K E = 2 ∧
      Fintype.card (DefiningCoord K E 1 (1 : K)) = 9 ∧
      Module.finrank K (traceCode K E 1 (1 : K)) = 2 ∧
      (traceCode K E 1 (1 : K) : Set (DefiningCoord K E 1 (1 : K) → K)).hammingMinDist = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, hq, hm⟩ :=
    exists_extension_params 2 3 1 (by omega) (by omega)
  have instFinD : Fintype (DefiningCoord K E 1 (1 : K)) := Fintype.ofFinite _
  have hchar2 : ringChar K = 2 := by
    have hdvd : ringChar K ∣ 8 := (CharP.cast_eq_zero_iff K (ringChar K) 8).mp (by
      have : (Fintype.card K : K) = 0 := Nat.cast_card_eq_zero K
      rw [hq] at this; exact_mod_cast this)
    have hp := CharP.char_is_prime K (ringChar K)
    have : ringChar K ∣ 2 ^ 3 := hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
  refine ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, instFinD,
    ?_, hm, ?_, ?_, ?_⟩
  · simpa using hq
  · rw [card_definingCoord_of_ne_zero hm (by omega) one_ne_zero, hq]; norm_num
  · exact finrank_traceCode_of_ne_zero hm (by omega) one_ne_zero
  · erw [Set.hammingMinDist_eq_sInf_weightDistribution
      (E := (traceCode K E 1 (1 : K)).toAddSubgroup) (Set.toFinite _)]
    have hwd := weightDistribution_traceCode_of_ne_zero_of_charTwo hm (by omega) hchar2 one_ne_zero
    dsimp only at hwd
    rw [hq] at hwd
    norm_num at hwd
    have hmem8 : 8 ∈ {d : ℕ | 0 < d ∧
        (traceCode K E 1 (1 : K) : Set (DefiningCoord K E 1 (1 : K) → K)).weightDistribution d ≠
          0} :=
      ⟨by omega, by rw [hwd.2.1]; omega⟩
    refine le_antisymm (Nat.sInf_le hmem8) (le_csInf ⟨8, hmem8⟩ ?_)
    rintro d ⟨hd0, hdne⟩
    by_contra hlt
    by_cases hd7 : d = 7
    · subst hd7; exact hdne hwd.1
    · exact hdne (hwd.2.2 d hd0.ne' hd7 (by omega))

/-- **Table 1, Row 7**: nonary `[10, 2, 8]_9` trace code (`c = 1`, `m = 2`, `q = 9`). -/
theorem table1_row7_nonary_10_2_8 :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 1 (1 : K))),
      Fintype.card K = 9 ∧
      Module.finrank K E = 2 ∧
      Fintype.card (DefiningCoord K E 1 (1 : K)) = 10 ∧
      Module.finrank K (traceCode K E 1 (1 : K)) = 2 ∧
      (traceCode K E 1 (1 : K) : Set (DefiningCoord K E 1 (1 : K) → K)).hammingMinDist = 8 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, hq, hm⟩ :=
    exists_extension_params 3 2 1 (by omega) (by omega)
  have instFinD : Fintype (DefiningCoord K E 1 (1 : K)) := Fintype.ofFinite _
  have hchar3 : ringChar K ≠ 2 := by
    intro h2
    have hdvd : ringChar K ∣ 9 := (CharP.cast_eq_zero_iff K (ringChar K) 9).mp (by
      have : (Fintype.card K : K) = 0 := Nat.cast_card_eq_zero K
      rw [hq] at this; exact_mod_cast this)
    rw [h2] at hdvd
    omega
  have hc1 : (1 : K) ≠ 0 := one_ne_zero
  have hcard := card_definingCoord_of_ne_zero (s := 1) hm (by omega) hc1
  have hmin := hammingMinDist_traceCode_of_ne_zero_of_odd (s := 1) hm (by omega) hchar3 hc1
  refine ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, instFinD,
    ?_, hm, ?_, ?_, ?_⟩
  · simpa using hq
  · rw [hcard, hq]; norm_num
  · exact finrank_traceCode_of_ne_zero (s := 1) hm (by omega) hc1
  · rw [hmin, hq]; norm_num

/-- **Table 1, Row 8**: ternary `[30, 4, 18]_3` trace code (`c = 1`, `m = 4`, `q = 3`). -/
theorem table1_row8_ternary_30_4_18 :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra K E)
      (_ : Fintype (DefiningCoord K E 2 (1 : K))),
      Fintype.card K = 3 ∧
      Module.finrank K E = 4 ∧
      Fintype.card (DefiningCoord K E 2 (1 : K)) = 30 ∧
      Module.finrank K (traceCode K E 2 (1 : K)) = 4 ∧
      (traceCode K E 2 (1 : K) : Set (DefiningCoord K E 2 (1 : K) → K)).hammingMinDist = 18 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, hq, hm⟩ :=
    exists_extension_params 3 1 2 (by omega) (by omega)
  have instFinD : Fintype (DefiningCoord K E 2 (1 : K)) := Fintype.ofFinite _
  have hchar3 : ringChar K ≠ 2 := by
    intro h2
    have hdvd : ringChar K ∣ 3 := (CharP.cast_eq_zero_iff K (ringChar K) 3).mp (by
      have : (Fintype.card K : K) = 0 := Nat.cast_card_eq_zero K
      rw [hq] at this; exact_mod_cast this)
    rw [h2] at hdvd
    omega
  have hc1 : (1 : K) ≠ 0 := one_ne_zero
  have hcard := card_definingCoord_of_ne_zero (s := 2) hm (by omega) hc1
  have hmin := hammingMinDist_traceCode_of_ne_zero_of_odd (s := 2) hm (by omega) hchar3 hc1
  refine ⟨K, E, instFK, instFinK, instDecK, instFE, instFinE, instDecE, instAlg, instFinD,
    ?_, hm, ?_, ?_, ?_⟩
  · simpa using hq
  · rw [hcard, hq]; norm_num
  · exact finrank_traceCode_of_ne_zero (s := 2) hm (by omega) hc1
  · rw [hmin, hq]; norm_num

end TableOne

end Papers.arxiv_2103_13633
