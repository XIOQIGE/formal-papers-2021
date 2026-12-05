module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Liu, Chengqing Li, Qiao Hu,
   "Cryptanalyzing two image encryption algorithms based on a first-order time-delay system",
   arXiv:2109.11718, https://arxiv.org/abs/2109.11718, DOI:
   https://doi.org/10.1109/MMUL.2021.3114589. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11718.Defs
public import Papers.arxiv_2109_11718.IEATD
public import Papers.arxiv_2109_11718.IEACDWeaknesses
public import Papers.arxiv_2109_11718.IEACDAttack
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Worked `4 × 4` Examples (Tables 1–2) and Non-Vacuity Witnesses (`arXiv:2109.11718`)

This module formally verifies every numerical entry of the `4 × 4` IEACD encryption and
cryptanalysis worked examples in Table 1 (`table:encryption`, `main.tex:782-802`) and Table 2
(`table:attack`, `main.tex:804-824`) of `arXiv:2109.11718`, strictly under standard Lean axioms.

It also establishes:
* `table2_Istar_is_perturbed_I1`: a compiling source-note verification showing that the vector
  labeled `I_0^*` in Table 2 (`main.tex:817`) differs from Table 1's `I_0^*` (`main.tex:797`)
  and equals `I_1^*` for the `+1`-perturbed plain-image `I_1` (`I_1(7) = I_0(7) + 1 = 2`).
* `nonvacuity_ieacd_cpa_standing_hyps`: an unconditional, non-degenerate joint-hypothesis
  witness inhabiting all standing hypotheses of the IEATD, SMN, and IEACD cryptanalysis
  theorems simultaneously on the genuine `4 × 4` example (`n = 16`, `N₀ = 4`, `C = 216`,
  `a = 7`, `b = 3`) and the paper's typical Ikeda parameters (`h = 0.1, α = 6, m = 19.5`,
  `main.tex:750`).

## Main definitions

* `table1I0`, `table1I1`, `table1Z`, `table1YMaster`: the `4 × 4` plain-image pair, permutation
  `Z`, and master keystream from Tables 1 and 2 (`main.tex:791-821`).

## Main results

* `table1_encryption_verified`: exact verification of all seven computed rows of Table 1.
* `table2_attack_verified`: exact verification of `a`, `b`, `z'(b-1)`, `{z'(i)}_{i=0}^{b-2}`,
  `{z'(i)}_{i=b+1}^{15}`, `{Y_0(i)}_{i=1}^{15}`, `N₀ = 4`, `C = 216`, `Y^L`, and full IEACD
  decryption back to `I_0`.
* `table2_Istar_is_perturbed_I1`: proof that Table 2's row at `main.tex:817` is `I_1^*`.
* `nonvacuity_ieacd_cpa_standing_hyps`: joint non-vacuity witness on non-degenerate data.
-/

public section

namespace Papers.arxiv_2109_11718

/-! ### Data of the `4 × 4` example (`main.tex:782-824`) -/

/-- Helper converting a 16-element `List ℕ` to an `Image 16`. -/
@[expose] public def imageOfList16 (xs : List ℕ) : Image 16 :=
  fun i ↦ BitVec.ofNat 8 (xs.getD i.val 0)

/-- Plain-image `I_0` of size `4 × 4` from Table 1 (`main.tex:791`). -/
@[expose] public def table1I0 : Image 16 :=
  imageOfList16 [7, 5, 7, 3, 3, 10, 0, 1, 6, 3, 3, 2, 3, 6, 5, 6]

/-- Perturbed plain-image `I_1` differing from `table1I0` only at `a = 7` with
`I_1(7) = I_0(7) + 1 = 2` (`main.tex:555, 812`). -/
@[expose] public def table1I1 : Image 16 :=
  fun i ↦ if i.val = 7 then (2 : Pixel) else table1I0 i

/-- Forward lookup table of the permutation `Z` from Table 1 (`main.tex:792`). -/
@[expose] public def table1ZList : List ℕ :=
  [14, 6, 4, 12, 2, 15, 10, 0, 8, 7, 9, 1, 11, 3, 5, 13]

/-- Inverse lookup table of the permutation `Z` from Table 1 (`main.tex:792`). -/
@[expose] public def table1ZInvList : List ℕ :=
  [7, 11, 4, 13, 2, 14, 1, 9, 8, 10, 6, 12, 3, 15, 0, 5]

/-- Permutation `Z : Equiv.Perm (Fin 16)` from Table 1 (`main.tex:792`). -/
@[expose] public def table1Z : Equiv.Perm (Fin 16) where
  toFun i := ⟨table1ZList.getD i.val 0, by revert i; decide⟩
  invFun j := ⟨table1ZInvList.getD j.val 0, by revert j; decide⟩
  left_inv := by decide
  right_inv := by decide

/-- Master keystream `y : ℕ → Pixel` extending the 12-byte `Y^L` from Table 2
(`main.tex:795, 821`). -/
@[expose] public def table1YMaster (i : ℕ) : Pixel :=
  BitVec.ofNat 8 ([233, 33, 101, 80, 187, 24, 172, 246, 41, 29, 12, 24].getD i 0)

/-- Proof that `16` is even. -/
public theorem even_sixteen : Even 16 := ⟨8, rfl⟩

/-- Exact block partition `N = [4, 6, 6]` for `I_0^⋆` (`main.tex:794`). -/
private theorem table1_blockLengths_I0 :
    blockLengths (permuteStep1 table1Z table1I0) 4 (by omega) = [4, 6, 6] := by
  set I0s := permuteStep1 table1Z table1I0
  have hm0 : blockMeanFloor I0s 0 4 = 2 := by
    rw [blockMeanFloor_eq_list_div]
    decide
  have hm1 : blockMeanFloor I0s 4 6 = 5 := by
    rw [blockMeanFloor_eq_list_div]
    decide
  have hs0 := partitionAux_of_step I0s (pos := 0) (len := 4) (by omega) (by omega)
  have hs1 := partitionAux_of_step I0s (pos := 4) (len := 6) (by omega) (by omega)
  have hs2 := partitionAux_of_last I0s (pos := 10) (len := 11) (by omega) (by omega) (by omega)
  simpa [blockLengths_eq_partitionAux, hm0, hm1, hs1, hs2] using hs0

/-- Exact intermediate keystream `Y_0` for `I_0^⋆` (`main.tex:795`). -/
private theorem table1_keystream_I0 :
    blockKeystream table1YMaster (permuteStep1 table1Z table1I0) 4 (by omega) =
      imageOfList16 [233, 33, 101, 80, 233, 33, 101, 80, 187, 24, 233, 33, 101, 80, 187, 24] := by
  funext i
  simp only [blockKeystream_apply, table1_blockLengths_I0]
  revert i
  decide

/-- Exact confusion output `I_0^{⋆⋆}` (`main.tex:796`). -/
private theorem table1_confusion_I0 :
    confusionStep2 table1YMaster 4 (by omega) (permuteStep1 table1Z table1I0) =
      imageOfList16 [236, 33, 102, 83, 238, 39, 102, 87, 189, 25, 234, 36, 103, 83, 177, 30] := by
  funext i
  change permuteStep1 table1Z table1I0 i ^^^
    blockKeystream table1YMaster (permuteStep1 table1Z table1I0) 4 (by omega) i = _
  rw [table1_keystream_I0]
  revert i
  decide

/-- Exact first-round crossover diffusion `I_0^*` (`main.tex:797`). -/
private theorem table1_IStar_I0 :
    ieacdIStar even_sixteen table1YMaster 4 (by omega) 216 table1Z table1I0 =
      imageOfList16 [10, 148, 224, 92, 149, 241, 215, 58, 175, 130, 3, 121, 199, 167, 109, 89] := by
  funext i
  change diffRound1 (confusionStep2 table1YMaster 4 (by omega) (permuteStep1 table1Z table1I0))
    216 (crossoverPerm even_sixteen) table1Z i = _
  rw [table1_confusion_I0]
  revert i
  decide

/-- Exact second-round crossover diffusion `I_0^{**}` (`main.tex:798`). -/
private theorem table1_IStar2_I0 :
    ieacdIStar2 even_sixteen (by omega) table1YMaster 4 (by omega) 216 table1Z table1I0 =
      imageOfList16
        [109, 116, 29, 109, 140, 174, 247, 171, 218, 249, 37, 23, 80, 22, 145, 225] := by
  funext i
  change diffRound2 (by omega)
    (ieacdIStar even_sixteen table1YMaster 4 (by omega) 216 table1Z table1I0)
    (crossoverPerm even_sixteen) table1Z i = _
  rw [table1_IStar_I0]
  revert i
  decide

/-- Exact ciphertext `I'_0` (`main.tex:799`). -/
private theorem table1_encrypt_I0 :
    ieacdEncrypt even_sixteen (by omega) table1YMaster 4 (by omega) 216 table1Z table1I0 =
      imageOfList16
        [171, 23, 140, 22, 29, 145, 116, 249, 218, 37, 247, 80, 109, 225, 109, 174] := by
  funext i
  change permuteStep4 table1Z
    (ieacdIStar2 even_sixteen (by omega) table1YMaster 4 (by omega) 216 table1Z table1I0) i = _
  rw [table1_IStar2_I0]
  revert i
  decide

/-- Keystream invariance `Y_1 = Y_0` for the `+1`-perturbed image `table1I1` (`I_1(7) = 2`):
`z⁻¹(7) = 9`, which lies in block `1` (`[4, 10)`) where `blockSum = 30 ≡ 0 ≠ 5 (mod 6)`. -/
private theorem table1_keystream_I1_eq :
    blockKeystream table1YMaster (permuteStep1 table1Z table1I1) 4 (by omega) =
      blockKeystream table1YMaster (permuteStep1 table1Z table1I0) 4 (by omega) := by
  apply ieacd_keystream_eq_of_add_one_perturbation table1YMaster table1Z (by omega)
    (a := ⟨7, by omega⟩)
  · intro j hj
    dsimp only [table1I1]
    have hne : j.val ≠ 7 := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · decide
  · intro k hk
    dsimp only
    simp only [table1_blockLengths_I0] at hk ⊢
    intro hge hlt
    have hk_lt : k < 2 := by simp at hk; omega
    have hinv : (table1Z.symm ⟨7, by omega⟩).val = 9 := rfl
    rw [hinv] at hge hlt
    interval_cases k
    · simp at hlt
    · simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, Nat.add_zero,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [blockSum_eq_list_sum]
      decide

/-! ### Complete verification of Table 1 (`table:encryption`, `main.tex:782-802`) -/

/-- Exact verification of all seven computed rows of Table 1 (`table:encryption`,
`main.tex:793-799`) for `N₀ = 4`, `C = 216`, `Z = table1Z`, `y = table1YMaster`,
`I_0 = table1I0`. -/
public theorem table1_encryption_verified :
    (List.ofFn (fun i : Fin 16 ↦ (permuteStep1 table1Z table1I0 i).toNat) =
      [5, 0, 3, 3, 7, 6, 3, 7, 6, 1, 3, 5, 2, 3, 10, 6]) ∧
    (blockLengths (permuteStep1 table1Z table1I0) 4 (by omega) = [4, 6, 6]) ∧
    (List.ofFn (fun i : Fin 16 ↦
      (blockKeystream table1YMaster (permuteStep1 table1Z table1I0) 4 (by omega) i).toNat) =
      [233, 33, 101, 80, 233, 33, 101, 80, 187, 24, 233, 33, 101, 80, 187, 24]) ∧
    (List.ofFn (fun i : Fin 16 ↦
      (confusionStep2 table1YMaster 4 (by omega)
        (permuteStep1 table1Z table1I0) i).toNat) =
      [236, 33, 102, 83, 238, 39, 102, 87, 189, 25, 234, 36, 103, 83, 177, 30]) ∧
    (List.ofFn (fun i : Fin 16 ↦
      (ieacdIStar even_sixteen table1YMaster 4 (by omega) 216 table1Z table1I0 i).toNat) =
      [10, 148, 224, 92, 149, 241, 215, 58, 175, 130, 3, 121, 199, 167, 109, 89]) ∧
    (List.ofFn (fun i : Fin 16 ↦
      (ieacdIStar2 even_sixteen (by omega) table1YMaster 4 (by omega) 216
        table1Z table1I0 i).toNat) =
      [109, 116, 29, 109, 140, 174, 247, 171, 218, 249, 37, 23, 80, 22, 145, 225]) ∧
    (List.ofFn (fun i : Fin 16 ↦
      (ieacdEncrypt even_sixteen (by omega) table1YMaster 4 (by omega) 216
        table1Z table1I0 i).toNat) =
      [171, 23, 140, 22, 29, 145, 116, 249, 218, 37, 247, 80, 109, 225, 109, 174]) := by
  refine ⟨by decide, table1_blockLengths_I0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [table1_keystream_I0]; decide
  · rw [table1_confusion_I0]; decide
  · rw [table1_IStar_I0]; decide
  · rw [table1_IStar2_I0]; decide
  · rw [table1_encrypt_I0]; decide

/-! ### Complete verification of Table 2 (`table:attack`, `main.tex:804-824`) -/

/-- Exact verification of Table 2 (`table:attack`, `main.tex:812-821`): permutation indices
`a = 7`, `b = 3`, `z'(b - 1) = 6`, prefix `[14, 8]`, suffix `[4, 9, ..., 13]`, recovered
`{Y_0(i)}_{i=1}^{15}`, `N₀ = 4` verification, `C = 216` recovery, 12-byte `Y^L` from `I_255`,
and full decryption of `I'_0` back to `I_0`. -/
public theorem table2_attack_verified :
    let z' := composedPerm even_sixteen table1Z
    let I0' := ieacdEncrypt even_sixteen (by omega) table1YMaster 4 (by omega) 216 table1Z table1I0
    let Yrec := recoverKeystreamPos even_sixteen (by omega) table1Z table1I0 I0'
    let yL := extractLongestKeystream (constImage 16 255)
      (ieatdEncrypt table1YMaster 4 (by omega) (constImage 16 255)) 4 (by omega)
    ((z'.symm ⟨7, by omega⟩).val = 3) ∧
    ((z' ⟨2, by omega⟩).val = 6) ∧
    ([((z' ⟨0, by omega⟩).val), ((z' ⟨1, by omega⟩).val)] = [14, 8]) ∧
    (List.ofFn (fun k : Fin 12 ↦ (z' ⟨k.val + 4, by omega⟩).val) =
      [4, 9, 12, 1, 2, 11, 15, 3, 10, 5, 0, 13]) ∧
    (List.ofFn (fun k : Fin 15 ↦ (Yrec ⟨k.val + 1, by omega⟩).toNat) =
      [33, 101, 80, 233, 33, 101, 80, 187, 24, 233, 33, 101, 80, 187, 24]) ∧
    (kpaVerifyN0IgnoreZero (permuteStep1 table1Z table1I0) Yrec 4 = true) ∧
    ((recoverC even_sixteen (by omega) table1Z table1I0 I0' 4 (by omega)).toNat = 216) ∧
    (yL.map BitVec.toNat = [233, 33, 101, 80, 187, 24, 172, 246, 41, 29, 12, 24]) ∧
    (ieacdDecryptEquiv even_sixteen (by omega) 4 (by omega) (BitVec.ofNat 8 216)
      table1Z yL I0' = table1I0) := by
  dsimp only
  have h255_len : blockLengths (constImage 16 255) 4 (by omega) = [4, 12] := by
    have hm0 : blockMeanFloor (constImage 16 255) 0 4 = 255 :=
      blockMeanFloor_const 255 (by omega) (by omega)
    have hs0 := partitionAux_of_step (constImage 16 255) (pos := 0) (len := 4)
      (by omega) (by omega)
    simp only [Nat.zero_add, hm0] at hs0
    have hs1 := partitionAux_of_last (constImage 16 255) (pos := 4) (len := 259)
      (by omega) (by omega) (by omega)
    rw [blockLengths_eq_partitionAux, hs0]
    exact congrArg (4 :: ·) hs1
  have hyL_spec := extractLongestKeystream_spec table1YMaster (by omega) (constImage 16 255)
    4 (by omega)
  dsimp only at hyL_spec
  have hyL_len : (extractLongestKeystream (constImage 16 255)
      (ieatdEncrypt table1YMaster 4 (by omega) (constImage 16 255)) 4 (by omega)).length = 12 := by
    rw [hyL_spec.1, maxBlockLen_eq_foldr, h255_len]
    decide
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · have hcongr :
        (fun k : Fin 15 ↦
          (recoverKeystreamPos even_sixteen (by omega) table1Z table1I0
            (ieacdEncrypt even_sixteen (by omega) table1YMaster 4 (by omega) 216 table1Z table1I0)
            ⟨k.val + 1, by omega⟩).toNat) =
        (fun k : Fin 15 ↦
          (imageOfList16
            [233, 33, 101, 80, 233, 33, 101, 80, 187, 24, 233, 33, 101, 80, 187, 24]
            ⟨k.val + 1, by omega⟩).toNat) := by
      funext k
      rw [recoverKeystreamPos_eq even_sixteen (by omega) table1YMaster 4 (by omega) 216
        table1Z table1I0 (by dsimp only; omega), table1_keystream_I0]
    rw [hcongr]
    decide
  · exact kpaVerifyN0IgnoreZero_sound even_sixteen (by omega) table1YMaster (by omega) (by omega)
      216 table1Z table1I0
  · rw [recoverC_eq even_sixteen (by omega) table1YMaster (by omega) (by omega)
      216 table1Z table1I0]
    decide
  · apply List.ext_getElem
    · rw [List.length_map, hyL_len]; rfl
    · intro i hi₁ hi₂
      simp only [List.getElem_map]
      rw [hyL_spec.2 i (by simpa using hi₁)]
      have hcheck : ∀ j (hj : j < 12),
          (table1YMaster j).toNat =
            [233, 33, 101, 80, 187, 24, 172, 246, 41, 29, 12, 24][j] := by decide
      exact hcheck i hi₂
  · apply ieacdDecryptEquiv_ieacdEncrypt even_sixteen (by omega) table1YMaster 4 (by omega)
      216 table1Z _ hyL_spec.2 table1I0
    rw [hyL_len, maxBlockLen_eq_foldr, table1_blockLengths_I0]
    decide

/-- Source note on Table 2 (`table:attack`, `main.tex:817`): the vector
`[10, 148, 227, 65, 134, 34, 230, 13, 175, 129, 6, 102, 246, 118, 90, 4]` labeled `I_0^*` in
Table 2 differs from Table 1's `I_0^*` (`[10, 148, 224, 92, ...]`) and is in fact `I_1^*` for
the `+1`-perturbed image `table1I1` (`I_1(7) = I_0(7) + 1 = 2`). -/
public theorem table2_Istar_is_perturbed_I1 :
    let table2Row : List ℕ :=
      [10, 148, 227, 65, 134, 34, 230, 13, 175, 129, 6, 102, 246, 118, 90, 4]
    (List.ofFn (fun i : Fin 16 ↦
      (ieacdIStar even_sixteen table1YMaster 4 (by omega) 216 table1Z table1I0 i).toNat) ≠
      table2Row) ∧
    (List.ofFn (fun i : Fin 16 ↦
      (ieacdIStar even_sixteen table1YMaster 4 (by omega) 216 table1Z table1I1 i).toNat) =
      table2Row) := by
  dsimp only
  have hI1_conf :
      confusionStep2 table1YMaster 4 (by omega) (permuteStep1 table1Z table1I1) =
        fun i ↦ permuteStep1 table1Z table1I1 i ^^^
          imageOfList16
            [233, 33, 101, 80, 233, 33, 101, 80, 187, 24, 233, 33, 101, 80, 187, 24] i := by
    funext i
    change permuteStep1 table1Z table1I1 i ^^^
      blockKeystream table1YMaster (permuteStep1 table1Z table1I1) 4 (by omega) i = _
    rw [table1_keystream_I1_eq, table1_keystream_I0]
  have hI1_star :
      ieacdIStar even_sixteen table1YMaster 4 (by omega) 216 table1Z table1I1 =
        diffRound1
          (fun i ↦ permuteStep1 table1Z table1I1 i ^^^
            imageOfList16
              [233, 33, 101, 80, 233, 33, 101, 80, 187, 24, 233, 33, 101, 80, 187, 24] i)
          216 (crossoverPerm even_sixteen) table1Z := by
    change diffRound1 (confusionStep2 table1YMaster 4 (by omega) (permuteStep1 table1Z table1I1))
      216 (crossoverPerm even_sixteen) table1Z = _
    rw [hI1_conf]
  constructor
  · rw [table1_IStar_I0]; decide
  · rw [hI1_star]; decide

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witness -/

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness: the `4 × 4` worked example
(`n = 16`, `N₀ = 4 < 8 = L`, `C = 216`, non-trivial permutation `table1Z ≠ 1`, non-constant
images `table1I0 ≠ table1I1` differing only at `a = 7` by `+1` with `b = 3 > 1`) simultaneously
satisfies all standing hypotheses of the IEATD KPA (`kpaVerifyN0_sound`), IEACD differential
attack (`ieacd_eq_attack_first1`, `ieacd_eq_attack_first1_literal_false`, `ieacd_eq_attack_diffb`,
`ieacd_eq_attack_diff1`, `ieacd_eq_attack_diff2`), Section 4.2.2 recovery (`recoverIStar_eq`,
`recoverKeystreamPos_eq`, `kpaVerifyN0IgnoreZero_sound`, `recoverC_eq`), equivalent-key
decryption (`ieacdDecryptEquiv_ieacdEncrypt`), and the paper's typical Ikeda parameter range
(`h = 0.1, α = 6, m = 19.5`, `main.tex:750`). -/
public theorem nonvacuity_ieacd_cpa_standing_hyps :
    let a : Fin 16 := ⟨7, by omega⟩
    let p : IkedaParams := ⟨0.1, 6, 19.5⟩
    p.InRange ∧
    table1Z ≠ 1 ∧
    (∀ j : Fin 16, j ≠ a → table1I0 j = table1I1 j) ∧
    table1I0 a ≠ table1I1 a ∧
    (table1I1 a).toNat = (table1I0 a).toNat + 1 ∧
    blockKeystream table1YMaster (permuteStep1 table1Z table1I0) 4 (by omega) =
      blockKeystream table1YMaster (permuteStep1 table1Z table1I1) 4 (by omega) ∧
    1 < ((composedPerm even_sixteen table1Z).symm a).val ∧
    kpaVerifyN0 table1I0
      (xorImage table1I0 (ieatdEncrypt table1YMaster 4 (by omega) table1I0)) 4 = true := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, table1_keystream_I1_eq.symm, by decide, ?_⟩
  · rw [IkedaParams.inRange_iff]
    norm_num
  · intro h1
    have h0 := Equiv.congr_fun h1 ⟨0, by omega⟩
    have hv : (table1Z ⟨0, by omega⟩).val = 0 := congrArg Fin.val h0
    revert hv
    decide
  · decide
  · decide
  · decide
  · exact kpaVerifyN0_sound table1YMaster table1I0 (by omega) (by omega)

end Papers.arxiv_2109_11718
