module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Michel Dekking, "Sumsets and fixed
   points of substitutions", arXiv:2105.04959 (v1), https://arxiv.org/abs/2105.04959, DOI:
   https://doi.org/10.1090/bproc/132. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Papers.arxiv_2105_04959.GeneralProduct

/-!
# Sumsets of the Thue–Morse Sequence

This module formalizes Section 4 (``) of F. Michel Dekking, *Sumsets and fixed
points of substitutions* (`arXiv:2105.04959v1`), determining `A + A`, `B + B`, and `A + B` for the
`0`- and `1`-position sets `A` and `B` of the 0-indexed Thue–Morse word `TauCeti.thueMorse`.

## Main declarations

- **Substitution and bridge**: `thueMorseSubst`, `thueMorseSubst_eq_ofUniformMorphism`,
  `thueMorseSubst_fixedPoint_eq`, `thueMorseA`, `thueMorseB`,
  `six_mem_thueMorseA_notMem_thueMorseB`, `thueMorseProdGrid` (in `Papers.arxiv_2105_04959`).
- **Diagonals, 2-blocks, and `τ^n` induction**: `thueMorse_initial_diags`,
  `thueMorseDiagSubst`, `thueMorseDiagBeta`, `prop_diag`, `diagWord₀_thueMorse_two_pow_odd`,
  `diagWord₀_thueMorse_two_pow_even`, `thueMorseDistinctPairs`, `thueMorseDistinctPairs_propagate`,
  `not_all_thueMorseDistinctPairs_diag_four`, `tauBlockLowerDiag`, `tauBlockUpperDiag`,
  `not_symA_mem_tauBlockUpperDiag_five_24`, `tauBlockLowerDiag_meets_target`,
  `tauBlockUpperDiag_meets_target`.
- **Sumset theorems**: `th_TM_AA`, `th_TM_BB_unrepaired_false`, `th_TM_BB`, `th_TM_AB`, `th_TM`,
  `th_TM_boundary_witnesses`.

## Source correspondence

Section 4 (``, `Sumsets-fixed-points.tex` lines 339–629): `\theta`, `A`, `B`,
Eq. `` (341–381); Eq. `` (464); Prop. ``
(468–534); `\sigma^2`, `d(2^m)`, 12-pair set `T`, Figs. ``–`ttp4-final` (554–622);
Thm. `` (537–542).

## Formalization Notes

1. **`0 ∉ B + B` omitted in `` (line 540)**: Line 540 writes
   `B + B = ℕ_0 \ {2^{2n+1} - 1 | n ≥ 0}`, missing `0`: since `t_0 = 0`, `min B = 1` so `0 ∉ B + B`
   (`th_TM_BB_unrepaired_false`, repaired in `th_TM_BB`).
2. **Upper-diagonal `d^+_i` index convention (line 615)**: Property 3) writes `i ∈ {2^N | N ≥ 2}`,
   whereas `d^+_i` in `\tau^n` has length `2^n - i`; power-of-2 upper diagonals satisfy
   `2^n - i = 2^N` (`N ≥ 2`), e.g. `n = 5, i = 24` (`not_symA_mem_tauBlockUpperDiag_five_24`).
3. **`6 ∈ B` misprint in `` (line 538)**: Line 538 lists `B = 1, 2, 4, 6, 7, 8, ...`
   (cf. line 342 `B = 1, 2, 4, 7, ...`), whereas `t_6 = 0` (`six_mem_thueMorseA_notMem_thueMorseB`).
-/

public section

namespace Papers.arxiv_2105_04959

open PaperLib

section ThueMorseSubstAndBridge

/-- The binary Thue–Morse substitution `0 ↦ 01`, `1 ↦ 10` (`b ↦ [b, !b]`). -/
@[expose] def thueMorseSubst : WordMorphism Bool := ⟨fun b ↦ [b, !b]⟩
/-- Definitional unfolding of `thueMorseSubst`. -/
lemma thueMorseSubst_def : thueMorseSubst = ⟨fun b ↦ [b, !b]⟩ := by rfl
@[simp, grind =] lemma thueMorseSubst_mapLetter (b : Bool) :
    thueMorseSubst.mapLetter b = [b, !b] := by rfl
/-- Evaluation of `thueMorseSubst.mapLetter` at `false`. -/
lemma thueMorseSubst_mapLetter_false : thueMorseSubst.mapLetter false = [false, true] := by rfl
/-- Evaluation of `thueMorseSubst.mapLetter` at `true`. -/
lemma thueMorseSubst_mapLetter_true : thueMorseSubst.mapLetter true = [true, false] := by rfl
/-- `thueMorseSubst` is the `WordMorphism` underlying `TauCeti.thueMorseMorphism`. -/
theorem thueMorseSubst_eq_ofUniformMorphism :
    thueMorseSubst = WordMorphism.ofUniformMorphism TauCeti.thueMorseMorphism := by
  ext b; rw [thueMorseSubst_mapLetter, WordMorphism.ofUniformMorphism_mapLetter,
    TauCeti.UniformMorphism.wordBlock_def, show List.finRange 2 = [0, 1] from rfl]; simp
/-- Complement symmetry of `thueMorseSubst` on single letters: `θ(!b) = map (!) (θ(b))`. -/
theorem thueMorseSubst_mapLetter_not (b : Bool) :
    thueMorseSubst.mapLetter (!b) = (thueMorseSubst.mapLetter b).map Bool.not := by
  cases b <;> rfl
/-- Complement symmetry of `thueMorseSubst` on finite words (`θ` commutes with `!`). -/
theorem thueMorseSubst_expand_map_not (w : List Bool) :
    thueMorseSubst.expand (w.map Bool.not) = (thueMorseSubst.expand w).map Bool.not := by
  induction w with | nil => rfl | cons b w ih =>
    simp only [List.map_cons, WordMorphism.expand_cons, List.map_append,
      thueMorseSubst_mapLetter_not, ih]
/-- Complement symmetry for iterates of `thueMorseSubst`. -/
theorem thueMorseSubst_iterWord_not (b : Bool) (n : ℕ) :
    thueMorseSubst.iterWord (!b) n = (thueMorseSubst.iterWord b n).map Bool.not := by
  induction n with | zero => rfl | succ n ih =>
    rw [WordMorphism.iterWord_succ, WordMorphism.iterWord_succ, ih, thueMorseSubst_expand_map_not]
/-- Halving decomposition `thueMorseSubst.iterWord b (n + 1) = θ^n(b) ++ θ^n(!b)`. -/
theorem thueMorseSubst_iterWord_succ_append (b : Bool) (n : ℕ) :
    thueMorseSubst.iterWord b (n + 1) =
      thueMorseSubst.iterWord b n ++ thueMorseSubst.iterWord (!b) n := by
  rw [WordMorphism.iterWord_succ_apply, thueMorseSubst_mapLetter, List.flatMap_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
/-- The Thue–Morse substitution is prolongable at `false`. -/
theorem isProlongable_thueMorseSubst : thueMorseSubst.IsProlongable false :=
  WordMorphism.IsProlongable.of_nonerasing ⟨[true], rfl⟩ (by decide) fun b ↦ by cases b <;> decide
/-- The `n`-th iterate `thueMorseSubst.iterWord b n` has length `2 ^ n`. -/
@[simp, grind =] theorem length_thueMorseSubst_iterWord (b : Bool) (n : ℕ) :
    (thueMorseSubst.iterWord b n).length = 2 ^ n := by
  rw [thueMorseSubst_eq_ofUniformMorphism, WordMorphism.iterWord_ofUniformMorphism,
    TauCeti.UniformMorphism.length_iterWord]
/-- Every position `k < 2 ^ n` of `thueMorseSubst.iterWord false n` equals
`TauCeti.thueMorse k`. -/
theorem thueMorseSubst_iterWord_false_getElem (n : ℕ) {k : ℕ}
    (hk : k < (thueMorseSubst.iterWord false n).length) :
    (thueMorseSubst.iterWord false n)[k] = TauCeti.thueMorse k := by
  simp_rw [thueMorseSubst_eq_ofUniformMorphism, WordMorphism.iterWord_ofUniformMorphism] at hk ⊢
  rw [TauCeti.isProlongable_thueMorseMorphism.getElem_iterWord (by decide) n hk,
    TauCeti.fixedPoint_thueMorseMorphism]
/-- Letterwise evaluation of `thueMorseSubst.iterWord b n` via XOR with `TauCeti.thueMorse`. -/
theorem thueMorseSubst_iterWord_getElem (b : Bool) (n : ℕ) {k : ℕ}
    (hk : k < (thueMorseSubst.iterWord b n).length) :
    (thueMorseSubst.iterWord b n)[k] = bne b (TauCeti.thueMorse k) := by
  cases b
  · simpa only [Bool.false_bne] using thueMorseSubst_iterWord_false_getElem n hk
  · have hnot : thueMorseSubst.iterWord true n = (thueMorseSubst.iterWord false n).map Bool.not :=
      thueMorseSubst_iterWord_not false n
    simp only [hnot, List.getElem_map,
      thueMorseSubst_iterWord_false_getElem n (by simpa using hk), Bool.true_bne]
/-- The infinite fixed point of `thueMorseSubst` starting at `false` equals
`TauCeti.thueMorse`. -/
theorem thueMorseSubst_fixedPoint_eq :
    thueMorseSubst.fixedPoint isProlongable_thueMorseSubst = TauCeti.thueMorse := by
  have hfp := WordMorphism.fixedPoint_ofUniformMorphism (by decide : 2 ≤ 2)
    TauCeti.isProlongable_thueMorseMorphism
  rw [TauCeti.fixedPoint_thueMorseMorphism] at hfp
  exact ((WordMorphism.eq_fixedPoint_iff isProlongable_thueMorseSubst).mpr fun k ↦ by
    simpa only [thueMorseSubst_eq_ofUniformMorphism] using
      (WordMorphism.eq_fixedPoint_iff _).mp hfp.symm k).symm

/-- The 0-indexed set `A = {k : ℕ | TauCeti.thueMorse k = false}` of `0`-positions. -/
def thueMorseA : Set ℕ := List.fiberPos₀ TauCeti.thueMorse false
/-- The 0-indexed set `B = {k : ℕ | TauCeti.thueMorse k = true}` of `1`-positions. -/
def thueMorseB : Set ℕ := List.fiberPos₀ TauCeti.thueMorse true
/-- Definitional unfolding of `thueMorseA`. -/
lemma thueMorseA_def : thueMorseA = List.fiberPos₀ TauCeti.thueMorse false := by rfl
/-- Definitional unfolding of `thueMorseB`. -/
lemma thueMorseB_def : thueMorseB = List.fiberPos₀ TauCeti.thueMorse true := by rfl
@[simp, grind =] lemma mem_thueMorseA {k : ℕ} :
    k ∈ thueMorseA ↔ TauCeti.thueMorse k = false := by rw [thueMorseA_def, List.mem_fiberPos₀]
@[simp, grind =] lemma mem_thueMorseB {k : ℕ} :
    k ∈ thueMorseB ↔ TauCeti.thueMorse k = true := by rw [thueMorseB_def, List.mem_fiberPos₀]
/-- `thueMorseA` coincides with the 0-based `false`-fiber of `thueMorseSubst.fixedPoint`. -/
theorem thueMorseA_eq_fiberPos₀_fixedPoint :
    thueMorseA = List.fiberPos₀ (thueMorseSubst.fixedPoint isProlongable_thueMorseSubst) false :=
  by rw [thueMorseA_def, thueMorseSubst_fixedPoint_eq]
/-- `thueMorseB` coincides with the 0-based `true`-fiber of `thueMorseSubst.fixedPoint`. -/
theorem thueMorseB_eq_fiberPos₀_fixedPoint :
    thueMorseB = List.fiberPos₀ (thueMorseSubst.fixedPoint isProlongable_thueMorseSubst) true :=
  by rw [thueMorseB_def, thueMorseSubst_fixedPoint_eq]
/-- Concrete witness refuting the `6 ∈ B` misprint in `th_TM`: `t_6 = 0`, so `6 ∈ thueMorseA` and
`6 ∉ thueMorseB`. -/
theorem six_mem_thueMorseA_notMem_thueMorseB : 6 ∈ thueMorseA ∧ 6 ∉ thueMorseB := by
  rw [mem_thueMorseA, mem_thueMorseB, show (6 : ℕ) = 2 * (2 * 1 + 1) from rfl,
    TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_one]; decide

/-- The two-dimensional Thue–Morse direct product substitution `τ = θ × θ`. -/
@[expose] def thueMorseProdGrid (p : Bool × Bool) : List (List (Bool × Bool)) :=
  directProdGrid thueMorseSubst thueMorseSubst p
/-- Definitional unfolding of `thueMorseProdGrid`. -/
lemma thueMorseProdGrid_def (p : Bool × Bool) :
    thueMorseProdGrid p = directProdGrid thueMorseSubst thueMorseSubst p := by rfl
/-- Explicit `2 × 2` block formula for `thueMorseProdGrid (i, j)`. -/
theorem thueMorseProdGrid_mk (i j : Bool) :
    thueMorseProdGrid (i, j) = [[(i, j), (i, !j)], [(!i, j), (!i, !j)]] := by rfl
/-- Evaluation of `thueMorseProdGrid` on `symA = (false, false)`. -/
theorem thueMorseProdGrid_symA : thueMorseProdGrid symA = [[symA, symB], [symC, symD]] := by rfl
/-- Evaluation of `thueMorseProdGrid` on `symB = (false, true)`. -/
theorem thueMorseProdGrid_symB : thueMorseProdGrid symB = [[symB, symA], [symD, symC]] := by rfl
/-- Evaluation of `thueMorseProdGrid` on `symC = (true, false)`. -/
theorem thueMorseProdGrid_symC : thueMorseProdGrid symC = [[symC, symD], [symA, symB]] := by rfl
/-- Evaluation of `thueMorseProdGrid` on `symD = (true, true)`. -/
theorem thueMorseProdGrid_symD : thueMorseProdGrid symD = [[symD, symC], [symB, symA]] := by rfl

end ThueMorseSubstAndBridge

section DiagonalMorphismsAndPropDiag

/-- Initial 0-based diagonal words `d_1` through `d_5` of the Thue–Morse product array. -/
theorem thueMorse_initial_diags :
    let M := prodArray TauCeti.thueMorse TauCeti.thueMorse
    List.diagWord₀ M 1 = [symA] ∧ List.diagWord₀ M 2 = [symB, symC] ∧
      List.diagWord₀ M 3 = [symB, symD, symC] ∧
      List.diagWord₀ M 4 = [symA, symD, symD, symA] ∧
      List.diagWord₀ M 5 = [symB, symC, symD, symB, symC] := by
  dsimp only; rw [← thueMorseSubst_fixedPoint_eq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [diagWord₀_eq_directProdIter_diag isProlongable_thueMorseSubst (k := 3) (by decide)];
     decide)
/-- Concrete 0-based diagonal word `d_1 = [symA]`. -/
theorem diagWord₀_thueMorse_one :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) 1 = [symA] :=
  thueMorse_initial_diags.1
/-- Concrete 0-based diagonal word `d_2 = [symB, symC]`. -/
theorem diagWord₀_thueMorse_two :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) 2 = [symB, symC] :=
  thueMorse_initial_diags.2.1
/-- Concrete 0-based diagonal word `d_3 = [symB, symD, symC]`. -/
theorem diagWord₀_thueMorse_three :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) 3 = [symB, symD, symC] :=
  thueMorse_initial_diags.2.2.1
/-- Concrete 0-based diagonal word `d_4 = [symA, symD, symD, symA]`. -/
theorem diagWord₀_thueMorse_four :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) 4 = [symA, symD, symD, symA] :=
  thueMorse_initial_diags.2.2.2.1
/-- Concrete 0-based diagonal word `d_5 = [symB, symC, symD, symB, symC]`. -/
theorem diagWord₀_thueMorse_five :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) 5 =
      [symB, symC, symD, symB, symC] := thueMorse_initial_diags.2.2.2.2

/-- The length-2 diagonal substitution `σ` on `Bool × Bool` (`(i, j) ↦ [(i, !j), (!i, j)]`). -/
@[expose] def thueMorseDiagSubst : WordMorphism (Bool × Bool) :=
  ⟨fun p ↦ [(p.1, !p.2), (!p.1, p.2)]⟩
/-- Definitional unfolding of `thueMorseDiagSubst`. -/
lemma thueMorseDiagSubst_def :
    thueMorseDiagSubst = ⟨fun p ↦ [(p.1, !p.2), (!p.1, p.2)]⟩ := by rfl
@[simp, grind =] lemma thueMorseDiagSubst_mapLetter (p : Bool × Bool) :
    thueMorseDiagSubst.mapLetter p = [(p.1, !p.2), (!p.1, p.2)] := by rfl
/-- Explicit `abcd`-coding evaluations of `thueMorseDiagSubst`. -/
theorem thueMorseDiagSubst_sym :
    thueMorseDiagSubst.mapLetter symA = [symB, symC] ∧
      thueMorseDiagSubst.mapLetter symB = [symA, symD] ∧
      thueMorseDiagSubst.mapLetter symC = [symD, symA] ∧
      thueMorseDiagSubst.mapLetter symD = [symC, symB] := ⟨rfl, rfl, rfl, rfl⟩
/-- `thueMorseDiagSubst.mapLetter (i, j)` reads the antidiagonal of `thueMorseProdGrid (i, j)`. -/
theorem thueMorseProdGrid_antidiag_eq (i j : Bool) :
    [((thueMorseProdGrid (i, j))[0]'(by simp [thueMorseProdGrid_mk]))[1]'(by
        simp [thueMorseProdGrid_mk]),
     ((thueMorseProdGrid (i, j))[1]'(by simp [thueMorseProdGrid_mk]))[0]'(by
        simp [thueMorseProdGrid_mk])] = thueMorseDiagSubst.mapLetter (i, j) := by rfl
private lemma getElem?_thueMorseDiagSubst_expand (w : List (Bool × Bool)) (m : ℕ) :
    (thueMorseDiagSubst.expand w)[m]? =
      w[m / 2]?.map fun p ↦ if m % 2 = 0 then (p.1, !p.2) else (!p.1, p.2) := by
  induction w generalizing m with | nil => rfl | cons p₀ w ih =>
    rcases m with _ | _ | m <;> try rfl
    rw [WordMorphism.expand_cons, List.getElem?_append_right
      (by simp only [thueMorseDiagSubst_mapLetter, List.length_cons, List.length_nil]; omega)]
    change (thueMorseDiagSubst.expand w)[m]? = _
    rw [ih m, show (m + 2) / 2 = m / 2 + 1 by omega, show (m + 2) % 2 = m % 2 by omega,
      List.getElem?_cons_succ]

/-- The 2-to-1 sliding-block map `β` mapping adjacent pairs `((i, j), (i', j'))` to `(i, j')`. -/
@[expose] def thueMorseDiagBeta (w : List (Bool × Bool)) : List (Bool × Bool) :=
  List.zipWith (fun p q ↦ (p.1, q.2)) w w.tail
/-- Definitional unfolding of `thueMorseDiagBeta`. -/
lemma thueMorseDiagBeta_def (w : List (Bool × Bool)) :
    thueMorseDiagBeta w = List.zipWith (fun p q ↦ (p.1, q.2)) w w.tail := by rfl
@[simp, grind =] lemma thueMorseDiagBeta_nil : thueMorseDiagBeta [] = [] := by rfl
@[simp, grind =] lemma thueMorseDiagBeta_singleton (p : Bool × Bool) :
    thueMorseDiagBeta [p] = [] := by rfl
@[simp, grind =] lemma thueMorseDiagBeta_cons_cons (p q : Bool × Bool) (w : List (Bool × Bool)) :
    thueMorseDiagBeta (p :: q :: w) = (p.1, q.2) :: thueMorseDiagBeta (q :: w) := by rfl
@[simp, grind =] lemma length_thueMorseDiagBeta (w : List (Bool × Bool)) :
    (thueMorseDiagBeta w).length = w.length - 1 := by
  cases w with | nil => rfl | cons p w =>
    simp only [thueMorseDiagBeta_def, List.tail_cons, List.length_zipWith, List.length_cons]
    omega
/-- Elementwise formula for `thueMorseDiagBeta w`: entry `k` pairs `w[k].1` with `w[k + 1].2`. -/
lemma getElem_thueMorseDiagBeta (w : List (Bool × Bool)) {k : ℕ}
    (hk : k < (thueMorseDiagBeta w).length) :
    (thueMorseDiagBeta w)[k] = ((w[k]'(by rw [length_thueMorseDiagBeta] at hk; omega)).1,
      (w[k + 1]'(by rw [length_thueMorseDiagBeta] at hk; omega)).2) := by
  cases w with | nil => simp at hk | cons p w =>
    simp only [thueMorseDiagBeta_def, List.tail_cons, List.getElem_zipWith]; rfl
/-- Intra- and inter-block corner evaluations of `thueMorseDiagBeta`. -/
theorem thueMorseDiagBeta_block_corners (i j i' j' : Bool) :
    thueMorseDiagBeta [(i, !j), (!i, j)] = [(i, j)] ∧
      thueMorseDiagBeta [(!i, j), (i', !j')] = [(!i, !j')] := ⟨rfl, rfl⟩

/-- **Even-index diagonal recurrence**: `d_{2n} = σ(d_n)` for all `n : ℕ`. -/
theorem prop_diag_even (n : ℕ) :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 * n) =
      thueMorseDiagSubst.expand
        (List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) n) := by
  refine List.ext_getElem? fun m ↦ ?_; rw [getElem?_thueMorseDiagSubst_expand]
  by_cases hm : m < 2 * n
  · rw [List.getElem?_eq_getElem (by rw [List.length_diagWord₀]; exact hm),
      List.getElem?_eq_getElem (by rw [List.length_diagWord₀]; omega), Option.map_some,
      Option.some_inj, List.getElem_diagWord₀, List.getElem_diagWord₀, prodArray_apply,
      prodArray_apply]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · simp only [hmod, ↓reduceIte]; conv_lhs => rw [show m = 2 * (m / 2) by omega]
      rw [show 2 * n - 1 - 2 * (m / 2) = 2 * (n - 1 - m / 2) + 1 by omega,
        TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one]
    · simp only [hmod, one_ne_zero, ↓reduceIte]
      conv_lhs => rw [show m = 2 * (m / 2) + 1 by omega]
      rw [show 2 * n - 1 - (2 * (m / 2) + 1) = 2 * (n - 1 - m / 2) by omega,
        TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_two_mul]
  · rw [List.getElem?_eq_none (by rw [List.length_diagWord₀]; omega),
      List.getElem?_eq_none (by rw [List.length_diagWord₀]; omega), Option.map_none]
/-- **Odd-index diagonal recurrence**: `d_{2n + 1} = β(d_{2n + 2})` for all `n : ℕ`. -/
theorem prop_diag_odd (n : ℕ) :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 * n + 1) =
      thueMorseDiagBeta
        (List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 * n + 2)) := by
  refine List.ext_getElem (by simp only [List.length_diagWord₀, length_thueMorseDiagBeta]; omega)
    fun m hm₁ hm₂ ↦ ?_
  rw [List.getElem_diagWord₀, getElem_thueMorseDiagBeta _ hm₂, List.getElem_diagWord₀,
    List.getElem_diagWord₀, prodArray_apply, prodArray_apply, prodArray_apply,
    show 2 * n + 1 - 1 - m = 2 * n - m by omega,
    show 2 * n + 2 - 1 - (m + 1) = 2 * n - m by omega]
/-- Combined even and odd diagonal recurrences for the Thue–Morse product array. -/
theorem prop_diag (n : ℕ) :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 * n) =
        thueMorseDiagSubst.expand
          (List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) n) ∧
      List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 * n + 1) =
        thueMorseDiagBeta
          (List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 * n + 2)) :=
  ⟨prop_diag_even n, prop_diag_odd n⟩

end DiagonalMorphismsAndPropDiag

section PowerOfTwoDiagonalsAndSquareInduction

/-- Explicit evaluations of `σ^2 = thueMorseDiagSubst.pow 2` (`adda`, `bccb`, `cbbc`, `daad`). -/
theorem thueMorseDiagSubst_pow_two_sym :
    (thueMorseDiagSubst.pow 2).mapLetter symA = [symA, symD, symD, symA] ∧
      (thueMorseDiagSubst.pow 2).mapLetter symB = [symB, symC, symC, symB] ∧
      (thueMorseDiagSubst.pow 2).mapLetter symC = [symC, symB, symB, symC] ∧
      (thueMorseDiagSubst.pow 2).mapLetter symD = [symD, symA, symA, symD] := ⟨rfl, rfl, rfl, rfl⟩
/-- Power-of-2 diagonal formula: `d_{2^m} = thueMorseDiagSubst.iterWord symA m`. -/
theorem diagWord₀_thueMorse_two_pow (m : ℕ) :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 ^ m) =
      thueMorseDiagSubst.iterWord symA m := by
  induction m with | zero => exact diagWord₀_thueMorse_one | succ m ih =>
    rw [pow_succ', prop_diag_even, ih, WordMorphism.iterWord_succ]
private lemma thueMorseDiagSubst_iterWord_eq_parity (s : Bool × Bool) (m : ℕ) :
    (∀ p ∈ thueMorseDiagSubst.iterWord s m,
        (p.1 == p.2) = ((s.1 == s.2) == decide (Even m))) ∧
      (1 ≤ m → ∀ q : Bool × Bool,
        (q.1 == q.2) = ((s.1 == s.2) == decide (Even m)) →
        q ∈ thueMorseDiagSubst.iterWord s m) := by
  induction m with
  | zero =>
    simp only [WordMorphism.iterWord_zero, List.mem_singleton, Even.zero, decide_true]
    exact ⟨by rintro p rfl; cases (p.1 == p.2) <;> rfl, fun h ↦ by omega⟩
  | succ m ih =>
    have hpar : decide (Even (m + 1)) = !decide (Even m) := by
      by_cases hm : Even m <;> simp [Nat.even_add_one, hm]
    obtain ⟨p₀, hp₀⟩ : ∃ p, p ∈ thueMorseDiagSubst.iterWord s m := by
      cases m with | zero => exact ⟨s, by simp⟩ | succ k => exact
        ⟨if (s.1 == s.2) == decide (Even (k + 1)) then symA else symB,
         ih.2 (by omega) _ (by cases (s.1 == s.2) <;> cases decide (Even (k + 1)) <;> decide)⟩
    rw [WordMorphism.iterWord_succ, WordMorphism.expand_def, hpar]
    refine ⟨fun q hq ↦ ?_, fun _ q hq ↦ List.mem_flatMap.mpr ⟨p₀, hp₀, ?_⟩⟩
    · obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hq
      have hp_eq := ih.1 p hp; clear hq hp ih hp₀; revert p q hqp hp_eq
      cases (s.1 == s.2) <;> cases decide (Even m) <;> decide
    · have hp_eq := ih.1 p₀ hp₀; clear hp₀ ih; revert p₀ q hq hp_eq
      cases (s.1 == s.2) <;> cases decide (Even m) <;> decide
/-- Odd-exponent power-of-2 diagonals `d_{2^{2n + 1}}`: every letter lies in `{symB, symC}` and
both `symB` and `symC` occur. -/
theorem diagWord₀_thueMorse_two_pow_odd (n : ℕ) :
    (∀ p ∈ List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 ^ (2 * n + 1)),
      p = symB ∨ p = symC) ∧
    symB ∈ List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 ^ (2 * n + 1)) ∧
    symC ∈ List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 ^ (2 * n + 1)) := by
  rw [diagWord₀_thueMorse_two_pow]
  have h := thueMorseDiagSubst_iterWord_eq_parity symA (2 * n + 1)
  rw [decide_eq_false (Nat.not_even_iff_odd.mpr ⟨n, rfl⟩)] at h
  refine ⟨fun p hp ↦ ?_, h.2 (by omega) symB rfl, h.2 (by omega) symC rfl⟩
  have hp' := h.1 p hp; clear hp h; revert p hp'; decide
/-- Even-exponent power-of-2 diagonals `d_{2^{2n}}`: every letter lies in `{symA, symD}`, with
`symD ∉ d_1` at `n = 0`, while both `symA` and `symD` occur for `n ≥ 1`. -/
theorem diagWord₀_thueMorse_two_pow_even (n : ℕ) :
    (∀ p ∈ List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 ^ (2 * n)),
      p = symA ∨ p = symD) ∧
    symA ∈ List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 ^ (2 * n)) ∧
    (n = 0 →
      symD ∉ List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 ^ (2 * n))) ∧
    (1 ≤ n →
      symD ∈ List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 ^ (2 * n))) := by
  rw [diagWord₀_thueMorse_two_pow]
  have h := thueMorseDiagSubst_iterWord_eq_parity symA (2 * n)
  rw [decide_eq_true ⟨n, by omega⟩] at h
  refine ⟨fun p hp ↦ ?_, ?_, ?_, fun hn ↦ h.2 (by omega) symD rfl⟩
  · have hp' := h.1 p hp; clear hp h; revert p hp'; decide
  · rcases n with _ | k <;> [simp; exact h.2 (by omega) symA rfl]
  · rintro rfl; simp only [Nat.mul_zero, WordMorphism.iterWord_zero, List.mem_singleton]; decide

/-- The 12-element finite set `T` of length-2 words `[p, q]` over `Bool × Bool` with `p ≠ q`. -/
@[expose] def thueMorseDistinctPairs : Finset (List (Bool × Bool)) :=
  ((Finset.univ : Finset ((Bool × Bool) × (Bool × Bool))).filter (fun pq ↦ pq.1 ≠ pq.2)).image
    fun pq ↦ [pq.1, pq.2]
/-- Definitional unfolding of `thueMorseDistinctPairs`. -/
lemma thueMorseDistinctPairs_def : thueMorseDistinctPairs =
    ((Finset.univ : Finset ((Bool × Bool) × (Bool × Bool))).filter (fun pq ↦ pq.1 ≠ pq.2)).image
      fun pq ↦ [pq.1, pq.2] := by rfl
/-- `thueMorseDistinctPairs` consists of `12` distinct-symbol 2-blocks. -/
theorem card_thueMorseDistinctPairs : thueMorseDistinctPairs.card = 12 := by decide
@[simp] lemma mem_thueMorseDistinctPairs {u : List (Bool × Bool)} :
    u ∈ thueMorseDistinctPairs ↔ ∃ p q : Bool × Bool, p ≠ q ∧ [p, q] = u := by
  simp only [thueMorseDistinctPairs_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]
private lemma thueMorseDiagBeta_infix_of_infix {u v : List (Bool × Bool)} (h : u <:+: v) :
    thueMorseDiagBeta u <:+: thueMorseDiagBeta v := by
  have hpref : ∀ a b, thueMorseDiagBeta a <+: thueMorseDiagBeta (a ++ b) := fun a b ↦ by
    induction a with | nil => exact List.nil_prefix | cons p a ih =>
      cases a with | nil => exact List.nil_prefix | cons q a' =>
        rcases ih with ⟨r, hr⟩; exact ⟨r, by simp [hr]⟩
  have hsuff : ∀ a b, thueMorseDiagBeta b <:+ thueMorseDiagBeta (a ++ b) := fun a b ↦ by
    induction a with | nil => exact List.suffix_rfl | cons x a ih =>
      cases hab : a ++ b with
      | nil => obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.mp hab; exact List.nil_suffix
      | cons y r =>
        rw [List.cons_append, hab, thueMorseDiagBeta_cons_cons, ← hab]
        exact ih.trans (List.suffix_cons _ _)
  rcases h with ⟨s, t, rfl⟩; rw [List.append_assoc]
  exact (hpref u t).isInfix.trans (hsuff s (u ++ t)).isInfix
private lemma thueMorseDistinctPairs_in_sigma_and_beta_sigma :
    (∀ v ∈ thueMorseDistinctPairs, ∃ u ∈ thueMorseDistinctPairs,
      v <:+: thueMorseDiagSubst.expand u) ∧
    (∀ v ∈ thueMorseDistinctPairs, ∃ u ∈ thueMorseDistinctPairs,
      v <:+: thueMorseDiagBeta (thueMorseDiagSubst.expand u)) := by decide
/-- Propagation of the 12-pair property from `d_n` (`n ≥ 1`) to both `d_{2n}` and `d_{2n - 1}`. -/
theorem thueMorseDistinctPairs_propagate {n : ℕ} (hn : 1 ≤ n)
    (hall : ∀ u ∈ thueMorseDistinctPairs,
      u <:+: List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) n) :
    (∀ v ∈ thueMorseDistinctPairs,
      v <:+: List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 * n)) ∧
    (∀ v ∈ thueMorseDistinctPairs,
      v <:+: List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (2 * n - 1)) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨u, hu, hvu⟩ := thueMorseDistinctPairs_in_sigma_and_beta_sigma.1 v hv
    rw [prop_diag_even]; exact hvu.trans (thueMorseDiagSubst.expand_infix_of_infix (hall u hu))
  · obtain ⟨u, hu, hvu⟩ := thueMorseDistinctPairs_in_sigma_and_beta_sigma.2 v hv
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, prop_diag_odd,
      show 2 * m + 2 = 2 * (m + 1) by omega, prop_diag_even]
    exact hvu.trans (thueMorseDiagBeta_infix_of_infix
      (thueMorseDiagSubst.expand_infix_of_infix (hall u hu)))
/-- Obstruction witness on `d_4` (`4 = 2^1 + 2^1`) and `d_6` (`6 = 2^2 + 2^1`): `[symA, symB] ∈
thueMorseDistinctPairs` fails to occur in either `d_4` or `d_6`. -/
theorem not_all_thueMorseDistinctPairs_diag_four :
    [symA, symB] ∈ thueMorseDistinctPairs ∧
      ¬ ([symA, symB] <:+: List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) 4) ∧
      ¬ (∀ u ∈ thueMorseDistinctPairs,
        u <:+: List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) 6) := by
  refine ⟨by decide, by rw [diagWord₀_thueMorse_four]; decide, fun h ↦ ?_⟩
  have h6 := h [symA, symB] (by decide)
  rw [show (6 : ℕ) = 2 * 3 from rfl, prop_diag_even, diagWord₀_thueMorse_three] at h6
  revert h6; decide

/-- Lower antidiagonal `d_i` (`1 ≤ i ≤ 2 ^ n`) of `τ^n(s)`, reading `(x, i - 1 - x)`. -/
@[expose] def tauBlockLowerDiag (s : Bool × Bool) (n i : ℕ) : List (Bool × Bool) :=
  if i ≤ 2 ^ n then (List.range i).filterMap fun x ↦
    (directProdIter thueMorseSubst thueMorseSubst s.1 s.2 n)[x]?.bind (·[i - 1 - x]?) else []
/-- Upper antidiagonal `d^+_i` (`1 ≤ i ≤ 2 ^ n - 1`) of `τ^n(s)` on `(x, 2 ^ n - 1 + i - x)`. -/
@[expose] def tauBlockUpperDiag (s : Bool × Bool) (n i : ℕ) : List (Bool × Bool) :=
  if 1 ≤ i then (List.range (2 ^ n - i)).filterMap fun k ↦
    (directProdIter thueMorseSubst thueMorseSubst s.1 s.2 n)[i + k]?.bind
      (·[2 ^ n - 1 + i - (i + k)]?) else []
/-- Definitional unfolding of `tauBlockLowerDiag`. -/
lemma tauBlockLowerDiag_def (s : Bool × Bool) (n i : ℕ) :
    tauBlockLowerDiag s n i = if i ≤ 2 ^ n then (List.range i).filterMap fun x ↦
      (directProdIter thueMorseSubst thueMorseSubst s.1 s.2 n)[x]?.bind (·[i - 1 - x]?) else [] :=
  by rfl
/-- Definitional unfolding of `tauBlockUpperDiag`. -/
lemma tauBlockUpperDiag_def (s : Bool × Bool) (n i : ℕ) :
    tauBlockUpperDiag s n i = if 1 ≤ i then (List.range (2 ^ n - i)).filterMap fun k ↦
      (directProdIter thueMorseSubst thueMorseSubst s.1 s.2 n)[i + k]?.bind
        (·[2 ^ n - 1 + i - (i + k)]?) else [] := by rfl
/-- For `i ≤ 2 ^ n`, `tauBlockLowerDiag symA n i` coincides with `d_i`. -/
theorem diagWord₀_thueMorse_eq_tauBlockLowerDiag {n i : ℕ} (hi : i ≤ 2 ^ n) :
    List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) i =
      tauBlockLowerDiag symA n i := by
  have hi' : i ≤ (thueMorseSubst.iterWord false n).length := by
    rwa [length_thueMorseSubst_iterWord]
  rw [← thueMorseSubst_fixedPoint_eq,
    diagWord₀_eq_directProdIter_diag isProlongable_thueMorseSubst hi', tauBlockLowerDiag_def]
  simp only [hi, ↓reduceIte, symA_fst, symA_snd]
/-- In `τ^3(symA)`, both upper diagonals `d^+_6` and `d^+_7` avoid `symA`. -/
theorem not_symA_mem_tauBlockUpperDiag_three_six_seven :
    symA ∉ tauBlockUpperDiag symA 3 6 ∧ symA ∉ tauBlockUpperDiag symA 3 7 := by decide
private lemma filterMap_eq_map_of_forall_mem {α β : Type*} {l : List α} {f : α → Option β}
    {g : α → β} (h : ∀ a ∈ l, f a = some (g a)) : l.filterMap f = l.map g := by
  induction l with | nil => rfl | cons a l ih =>
    simp only [List.filterMap_cons, List.map_cons, h a List.mem_cons_self,
      ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]
private lemma tauBlockLowerDiag_eq_map (s : Bool × Bool) {n i : ℕ} (hi : i ≤ 2 ^ n) :
    tauBlockLowerDiag s n i = (List.range i).map fun x ↦
      (bne s.1 (TauCeti.thueMorse x), bne s.2 (TauCeti.thueMorse (i - 1 - x))) := by
  rw [tauBlockLowerDiag_def]; simp only [hi, ↓reduceIte]
  refine filterMap_eq_map_of_forall_mem fun x hx ↦ ?_; rw [List.mem_range] at hx
  rw [List.getElem?_eq_getElem (by simp; omega), Option.bind_some,
    List.getElem?_eq_getElem (by simp; omega), getElem_directProdIter,
    thueMorseSubst_iterWord_getElem, thueMorseSubst_iterWord_getElem]
private lemma tauBlockUpperDiag_eq_map (s : Bool × Bool) {n i : ℕ} (hi : 1 ≤ i) :
    tauBlockUpperDiag s n i = (List.range (2 ^ n - i)).map fun k ↦
      (bne s.1 (TauCeti.thueMorse (i + k)), bne s.2 (TauCeti.thueMorse (2 ^ n - 1 - k))) := by
  rw [tauBlockUpperDiag_def]; simp only [hi, ↓reduceIte]
  refine filterMap_eq_map_of_forall_mem fun k hk ↦ ?_; rw [List.mem_range] at hk
  rw [show 2 ^ n - 1 + i - (i + k) = 2 ^ n - 1 - k by omega,
    List.getElem?_eq_getElem (by simp; omega), Option.bind_some,
    List.getElem?_eq_getElem (by simp; omega), getElem_directProdIter,
    thueMorseSubst_iterWord_getElem, thueMorseSubst_iterWord_getElem]
/-- Reversal symmetry of `thueMorseSubst.iterWord`: even iterates are palindromes, while odd
iterates reverse to the iterate of the negated letter. -/
theorem reverse_thueMorseSubst_iterWord (b : Bool) (n : ℕ) :
    (thueMorseSubst.iterWord b n).reverse =
      if Even n then thueMorseSubst.iterWord b n else thueMorseSubst.iterWord (!b) n := by
  induction n generalizing b with
  | zero => simp [WordMorphism.iterWord_zero]
  | succ n ih =>
    rw [thueMorseSubst_iterWord_succ_append, List.reverse_append, ih (!b), ih b]
    by_cases hn : Even n <;> simp [Nat.even_add_one, hn, thueMorseSubst_iterWord_succ_append]
private lemma thueMorse_complement_index {n m : ℕ} (hm : m < 2 ^ n) :
    TauCeti.thueMorse (2 ^ n - 1 - m) =
      if Even n then TauCeti.thueMorse m else !TauCeti.thueMorse m := by
  have hrev : ((thueMorseSubst.iterWord false n).reverse)[m]'(by simp [hm]) =
      TauCeti.thueMorse (2 ^ n - 1 - m) := by
    simp [List.getElem_reverse, thueMorseSubst_iterWord_false_getElem]
  rw [← hrev]; simp only [reverse_thueMorseSubst_iterWord]; split_ifs
  · exact thueMorseSubst_iterWord_false_getElem n _
  · rw [thueMorseSubst_iterWord_getElem]; simp
/-- Reversing `d^+_i` (`1 ≤ i < 2^n`) of `τ^n(s)` yields the `(2^n - i)`-th lower diagonal of
`τ^n(if Even n then s else (!s.1, !s.2))`. -/
theorem reverse_tauBlockUpperDiag (s : Bool × Bool) (n : ℕ) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i < 2 ^ n) : (tauBlockUpperDiag s n i).reverse =
      tauBlockLowerDiag (if Even n then s else (!s.1, !s.2)) n (2 ^ n - i) := by
  rw [tauBlockUpperDiag_eq_map s hi₁, tauBlockLowerDiag_eq_map _ (by omega)]
  refine List.ext_getElem (by simp) fun x hx₁ _ ↦ ?_
  simp only [List.length_reverse, List.length_map, List.length_range] at hx₁
  simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, show i + (2 ^ n - i - 1 - x) = 2 ^ n - 1 - x by omega,
    thueMorse_complement_index (by omega : x < 2 ^ n),
    thueMorse_complement_index (by omega : 2 ^ n - i - 1 - x < 2 ^ n)]
  by_cases hn : Even n <;> simp only [hn, ↓reduceIte]
  cases s.1 <;> cases s.2 <;>
    cases TauCeti.thueMorse x <;> cases TauCeti.thueMorse (2 ^ n - i - 1 - x) <;> rfl
/-- Lower diagonals `i ≤ 2 ^ n` stabilize under `n ↦ n + 1`. -/
theorem tauBlockLowerDiag_succ_of_le (s : Bool × Bool) (n : ℕ) {i : ℕ} (hi : i ≤ 2 ^ n) :
    tauBlockLowerDiag s (n + 1) i = tauBlockLowerDiag s n i := by
  rw [tauBlockLowerDiag_eq_map s (le_trans hi (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))),
    tauBlockLowerDiag_eq_map s hi]
/-- Quadrant concatenation formula for lower diagonals `2^n + j` (`1 ≤ j < 2^n`) of
`τ^{n+1}(s)`. -/
theorem tauBlockLowerDiag_succ_add (s : Bool × Bool) (n : ℕ) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j < 2 ^ n) :
    tauBlockLowerDiag s (n + 1) (2 ^ n + j) = tauBlockLowerDiag (s.1, !s.2) n j ++
      tauBlockUpperDiag s n j ++ tauBlockLowerDiag (!s.1, s.2) n j := by
  rw [tauBlockLowerDiag_eq_map s (by rw [pow_succ]; omega), tauBlockLowerDiag_eq_map _ hj₂.le,
    tauBlockUpperDiag_eq_map s hj₁, tauBlockLowerDiag_eq_map _ hj₂.le,
    show List.range (2 ^ n + j) = List.range (j + (2 ^ n - j) + j) by congr 1; omega,
    List.range_add, List.range_add, List.map_append, List.map_append, List.map_map, List.map_map,
    show j + (2 ^ n - j) = 2 ^ n by omega]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (List.map_congr_left fun x hx ↦ ?_)
    (List.map_congr_left fun k hk ↦ ?_)) (List.map_congr_left fun k hk ↦ ?_)
  · rw [List.mem_range] at hx; rw [show 2 ^ n + j - 1 - x = 2 ^ n + (j - 1 - x) by omega,
      TauCeti.thueMorse_two_pow_add (by omega)]
    cases s.2 <;> cases TauCeti.thueMorse (j - 1 - x) <;> rfl
  · rw [List.mem_range] at hk; dsimp only [Function.comp_apply]
    rw [show 2 ^ n + j - 1 - (j + k) = 2 ^ n - 1 - k by omega]
  · rw [List.mem_range] at hk; dsimp only [Function.comp_apply]
    rw [TauCeti.thueMorse_two_pow_add (by omega),
      show 2 ^ n + j - 1 - (2 ^ n + k) = j - 1 - k by omega]
    cases s.1 <;> cases TauCeti.thueMorse k <;> rfl
private lemma tauBlockLowerDiag_map_bne (s : Bool × Bool) (n : ℕ) {i : ℕ} (hi : i ≤ 2 ^ n) :
    tauBlockLowerDiag s n i =
      (tauBlockLowerDiag symA n i).map fun p ↦ (bne s.1 p.1, bne s.2 p.2) := by
  rw [tauBlockLowerDiag_eq_map s hi, tauBlockLowerDiag_eq_map symA hi, List.map_map]
  exact List.map_congr_left fun x _ ↦ by simp [symA_fst, symA_snd]
private lemma map_bne_thueMorseDiagSubst_expand (s : Bool × Bool) (w : List (Bool × Bool)) :
    (thueMorseDiagSubst.expand w).map (fun p ↦ (bne s.1 p.1, bne s.2 p.2)) =
      thueMorseDiagSubst.expand (w.map fun p ↦ (bne s.1 p.1, bne s.2 p.2)) := by
  induction w with | nil => rfl | cons p w ih =>
    simp only [List.map_cons, WordMorphism.expand_cons, List.map_append, ih,
      thueMorseDiagSubst_mapLetter, List.map_nil]
    cases s.1 <;> cases s.2 <;> cases p.1 <;> cases p.2 <;> rfl
/-- `2^k`-th lower diagonal of `τ^n(s)` (`k ≤ n`) equals `thueMorseDiagSubst.iterWord s k`. -/
theorem tauBlockLowerDiag_two_pow (s : Bool × Bool) {n k : ℕ} (hk : k ≤ n) :
    tauBlockLowerDiag s n (2 ^ k) = thueMorseDiagSubst.iterWord s k := by
  have hk_pow : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
  rw [tauBlockLowerDiag_map_bne s n hk_pow, ← diagWord₀_thueMorse_eq_tauBlockLowerDiag hk_pow,
    diagWord₀_thueMorse_two_pow k]; clear hk hk_pow; induction k with
  | zero => rcases s with ⟨_ | _, _ | _⟩ <;> rfl
  | succ k ih =>
    rw [WordMorphism.iterWord_succ, map_bne_thueMorseDiagSubst_expand, ih,
      WordMorphism.iterWord_succ]
/-- Witness for the upper-diagonal power-of-2 index convention at `n = 5`: `24 ∉ {27..31}`,
`24` is not a power of `2`, yet `symA ∉ tauBlockUpperDiag symA 5 24` (`2^5 - 24 = 8 = 2^3`). -/
theorem not_symA_mem_tauBlockUpperDiag_five_24 :
    (24 : ℕ) ∉ ({27, 28, 29, 30, 31} : Set ℕ) ∧ (¬ ∃ N : ℕ, 2 ≤ N ∧ 24 = 2 ^ N) ∧
      symA ∉ tauBlockUpperDiag symA 5 24 := by
  refine ⟨by simp, ?_, fun hmem ↦ ?_⟩
  · rintro ⟨N, _, hN⟩
    rcases (by omega : N = 2 ∨ N = 3 ∨ N = 4 ∨ 5 ≤ N) with rfl | rfl | rfl | hge <;> try omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hge; omega
  · have hrev := List.mem_reverse.mpr hmem
    rw [reverse_tauBlockUpperDiag symA 5 (by decide) (by decide)] at hrev
    simp only [show ¬ Even 5 from by decide, ↓reduceIte, show (!symA.1, !symA.2) = symD from rfl,
      show 2 ^ 5 - 24 = 2 ^ 3 from rfl,
      tauBlockLowerDiag_two_pow symD (n := 5) (k := 3) (by decide)] at hrev; revert hrev; decide
private lemma base_four_symA_all_symbols :
    ∀ i : Fin 17, 1 ≤ i.1 → i.1 ∉ ([1, 2, 3, 4, 5, 8, 16] : List ℕ) →
      ∀ p : Bool × Bool, p ∈ tauBlockLowerDiag symA 4 i.1 := by decide
private lemma le_half_of_not_good {n k : ℕ} (hn : 4 ≤ n) (hk : k < 2 ^ n)
    (hbad : ¬ (k ∉ ({1, 2, 3, 4, 5} : Set ℕ) ∧ ¬ ∃ N : ℕ, 2 ≤ N ∧ k = 2 ^ N)) :
    k ≤ 2 ^ (n - 1) := by
  have h8 : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (show 3 ≤ n - 1 by omega)
  by_contra hgt; apply hbad; refine ⟨?_, fun ⟨N, _, hN⟩ ↦ hgt ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · subst hN; have hN : N < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk
    exact Nat.pow_le_pow_right (by decide) (by omega)
private lemma mem_all_symbols_tauBlockLowerDiag {n : ℕ} (hn : 4 ≤ n) (s : Bool × Bool) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ 2 ^ n) (h5 : i ∉ ({1, 2, 3, 4, 5} : Set ℕ))
    (hpow : ¬ ∃ N : ℕ, 2 ≤ N ∧ i = 2 ^ N) (q : Bool × Bool) : q ∈ tauBlockLowerDiag s n i := by
  induction n, hn using Nat.le_induction generalizing s i q with
  | base =>
    rw [tauBlockLowerDiag_map_bne s 4 hi₂, List.mem_map]
    refine ⟨(bne s.1 q.1, bne s.2 q.2), base_four_symA_all_symbols ⟨i, by omega⟩ hi₁ ?_ _, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        solve | (apply h5; simp) | (refine hpow ⟨3, ?_, rfl⟩; decide) |
          (refine hpow ⟨4, ?_, rfl⟩; decide)
    · rcases s with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;> rfl
  | succ n hn ih =>
    by_cases hle : i ≤ 2 ^ n
    · rw [tauBlockLowerDiag_succ_of_le s n hle]; exact ih s hi₁ hle h5 hpow q
    · have hi_lt : i < 2 ^ (n + 1) := lt_of_le_of_ne hi₂ fun heq ↦ hpow ⟨n + 1, by omega, heq⟩
      set j := i - 2 ^ n; have hj₁ : 1 ≤ j := by omega
      have hj₂ : j < 2 ^ n := by rw [pow_succ] at hi_lt; omega
      rw [show i = 2 ^ n + j by omega, tauBlockLowerDiag_succ_add s n hj₁ hj₂, List.mem_append,
        List.mem_append]
      by_cases hj_good : j ∉ ({1, 2, 3, 4, 5} : Set ℕ) ∧ ¬ ∃ N : ℕ, 2 ≤ N ∧ j = 2 ^ N
      · exact Or.inl (Or.inl (ih (s.1, !s.2) hj₁ hj₂.le hj_good.1 hj_good.2 q))
      · by_cases hup_good :
            2 ^ n - j ∉ ({1, 2, 3, 4, 5} : Set ℕ) ∧ ¬ ∃ M : ℕ, 2 ≤ M ∧ 2 ^ n - j = 2 ^ M
        · refine Or.inl (Or.inr (List.mem_reverse.mp ?_))
          rw [reverse_tauBlockUpperDiag s n hj₁ hj₂]
          exact ih _ (by omega) (by omega) hup_good.1 hup_good.2 q
        · have hj_le := le_half_of_not_good hn hj₂ hj_good
          have hup_le := le_half_of_not_good hn (by omega) hup_good
          have h2n_dbl : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
            rw [← Nat.two_mul, ← pow_succ', show n - 1 + 1 = n by omega]
          have hj_mid : j = 2 ^ (n - 1) := by omega
          set s₁ : Bool × Bool := (s.1, !s.2)
          set s₂ : Bool × Bool := if Even n then s else (!s.1, !s.2)
          by_cases hq_eq : (q.1 == q.2) = ((s₁.1 == s₁.2) == decide (Even (n - 1)))
          · refine Or.inl (Or.inl ?_); rw [hj_mid, tauBlockLowerDiag_two_pow s₁ (by omega)]
            exact (thueMorseDiagSubst_iterWord_eq_parity s₁ (n - 1)).2 (by omega) q hq_eq
          · refine Or.inl (Or.inr (List.mem_reverse.mp ?_))
            rw [reverse_tauBlockUpperDiag s n hj₁ hj₂, show 2 ^ n - j = 2 ^ (n - 1) by omega,
              tauBlockLowerDiag_two_pow s₂ (by omega)]
            refine (thueMorseDiagSubst_iterWord_eq_parity s₂ (n - 1)).2 (by omega) q ?_
            have hev_sub : decide (Even (n - 1)) = !decide (Even n) := by
              by_cases h : Even n <;> simp [Nat.even_sub (by omega : 1 ≤ n), h]
            by_cases hev : Even n <;> simp only [s₁, s₂, hev, ↓reduceIte, hev_sub] at hq_eq ⊢ <;>
              (revert hq_eq; cases q.1 <;> cases q.2 <;> cases s.1 <;> cases s.2 <;> decide)
/-- **Sharp lower-diagonal inductive invariant for `τ^n` squares (`n ≥ 4`)**: for every
`s : Bool × Bool`, target `P ∈ {{symA}, {symD}, {symB, symC}}`, and `1 ≤ i ≤ 2^n` outside
`{1..5}` and `{2^N | N ≥ 2}`, `tauBlockLowerDiag s n i` meets `P`. -/
theorem tauBlockLowerDiag_meets_target {n : ℕ} (hn : 4 ≤ n) (s : Bool × Bool)
    {P : Set (Bool × Bool)} (hP : P = {symA} ∨ P = {symD} ∨ P = {symB, symC}) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ 2 ^ n) (h5 : i ∉ ({1, 2, 3, 4, 5} : Set ℕ))
    (hpow : ¬ ∃ N : ℕ, 2 ≤ N ∧ i = 2 ^ N) : ∃ p ∈ P, p ∈ tauBlockLowerDiag s n i := by
  have hall := mem_all_symbols_tauBlockLowerDiag hn s hi₁ hi₂ h5 hpow
  rcases hP with rfl | rfl | rfl
  · exact ⟨symA, rfl, hall symA⟩
  · exact ⟨symD, rfl, hall symD⟩
  · exact ⟨symB, Set.mem_insert symB _, hall symB⟩
/-- **Sharp upper-diagonal inductive invariant for `τ^n` squares (`n ≥ 4`)**: for every
`s : Bool × Bool`, target `P ∈ {{symA}, {symD}, {symB, symC}}`, and `1 ≤ i ≤ 2^n - 1` with
`2^n - i` outside `{1..5}` and `{2^N | N ≥ 2}`, `tauBlockUpperDiag s n i` meets `P`. -/
theorem tauBlockUpperDiag_meets_target {n : ℕ} (hn : 4 ≤ n) (s : Bool × Bool)
    {P : Set (Bool × Bool)} (hP : P = {symA} ∨ P = {symD} ∨ P = {symB, symC}) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ 2 ^ n - 1) (h5 : 2 ^ n - i ∉ ({1, 2, 3, 4, 5} : Set ℕ))
    (hpow : ¬ ∃ N : ℕ, 2 ≤ N ∧ 2 ^ n - i = 2 ^ N) : ∃ p ∈ P, p ∈ tauBlockUpperDiag s n i := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨p, hpP, hpmem⟩ := tauBlockLowerDiag_meets_target hn
    (if Even n then s else (!s.1, !s.2)) hP (by omega) (by omega) h5 hpow
  exact ⟨p, hpP, List.mem_reverse.mp (by rwa [reverse_tauBlockUpperDiag s n hi₁ (by omega)])⟩

end PowerOfTwoDiagonalsAndSquareInduction

section SumsetTheorem

open scoped Pointwise

private lemma odd_pow_sub_one_iff_of_lt_five {k : ℕ} (hk : k < 5) :
    (∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1) ↔ k = 1 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨0, by omega⟩⟩
  rcases (by omega : n = 0 ∨ 1 ≤ n) with rfl | hn1; · omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ 2 * n + 1 by omega); omega
private lemma even_pow_sub_one_iff_of_lt_five {k : ℕ} (hk : k < 5) :
    (∃ n : ℕ, k = 2 ^ (2 * n) - 1) ↔ k = 0 ∨ k = 3 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2 <;> try omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2 * n by omega); omega
private lemma diag_thueMorse_mem_iff (k : ℕ) :
    let d := List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse) (k + 1)
    (symA ∈ d ↔ (k ≠ 2 ∧ k ≠ 4) ∧ ¬ ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1) ∧
    (symD ∈ d ↔ k ≠ 0 ∧ ¬ ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1) ∧
    ((symB ∈ d ∨ symC ∈ d) ↔ ¬ ∃ n : ℕ, k = 2 ^ (2 * n) - 1) := by
  dsimp only; by_cases hk5 : k < 5
  · rw [diagWord₀_thueMorse_eq_tauBlockLowerDiag (n := 3) (by omega),
      odd_pow_sub_one_iff_of_lt_five hk5, even_pow_sub_one_iff_of_lt_five hk5]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  · by_cases hodd : ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1
    · obtain ⟨n, hn⟩ := hodd; have := Nat.one_le_two_pow (n := 2 * n + 1)
      have hne_ev : ¬ ∃ m : ℕ, k = 2 ^ (2 * m) - 1 := fun ⟨m, hm⟩ ↦ by
        have := Nat.one_le_two_pow (n := 2 * m)
        have := (Nat.pow_right_inj (by decide)).mp (show 2 ^ (2 * n + 1) = 2 ^ (2 * m) by omega)
        omega
      rw [show k + 1 = 2 ^ (2 * n + 1) by omega]; have ho := diagWord₀_thueMorse_two_pow_odd n
      exact ⟨⟨fun h ↦ absurd (ho.1 symA h) (by decide), fun ⟨_, c⟩ ↦ (c ⟨n, hn⟩).elim⟩,
        ⟨fun h ↦ absurd (ho.1 symD h) (by decide), fun ⟨_, c⟩ ↦ (c ⟨n, hn⟩).elim⟩,
        ⟨fun _ ↦ hne_ev, fun _ ↦ Or.inl ho.2.1⟩⟩
    · by_cases hev : ∃ n : ℕ, k = 2 ^ (2 * n) - 1
      · obtain ⟨n, hn⟩ := hev; have := Nat.one_le_two_pow (n := 2 * n)
        have hn1 : 1 ≤ n := by rcases n with _ | n <;> omega
        rw [show k + 1 = 2 ^ (2 * n) by omega]; have he := diagWord₀_thueMorse_two_pow_even n
        exact ⟨⟨fun _ ↦ ⟨by omega, hodd⟩, fun _ ↦ he.2.1⟩,
          ⟨fun _ ↦ ⟨by omega, hodd⟩, fun _ ↦ he.2.2.2 hn1⟩,
          ⟨fun h ↦ h.elim (fun hB ↦ absurd (he.1 symB hB) (by decide))
            (fun hC ↦ absurd (he.1 symC hC) (by decide)), fun c ↦ (c ⟨n, hn⟩).elim⟩⟩
      · have hpow : ¬ ∃ N : ℕ, 2 ≤ N ∧ k + 1 = 2 ^ N := by
          rintro ⟨N, _, hN⟩; rcases Nat.mod_two_eq_zero_or_one N with h | h
          · exact hev ⟨N / 2, by rw [show 2 * (N / 2) = N by omega]; omega⟩
          · exact hodd ⟨N / 2, by rw [show 2 * (N / 2) + 1 = N by omega]; omega⟩
        have hle : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        have hall : ∀ q, q ∈ List.diagWord₀ (prodArray TauCeti.thueMorse TauCeti.thueMorse)
            (k + 1) := fun q ↦ by
          rw [diagWord₀_thueMorse_eq_tauBlockLowerDiag hle]
          exact mem_all_symbols_tauBlockLowerDiag (by omega) symA (by omega) hle (by simp; omega)
            hpow q
        exact ⟨⟨fun _ ↦ ⟨by omega, hodd⟩, fun _ ↦ hall symA⟩,
          ⟨fun _ ↦ ⟨by omega, hodd⟩, fun _ ↦ hall symD⟩,
          ⟨fun _ ↦ hev, fun _ ↦ Or.inl (hall symB)⟩⟩

/-- **Sumset `A + A` of the Thue–Morse `0`-positions**:
`thueMorseA + thueMorseA = Set.univ \ ({2, 4} ∪ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1})`. -/
theorem th_TM_AA : thueMorseA + thueMorseA =
    Set.univ \ ({2, 4} ∪ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1}) := by
  rw [thueMorseA_def, fiberPos₀_add_self_eq_diagWord₀]; ext k
  simpa only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using (diag_thueMorse_mem_iff k).1
/-- **Repaired sumset `B + B` of the Thue–Morse `1`-positions**:
`thueMorseB + thueMorseB = Set.univ \ ({0} ∪ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1})`. -/
theorem th_TM_BB : thueMorseB + thueMorseB =
    Set.univ \ ({0} ∪ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1}) := by
  rw [thueMorseB_def, fiberPos₀_true_add_self_eq_diagWord₀]; ext k
  simpa only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
    Set.mem_singleton_iff, not_or] using (diag_thueMorse_mem_iff k).2.1
/-- **Counterexample to the unrepaired `B + B` display**: `0 ∉ thueMorseB + thueMorseB` whereas
`0 ∉ {2^(2n + 1) - 1 | n : ℕ}`. -/
theorem th_TM_BB_unrepaired_false :
    thueMorseB + thueMorseB ≠ Set.univ \ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1} := by
  intro heq; have h0 : 0 ∉ thueMorseB + thueMorseB := by rw [th_TM_BB]; simp
  exact h0 (heq ▸ ⟨trivial, (odd_pow_sub_one_iff_of_lt_five (by decide : 0 < 5)).not.mpr
    (by decide)⟩)
/-- **Mixed sumset `A + B` of the Thue–Morse `0`- and `1`-positions**:
`thueMorseA + thueMorseB = Set.univ \ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n) - 1}`. -/
theorem th_TM_AB :
    thueMorseA + thueMorseB = Set.univ \ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n) - 1} := by
  rw [thueMorseA_def, thueMorseB_def, fiberPos₀_false_add_true_eq_diagWord₀]; ext k
  simpa only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and] using
    (diag_thueMorse_mem_iff k).2.2
/-- **Complete Thue–Morse sumset package**: characterizations of `A + A`, `B + B`, and `A + B`. -/
theorem th_TM :
    thueMorseA + thueMorseA = Set.univ \ ({2, 4} ∪ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1}) ∧
      thueMorseB + thueMorseB = Set.univ \ ({0} ∪ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n + 1) - 1}) ∧
      thueMorseA + thueMorseB = Set.univ \ {k : ℕ | ∃ n : ℕ, k = 2 ^ (2 * n) - 1} :=
  ⟨th_TM_AA, th_TM_BB, th_TM_AB⟩
private lemma thueMorse_eq_getElem_four {k : ℕ} (hk : k < 16) : TauCeti.thueMorse k =
    (thueMorseSubst.iterWord false 4)[k]'(by rw [length_thueMorseSubst_iterWord]; exact hk) :=
  (thueMorseSubst_iterWord_false_getElem 4 _).symm
/-- Concrete membership and exclusion boundary witnesses at `0`, `7 = 2^3 - 1`, and
`15 = 2^4 - 1` across `A + A`, `B + B`, and `A + B`. -/
theorem th_TM_boundary_witnesses :
    0 ∈ thueMorseA + thueMorseA ∧ 0 ∉ thueMorseB + thueMorseB ∧ 0 ∉ thueMorseA + thueMorseB ∧
      7 ∉ thueMorseA + thueMorseA ∧ 7 ∉ thueMorseB + thueMorseB ∧ 7 ∈ thueMorseA + thueMorseB ∧
      15 ∈ thueMorseA + thueMorseA ∧ 15 ∈ thueMorseB + thueMorseB ∧
      15 ∉ thueMorseA + thueMorseB := by
  refine ⟨⟨0, by simp, 0, by simp, rfl⟩, by rw [th_TM_BB]; simp,
    by rw [th_TM_AB]; exact fun ⟨_, h⟩ ↦ h ⟨0, rfl⟩,
    by rw [th_TM_AA]; exact fun ⟨_, h⟩ ↦ h (Or.inr ⟨1, rfl⟩),
    by rw [th_TM_BB]; exact fun ⟨_, h⟩ ↦ h (Or.inr ⟨1, rfl⟩),
    ⟨0, by simp, 7, by rw [mem_thueMorseB, thueMorse_eq_getElem_four (by decide)]; decide, rfl⟩,
    ⟨0, by simp, 15, by rw [mem_thueMorseA, thueMorse_eq_getElem_four (by decide)]; decide, rfl⟩,
    ⟨7, by rw [mem_thueMorseB, thueMorse_eq_getElem_four (by decide)]; decide,
     8, by rw [mem_thueMorseB, thueMorse_eq_getElem_four (by decide)]; decide, rfl⟩,
    by rw [th_TM_AB]; exact fun ⟨_, h⟩ ↦ h ⟨2, rfl⟩⟩

end SumsetTheorem

end Papers.arxiv_2105_04959
