module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02777.DyckCompleteAndVinculoids
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Nat.Prime.Nth

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5.4 Automata and Regular Expressions for `v4`

Formalization of the `v4` Section 5.4 automata and regular-expression results from Childress,
*Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`), proved
unconditionally under standard Lean axioms.

## Main declarations

* `stdQuasiMinRPFLang_not_isRegular`: non-regularity of `𝒟_{r_qmin}` via the pumping lemma.
* `primorialDyckRegex`, `primorialDyckRegex_map_matches_eq`: binary regular expression
  `10|(1100)+` recognizing the primorial Dyck natural numbers `∏_{i < k} p_i`.
* `sqrtPrimeDyckRegex`, `sqrtPrimeDyckRegex_map_matches_eq`,
  `contiguousEmptyPairs_add_ratCounterexampleWord_mem_stdQuasiMinRPFLang`,
  `rpfRealEval_contiguousEmptyPairs_add_ratCounterexampleWord`: binary regular expression
  `(10)*11101000` recognizing the square roots of prime numbers in `𝒟_{r_qmin}`.
-/

public section

namespace Papers.arxiv_2102_02777

open scoped Computability

private lemma toList_add_eq (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList := rfl
private lemma toList_nest_eq (p : DyckWord) :
    p.nest.toList = [DyckStep.U] ++ p.toList ++ [DyckStep.D] := rfl

private lemma lang_singleton_mul_singleton {α : Type*} (x y : List α) :
    ({x} : Language α) * {y} = {x ++ y} := by
  ext w; rw [Language.mem_mul]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by
    obtain rfl : a = x := ha; obtain rfl : b = y := hb; exact hab.symm,
    fun hw ↦ ⟨x, rfl, y, rfl, hw.symm⟩⟩

/-! ### Non-regularity of `𝒟_{r_qmin}` -/

/-- The standard quasiminimal RPF language `stdQuasiMinRPFLang` is not regular (`RPFs.tex`
Section 5.4). -/
theorem stdQuasiMinRPFLang_not_isRegular : ¬ stdQuasiMinRPFLang.IsRegular := by
  intro hreg
  obtain ⟨σ, _, M, hM⟩ := Language.isRegular_iff.{0, 0}.mp hreg
  let k := Fintype.card σ + 1
  let x := List.replicate k DyckStep.U ++ List.replicate k DyckStep.D
  have hx : x ∈ M.accepts := by
    rw [hM, stdQuasiMinRPFLang_def]
    exact stdInflationLang_mono (Nat.zero_le 1)
      (stdInflationLang_zero.symm ▸ replicate_U_append_replicate_D_mem_stdMinNatRPFLang k)
  obtain ⟨a, b, c, hx_eq, hab_len, hb_ne, hpump⟩ := M.pumping_lemma hx (by simp [x, k]; omega)
  have hab_rep : a ++ b = List.replicate (a ++ b).length DyckStep.U := by
    have ht := congrArg (List.take (a ++ b).length) hx_eq
    rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
      min_eq_left (by simp; omega : (a ++ b).length ≤ k), List.take_left] at ht
    exact ht.symm
  have hb_D : b.count DyckStep.D = 0 := by
    have h0 := congrArg (List.count DyckStep.D) hab_rep
    simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h0
    omega
  have hb_U_pos : 0 < b.count DyckStep.U := by
    cases b with
    | nil => exact absurd rfl hb_ne
    | cons d bs => cases d with | U => simp | D => simp at hb_D
  have hac_mem : a ++ c ∈ M.accepts := hpump <| Language.mem_mul.mpr
    ⟨a, Language.mem_mul.mpr ⟨a, rfl, [], Language.nil_mem_kstar _, List.append_nil a⟩, c, rfl, rfl⟩
  have hac_cnt := ((mem_dyckLanguage_iff (a ++ c)).mp
    (stdInflationLang_le_dyckLanguage 1 (stdQuasiMinRPFLang_def ▸ (hM ▸ hac_mem)))).2
  have hx_U : x.count DyckStep.U = k := by
    simp only [x, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
    have : (DyckStep.D == DyckStep.U) = false := rfl; simp [this]
  have hx_D : x.count DyckStep.D = k := by
    simp only [x, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
    have : (DyckStep.U == DyckStep.D) = false := rfl; simp [this]
  rw [hx_eq, List.count_append, List.count_append] at hx_U hx_D
  rw [List.count_append, List.count_append] at hac_cnt; omega

/-! ### Primorial regular expression `10|(1100)+` -/

/-- Binary regular expression `10|(1100)+` recognizing the primorial Dyck natural numbers
(`RPFs.tex` Section 5.4). -/
def primorialDyckRegex : RegularExpression Bool :=
  (RegularExpression.char true * RegularExpression.char false) +
    ((RegularExpression.char true * RegularExpression.char true *
        RegularExpression.char false * RegularExpression.char false) *
      (RegularExpression.char true * RegularExpression.char true *
        RegularExpression.char false * RegularExpression.char false).star)

theorem primorialDyckRegex_def :
    primorialDyckRegex =
      (RegularExpression.char true * RegularExpression.char false) +
        ((RegularExpression.char true * RegularExpression.char true *
            RegularExpression.char false * RegularExpression.char false) *
          (RegularExpression.char true * RegularExpression.char true *
            RegularExpression.char false * RegularExpression.char false).star) := by rfl

private lemma emptyPair_nest_toList :
    emptyPair.nest.toList = [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D] := by
  rw [toList_nest_eq, emptyPair_toList]; rfl

private lemma mem_uudd_kstar_iff (u : List DyckStep) :
    u ∈ ({[DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D]} : Language DyckStep)∗ ↔
      ∃ m : ℕ, u = (m • emptyPair.nest).toList := by
  rw [Language.mem_kstar]; refine ⟨?_, ?_⟩
  · rintro ⟨L, rfl, hL⟩; refine ⟨L.length, ?_⟩
    induction L with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatten_cons, show y = [.U, .U, .D, .D] from hL y List.mem_cons_self,
        ih fun z hz ↦ hL z (List.mem_cons_of_mem y hz), List.length_cons, succ_nsmul',
        toList_add_eq, emptyPair_nest_toList]
  · rintro ⟨m, rfl⟩
    refine ⟨List.replicate m [.U, .U, .D, .D], ?_, fun y hy ↦ (List.mem_replicate.mp hy).2⟩
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, ← ih, succ_nsmul', toList_add_eq,
        emptyPair_nest_toList]

private lemma rpfNatSpellWord_primorial (m : ℕ) :
    rpfNatSpellWord (∏ i ∈ Finset.range (m + 1), Nat.nth Nat.Prime i) =
      (m + 1) • emptyPair.nest := by
  have hprod : (∏ i : Fin (List.replicate (m + 1) 1).length,
      (Nat.nth Nat.Prime i.1) ^ (List.replicate (m + 1) 1)[i]) =
      ∏ i ∈ Finset.range (m + 1), Nat.nth Nat.Prime i := by
    have h1 : ∀ i : Fin (List.replicate (m + 1) 1).length,
        (Nat.nth Nat.Prime i.1) ^ (List.replicate (m + 1) 1)[i] = Nat.nth Nat.Prime i.1 := by
      intro i; simp
    simp_rw [h1]
    have h2 : (∏ i : Fin (List.replicate (m + 1) 1).length, Nat.nth Nat.Prime i.1) =
        ∏ i : Fin (m + 1), Nat.nth Nat.Prime i.1 :=
      Fin.prod_congr' (fun i ↦ Nat.nth Nat.Prime i) (List.length_replicate)
    rw [h2, Fin.prod_univ_eq_prod_range]
  have hspell := rpfNatSpellWord_prod_nthPrime (exps := List.replicate (m + 1) 1) (by simp)
    (by simp)
  rw [hprod] at hspell
  simpa [List.map_replicate, List.sum_replicate, emptyPair_def] using hspell

/-- Mapping `primorialDyckRegex` (`10|(1100)+`) under `boolToDyckStep` matches precisely the
minimal natural RPF words evaluating to primorials `∏_{i < k} p_i`. -/
theorem primorialDyckRegex_map_matches_eq :
    (primorialDyckRegex.map boolToDyckStep).matches' =
      { w : List DyckStep | ∃ hw : w ∈ stdMinNatRPFLang,
        ∃ k : ℕ, rpfNatEvalMin ⟨w, hw⟩ = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i } := by
  refine Language.ext fun w ↦ ?_
  have hmap : primorialDyckRegex.map boolToDyckStep =
      (RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.D) +
        ((RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.U *
            RegularExpression.char DyckStep.D * RegularExpression.char DyckStep.D) *
          (RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.U *
            RegularExpression.char DyckStep.D * RegularExpression.char DyckStep.D).star) := by
    simp [primorialDyckRegex_def, RegularExpression.map]
  have hmatches : (primorialDyckRegex.map boolToDyckStep).matches' =
      ({[DyckStep.U, DyckStep.D]} : Language DyckStep) +
        ({[DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D]} : Language DyckStep) *
          ({[DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D]} : Language DyckStep)∗ := by
    rw [hmap]
    simp only [RegularExpression.matches'_add, RegularExpression.matches'_mul,
      RegularExpression.matches'_star, RegularExpression.matches'_char,
      lang_singleton_mul_singleton, List.cons_append, List.nil_append]
  rw [hmatches]
  change w ∈ ({[DyckStep.U, DyckStep.D]} : Language DyckStep) ∨
      w ∈ ({[DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D]} : Language DyckStep) *
        ({[DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D]} : Language DyckStep)∗ ↔ _
  rw [Language.mem_mul]
  refine ⟨fun h ↦ ?_, fun ⟨hw, k, hk⟩ ↦ ?_⟩
  · rcases h with hw1 | ⟨u, hu, v, hv, hw_eq⟩
    · obtain rfl : w = [.U, .D] := hw1
      have h1 : ([DyckStep.U, DyckStep.D] : List DyckStep) = (rpfNatSpellWord 1).toList := by
        rw [rpfNatSpellWord_one]; rfl
      rw [h1]
      exact ⟨rpfNatSpellWord_mem_stdMinNatRPFLang 1, 0, by simp⟩
    · obtain rfl : u = [.U, .U, .D, .D] := hu
      obtain ⟨m, rfl⟩ := (mem_uudd_kstar_iff v).mp hv
      have hw_spell : w = (rpfNatSpellWord (∏ i ∈ Finset.range (m + 1),
          Nat.nth Nat.Prime i)).toList := by
        rw [rpfNatSpellWord_primorial, succ_nsmul', toList_add_eq, emptyPair_nest_toList, hw_eq]
      rw [hw_spell]
      exact ⟨rpfNatSpellWord_mem_stdMinNatRPFLang _, m + 1, by
        rw [rpfNatEvalMin_apply, rpfNatEval_rpfNatSpellWord]⟩
  · have hsp : (rpfNatSpell (rpfNatEvalMin ⟨w, hw⟩) : List DyckStep) = w :=
      congrArg Subtype.val (rpfNatSpell_rpfNatEvalMin ⟨w, hw⟩)
    have hw_eq : w = (rpfNatSpellWord (∏ i ∈ Finset.range k, Nat.nth Nat.Prime i)).toList := by
      rw [← hk, ← rpfNatSpell_coe]; exact hsp.symm
    rcases k with _ | m
    · left; rw [hw_eq, Finset.prod_range_zero, rpfNatSpellWord_one]; rfl
    · right
      rw [hw_eq, rpfNatSpellWord_primorial, succ_nsmul', toList_add_eq, emptyPair_nest_toList]
      exact ⟨[.U, .U, .D, .D], rfl, (m • emptyPair.nest).toList,
        (mem_uudd_kstar_iff _).mpr ⟨m, rfl⟩, rfl⟩

/-! ### Square roots of primes regular expression `(10)*11101000` -/

/-- Binary regular expression `(10)*11101000` recognizing the square roots of prime numbers in
`stdQuasiMinRPFLang` (`RPFs.tex` Section 5.4). -/
def sqrtPrimeDyckRegex : RegularExpression Bool :=
  (RegularExpression.char true * RegularExpression.char false).star *
    (RegularExpression.char true * RegularExpression.char true *
      RegularExpression.char true * RegularExpression.char false *
      RegularExpression.char true * RegularExpression.char false *
      RegularExpression.char false * RegularExpression.char false)

theorem sqrtPrimeDyckRegex_def :
    sqrtPrimeDyckRegex =
      (RegularExpression.char true * RegularExpression.char false).star *
        (RegularExpression.char true * RegularExpression.char true *
          RegularExpression.char true * RegularExpression.char false *
          RegularExpression.char true * RegularExpression.char false *
          RegularExpression.char false * RegularExpression.char false) := by rfl

private lemma mem_ud_kstar_iff_contiguous (u : List DyckStep) :
    u ∈ ({[DyckStep.U, DyckStep.D]} : Language DyckStep)∗ ↔
      ∃ k : ℕ, u = (contiguousEmptyPairs k).toList := by
  rw [Language.mem_kstar]; refine ⟨?_, ?_⟩
  · rintro ⟨L, rfl, hL⟩; refine ⟨L.length, ?_⟩
    induction L with
    | nil => rw [List.length_nil, contiguousEmptyPairs_zero]; rfl
    | cons y ys ih =>
      rw [List.flatten_cons, show y = [.U, .D] from hL y List.mem_cons_self,
        ih fun z hz ↦ hL z (List.mem_cons_of_mem y hz), List.length_cons,
        contiguousEmptyPairs_succ_left, toList_add_eq, emptyPair_toList]
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [.U, .D], ?_, fun y hy ↦ (List.mem_replicate.mp hy).2⟩
    induction k with
    | zero => rw [contiguousEmptyPairs_zero]; rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ← ih, contiguousEmptyPairs_succ_left,
        toList_add_eq, emptyPair_toList]

/-- Mapping `sqrtPrimeDyckRegex` (`(10)*11101000`) under `boolToDyckStep` matches precisely the
words `()^k ((()()))` for `k : ℕ`. -/
theorem sqrtPrimeDyckRegex_map_matches_eq :
    (sqrtPrimeDyckRegex.map boolToDyckStep).matches' =
      { w : List DyckStep | ∃ k : ℕ, (contiguousEmptyPairs k + ratCounterexampleWord).toList =
        w } :=
  by
    refine Language.ext fun w ↦ ?_
    have hmap : sqrtPrimeDyckRegex.map boolToDyckStep =
        (RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.D).star *
          (RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.U *
            RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.D *
            RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.D *
            RegularExpression.char DyckStep.D * RegularExpression.char DyckStep.D) := by
      simp [sqrtPrimeDyckRegex_def, RegularExpression.map]
    have hrc : ratCounterexampleWord.toList = [.U, .U, .U, .D, .U, .D, .D, .D] := by
      rw [ratCounterexampleWord_def, toList_nest_eq, toList_nest_eq, contiguousEmptyPairs_succ,
        contiguousEmptyPairs_one, toList_add_eq, emptyPair_toList]; rfl
    have hmatches : (sqrtPrimeDyckRegex.map boolToDyckStep).matches' =
        ({[DyckStep.U, DyckStep.D]} : Language DyckStep)∗ *
          {[DyckStep.U, DyckStep.U, DyckStep.U, DyckStep.D,
            DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D]} := by
      rw [hmap]
      simp only [RegularExpression.matches'_mul, RegularExpression.matches'_star,
        RegularExpression.matches'_char, lang_singleton_mul_singleton, List.cons_append,
        List.nil_append]
    rw [hmatches]
    change w ∈ ({[DyckStep.U, DyckStep.D]} : Language DyckStep)∗ *
        {[DyckStep.U, DyckStep.U, DyckStep.U, DyckStep.D,
          DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D]} ↔ _
    rw [Language.mem_mul]
    refine ⟨fun ⟨u, hu, v, hv, hw⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := (mem_ud_kstar_iff_contiguous u).mp hu
      obtain rfl : v = [.U, .U, .U, .D, .U, .D, .D, .D] := hv
      exact ⟨k, by rw [toList_add_eq, hrc, hw]⟩
    · exact ⟨(contiguousEmptyPairs k).toList, (mem_ud_kstar_iff_contiguous _).mpr ⟨k, rfl⟩,
        [.U, .U, .U, .D, .U, .D, .D, .D], rfl, by rw [← hrc]; exact hk⟩

/-- Every word `()^k ((()()))` belongs to `stdQuasiMinRPFLang`. -/
theorem contiguousEmptyPairs_add_ratCounterexampleWord_mem_stdQuasiMinRPFLang (k : ℕ) :
    (contiguousEmptyPairs k + ratCounterexampleWord).toList ∈ stdQuasiMinRPFLang := by
  have hrc_chunks : dyckChunks ratCounterexampleWord = [ratCounterexampleWord] := by
    rw [ratCounterexampleWord_def, dyckChunks_nest]
  have hrc_ne : ratCounterexampleWord ≠ emptyPair := fun h ↦ by
    have hs := congrArg DyckWord.semilength h; simp [ratCounterexampleWord_def] at hs
  have hne : contiguousEmptyPairs k + ratCounterexampleWord ≠ 0 := by
    simp [ratCounterexampleWord_def, DyckWord.nest_ne_zero]
  have hlast : (dyckChunks (contiguousEmptyPairs k + ratCounterexampleWord)).getLast
      (by simpa using hne) ≠ emptyPair := by
    simp [dyckChunks_add, hrc_chunks, hrc_ne]
  have htec : trailingEmptyCount (contiguousEmptyPairs k + ratCounterexampleWord) = 0 := by
    simpa using trailingEmptyCount_add_contiguousEmptyPairs hne hlast 0
  rw [toList_mem_stdQuasiMinRPFLang_iff_chunks]
  refine ⟨by rw [htec]; omega, fun c hc ↦ ?_⟩
  rw [dyckChunks_add, dyckChunks_contiguousEmptyPairs, hrc_chunks, List.mem_append,
    List.mem_singleton] at hc
  rcases hc with hc | rfl
  · rw [(List.mem_replicate.mp hc).2]; simp [emptyPair_def]
  · have hmem := (toList_mem_stdQuasiMinRPFLang_iff_chunks ratCounterexampleWord).mp
      ratCounterexampleWord_mem_stdQuasiMinRPFLang
    exact hmem.2 ratCounterexampleWord (by simp [hrc_chunks])

/-- Every word `()^k ((()()))` evaluates under `rpfRealEval` to `√(p_{k+1})`. -/
theorem rpfRealEval_contiguousEmptyPairs_add_ratCounterexampleWord (k : ℕ) :
    rpfRealEval (contiguousEmptyPairs k + ratCounterexampleWord) =
      Real.sqrt (Nat.nth Nat.Prime k) := by
  set xs : List DyckWord := List.replicate k 0 ++ [(contiguousEmptyPairs 2).nest]
  have hsum : (xs.map fun a ↦ a.nest).sum = contiguousEmptyPairs k + ratCounterexampleWord := by
    simp only [xs, List.map_append, List.sum_append, List.map_replicate, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, ratCounterexampleWord_def]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.sum_cons, ih, contiguousEmptyPairs_succ_left, emptyPair_def]
  have hne : xs ≠ [] := by simp [xs]
  have hlast : xs.getLast hne ≠ 0 := by simp [xs, DyckWord.nest_ne_zero]
  rw [← hsum, rpfRealEval_sum_nest xs (fun a ↦ a) hne hlast]
  have hlen : xs.length = k + 1 := by simp [xs]
  have hk_lt : k < xs.length := by omega
  rw [Finset.prod_eq_single ⟨k, hk_lt⟩]
  · have hget : xs[k] = (contiguousEmptyPairs 2).nest := by simp [xs]
    change (Nat.nth Nat.Prime k : ℝ) ^ rpfRealEval (xs[k]) = _
    rw [hget, rpfRealEval_nest, rpfRealEval_contiguousEmptyPairs_two, Real.rpow_neg_one,
      Real.sqrt_eq_rpow, one_div]
  · intro i _ hi
    have hlt : i.1 < k := by
      have hne_i : i.1 ≠ k := fun h ↦ hi (Fin.ext h); omega
    have hget : xs[i.1] = 0 := by
      have hi' : i.1 < (List.replicate k (0 : DyckWord)).length := by simp [hlt]
      simp [xs, List.getElem_append_left hi']
    change (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval (xs[i.1]) = 1
    rw [hget, rpfRealEval_zero, Real.rpow_zero]
  · simp

end Papers.arxiv_2102_02777
