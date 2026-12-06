module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.OracleSeparationInv

import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Inversion Probability Bound for Half 2

Proves `exists_relInverter`, establishing that the oracle-PPT sampler of
`exists_relInverter_aux` inverts `f n` with probability at least
`1 - 2 * |Goodᶜ| / 2^{s(n)} - s(n) / 2^{n + 5}` whenever the `PSPACE`-simulated evaluator
`tableSimFn` agrees with `f n` on `Good`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.Complexity Cslib.BitString Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

private theorem countPref_eq_card (decTQBF : List Bool → Bool) (cand : AdvCandidate)
    (s : Polynomial ℕ) (n : ℕ) (y pref : List Bool) (F_table : List (List Bool))
    (hp : pref.length ≤ s.eval n) :
    countPref decTQBF cand s ((n, y, pref), F_table) =
      (Finset.univ.filter fun suf : BitString (s.eval n - pref.length) =>
        tableSimFn decTQBF cand ((n, pref ++ List.ofFn suf), F_table) = y).card := by
  rw [countPref_eq]
  refine congrArg Finset.card (Finset.ext fun suf => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨by simp only [List.length_append, List.length_ofFn]; omega, h⟩⟩

private theorem countPref_split (decTQBF : List Bool → Bool) (cand : AdvCandidate)
    (s : Polynomial ℕ) (n : ℕ) (y pref : List Bool) (F_table : List (List Bool))
    (hp : pref.length < s.eval n) :
    countPref decTQBF cand s ((n, y, pref), F_table) =
      countPref decTQBF cand s ((n, y, pref ++ [false]), F_table) +
        countPref decTQBF cand s ((n, y, pref ++ [true]), F_table) := by
  rw [countPref_eq_card decTQBF cand s n y pref F_table hp.le,
    countPref_eq_card decTQBF cand s n y (pref ++ [false]) F_table (by simp; omega),
    countPref_eq_card decTQBF cand s n y (pref ++ [true]) F_table (by simp; omega)]
  set d := s.eval n - (pref ++ [false]).length
  have hd : s.eval n - pref.length = d + 1 := by simp [d]; omega
  have hd' : s.eval n - (pref ++ [true]).length = d := by simp [d]
  let S := Finset.univ.filter fun suf : BitString (s.eval n - pref.length) =>
    tableSimFn decTQBF cand ((n, pref ++ List.ofFn suf), F_table) = y
  let S0 := S.filter fun suf => suf ⟨0, by omega⟩ = false
  let S1 := S.filter fun suf => suf ⟨0, by omega⟩ = true
  have hsplit : S.card = S0.card + S1.card := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro a ha0 ha1
      have h0 := (Finset.mem_filter.mp ha0).2
      have h1 := (Finset.mem_filter.mp ha1).2
      rw [h0] at h1
      cases h1
    have hun : S = S0 ∪ S1 := by
      ext a
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha
        by_cases hb : a ⟨0, by omega⟩ = false
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, Bool.eq_true_of_not_eq_false hb⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    rw [hun, Finset.card_union_of_disjoint hdisj]
  have hcons : ∀ (b : Bool) (suf' : BitString d),
      pref ++ List.ofFn (fun i : Fin (s.eval n - pref.length) =>
        if h0 : i.val = 0 then b else suf' ⟨i.val - 1, by omega⟩) =
      (pref ++ [b]) ++ List.ofFn suf' := by
    intro b suf'
    rw [List.append_assoc]
    congr 1
    refine List.ext_getElem (by simp [hd]) fun i hi1 hi2 => ?_
    rcases i with _ | i
    · simp
    · simp [List.getElem_cons_succ]
  have hc0 : S0.card =
      (Finset.univ.filter fun suf' : BitString d =>
        tableSimFn decTQBF cand ((n, (pref ++ [false]) ++ List.ofFn suf'), F_table) = y).card := by
    refine Finset.card_bij'
      (fun suf _ (j : Fin d) => suf ⟨j.val + 1, by omega⟩)
      (fun suf' _ (i : Fin (s.eval n - pref.length)) =>
        if h0 : i.val = 0 then false else suf' ⟨i.val - 1, by omega⟩)
      (fun suf hsuf => ?_) (fun suf' hsuf' => ?_) (fun suf hsuf => ?_) (fun suf' _ => ?_)
    · simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hsuf ⊢
      have hof : List.ofFn suf =
          [false] ++ List.ofFn (fun j : Fin d => suf ⟨j.val + 1, by omega⟩) := by
        rw [List.singleton_append]
        refine List.ext_getElem (by simp [hd]) fun i hi1 _ => ?_
        rcases i with _ | i
        · simp [← hsuf.2]
        · simp
      rw [← hsuf.1, List.append_assoc, ← hof]
    · simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hsuf' ⊢
      refine ⟨?_, by simp⟩
      simpa only [hcons false suf'] using hsuf'
    · ext i
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · have hzero : i = ⟨0, by omega⟩ := Fin.ext h0
        have hs0 := (Finset.mem_filter.mp hsuf).2
        simp only [↓reduceDIte, hzero, hs0]
      · have hsucc : i.val - 1 + 1 = i.val := by omega
        simp only [h0, ↓reduceDIte, hsucc]
    · ext j
      simp
  have hc1 : S1.card =
      (Finset.univ.filter fun suf' : BitString (s.eval n - (pref ++ [true]).length) =>
        tableSimFn decTQBF cand ((n, (pref ++ [true]) ++ List.ofFn suf'), F_table) = y).card := by
    rw [hd']
    refine Finset.card_bij'
      (fun suf _ (j : Fin d) => suf ⟨j.val + 1, by omega⟩)
      (fun suf' _ (i : Fin (s.eval n - pref.length)) =>
        if h0 : i.val = 0 then true else suf' ⟨i.val - 1, by omega⟩)
      (fun suf hsuf => ?_) (fun suf' hsuf' => ?_) (fun suf hsuf => ?_) (fun suf' _ => ?_)
    · simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hsuf ⊢
      have hof : List.ofFn suf =
          [true] ++ List.ofFn (fun j : Fin d => suf ⟨j.val + 1, by omega⟩) := by
        rw [List.singleton_append]
        refine List.ext_getElem (by simp [hd]) fun i hi1 _ => ?_
        rcases i with _ | i
        · simp [← hsuf.2]
        · simp
      rw [← hsuf.1, List.append_assoc, ← hof]
    · simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hsuf' ⊢
      refine ⟨?_, by simp⟩
      simpa only [hcons true suf'] using hsuf'
    · ext i
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · have hzero : i = ⟨0, by omega⟩ := Fin.ext h0
        have hs1 := (Finset.mem_filter.mp hsuf).2
        simp only [↓reduceDIte, hzero, hs1]
      · have hsucc : i.val - 1 + 1 = i.val := by omega
        simp only [h0, ↓reduceDIte, hsucc]
    · ext j
      simp
  rw [hsplit, hc0, hc1, hd']

private theorem card_filter_binaryValue_lt (K M : ℕ) (hM : M ≤ 2 ^ K) :
    (Finset.univ.filter fun u : Fin K → Bool =>
      Cslib.BitString.binaryValue (List.ofFn u) < M).card = M := by
  have h1 :
      (Finset.univ.filter fun u : Fin K → Bool =>
        Cslib.BitString.binaryValue (List.ofFn u) < M).card =
      (Finset.univ : Finset (Fin M)).card := by
    refine Finset.card_bij'
      (fun u hu => ⟨Cslib.BitString.binaryValue (List.ofFn u), (Finset.mem_filter.mp hu).2⟩)
      (fun k _ j => (Cslib.BitString.binaryWord K k.val)[j.val]'(by
        rw [Cslib.BitString.length_binaryWord (k.isLt.trans_le hM)]; exact j.isLt))
      (fun _ _ => Finset.mem_univ _)
      (fun k _ => ?_)
      (fun u _ => ?_)
      (fun k _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw : List.ofFn (fun j : Fin K => (Cslib.BitString.binaryWord K k.val)[j.val]'(by
          rw [Cslib.BitString.length_binaryWord (k.isLt.trans_le hM)]; exact j.isLt)) =
          Cslib.BitString.binaryWord K k.val :=
        List.ext_getElem (by
          simp [Cslib.BitString.length_binaryWord (k.isLt.trans_le hM)]) fun i _ _ => by simp
      rw [hw, Cslib.BitString.binaryValue_binaryWord]
      exact k.isLt
    · have hlen :
          (Cslib.BitString.binaryWord K (Cslib.BitString.binaryValue (List.ofFn u))).length = K :=
        Cslib.BitString.length_binaryWord (by
          simpa using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn u))
      have heq : Cslib.BitString.binaryWord K (Cslib.BitString.binaryValue (List.ofFn u)) =
          List.ofFn u :=
        Cslib.BitString.binaryValue_injective_of_length_eq (by simp [hlen]) (by simp)
      ext j
      have hg := congrArg (fun l => l[j.val]?) heq
      simpa [j.isLt, hlen] using hg
    · have hw : List.ofFn (fun j : Fin K => (Cslib.BitString.binaryWord K k.val)[j.val]'(by
          rw [Cslib.BitString.length_binaryWord (k.isLt.trans_le hM)]; exact j.isLt)) =
          Cslib.BitString.binaryWord K k.val :=
        List.ext_getElem (by
          simp [Cslib.BitString.length_binaryWord (k.isLt.trans_le hM)]) fun i _ _ => by simp
      ext
      simp [hw]
  simpa using h1

private theorem step_bit_prob_ge (K c0 c1 : ℕ) (hcPos : 0 < c0 + c1) (b : Bool) :
    ((if b then c1 else c0 : ℕ) : ℝ) / ((c0 + c1 : ℕ) : ℝ) - 1 / (2 ^ K : ℝ) ≤
      (((BitString.uniformList K).map fun uBits =>
        decide (0 < c0 + c1 ∧
          Cslib.BitString.binaryValue uBits * (c0 + c1) < c1 * 2 ^ K)) b).toReal := by
  set c := c0 + c1
  have hc01 : c1 ≤ c := Nat.le_add_left c1 c0
  have huniform : BitString.uniformList K =
      (PMF.uniformOfFintype (Fin K → Bool)).map List.ofFn := rfl
  rw [huniform, PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (((2 ^ K : ℕ) : ENNReal)⁻¹).toReal = (2 ^ K : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; rfl
  have hsum :
      (∑ a : Fin K → Bool,
        if b = decide (0 < c ∧ Cslib.BitString.binaryValue (List.ofFn a) * c < c1 * 2 ^ K) then
          ((2 ^ K : ℕ) : ENNReal)⁻¹
        else 0).toReal =
      ((Finset.univ.filter fun a : Fin K → Bool =>
        b = decide (0 < c ∧ Cslib.BitString.binaryValue (List.ofFn a) * c < c1 * 2 ^ K)).card : ℝ) /
        (2 ^ K : ℝ) := by
    rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
    simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [hpow, Nat.cast_one, one_div]
    · simp
  rw [hsum]
  set S_true := Finset.univ.filter fun a : Fin K → Bool =>
    Cslib.BitString.binaryValue (List.ofFn a) * c < c1 * 2 ^ K
  set M_lo := (c1 * 2 ^ K) / c
  have hMlo_le : M_lo ≤ 2 ^ K := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hc01)
  have hSlo : M_lo ≤ S_true.card := by
    rw [← card_filter_binaryValue_lt K M_lo hMlo_le]
    refine Finset.card_le_card fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_true] at ha ⊢
    have h1 : (Cslib.BitString.binaryValue (List.ofFn a) + 1) * c ≤ M_lo * c :=
      Nat.mul_le_mul_right c ha
    have h2 : M_lo * c ≤ c1 * 2 ^ K := Nat.div_mul_le_self _ _
    have hadd : Cslib.BitString.binaryValue (List.ofFn a) * c + c =
        (Cslib.BitString.binaryValue (List.ofFn a) + 1) * c := by ring
    omega
  have hShi : S_true.card ≤ M_lo + 1 := by
    have hmin_le : min (2 ^ K) (M_lo + 1) ≤ M_lo + 1 := Nat.min_le_right _ _
    refine le_trans ?_ hmin_le
    rw [← card_filter_binaryValue_lt K (min (2 ^ K) (M_lo + 1)) (Nat.min_le_left _ _)]
    refine Finset.card_le_card fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_true] at ha ⊢
    have hltK : Cslib.BitString.binaryValue (List.ofFn a) < 2 ^ K := by
      simpa using Cslib.BitString.binaryValue_lt_two_pow (List.ofFn a)
    have hltM : Cslib.BitString.binaryValue (List.ofFn a) < M_lo + 1 := by
      by_contra hnot
      have hge : (M_lo + 1) * c ≤ Cslib.BitString.binaryValue (List.ofFn a) * c :=
        Nat.mul_le_mul_right c (by omega)
      have hdiv : c1 * 2 ^ K < (M_lo + 1) * c := by
        simpa [M_lo, Nat.add_mul, Nat.one_mul] using Nat.lt_div_mul_add hcPos
      omega
    exact lt_min hltK hltM
  have hcPosR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcPos
  have hdiv_bounds : ((c1 * 2 ^ K : ℝ) / (c : ℝ)) - 1 ≤ (M_lo : ℝ) ∧
      (M_lo : ℝ) ≤ (c1 * 2 ^ K : ℝ) / (c : ℝ) := by
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hcPosR]
      have hnat : c1 * 2 ^ K < (M_lo + 1) * c := by
        simpa [M_lo, Nat.add_mul, Nat.one_mul] using Nat.lt_div_mul_add hcPos
      exact_mod_cast hnat.le
    · rw [le_div_iff₀ hcPosR]
      exact_mod_cast Nat.div_mul_le_self (c1 * 2 ^ K) c
  have h2KPos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
  cases b
  · have hcompl :
        (Finset.univ.filter fun a : Fin K → Bool =>
          false = decide
            (0 < c ∧ Cslib.BitString.binaryValue (List.ofFn a) * c < c1 * 2 ^ K)).card =
        2 ^ K - S_true.card := by
      have hdisj : Disjoint S_true
          (Finset.univ.filter fun a : Fin K → Bool =>
            false = decide
              (0 < c ∧ Cslib.BitString.binaryValue (List.ofFn a) * c < c1 * 2 ^ K)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_true] at ha1 ha2
        simp [hcPos, ha1] at ha2
      have hun : S_true ∪ (Finset.univ.filter fun a : Fin K → Bool =>
          false = decide
            (0 < c ∧ Cslib.BitString.binaryValue (List.ofFn a) * c < c1 * 2 ^ K)) =
          Finset.univ := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_true]
        constructor
        · intro _; trivial
        · intro _
          by_cases h : Cslib.BitString.binaryValue (List.ofFn a) * c < c1 * 2 ^ K
          · exact Or.inl h
          · exact Or.inr (by simp [hcPos, h])
      have hcard := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rw [hcompl]
    have hS_le : S_true.card ≤ 2 ^ K := by
      calc S_true.card ≤ (Finset.univ : Finset (Fin K → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ K := by simp [Fintype.card_pi, Fintype.card_bool]
    have hsub : ((2 ^ K - S_true.card : ℕ) : ℝ) = (2 ^ K : ℝ) - (S_true.card : ℝ) := by
      rw [Nat.cast_sub hS_le]
      push_cast
      rfl
    rw [hsub]
    have hMloC : (S_true.card : ℝ) * (c : ℝ) ≤ (c1 : ℝ) * (2 ^ K : ℝ) + (c : ℝ) := by
      have h1 : (S_true.card : ℝ) ≤ (M_lo : ℝ) + 1 := by exact_mod_cast hShi
      have h2 : (S_true.card : ℝ) ≤ (c1 * 2 ^ K : ℝ) / (c : ℝ) + 1 := by linarith [hdiv_bounds.2]
      have h3 : (S_true.card : ℝ) - 1 ≤ (c1 * 2 ^ K : ℝ) / (c : ℝ) := by linarith
      linarith [(le_div_iff₀ hcPosR).mp h3]
    have hc0eq : (c0 : ℝ) = (c : ℝ) - (c1 : ℝ) := by
      have : (c0 : ℝ) + (c1 : ℝ) = (c : ℝ) := by exact_mod_cast (rfl : c0 + c1 = c)
      linarith
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hc0eq, div_sub_div _ _ hcPosR.ne' h2KPos.ne', div_le_div_iff₀ (by positivity) h2KPos]
    nlinarith [hMloC, h2KPos]
  · have heq :
        (Finset.univ.filter fun a : Fin K → Bool =>
          true = decide (0 < c ∧ Cslib.BitString.binaryValue (List.ofFn a) * c < c1 * 2 ^ K)) =
        S_true := by
      ext a
      simp [S_true, hcPos]
    rw [heq]
    have hS_loC : (c1 : ℝ) * (2 ^ K : ℝ) - (c : ℝ) ≤ (S_true.card : ℝ) * (c : ℝ) := by
      have h1 : (M_lo : ℝ) ≤ (S_true.card : ℝ) := by exact_mod_cast hSlo
      have h2 : (c1 * 2 ^ K : ℝ) / (c : ℝ) - 1 ≤ (S_true.card : ℝ) := by linarith [hdiv_bounds.1]
      have h3 : (c1 * 2 ^ K : ℝ) / (c : ℝ) ≤ (S_true.card : ℝ) + 1 := by linarith
      linarith [(div_le_iff₀ hcPosR).mp h3]
    simp only [↓reduceIte]
    rw [div_sub_div _ _ hcPosR.ne' h2KPos.ne', div_le_div_iff₀ (by positivity) h2KPos]
    nlinarith [hS_loC, h2KPos]

private theorem iterate_pref_prob_ge (decTQBF : List Bool → Bool) (cand : AdvCandidate)
    (s : Polynomial ℕ) (n : ℕ) (y : List Bool) (F_table : List (List Bool)) :
    let cPref (pref : List Bool) := countPref decTQBF cand s ((n, y, pref), F_table)
    let K := s.eval n + n + 5
    let step (pref : List Bool) : PMF (List Bool) :=
      (BitString.uniformList K).map fun uBits =>
        let c0 := cPref (pref ++ [false])
        let c1 := cPref (pref ++ [true])
        let u := Cslib.BitString.binaryValue uBits
        pref ++ [decide (0 < c0 + c1 ∧ u * (c0 + c1) < c1 * 2 ^ K)]
    ∀ (k : ℕ) (pref : List Bool) (x : BitString (s.eval n)),
      pref.length + k = s.eval n →
      pref <+: List.ofFn x →
      tableSimFn decTQBF cand ((n, List.ofFn x), F_table) = y →
      1 / (cPref pref : ℝ) - (k : ℝ) / (2 ^ K : ℝ) ≤
        (pmfIterate k step pref (List.ofFn x)).toReal := by
  intro cPref K step k
  induction k with
  | zero =>
    intro pref x hlen hpref hsim
    have hlen' : pref.length = (List.ofFn x).length := by simp; omega
    have hpreEq : pref = List.ofFn x := hpref.eq_of_length hlen'
    have hcnt : cPref pref = 1 := by
      dsimp only [cPref]
      rw [countPref_eq_card decTQBF cand s n y pref F_table (by omega)]
      have hsub : s.eval n - pref.length = 0 := by omega
      have hcard :
          (Finset.univ.filter fun suf : BitString (s.eval n - pref.length) =>
            tableSimFn decTQBF cand ((n, pref ++ List.ofFn suf), F_table) = y).card =
          (Finset.univ : Finset (BitString (s.eval n - pref.length))).card := by
        congr 1
        rw [Finset.filter_eq_self]
        intro suf _
        have hsnil : List.ofFn suf = [] := by rw [List.ofFn_eq_nil_iff]; omega
        rw [hsnil, List.append_nil, hpreEq, hsim]
      rw [hcard]
      simp [hsub]
    rw [← hpreEq, hcnt]
    simp only [pmfIterate_zero, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
    norm_num
  | succ k ih =>
    intro pref x hlen hpref hsim
    have hpLt : pref.length < s.eval n := by omega
    let b : Bool := x ⟨pref.length, hpLt⟩
    have hpref' : pref ++ [b] <+: List.ofFn x := by
      rcases hpref with ⟨t, ht⟩
      have htlen : t.length = k + 1 := by
        have := congrArg List.length ht
        simp [List.length_append, List.length_ofFn] at this
        omega
      rcases t with _ | ⟨b', t'⟩
      · simp at htlen
      · have hb' : b' = b := by
          have hget := congrArg (fun l => l[pref.length]?) ht
          simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, List.getElem?_ofFn, hpLt, ↓reduceDIte,
            Option.some.injEq] at hget
          exact hget
        subst hb'
        exact ⟨t', by simpa [List.append_assoc] using ht⟩
    have hsplit : cPref pref = cPref (pref ++ [false]) + cPref (pref ++ [true]) :=
      countPref_split decTQBF cand s n y pref F_table hpLt
    let c := cPref pref
    let c0 := cPref (pref ++ [false])
    let c1 := cPref (pref ++ [true])
    let cb := cPref (pref ++ [b])
    have hcbEq : cb = (if b then c1 else c0) := by
      dsimp only [cb, c0, c1]; cases b <;> rfl
    have hcbPos : 0 < cb := by
      dsimp only [cb, cPref]
      rw [countPref_eq_card decTQBF cand s n y (pref ++ [b]) F_table (by simp; omega)]
      rcases hpref' with ⟨t, ht⟩
      have htlen : t.length = s.eval n - (pref ++ [b]).length := by
        have := congrArg List.length ht
        rw [List.length_append, List.length_ofFn] at this
        omega
      let suf : BitString (s.eval n - (pref ++ [b]).length) :=
        fun j => t[j.val]'(j.isLt.trans_eq htlen.symm)
      have hsuf : List.ofFn suf = t :=
        List.ext_getElem (by simp [htlen]) fun i _ _ => by simp [suf]
      refine Finset.card_pos.mpr ⟨suf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hsuf, ht, hsim]
    have hcPos : 0 < c := by
      dsimp only [c]
      have hle : cb ≤ cPref pref := by rw [hsplit, hcbEq]; cases b <;> simp <;> omega
      omega
    have hcb_le_c : cb ≤ c := by
      dsimp only [c]
      rw [hsplit, hcbEq]
      cases b <;> simp <;> omega
    have hnext :
        1 / (cb : ℝ) - (k : ℝ) / (2 ^ K : ℝ) ≤
          (pmfIterate k step (pref ++ [b]) (List.ofFn x)).toReal :=
      ih (pref ++ [b]) x (by simp; omega) hpref' hsim
    have hstepProb :
        (cb : ℝ) / (c : ℝ) - 1 / (2 ^ K : ℝ) ≤ (step pref (pref ++ [b])).toReal := by
      have hge := step_bit_prob_ge K c0 c1 (by omega : 0 < c0 + c1) b
      rw [← hcbEq] at hge
      dsimp only [step]
      have hsub_le :
          (((BitString.uniformList K).map fun uBits =>
            decide (0 < c0 + c1 ∧
              Cslib.BitString.binaryValue uBits * (c0 + c1) < c1 * 2 ^ K)) b) ≤
          ((BitString.uniformList K).map fun uBits =>
            let u := Cslib.BitString.binaryValue uBits
            pref ++ [decide (0 < c0 + c1 ∧ u * (c0 + c1) < c1 * 2 ^ K)]) (pref ++ [b]) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_le_tsum fun uBits => ?_
        split_ifs with h1 h2 h3
        · exact le_rfl
        · dsimp only at h2
          simp only [h1, not_true_eq_false] at h2
        · exact bot_le
        · exact le_rfl
      have htoR := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsub_le
      dsimp only [c, c0, c1] at hge htoR ⊢
      rw [hsplit]
      exact hge.trans htoR
    have hterm_le :
        (step pref (pref ++ [b])).toReal *
          (pmfIterate k step (pref ++ [b]) (List.ofFn x)).toReal ≤
        (pmfIterate (k + 1) step pref (List.ofFn x)).toReal := by
      have hsingle :
          step pref (pref ++ [b]) * pmfIterate k step (pref ++ [b]) (List.ofFn x) ≤
            pmfIterate (k + 1) step pref (List.ofFn x) := by
        simp only [pmfIterate_succ, PMF.bind_apply]
        exact le_tsum (f := fun pref' => step pref pref' * pmfIterate k step pref' (List.ofFn x))
          (pref ++ [b])
      have htoR := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsingle
      rwa [ENNReal.toReal_mul] at htoR
    have h2KPos : (0 : ℝ) < (2 ^ K : ℝ) := by positivity
    have hcbPosR : (0 : ℝ) < (cb : ℝ) := by exact_mod_cast hcbPos
    have hcPosR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcPos
    have hcb_leR : (cb : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcb_le_c
    have hcb_ge1 : (1 : ℝ) ≤ (cb : ℝ) := by exact_mod_cast hcbPos
    by_cases hA : (cb : ℝ) / (c : ℝ) - 1 / (2 ^ K : ℝ) ≤ 0
    · have hle : 1 / (c : ℝ) ≤ 1 / (2 ^ K : ℝ) := by
        have : (cb : ℝ) / (c : ℝ) ≤ 1 / (2 ^ K : ℝ) := by linarith
        calc 1 / (c : ℝ) = (1 / (cb : ℝ)) * ((cb : ℝ) / (c : ℝ)) := by field_simp
          _ ≤ 1 * (1 / (2 ^ K : ℝ)) := by
              refine mul_le_mul (by rw [div_le_one hcbPosR]; exact hcb_ge1) this (by positivity)
                (by norm_num)
          _ = 1 / (2 ^ K : ℝ) := one_mul _
      have hk_ge : 1 / (2 ^ K : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 ^ K : ℝ) := by
        rw [div_le_div_iff_of_pos_right h2KPos]
        exact_mod_cast Nat.le_add_left 1 k
      have hneg : 1 / (c : ℝ) - ((k + 1 : ℕ) : ℝ) / (2 ^ K : ℝ) ≤ 0 := by linarith
      exact hneg.trans ENNReal.toReal_nonneg
    · push Not at hA
      by_cases hB : 1 / (cb : ℝ) - (k : ℝ) / (2 ^ K : ℝ) ≤ 0
      · have hle : 1 / (c : ℝ) ≤ (k : ℝ) / (2 ^ K : ℝ) := by
          have : 1 / (cb : ℝ) ≤ (k : ℝ) / (2 ^ K : ℝ) := by linarith
          calc 1 / (c : ℝ) ≤ 1 / (cb : ℝ) := one_div_le_one_div_of_le hcbPosR hcb_leR
            _ ≤ (k : ℝ) / (2 ^ K : ℝ) := this
        have hk_ge : (k : ℝ) / (2 ^ K : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 ^ K : ℝ) := by
          rw [div_le_div_iff_of_pos_right h2KPos]
          exact_mod_cast Nat.le_succ k
        have hneg : 1 / (c : ℝ) - ((k + 1 : ℕ) : ℝ) / (2 ^ K : ℝ) ≤ 0 := by linarith
        exact hneg.trans ENNReal.toReal_nonneg
      · push Not at hB
        have hmul := mul_le_mul hstepProb hnext hB.le ENNReal.toReal_nonneg
        have halg :
            1 / (c : ℝ) - ((k + 1 : ℕ) : ℝ) / (2 ^ K : ℝ) ≤
              ((cb : ℝ) / (c : ℝ) - 1 / (2 ^ K : ℝ)) *
                (1 / (cb : ℝ) - (k : ℝ) / (2 ^ K : ℝ)) := by
          have hcbc : (cb : ℝ) / (c : ℝ) ≤ 1 := (div_le_one hcPosR).mpr hcb_leR
          have h1cb : 1 / (cb : ℝ) ≤ 1 := (div_le_one hcbPosR).mpr hcb_ge1
          have h1 : ((cb : ℝ) / (c : ℝ)) * (1 / (cb : ℝ)) = 1 / (c : ℝ) := by field_simp
          have h2 : ((cb : ℝ) / (c : ℝ)) * ((k : ℝ) / (2 ^ K : ℝ)) ≤
              (k : ℝ) / (2 ^ K : ℝ) :=
            mul_le_of_le_one_left (by positivity) hcbc
          have h3 : (1 / (2 ^ K : ℝ)) * (1 / (cb : ℝ)) ≤ 1 / (2 ^ K : ℝ) :=
            mul_le_of_le_one_right (by positivity) h1cb
          have h4 : (0 : ℝ) ≤ (1 / (2 ^ K : ℝ)) * ((k : ℝ) / (2 ^ K : ℝ)) := by positivity
          have hexp :
              ((cb : ℝ) / (c : ℝ) - 1 / (2 ^ K : ℝ)) *
                (1 / (cb : ℝ) - (k : ℝ) / (2 ^ K : ℝ)) =
              ((cb : ℝ) / (c : ℝ)) * (1 / (cb : ℝ)) -
                ((cb : ℝ) / (c : ℝ)) * ((k : ℝ) / (2 ^ K : ℝ)) -
                (1 / (2 ^ K : ℝ)) * (1 / (cb : ℝ)) +
                (1 / (2 ^ K : ℝ)) * ((k : ℝ) / (2 ^ K : ℝ)) := by ring
          rw [hexp, h1]
          have hcast : ((k + 1 : ℕ) : ℝ) / (2 ^ K : ℝ) =
              (k : ℝ) / (2 ^ K : ℝ) + 1 / (2 ^ K : ℝ) := by
            push_cast; ring
          rw [hcast]
          linarith
        exact (halg.trans hmul).trans hterm_le

/-- **Half 2 OWF inversion lower bound**: whenever `cand` matches `f` on `Good` via
`tableOfSet F D n`, there is a uniform oracle-PPT inverter achieving inversion probability at least
`1 - 2 * |Goodᶜ| / 2^{s(n)} - s(n) / 2^{n + 5}`. -/
theorem exists_relInverter (D : ℕ) (cand : AdvCandidate) (s : Polynomial ℕ) :
    ∃ A : ℕ × List Bool → WordOracleComp Unit (List Bool),
      IsOraclePPTOn (encPair encUnary encBits) encBits A ∧
      ∃ decTQBF : List Bool → Bool,
        (∀ w, w ∈ encQBF '' TQBF ↔ decTQBF w = true) ∧
        ∀ (F : Set (List Bool)) (f : ℕ → List Bool → List Bool) (n : ℕ)
          (Good : Finset (BitString (s.eval n))),
          (∀ x ∈ Good,
            tableSimFn decTQBF cand ((n, List.ofFn x), tableOfSet F D n) =
              f n (List.ofFn x)) →
          1 - 2 * (((Finset.univ \ Good).card : ℝ) / (2 ^ (s.eval n) : ℝ)) -
              (((s.eval n : ℕ) : ℝ) / (2 ^ (n + 5) : ℝ)) ≤
            invertSuccessProb (f n) (s.eval n)
              (fun y => runWithLanguageOracle (oracleOf F) (A (n, y))) := by
  obtain ⟨A, hA_ppt, decTQBF, hTQBF, hA_eval⟩ := exists_relInverter_aux D cand s
  refine ⟨A, hA_ppt, decTQBF, hTQBF, fun F f n Good hGood => ?_⟩
  let sn := s.eval n
  let K := sn + n + 5
  let simFn : BitString (s.eval n) → List Bool :=
    fun x => tableSimFn decTQBF cand ((n, List.ofFn x), tableOfSet F D n)
  let cPref := fun y pref => countPref decTQBF cand s ((n, y, pref), tableOfSet F D n)
  have hpoint : ∀ x : BitString (s.eval n),
      1 / (cPref (simFn x) [] : ℝ) - (sn : ℝ) / (2 ^ K : ℝ) ≤
        (runWithLanguageOracle (oracleOf F) (A (n, simFn x)) (List.ofFn x)).toReal := by
    intro x
    rw [hA_eval F n (simFn x)]
    exact iterate_pref_prob_ge decTQBF cand s n (simFn x) (tableOfSet F D n)
      sn [] x (by simp [sn]) List.nil_prefix rfl
  let invProb (x : BitString (s.eval n)) : ℝ :=
    (((runWithLanguageOracle (oracleOf F) (A (n, f n (List.ofFn x)))).map
      fun x' => decide (x'.length = sn ∧ f n x' = f n (List.ofFn x))) true).toReal
  have hpow : (((2 ^ sn : ℕ) : ENNReal)⁻¹).toReal = (2 ^ sn : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; push_cast; rfl
  have hinvEq : invertSuccessProb (f n) sn
      (fun y => runWithLanguageOracle (oracleOf F) (A (n, y))) =
      (∑ x : BitString (s.eval n), invProb x) / (2 ^ sn : ℝ) := by
    rw [invertSuccessProb_eq]
    change (((PMF.uniformOfFintype (BitString (s.eval n))).map List.ofFn).bind _ true).toReal = _
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Function.comp_apply]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, hpow, div_eq_mul_inv, mul_comm]
  have hinvLower : ∀ x ∈ Good,
      let y := simFn x
      let G_y := Good.filter fun x' => simFn x' = y
      let F_y := Finset.univ.filter fun x' => simFn x' = y
      (G_y.card : ℝ) / (F_y.card : ℝ) - (G_y.card : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ)) ≤
        invProb x := by
    intro x hx
    set y := simFn x
    set G_y := Good.filter fun x' => simFn x' = y
    set F_y := Finset.univ.filter fun x' => simFn x' = y
    have hfy_eq : f n (List.ofFn x) = y := (hGood x hx).symm
    have hFy_cnt : F_y.card = cPref y [] := by
      dsimp only [F_y, cPref, simFn]
      rw [countPref_eq_card decTQBF cand s n y [] (tableOfSet F D n) (Nat.zero_le _)]
      simp
    have hmap_sum :
        (∑ x' ∈ G_y,
          (runWithLanguageOracle (oracleOf F) (A (n, y)) (List.ofFn x')).toReal) ≤
        invProb x := by
      dsimp only [invProb]
      rw [hfy_eq, PMF.map_apply]
      set q := runWithLanguageOracle (oracleOf F) (A (n, y))
      have hinj : ∀ a ∈ G_y, ∀ b ∈ G_y, List.ofFn a = List.ofFn b → a = b := by
        intro a _ b _ heq
        ext j
        have := congrArg (fun l => l[j.val]?) heq
        simpa [j.isLt] using this
      have hterm_eq :
          (∑ x' ∈ G_y, (q (List.ofFn x')).toReal) =
          (∑ w ∈ G_y.image (List.ofFn : BitString (s.eval n) → List Bool),
            (q w).toReal) := by
        symm
        exact Finset.sum_image (fun a ha b hb hab => hinj a ha b hb hab)
      have hsum_enn :
          ∑ w ∈ G_y.image (List.ofFn : BitString (s.eval n) → List Bool), q w ≤
          ∑' w, if true = decide (w.length = sn ∧ f n w = y) then q w else 0 := by
        have hfin :
            (∑ w ∈ G_y.image (List.ofFn : BitString (s.eval n) → List Bool), q w) =
            ∑ w ∈ G_y.image (List.ofFn : BitString (s.eval n) → List Bool),
              if true = decide (w.length = sn ∧ f n w = y) then q w else 0 := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rcases Finset.mem_image.mp hw with ⟨x', hx', rfl⟩
          have hx'G := (Finset.mem_filter.mp hx').1
          have hx'y := (Finset.mem_filter.mp hx').2
          have hfx' : f n (List.ofFn x') = y := (hGood x' hx'G).symm.trans hx'y
          simp [sn, hfx']
        rw [hfin]
        exact sum_le_tsum _
      have htsum_ne_top :
          (∑' w, if true = decide (w.length = sn ∧ f n w = y) then q w else 0) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (by simp : (1 : ENNReal) ≠ ⊤) ?_
        calc (∑' w, if true = decide (w.length = sn ∧ f n w = y) then q w else 0)
            ≤ ∑' w, q w := tsum_le_tsum fun w => by split_ifs <;> simp
          _ = 1 := q.tsum_coe
      have htoR := ENNReal.toReal_mono htsum_ne_top hsum_enn
      rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ← hterm_eq] at htoR
      convert htoR
    have hpt_sum :
        (G_y.card : ℝ) / (F_y.card : ℝ) - (G_y.card : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ)) ≤
        ∑ x' ∈ G_y, (runWithLanguageOracle (oracleOf F) (A (n, y)) (List.ofFn x')).toReal := by
      calc (G_y.card : ℝ) / (F_y.card : ℝ) - (G_y.card : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ))
          = ∑ _x' ∈ G_y, (1 / (F_y.card : ℝ) - (sn : ℝ) / (2 ^ K : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ x' ∈ G_y,
              (runWithLanguageOracle (oracleOf F) (A (n, y)) (List.ofFn x')).toReal := by
              refine Finset.sum_le_sum fun x' hx' => ?_
              have hx'y : simFn x' = y := (Finset.mem_filter.mp hx').2
              have hpt := hpoint x'
              rw [hx'y, ← hFy_cnt] at hpt
              exact hpt
    exact hpt_sum.trans hmap_sum
  have hfiber :
      (Good.card : ℝ) - ((Finset.univ \ Good).card : ℝ) -
        ((Good.card : ℝ) * (2 ^ sn : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ))) ≤
      ∑ x : BitString (s.eval n), invProb x := by
    have hsum_good : ∑ x ∈ Good, invProb x ≤ ∑ x : BitString (s.eval n), invProb x :=
      Finset.sum_le_univ_sum_of_nonneg fun x => ENNReal.toReal_nonneg
    refine le_trans ?_ hsum_good
    let Y := Good.image simFn
    rw [← Finset.sum_fiberwise_of_maps_to (s := Good) (t := Y) (g := simFn) (f := invProb)
      (fun x hx => Finset.mem_image_of_mem simFn hx)]
    have hY_sum :
        ∑ y ∈ Y, ∑ x ∈ Good.filter (fun x => simFn x = y), invProb x ≥
        ∑ y ∈ Y,
          ((Good.filter (fun x => simFn x = y)).card : ℝ) *
            ((((Good.filter (fun x => simFn x = y)).card : ℝ) /
              ((Finset.univ.filter (fun x => simFn x = y)).card : ℝ)) -
              ((Good.filter (fun x => simFn x = y)).card : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ))) := by
      refine Finset.sum_le_sum fun y _ => ?_
      calc ((Good.filter (fun x => simFn x = y)).card : ℝ) *
              ((((Good.filter (fun x => simFn x = y)).card : ℝ) /
                ((Finset.univ.filter (fun x => simFn x = y)).card : ℝ)) -
                ((Good.filter (fun x => simFn x = y)).card : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ)))
          = ∑ _x ∈ Good.filter (fun x => simFn x = y),
              ((((Good.filter (fun x => simFn x = y)).card : ℝ) /
                ((Finset.univ.filter (fun x => simFn x = y)).card : ℝ)) -
                ((Good.filter (fun x => simFn x = y)).card : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Good.filter (fun x => simFn x = y), invProb x := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxG := (Finset.mem_filter.mp hx).1
              have hxy := (Finset.mem_filter.mp hx).2
              simpa only [hxy] using hinvLower x hxG
    have hY_term : ∀ y ∈ Y,
        ((Good.filter (fun x => simFn x = y)).card : ℝ) -
          (((Finset.univ.filter (fun x => simFn x = y)) \
              (Good.filter (fun x => simFn x = y))).card : ℝ) -
          ((Good.filter (fun x => simFn x = y)).card : ℝ) * (2 ^ sn : ℝ) *
            ((sn : ℝ) / (2 ^ K : ℝ)) ≤
        ((Good.filter (fun x => simFn x = y)).card : ℝ) *
          ((((Good.filter (fun x => simFn x = y)).card : ℝ) /
            ((Finset.univ.filter (fun x => simFn x = y)).card : ℝ)) -
            ((Good.filter (fun x => simFn x = y)).card : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ))) := by
      intro y hy
      set G_y := Good.filter (fun x => simFn x = y)
      set F_y := Finset.univ.filter (fun x => simFn x = y)
      have hGF : G_y ⊆ F_y := Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hGPos : 0 < G_y.card := by
        obtain ⟨x, hxG, hxy⟩ := Finset.mem_image.mp hy
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxG, hxy⟩⟩
      have hFPos : (0 : ℝ) < (F_y.card : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hGPos (Finset.card_le_card hGF)
      have hG_le_F : (G_y.card : ℝ) ≤ (F_y.card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hGF
      have hG_le_2s : (G_y.card : ℝ) ≤ (2 ^ sn : ℝ) := by
        have h1 : G_y.card ≤ (Finset.univ : Finset (BitString (s.eval n))).card :=
          Finset.card_le_univ _
        have h2 : (Finset.univ : Finset (BitString (s.eval n))).card = 2 ^ sn := by
          simp [sn, Fintype.card_pi, Fintype.card_bool]
        exact_mod_cast h1.trans_eq h2
      have hsdiff : ((F_y \ G_y).card : ℝ) = (F_y.card : ℝ) - (G_y.card : ℝ) := by
        have hnat := Finset.card_sdiff_add_card_eq_card hGF
        have hr : ((F_y \ G_y).card : ℝ) + (G_y.card : ℝ) = (F_y.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [hsdiff]
      have hdiv_le : ((F_y.card : ℝ) - (G_y.card : ℝ)) * ((G_y.card : ℝ) / (F_y.card : ℝ)) ≤
          (F_y.card : ℝ) - (G_y.card : ℝ) :=
        mul_le_of_le_one_right (by linarith) ((div_le_one hFPos).mpr hG_le_F)
      have hmain : (G_y.card : ℝ) - ((F_y.card : ℝ) - (G_y.card : ℝ)) ≤
          (G_y.card : ℝ) * ((G_y.card : ℝ) / (F_y.card : ℝ)) := by
        have heq : (G_y.card : ℝ) * ((G_y.card : ℝ) / (F_y.card : ℝ)) =
            (G_y.card : ℝ) - ((F_y.card : ℝ) - (G_y.card : ℝ)) *
              ((G_y.card : ℝ) / (F_y.card : ℝ)) := by field_simp; ring
        linarith
      have htail : (G_y.card : ℝ) * (G_y.card : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ)) ≤
          (G_y.card : ℝ) * (2 ^ sn : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ)) := by
        gcongr
      linarith
    have hY_sum' :
        (∑ y ∈ Y, ((Good.filter (fun x => simFn x = y)).card : ℝ)) -
          (∑ y ∈ Y,
            (((Finset.univ.filter (fun x => simFn x = y)) \
                (Good.filter (fun x => simFn x = y))).card : ℝ)) -
          (∑ y ∈ Y, ((Good.filter (fun x => simFn x = y)).card : ℝ)) * (2 ^ sn : ℝ) *
            ((sn : ℝ) / (2 ^ K : ℝ)) ≤
        ∑ y ∈ Y, ∑ x ∈ Good.filter (fun x => simFn x = y), invProb x := by
      have hs := Finset.sum_le_sum hY_term
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
      exact hs.trans hY_sum
    have hsum_Gcard :
        ∑ y ∈ Y, ((Good.filter (fun x => simFn x = y)).card : ℝ) = (Good.card : ℝ) := by
      have hnat : ∑ y ∈ Y, (Good.filter (fun x => simFn x = y)).card = Good.card := by
        rw [← Finset.card_eq_sum_card_fiberwise]
        intro x hx
        exact Finset.mem_image_of_mem simFn hx
      exact_mod_cast hnat
    have hsum_bad :
        ∑ y ∈ Y,
          (((Finset.univ.filter (fun x => simFn x = y)) \
              (Good.filter (fun x => simFn x = y))).card : ℝ) ≤
        ((Finset.univ \ Good).card : ℝ) := by
      have hsub :
          Y.biUnion (fun y =>
            (Finset.univ.filter (fun x => simFn x = y)) \
              (Good.filter (fun x => simFn x = y))) ⊆
          Finset.univ \ Good := by
        intro x hx
        simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨y, -, hxy, hnot⟩
        exact fun hG => hnot ⟨hG, hxy⟩
      have hdisj : Set.PairwiseDisjoint (Y : Set (List Bool)) fun y =>
          (Finset.univ.filter (fun x => simFn x = y)) \
            (Good.filter (fun x => simFn x = y)) := by
        intro y1 _ y2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (hx1.1.symm.trans hx2.1)
      have hcardEq :
          (Y.biUnion fun y =>
            (Finset.univ.filter (fun x => simFn x = y)) \
              (Good.filter (fun x => simFn x = y))).card =
          ∑ y ∈ Y,
            ((Finset.univ.filter (fun x => simFn x = y)) \
              (Good.filter (fun x => simFn x = y))).card :=
        Finset.card_biUnion hdisj
      exact_mod_cast (hcardEq.symm.trans_le (Finset.card_le_card hsub))
    rw [hsum_Gcard] at hY_sum'
    linarith
  have hGoodCard : (Good.card : ℝ) = (2 ^ sn : ℝ) - ((Finset.univ \ Good).card : ℝ) := by
    have hnat := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Good)
    have h2 : (Finset.univ : Finset (BitString (s.eval n))).card = 2 ^ sn := by
      simp [sn, Fintype.card_pi, Fintype.card_bool]
    have hr : ((Finset.univ \ Good).card : ℝ) + (Good.card : ℝ) = (2 ^ sn : ℝ) := by
      exact_mod_cast hnat.trans h2
    linarith
  have hGood_le_2s : (Good.card : ℝ) ≤ (2 ^ sn : ℝ) := by
    have h1 : Good.card ≤ (Finset.univ : Finset (BitString (s.eval n))).card :=
      Finset.card_le_univ _
    have h2 : (Finset.univ : Finset (BitString (s.eval n))).card = 2 ^ sn := by
      simp [sn, Fintype.card_pi, Fintype.card_bool]
    exact_mod_cast h1.trans_eq h2
  have h2sPos : (0 : ℝ) < (2 ^ sn : ℝ) := by positivity
  have h2Keq : (2 ^ K : ℝ) = (2 ^ sn : ℝ) * (2 ^ (n + 5) : ℝ) := by
    dsimp only [K]
    rw [pow_add, pow_add]
    ring
  have herr :
      (Good.card : ℝ) * (2 ^ sn : ℝ) * ((sn : ℝ) / (2 ^ K : ℝ)) ≤
      (2 ^ sn : ℝ) * ((sn : ℝ) / (2 ^ (n + 5) : ℝ)) := by
    rw [h2Keq]
    have h1 : (Good.card : ℝ) * (2 ^ sn : ℝ) * ((sn : ℝ) / ((2 ^ sn : ℝ) * (2 ^ (n + 5) : ℝ))) =
        (Good.card : ℝ) * ((sn : ℝ) / (2 ^ (n + 5) : ℝ)) := by field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right hGood_le_2s (by positivity)
  have hnum :
      (2 ^ sn : ℝ) - 2 * ((Finset.univ \ Good).card : ℝ) -
        (2 ^ sn : ℝ) * ((sn : ℝ) / (2 ^ (n + 5) : ℝ)) ≤
      ∑ x : BitString (s.eval n), invProb x := by
    linarith [hfiber, hGoodCard, herr]
  rw [hinvEq]
  have hdiv := div_le_div_of_nonneg_right hnum h2sPos.le
  calc 1 - 2 * (((Finset.univ \ Good).card : ℝ) / (2 ^ sn : ℝ)) -
          ((sn : ℝ) / (2 ^ (n + 5) : ℝ))
      = ((2 ^ sn : ℝ) - 2 * ((Finset.univ \ Good).card : ℝ) -
          (2 ^ sn : ℝ) * ((sn : ℝ) / (2 ^ (n + 5) : ℝ))) / (2 ^ sn : ℝ) := by field_simp
    _ ≤ (∑ x : BitString (s.eval n), invProb x) / (2 ^ sn : ℝ) := hdiv

end Papers.lipics_itcs_2021_29
