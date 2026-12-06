module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import Papers.lipics_icalp_2021_37.BLPAffinePolyTime
public import Papers.lipics_icalp_2021_37.PCSP
public import Papers.lipics_icalp_2021_37.Shapley
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Papers.lipics_icalp_2021_37.ThresholdMinors

/-!
# Soundness, Completeness, and Theorem 14 for the BLP + Affine Algorithm

This module proves completeness (`blpAffineSolve_complete`), soundness from symmetric polymorphisms
of arbitrarily large arities (`blpAffineSolve_sound_of_symmetric`), and **Theorem 14**
(`theorem14_algorithm`): any finite Boolean Ordered PCSP template admitting polymorphisms of
arbitrarily small maximum Shapley value is solvable in deterministic polynomial time (`PromiseP`).
-/

namespace Papers.lipics_icalp_2021_37

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM Finset BigOperators

public section

/-! ### Completeness of `blpAffineSolve` -/

/-- Any strong-satisfying assignment `σ` gives an integral `{0, 1}` vector solving all BLP
equality rows. -/
private lemma exists_nat_solution_of_satisfiable {Rel : Type} (Γ : BooleanPCSPTemplate Rel)
    {kMax : ℕ} (hk : ∀ r : Rel, Γ.arity r ≤ kMax) {F : CSP Rel ℕ}
    (hWF : F.WellFormed Γ.arity) (hSat : F.Satisfiable Γ.semA) :
    ∃ z : Fin (blpNumVars kMax F.length) → ℕ,
      ∀ r ∈ blpEqRows Γ kMax F,
        ∑ col : Fin (blpNumVars kMax F.length), r.1.getD col.1 0 * (z col : ℤ) = r.2 := by
  obtain ⟨σ, hσ⟩ := hSat
  simp only [CSP.eval, List.all_eq_true] at hσ
  let m := F.length
  let N := blpNumVars kMax m
  have hmem_sat : ∀ i : Fin m, (F[i.1].scope.map σ) ∈ satTuples Γ F[i.1].rel := fun i => by
    rw [mem_satTuples_iff]
    exact ⟨by simp [hWF F[i.1] (List.getElem_mem i.2)], hσ F[i.1] (List.getElem_mem i.2)⟩
  let tIdx : Fin m → ℕ := fun i =>
    Classical.choose (List.mem_iff_getElem.1 (hmem_sat i))
  have htIdx_spec : ∀ i : Fin m, ∃ h : tIdx i < (satTuples Γ F[i.1].rel).length,
      (satTuples Γ F[i.1].rel)[tIdx i]'h = F[i.1].scope.map σ :=
    fun i => Classical.choose_spec (List.mem_iff_getElem.1 (hmem_sat i))
  let z : Fin N → ℕ := fun col =>
    if col.1 < 2 * m * kMax then
      let q := col.1 / 2
      let b := col.1 % 2
      let i := q / kMax
      let p := q % kMax
      if hi : i < m then
        if p < Γ.arity F[i].rel then
          if σ (F[i].scope.getD p 0) = decide (b = 1) then 1 else 0
        else if b = 0 then 1 else 0
      else 0
    else
      let rem := col.1 - 2 * m * kMax
      let i := rem / 2 ^ kMax
      let t := rem % 2 ^ kMax
      if hi : i < m then
        if t = tIdx ⟨i, hi⟩ then 1 else 0
      else 0
  have hz_x : ∀ (i p b : ℕ) (hi : i < m) (hp : p < kMax) (hb : b < 2),
      z ⟨blpXIdx kMax i p b, blpXIdx_lt_N hi hp hb⟩ =
        if p < Γ.arity F[i].rel then
          if σ (F[i].scope.getD p 0) = decide (b = 1) then 1 else 0
        else if b = 0 then 1 else 0 := by
    intro i p b hi hp hb
    have hlt := blpXIdx_lt hi hp hb
    have hdiv2 : blpXIdx kMax i p b / 2 = i * kMax + p := by rw [blpXIdx_eq_add]; omega
    have hmod2 : blpXIdx kMax i p b % 2 = b := by rw [blpXIdx_eq_add]; omega
    have hdivk : (i * kMax + p) / kMax = i := by
      rw [mul_comm i kMax, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp, add_zero]
    have hmodk : (i * kMax + p) % kMax = p := by
      rw [mul_comm i kMax, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
    simp only [z, hlt, ↓reduceDIte, ↓reduceIte, hdiv2, hmod2, hdivk, hmodk, hi]
  have hz_l : ∀ (i t : ℕ) (hi : i < m) (ht : t < 2 ^ kMax),
      z ⟨blpLIdx kMax m i t, blpLIdx_lt_N hi ht⟩ = if t = tIdx ⟨i, hi⟩ then 1 else 0 := by
    intro i t hi ht
    have hge : ¬ blpLIdx kMax m i t < 2 * m * kMax := by rw [blpLIdx_eq_add]; omega
    have hrem : blpLIdx kMax m i t - 2 * m * kMax = i * 2 ^ kMax + t := by
      rw [blpLIdx_eq_add]; omega
    have hpow_pos : 0 < 2 ^ kMax := Nat.pos_of_ne_zero (by positivity)
    have hdiv : (i * 2 ^ kMax + t) / 2 ^ kMax = i := by
      rw [mul_comm i (2 ^ kMax), Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt ht, add_zero]
    have hmod : (i * 2 ^ kMax + t) % 2 ^ kMax = t := by
      rw [mul_comm i (2 ^ kMax), Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    simp only [z, hge, ↓reduceIte, ↓reduceDIte, hrem, hdiv, hmod, hi]
  refine ⟨z, fun r hr => ?_⟩
  rw [blpEqRows_eq_append] at hr
  simp only [List.mem_append] at hr
  rcases hr with (((hr | hr) | hr) | hr) | hr
  · -- Family 1: `x_{i, p, 0} + x_{i, p, 1} = 1`
    rw [xNormRows_eq_flatMap] at hr
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, hi, p, hp, rfl⟩
    let c0 : Fin N := ⟨blpXIdx kMax i p 0, blpXIdx_lt_N hi hp (by omega)⟩
    let c1 : Fin N := ⟨blpXIdx kMax i p 1, blpXIdx_lt_N hi hp (by omega)⟩
    have hne : c0 ≠ c1 := by
      intro h; have := congrArg Fin.val h
      dsimp only [c0, c1] at this; rw [blpXIdx_eq_add, blpXIdx_eq_add] at this; omega
    have hsum : ∑ col : Fin N,
        (((List.range N).map fun c =>
          if decide (c = blpXIdx kMax i p 0) || decide (c = blpXIdx kMax i p 1) then (1 : ℤ)
          else 0).getD col.1 0) * (z col : ℤ) = (z c0 : ℤ) + (z c1 : ℤ) := by
      calc _ = ∑ col : Fin N,
              ((if col = c0 then (z col : ℤ) else 0) + (if col = c1 then (z col : ℤ) else 0)) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [getD_map_range_blp _ 0 col.2]
              by_cases h0 : col = c0
              · subst h0; simp [c0, hne]
              · by_cases h1 : col = c1
                · subst h1; simp [c1, hne.symm]
                · have hv0 : col.1 ≠ blpXIdx kMax i p 0 := fun h => h0 (Fin.ext h)
                  have hv1 : col.1 ≠ blpXIdx kMax i p 1 := fun h => h1 (Fin.ext h)
                  simp [h0, h1, hv0, hv1]
        _ = (z c0 : ℤ) + (z c1 : ℤ) := by rw [Finset.sum_add_distrib]; simp
    rw [hsum, hz_x i p 0 hi hp (by omega), hz_x i p 1 hi hp (by omega)]
    split_ifs <;> cases h : σ (F[i].scope.getD p 0) <;> simp_all
  · -- Family 2: `x_{i, p, b} - x_{j, q, b} = 0`
    rw [xMatchRows_eq_flatMap] at hr
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨ci, hci, cj, hcj, p, hp, q, hq, b, hb, rfl⟩
    have hb2 : b < 2 := by rcases hb with rfl | rfl <;> omega
    have hci_mem := List.mem_zipIdx hci
    have hcj_mem := List.mem_zipIdx hcj
    have hi : ci.2 < m := by omega
    have hj : cj.2 < m := by omega
    have hci_eq : ci.1 = F[ci.2]'hi := by simpa using hci_mem.2.2
    have hcj_eq : cj.1 = F[cj.2]'hj := by simpa using hcj_mem.2.2
    by_cases hcond : decide (p < Γ.arity ci.1.rel) && decide (q < Γ.arity cj.1.rel) &&
        decide (ci.1.scope.getD p 0 = cj.1.scope.getD q 0)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hp_ar, hq_ar⟩, hsc_eq⟩
      let c1 : Fin N := ⟨blpXIdx kMax ci.2 p b, blpXIdx_lt_N hi hp hb2⟩
      let c2 : Fin N := ⟨blpXIdx kMax cj.2 q b, blpXIdx_lt_N hj hq hb2⟩
      have hsum : ∑ col : Fin N,
          (((List.range N).map fun c =>
            if decide (p < Γ.arity ci.1.rel) && decide (q < Γ.arity cj.1.rel) &&
                decide (ci.1.scope.getD p 0 = cj.1.scope.getD q 0) then
              (if decide (c = blpXIdx kMax ci.2 p b) then (1 : ℤ) else 0) -
                (if decide (c = blpXIdx kMax cj.2 q b) then (1 : ℤ) else 0)
            else 0).getD col.1 0) * (z col : ℤ) = (z c1 : ℤ) - (z c2 : ℤ) := by
        calc _ = ∑ col : Fin N,
                ((if col = c1 then (z col : ℤ) else 0) -
                  (if col = c2 then (z col : ℤ) else 0)) := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [getD_map_range_blp _ 0 col.2]
                simp only [hp_ar, hq_ar, hsc_eq, decide_true, Bool.and_self, ↓reduceIte, sub_mul]
                congr 1
                · by_cases h : col = c1
                  · subst h; simp [c1]
                  · have hv : col.1 ≠ blpXIdx kMax ci.2 p b := fun h' => h (Fin.ext h')
                    simp [h, hv]
                · by_cases h : col = c2
                  · subst h; simp [c2]
                  · have hv : col.1 ≠ blpXIdx kMax cj.2 q b := fun h' => h (Fin.ext h')
                    simp [h, hv]
          _ = (z c1 : ℤ) - (z c2 : ℤ) := by rw [Finset.sum_sub_distrib]; simp
      rw [hsum, hz_x ci.2 p b hi hp hb2, hz_x cj.2 q b hj hq hb2]
      rw [← hci_eq, ← hcj_eq, hsc_eq]
      simp [hp_ar, hq_ar]
    · simp only [Bool.not_eq_true] at hcond
      refine Finset.sum_eq_zero fun col _ => ?_
      rw [getD_map_range_blp _ 0 col.2, hcond]; simp
  · -- Family 3: `∑_{t < len_i} λ_{i, t} = 1`
    rw [lNormRows_eq_map] at hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨ci, hci, rfl⟩
    have hci_mem := List.mem_zipIdx hci
    have hi : ci.2 < m := by omega
    have hci_eq : ci.1 = F[ci.2]'hi := by simpa using hci_mem.2.2
    obtain ⟨ht_lt, _⟩ := htIdx_spec ⟨ci.2, hi⟩
    have ht_lt_K : tIdx ⟨ci.2, hi⟩ < 2 ^ kMax :=
      lt_of_lt_of_le ht_lt (satTuples_length_le Γ hk _)
    let cStar : Fin N := ⟨blpLIdx kMax m ci.2 (tIdx ⟨ci.2, hi⟩), blpLIdx_lt_N hi ht_lt_K⟩
    have hsum : ∑ col : Fin N,
        (((List.range N).map fun c =>
          if (List.range (2 ^ kMax)).any fun t =>
              decide (t < (satTuples Γ ci.1.rel).length) &&
                decide (c = blpLIdx kMax m ci.2 t) then (1 : ℤ)
          else 0).getD col.1 0) * (z col : ℤ) = (z cStar : ℤ) := by
      calc _ = ∑ col : Fin N, if col = cStar then (z col : ℤ) else 0 := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [getD_map_range_blp _ 0 col.2]
              by_cases h : col = cStar
              · subst h
                have hany : ((List.range (2 ^ kMax)).any fun t =>
                    decide (t < (satTuples Γ ci.1.rel).length) &&
                      decide (cStar.1 = blpLIdx kMax m ci.2 t)) = true := by
                  rw [List.any_eq_true]
                  exact ⟨tIdx ⟨ci.2, hi⟩, List.mem_range.2 ht_lt_K, by
                    simp [cStar, hci_eq, ht_lt]⟩
                simp [hany]
              · by_cases hany : ((List.range (2 ^ kMax)).any fun t =>
                    decide (t < (satTuples Γ ci.1.rel).length) &&
                      decide (col.1 = blpLIdx kMax m ci.2 t)) = true
                · rw [List.any_eq_true] at hany
                  rcases hany with ⟨t, ht_mem, hcond⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  have htK : t < 2 ^ kMax := List.mem_range.1 ht_mem
                  have hcol_eq : col = ⟨blpLIdx kMax m ci.2 t, blpLIdx_lt_N hi htK⟩ :=
                    Fin.ext hcond.2
                  have ht_ne : t ≠ tIdx ⟨ci.2, hi⟩ := fun hEq =>
                    h (hcol_eq.trans (by simp [cStar, hEq]))
                  rw [hcol_eq, hz_l ci.2 t hi htK]
                  simp [ht_ne]
                · simp [h, hany]
        _ = (z cStar : ℤ) := by simp
    rw [hsum, hz_l ci.2 (tIdx ⟨ci.2, hi⟩) hi ht_lt_K]
    simp
  · -- Family 4: `λ_{i, t} = 0` for `t ≥ len_i`
    rw [lUnusedRows_eq_flatMap] at hr
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨ci, hci, t, htK, rfl⟩
    have hci_mem := List.mem_zipIdx hci
    have hi : ci.2 < m := by omega
    have hci_eq : ci.1 = F[ci.2]'hi := by simpa using hci_mem.2.2
    obtain ⟨ht_lt, _⟩ := htIdx_spec ⟨ci.2, hi⟩
    dsimp only at ht_lt
    refine Finset.sum_eq_zero fun col _ => ?_
    rw [getD_map_range_blp _ 0 col.2]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hcol_eq : col = ⟨blpLIdx kMax m ci.2 t, blpLIdx_lt_N hi htK⟩ := Fin.ext hcond.2
      rw [hcol_eq, hz_l ci.2 t hi htK]
      have ht_ne : t ≠ tIdx ⟨ci.2, hi⟩ := by rw [hci_eq] at hcond; omega
      simp [ht_ne]
    · simp
  · -- Family 5: marginal consistency
    rw [margRows_eq_flatMap] at hr
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨ci, hci, p, hp, b, hb, rfl⟩
    have hb2 : b < 2 := by rcases hb with rfl | rfl <;> omega
    have hci_mem := List.mem_zipIdx hci
    have hi : ci.2 < m := by omega
    have hci_eq : ci.1 = F[ci.2]'hi := by simpa using hci_mem.2.2
    by_cases hp_ar : p < Γ.arity ci.1.rel
    · obtain ⟨ht_lt, ht_val⟩ := htIdx_spec ⟨ci.2, hi⟩
      have ht_lt_K : tIdx ⟨ci.2, hi⟩ < 2 ^ kMax :=
        lt_of_lt_of_le ht_lt (satTuples_length_le Γ hk _)
      let cx : Fin N := ⟨blpXIdx kMax ci.2 p b, blpXIdx_lt_N hi hp hb2⟩
      let cl : Fin N := ⟨blpLIdx kMax m ci.2 (tIdx ⟨ci.2, hi⟩), blpLIdx_lt_N hi ht_lt_K⟩
      have hcx_ne_cl : cx ≠ cl := fun h => blpXIdx_ne_blpLIdx hi hp hb2 (congrArg Fin.val h)
      have hbm : satTupleBitMatches Γ ci.1.rel p b (tIdx ⟨ci.2, hi⟩) =
          decide (σ (F[ci.2].scope.getD p 0) = decide (b = 1)) := by
        rw [satTupleBitMatches_eq_and]
        rw [hci_eq]
        simp only [ht_lt, decide_true, Bool.true_and]
        rw [List.getD_eq_getElem _ _ ht_lt, ht_val]
        have hlen_sc : F[ci.2].scope.length = Γ.arity F[ci.2].rel :=
          hWF F[ci.2] (List.getElem_mem hi)
        have hp_sc : p < F[ci.2].scope.length := by rw [hlen_sc, ← hci_eq]; exact hp_ar
        rw [List.getD_eq_getElem _ _ (by simp [hp_sc]), List.getElem_map,
          List.getD_eq_getElem _ _ hp_sc]
      have hsum : ∑ col : Fin N,
          (((List.range N).map fun c =>
            if decide (p < Γ.arity ci.1.rel) then
              if decide (c = blpXIdx kMax ci.2 p b) then (1 : ℤ)
              else if (List.range (2 ^ kMax)).any fun t =>
                  satTupleBitMatches Γ ci.1.rel p b t &&
                    decide (c = blpLIdx kMax m ci.2 t) then (-1 : ℤ)
              else 0
            else 0).getD col.1 0) * (z col : ℤ) =
          (z cx : ℤ) - (if satTupleBitMatches Γ ci.1.rel p b (tIdx ⟨ci.2, hi⟩) then
            (z cl : ℤ) else 0) := by
        calc _ = ∑ col : Fin N,
                ((if col = cx then (z col : ℤ) else 0) -
                  if col = cl ∧ satTupleBitMatches Γ ci.1.rel p b (tIdx ⟨ci.2, hi⟩) = true then
                    (z col : ℤ) else 0) := by
                refine Finset.sum_congr rfl fun col _ => ?_
                rw [getD_map_range_blp _ 0 col.2]
                simp only [hp_ar, decide_true, ↓reduceIte]
                by_cases h1 : col = cx
                · subst h1; simp [cx, hcx_ne_cl]
                · have hv1 : col.1 ≠ blpXIdx kMax ci.2 p b := fun h => h1 (Fin.ext h)
                  simp only [hv1, decide_false, Bool.false_eq_true, ↓reduceIte, h1, zero_sub]
                  by_cases hany : ((List.range (2 ^ kMax)).any fun t =>
                      satTupleBitMatches Γ ci.1.rel p b t &&
                        decide (col.1 = blpLIdx kMax m ci.2 t)) = true
                  · simp only [hany, ↓reduceIte, neg_one_mul]
                    rw [List.any_eq_true] at hany
                    rcases hany with ⟨t, ht_mem, hcond⟩
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    have htK : t < 2 ^ kMax := List.mem_range.1 ht_mem
                    have hcol_eq : col = ⟨blpLIdx kMax m ci.2 t, blpLIdx_lt_N hi htK⟩ :=
                      Fin.ext hcond.2
                    by_cases ht_eq : t = tIdx ⟨ci.2, hi⟩
                    · subst ht_eq
                      have hcl : col = cl := hcol_eq
                      subst hcl
                      simp [hcond.1]
                    · rw [hcol_eq, hz_l ci.2 t hi htK]
                      simp [ht_eq]
                  · have hnot : ¬ (col = cl ∧
                        satTupleBitMatches Γ ci.1.rel p b (tIdx ⟨ci.2, hi⟩) = true) := by
                      rintro ⟨rfl, hbm_t⟩
                      apply hany
                      rw [List.any_eq_true]
                      exact ⟨tIdx ⟨ci.2, hi⟩, List.mem_range.2 ht_lt_K, by simp [cl, hbm_t]⟩
                    simp [hany, hnot]
          _ = (z cx : ℤ) - (if satTupleBitMatches Γ ci.1.rel p b (tIdx ⟨ci.2, hi⟩) then
                (z cl : ℤ) else 0) := by
              rw [Finset.sum_sub_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              congr 1
              split_ifs with hbm_t
              · simp [hbm_t]
              · simp [hbm_t]
      rw [hsum, hz_x ci.2 p b hi hp hb2, hz_l ci.2 (tIdx ⟨ci.2, hi⟩) hi ht_lt_K, hbm]
      rw [← hci_eq]
      simp only [hp_ar, ↓reduceIte]
      split_ifs <;> simp_all
    · refine Finset.sum_eq_zero fun col _ => ?_
      rw [getD_map_range_blp _ 0 col.2]
      simp [hp_ar]

/-- Completeness of `blpAffineSolve`: every well-formed strong-satisfiable CSP instance is
accepted. -/
theorem blpAffineSolve_complete {Rel : Type} (Γ : BooleanPCSPTemplate Rel) {kMax : ℕ}
    (hk : ∀ r : Rel, Γ.arity r ≤ kMax) {F : CSP Rel ℕ}
    (hWF : F.WellFormed Γ.arity) (hSat : F.Satisfiable Γ.semA) :
    blpAffineSolve Γ kMax F = true := by
  obtain ⟨z, hz⟩ := exists_nat_solution_of_satisfiable Γ hk hWF hSat
  have hval : CSP.validArity Γ.arity F = true := (CSP.validArity_eq_true_iff Γ.arity F).2 hWF
  have hlen : ∀ r ∈ blpEqRows Γ kMax F, r.1.length = blpNumVars kMax F.length :=
    fun _ hr => blpEqRows_length Γ kMax F hr
  let N := blpNumVars kMax F.length
  let rows := blpEqRows Γ kMax F
  have hzQ : ∀ r ∈ rows, ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * (z col : ℚ) = r.2 := by
    intro r hr
    have h := hz r hr
    exact_mod_cast h
  have hbase : lpFeasible (blpBaseLP rows N) = true := by
    rw [lpFeasible_iff, lpBase_iff hlen]
    exact ⟨fun col => (z col : ℚ), fun col => Nat.cast_nonneg _, hzQ⟩
  have haff : intLinearFeasible (blpAffineSys rows N
      ((List.range N).map fun j => lpFeasible (blpSupportLP rows N j))) = true := by
    rw [intLinearFeasible_iff, affineSys_iff]
    refine ⟨fun col => (z col : ℤ), hz, fun j hj => ?_⟩
    rw [getD_map_range_blp _ false j.2] at hj
    by_contra hne
    have hpos : (0 : ℚ) < (z j : ℚ) := by
      have hnat : 0 < z j := Nat.pos_of_ne_zero fun h => hne (by simp [h])
      exact_mod_cast hnat
    have hsupp : lpFeasible (blpSupportLP rows N j.1) = true := by
      rw [lpFeasible_iff, lpSupport_iff hlen j.2]
      exact ⟨fun col => (z col : ℚ), fun col => Nat.cast_nonneg _, hpos, hzQ⟩
    simp [hsupp] at hj
  change (if !CSP.validArity Γ.arity F then false else
    if !lpFeasible (blpBaseLP rows N) then false else
      intLinearFeasible (blpAffineSys rows N
        ((List.range N).map fun j => lpFeasible (blpSupportLP rows N j)))) = true
  simp [hval, hbase, haff]

/-! ### Soundness of `blpAffineSolve` from symmetric polymorphisms -/

/-- Two Boolean vectors of equal Hamming weight yield the same value under any symmetric
Boolean function. -/
private lemma isSymmetric_eq_of_card_eq {L : ℕ} {f : (Fin L → Bool) → Bool}
    (hsym : IsSymmetric f) {x y : Fin L → Bool}
    (hcard : (Finset.univ.filter fun k : Fin L => x k = true).card =
      (Finset.univ.filter fun k : Fin L => y k = true).card) :
    f x = f y := by
  let Sx : Finset (Fin L) := Finset.univ.filter fun k => x k = true
  let Sy : Finset (Fin L) := Finset.univ.filter fun k => y k = true
  have hcard_c : Sxᶜ.card = Syᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have eT : {k : Fin L // k ∈ Sx} ≃ {k : Fin L // k ∈ Sy} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
  have eF : {k : Fin L // k ∉ Sx} ≃ {k : Fin L // k ∉ Sy} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {k : Fin L // k ∉ Sx} = Sxᶜ.card := by
        simpa [Finset.mem_compl] using Fintype.card_coe Sxᶜ
      have h2 : Fintype.card {k : Fin L // k ∉ Sy} = Syᶜ.card := by
        simpa [Finset.mem_compl] using Fintype.card_coe Syᶜ
      rw [h1, h2, hcard_c])
  let σ : Equiv.Perm (Fin L) :=
    (Equiv.sumCompl (· ∈ Sx)).symm.trans ((Equiv.sumCongr eT eF).trans (Equiv.sumCompl (· ∈ Sy)))
  have hcomp : y ∘ σ = x := by
    funext k
    simp only [Function.comp_apply, σ, Equiv.trans_apply]
    by_cases hk : k ∈ Sx
    · have hxk : x k = true := (Finset.mem_filter.1 hk).2
      have hsymm : (Equiv.sumCompl (· ∈ Sx)).symm k = Sum.inl ⟨k, hk⟩ := by
        apply (Equiv.sumCompl (· ∈ Sx)).injective; simp
      rw [hsymm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      have hy : (eT ⟨k, hk⟩).1 ∈ Sy := (eT ⟨k, hk⟩).2
      rw [(Finset.mem_filter.1 hy).2, hxk]
    · have hxk : x k = false := by
        cases hx : x k
        · rfl
        · exfalso; exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
      have hsymm : (Equiv.sumCompl (· ∈ Sx)).symm k = Sum.inr ⟨k, hk⟩ := by
        apply (Equiv.sumCompl (· ∈ Sx)).injective; simp
      rw [hsymm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      have hy : (eF ⟨k, hk⟩).1 ∉ Sy := (eF ⟨k, hk⟩).2
      cases hyk : y (eF ⟨k, hk⟩).1
      · rw [hxk]
      · exfalso; exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyk⟩)
  rw [← hcomp, hsym σ y]

/-- Partition `Fin L` into fibers of prescribed sizes `counts : Fin k → ℕ` summing to `L`. -/
private lemma exists_partition_of_sum_eq {k L : ℕ} (counts : Fin k → ℕ)
    (hsum : ∑ t : Fin k, counts t = L) :
    ∃ slot : Fin L → Fin k,
      ∀ t : Fin k, (Finset.univ.filter fun j : Fin L => slot j = t).card = counts t := by
  let pref : ℕ → ℕ := fun t => ∑ s ∈ Finset.range t, if h : s < k then counts ⟨s, h⟩ else 0
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hpref_succ : ∀ t : Fin k, pref (t.1 + 1) = pref t.1 + counts t := fun t => by
    simp only [pref, Finset.sum_range_succ, t.2, ↓reduceDIte]
  have hpref_k : pref k = L := by
    rw [← hsum]
    simp only [pref, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => by simp [t.2]
  have hpref_mono : Monotone pref := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hex : ∀ j : Fin L, ∃ t : Fin k, pref t.1 ≤ j.1 ∧ j.1 < pref (t.1 + 1) := by
    intro j
    have hne : (Finset.univ.filter fun t : Fin k => j.1 < pref (t.1 + 1)).Nonempty := by
      have hjL : j.1 < pref k := hpref_k.symm ▸ j.2
      by_cases hk0 : k = 0
      · subst hk0; simp [hpref0] at hjL
      · refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [show k - 1 + 1 = k by omega] using hjL
    let tMin := (Finset.univ.filter fun t : Fin k => j.1 < pref (t.1 + 1)).min' hne
    have htMin_lt : j.1 < pref (tMin.1 + 1) :=
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have htMin_ge : pref tMin.1 ≤ j.1 := by
      by_cases h0 : tMin.1 = 0
      · rw [h0, hpref0]; exact Nat.zero_le _
      · let prev : Fin k := ⟨tMin.1 - 1, by omega⟩
        have hprev_lt : prev < tMin := by
          change prev.1 < tMin.1; simp [prev]; omega
        by_contra hlt
        push Not at hlt
        have hprev_mem : prev ∈ Finset.univ.filter fun t : Fin k => j.1 < pref (t.1 + 1) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          simpa [prev, show tMin.1 - 1 + 1 = tMin.1 by omega] using hlt
        exact absurd (Finset.min'_le _ prev hprev_mem) (not_le.2 hprev_lt)
    exact ⟨tMin, htMin_ge, htMin_lt⟩
  let slot : Fin L → Fin k := fun j => Classical.choose (hex j)
  have hslot_spec : ∀ j : Fin L, pref (slot j).1 ≤ j.1 ∧ j.1 < pref ((slot j).1 + 1) :=
    fun j => Classical.choose_spec (hex j)
  refine ⟨slot, fun t => ?_⟩
  have hfib : (Finset.univ.filter fun j : Fin L => slot j = t) =
      (Finset.univ.filter fun j : Fin L => pref t.1 ≤ j.1 ∧ j.1 < pref (t.1 + 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact hslot_spec j
    · rintro ⟨h1, h2⟩
      obtain ⟨hs1, hs2⟩ := hslot_spec j
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : pref ((slot j).1 + 1) ≤ pref t.1 := hpref_mono hlt
        omega
      · have hle : pref (t.1 + 1) ≤ pref (slot j).1 := hpref_mono hgt
        omega
  rw [hfib]
  have hbij : (Finset.univ.filter fun j : Fin L => pref t.1 ≤ j.1 ∧ j.1 < pref (t.1 + 1)).card =
      (Finset.range (counts t)).card := by
    refine Finset.card_bij (fun j _ => j.1 - pref t.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_range]
      rw [hpref_succ t] at hj
      omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact Fin.ext (by omega)
    · intro d hd
      rw [Finset.mem_range] at hd
      have hltL : pref t.1 + d < L := by
        have h1 : pref t.1 + d < pref (t.1 + 1) := by rw [hpref_succ t]; omega
        have h2 : pref (t.1 + 1) ≤ pref k := hpref_mono t.2
        omega
      refine ⟨⟨pref t.1 + d, hltL⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpref_succ t]; omega
  rw [hbij, Finset.card_range]

/-- Given a nonnegative integer vector `b : Fin N → ℕ` solving `A b = L • rhs` for the BLP rows
and a symmetric polymorphism `f` of arity `L`, construct a weak-satisfying assignment for `F`. -/
private lemma satisfiable_semB_of_nat_blp_solution {Rel : Type} (Γ : BooleanPCSPTemplate Rel)
    {kMax : ℕ} (hk : ∀ r : Rel, Γ.arity r ≤ kMax) {F : CSP Rel ℕ}
    (hWF : F.WellFormed Γ.arity) {L : ℕ} {f : (Fin L → Bool) → Bool}
    (hf_poly : Γ.IsPolymorphism f) (hf_sym : IsSymmetric f)
    (b : Fin (blpNumVars kMax F.length) → ℕ)
    (hb_eq : ∀ r ∈ blpEqRows Γ kMax F,
      ∑ col : Fin (blpNumVars kMax F.length), r.1.getD col.1 0 * (b col : ℤ) = (L : ℤ) * r.2) :
    F.Satisfiable Γ.semB := by
  let m := F.length
  let N := blpNumVars kMax m
  let rows := blpEqRows Γ kMax F
  have hb_xNorm : ∀ (i p : ℕ) (hi : i < m) (hp : p < kMax),
      b ⟨blpXIdx kMax i p 0, blpXIdx_lt_N hi hp (by omega)⟩ +
        b ⟨blpXIdx kMax i p 1, blpXIdx_lt_N hi hp (by omega)⟩ = L := by
    intro i p hi hp
    have hmem : (((List.range N).map fun col =>
        if decide (col = blpXIdx kMax i p 0) || decide (col = blpXIdx kMax i p 1) then (1 : ℤ)
        else 0), (1 : ℤ)) ∈ rows := by
      dsimp only [rows]
      rw [blpEqRows_eq_append, xNormRows_eq_flatMap]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, p, hp, rfl⟩)))
    have h := hb_eq _ hmem
    let c0 : Fin N := ⟨blpXIdx kMax i p 0, blpXIdx_lt_N hi hp (by omega)⟩
    let c1 : Fin N := ⟨blpXIdx kMax i p 1, blpXIdx_lt_N hi hp (by omega)⟩
    have hne : c0 ≠ c1 := fun hEq => by
      have := congrArg Fin.val hEq
      dsimp only [c0, c1] at this; rw [blpXIdx_eq_add, blpXIdx_eq_add] at this; omega
    have hsum : ∑ col : Fin N,
        (((List.range N).map fun c =>
          if decide (c = blpXIdx kMax i p 0) || decide (c = blpXIdx kMax i p 1) then (1 : ℤ)
          else 0).getD col.1 0) * (b col : ℤ) = (b c0 : ℤ) + (b c1 : ℤ) := by
      calc _ = ∑ col : Fin N,
              ((if col = c0 then (b col : ℤ) else 0) + (if col = c1 then (b col : ℤ) else 0)) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [getD_map_range_blp _ 0 col.2]
              by_cases h0 : col = c0
              · subst h0; simp [c0, hne]
              · by_cases h1 : col = c1
                · subst h1; simp [c1, hne.symm]
                · have hv0 : col.1 ≠ blpXIdx kMax i p 0 := fun h' => h0 (Fin.ext h')
                  have hv1 : col.1 ≠ blpXIdx kMax i p 1 := fun h' => h1 (Fin.ext h')
                  simp [h0, h1, hv0, hv1]
        _ = (b c0 : ℤ) + (b c1 : ℤ) := by rw [Finset.sum_add_distrib]; simp
    rw [hsum, mul_one] at h
    exact_mod_cast h
  have hb_xMatch : ∀ (i j p q' : ℕ) (hi : i < m) (hj : j < m)
      (hp : p < Γ.arity F[i].rel) (hq' : q' < Γ.arity F[j].rel),
      F[i].scope.getD p 0 = F[j].scope.getD q' 0 →
      b ⟨blpXIdx kMax i p 1, blpXIdx_lt_N hi (lt_of_lt_of_le hp (hk _)) (by omega)⟩ =
        b ⟨blpXIdx kMax j q' 1, blpXIdx_lt_N hj (lt_of_lt_of_le hq' (hk _)) (by omega)⟩ := by
    intro i j p q' hi hj hp hq' hsc
    have hpK : p < kMax := lt_of_lt_of_le hp (hk _)
    have hqK : q' < kMax := lt_of_lt_of_le hq' (hk _)
    have hci : (F[i], i) ∈ F.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simpa [m] using hi, by simp⟩
    have hcj : (F[j], j) ∈ F.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨j, by simpa [m] using hj, by simp⟩
    have hmem : (((List.range N).map fun col =>
        if decide (p < Γ.arity F[i].rel) && decide (q' < Γ.arity F[j].rel) &&
            decide (F[i].scope.getD p 0 = F[j].scope.getD q' 0) then
          (if decide (col = blpXIdx kMax i p 1) then (1 : ℤ) else 0) -
            (if decide (col = blpXIdx kMax j q' 1) then (1 : ℤ) else 0)
        else 0), (0 : ℤ)) ∈ rows := by
      dsimp only [rows]
      rw [blpEqRows_eq_append, xMatchRows_eq_flatMap]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(F[i], i), hci, (F[j], j), hcj, p, hpK, q', hqK, 1, by simp, rfl⟩)))
    have h := hb_eq _ hmem
    let c1 : Fin N := ⟨blpXIdx kMax i p 1, blpXIdx_lt_N hi hpK (by omega)⟩
    let c2 : Fin N := ⟨blpXIdx kMax j q' 1, blpXIdx_lt_N hj hqK (by omega)⟩
    have hsum : ∑ col : Fin N,
        (((List.range N).map fun c =>
          if decide (p < Γ.arity F[i].rel) && decide (q' < Γ.arity F[j].rel) &&
              decide (F[i].scope.getD p 0 = F[j].scope.getD q' 0) then
            (if decide (c = blpXIdx kMax i p 1) then (1 : ℤ) else 0) -
              (if decide (c = blpXIdx kMax j q' 1) then (1 : ℤ) else 0)
          else 0).getD col.1 0) * (b col : ℤ) = (b c1 : ℤ) - (b c2 : ℤ) := by
      calc _ = ∑ col : Fin N,
              ((if col = c1 then (b col : ℤ) else 0) - (if col = c2 then (b col : ℤ) else 0)) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [getD_map_range_blp _ 0 col.2]
              simp only [hp, hq', hsc, decide_true, Bool.and_self, ↓reduceIte, sub_mul]
              congr 1
              · by_cases h1 : col = c1
                · subst h1; simp [c1]
                · have hv : col.1 ≠ blpXIdx kMax i p 1 := fun h' => h1 (Fin.ext h')
                  simp [h1, hv]
              · by_cases h2 : col = c2
                · subst h2; simp [c2]
                · have hv : col.1 ≠ blpXIdx kMax j q' 1 := fun h' => h2 (Fin.ext h')
                  simp [h2, hv]
        _ = (b c1 : ℤ) - (b c2 : ℤ) := by rw [Finset.sum_sub_distrib]; simp
    rw [hsum, mul_zero] at h
    have heqZ : (b c1 : ℤ) = (b c2 : ℤ) := sub_eq_zero.1 h
    exact_mod_cast heqZ
  have hb_lNorm : ∀ (i : ℕ) (hi : i < m),
      ∑ t : Fin (satTuples Γ F[i].rel).length,
        b ⟨blpLIdx kMax m i t.1,
          blpLIdx_lt_N hi (lt_of_lt_of_le t.2 (satTuples_length_le Γ hk _))⟩ = L := by
    intro i hi
    have hci : (F[i], i) ∈ F.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simpa [m] using hi, by simp⟩
    have hmem : (((List.range N).map fun col =>
        if (List.range (2 ^ kMax)).any fun t =>
            decide (t < (satTuples Γ F[i].rel).length) &&
              decide (col = blpLIdx kMax m i t) then (1 : ℤ)
        else 0), (1 : ℤ)) ∈ rows := by
      dsimp only [rows]
      rw [blpEqRows_eq_append, lNormRows_eq_map]
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨(F[i], i), hci, rfl⟩))
    have h := hb_eq _ hmem
    let emb : Fin (satTuples Γ F[i].rel).length → Fin N := fun t =>
      ⟨blpLIdx kMax m i t.1, blpLIdx_lt_N hi (lt_of_lt_of_le t.2 (satTuples_length_le Γ hk _))⟩
    have hemb_inj : Function.Injective emb := fun t₁ t₂ hEq =>
      Fin.ext (blpLIdx_inj_t (congrArg Fin.val hEq))
    have hsum : ∑ col : Fin N,
        (((List.range N).map fun c =>
          if (List.range (2 ^ kMax)).any fun t =>
              decide (t < (satTuples Γ F[i].rel).length) &&
                decide (c = blpLIdx kMax m i t) then (1 : ℤ)
          else 0).getD col.1 0) * (b col : ℤ) =
        ∑ t : Fin (satTuples Γ F[i].rel).length, (b (emb t) : ℤ) := by
      calc _ = ∑ col : Fin N, ∑ t : Fin (satTuples Γ F[i].rel).length,
                if col = emb t then (b col : ℤ) else 0 := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [getD_map_range_blp _ 0 col.2]
              by_cases hex : ∃ t : Fin (satTuples Γ F[i].rel).length, col = emb t
              · obtain ⟨t₀, rfl⟩ := hex
                have hany : ((List.range (2 ^ kMax)).any fun t =>
                    decide (t < (satTuples Γ F[i].rel).length) &&
                      decide ((emb t₀).1 = blpLIdx kMax m i t)) = true := by
                  rw [List.any_eq_true]
                  exact ⟨t₀.1, List.mem_range.2 (lt_of_lt_of_le t₀.2 (satTuples_length_le Γ hk _)),
                    by simp [emb, t₀.2]⟩
                simp only [hany, ↓reduceIte, one_mul]
                symm
                calc ∑ t : Fin (satTuples Γ F[i].rel).length,
                      (if emb t₀ = emb t then (b (emb t₀) : ℤ) else 0)
                    = ∑ t : Fin (satTuples Γ F[i].rel).length,
                        (if t = t₀ then (b (emb t₀) : ℤ) else 0) := by
                      refine Finset.sum_congr rfl fun t _ => by
                        simp [hemb_inj.eq_iff, eq_comm]
                  _ = (b (emb t₀) : ℤ) := by simp
              · push Not at hex
                have hany : ((List.range (2 ^ kMax)).any fun t =>
                    decide (t < (satTuples Γ F[i].rel).length) &&
                      decide (col.1 = blpLIdx kMax m i t)) = false := by
                  rw [List.any_eq_false]
                  intro t ht_mem
                  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
                  intro ht_lt hcol_eq
                  exact hex ⟨t, ht_lt⟩ (Fin.ext hcol_eq)
                simp only [hany, Bool.false_eq_true, ↓reduceIte, zero_mul]
                symm
                exact Finset.sum_eq_zero fun t _ => ite_eq_right (hex t)
        _ = ∑ t : Fin (satTuples Γ F[i].rel).length, (b (emb t) : ℤ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => by simp
    rw [hsum, mul_one] at h
    exact_mod_cast h
  have hb_marg : ∀ (i p : ℕ) (hi : i < m) (hp : p < Γ.arity F[i].rel),
      b ⟨blpXIdx kMax i p 1, blpXIdx_lt_N hi (lt_of_lt_of_le hp (hk _)) (by omega)⟩ =
        ∑ t : Fin (satTuples Γ F[i].rel).length,
          if ((satTuples Γ F[i].rel)[t.1].getD p false = true) then
            b ⟨blpLIdx kMax m i t.1,
              blpLIdx_lt_N hi (lt_of_lt_of_le t.2 (satTuples_length_le Γ hk _))⟩
          else 0 := by
    intro i p hi hp
    have hpK : p < kMax := lt_of_lt_of_le hp (hk _)
    have hci : (F[i], i) ∈ F.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simpa [m] using hi, by simp⟩
    have hmem : (((List.range N).map fun col =>
        if decide (p < Γ.arity F[i].rel) then
          if decide (col = blpXIdx kMax i p 1) then (1 : ℤ)
          else if (List.range (2 ^ kMax)).any fun t =>
              satTupleBitMatches Γ F[i].rel p 1 t &&
                decide (col = blpLIdx kMax m i t) then (-1 : ℤ)
          else 0
        else 0), (0 : ℤ)) ∈ rows := by
      dsimp only [rows]
      rw [blpEqRows_eq_append, margRows_eq_flatMap]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨(F[i], i), hci, p, hpK, 1, by simp, rfl⟩
    have h := hb_eq _ hmem
    let cx : Fin N := ⟨blpXIdx kMax i p 1, blpXIdx_lt_N hi hpK (by omega)⟩
    let emb : Fin (satTuples Γ F[i].rel).length → Fin N := fun t =>
      ⟨blpLIdx kMax m i t.1, blpLIdx_lt_N hi (lt_of_lt_of_le t.2 (satTuples_length_le Γ hk _))⟩
    have hemb_inj : Function.Injective emb := fun t₁ t₂ hEq =>
      Fin.ext (blpLIdx_inj_t (congrArg Fin.val hEq))
    have hsum : ∑ col : Fin N,
        (((List.range N).map fun c =>
          if decide (p < Γ.arity F[i].rel) then
            if decide (c = blpXIdx kMax i p 1) then (1 : ℤ)
            else if (List.range (2 ^ kMax)).any fun t =>
                satTupleBitMatches Γ F[i].rel p 1 t &&
                  decide (c = blpLIdx kMax m i t) then (-1 : ℤ)
            else 0
          else 0).getD col.1 0) * (b col : ℤ) =
        (b cx : ℤ) - ∑ t : Fin (satTuples Γ F[i].rel).length,
          if (satTuples Γ F[i].rel)[t.1].getD p false = true then (b (emb t) : ℤ) else 0 := by
      calc _ = ∑ col : Fin N,
                ((if col = cx then (b col : ℤ) else 0) -
                  ∑ t : Fin (satTuples Γ F[i].rel).length,
                    if col = emb t ∧ (satTuples Γ F[i].rel)[t.1].getD p false = true then
                      (b col : ℤ)
                    else 0) := by
              refine Finset.sum_congr rfl fun col _ => ?_
              rw [getD_map_range_blp _ 0 col.2]
              simp only [hp, decide_true, ↓reduceIte]
              by_cases h1 : col = cx
              · subst h1
                have hno : ∀ t : Fin (satTuples Γ F[i].rel).length, cx ≠ emb t := fun t hEq =>
                  blpXIdx_ne_blpLIdx hi hpK (by omega) (congrArg Fin.val hEq)
                have h0 : ∑ t : Fin (satTuples Γ F[i].rel).length,
                    (if cx = emb t ∧ (satTuples Γ F[i].rel)[t.1].getD p false = true then
                      (b cx : ℤ) else 0) = 0 :=
                  Finset.sum_eq_zero fun t _ => by simp [hno t]
                rw [h0]; simp [cx]
              · have hv1 : col.1 ≠ blpXIdx kMax i p 1 := fun h' => h1 (Fin.ext h')
                simp only [hv1, decide_false, Bool.false_eq_true, ↓reduceIte, h1, zero_sub]
                by_cases hex : ∃ t : Fin (satTuples Γ F[i].rel).length,
                    col = emb t ∧ (satTuples Γ F[i].rel)[t.1].getD p false = true
                · obtain ⟨t₀, rfl, hbit⟩ := hex
                  have hbm : satTupleBitMatches Γ F[i].rel p 1 t₀.1 = true := by
                    rw [satTupleBitMatches_eq_and]
                    rw [List.getD_eq_getElem _ _ t₀.2, hbit]
                    simp [t₀.2]
                  have hany : ((List.range (2 ^ kMax)).any fun t =>
                      satTupleBitMatches Γ F[i].rel p 1 t &&
                        decide ((emb t₀).1 = blpLIdx kMax m i t)) = true := by
                    rw [List.any_eq_true]
                    exact ⟨t₀.1, List.mem_range.2
                      (lt_of_lt_of_le t₀.2 (satTuples_length_le Γ hk _)), by simp [emb, hbm]⟩
                  simp only [hany, ↓reduceIte, neg_one_mul]
                  congr 1
                  symm
                  calc ∑ t : Fin (satTuples Γ F[i].rel).length,
                        (if emb t₀ = emb t ∧
                            (satTuples Γ F[i].rel)[t.1].getD p false = true then
                          (b (emb t₀) : ℤ) else 0)
                      = ∑ t : Fin (satTuples Γ F[i].rel).length,
                          (if t = t₀ then (b (emb t₀) : ℤ) else 0) := by
                        refine Finset.sum_congr rfl fun t _ => by
                          by_cases ht : t = t₀
                          · subst ht; simp only [hbit, and_true, ↓reduceIte]
                          · have hne : emb t₀ ≠ emb t := fun hEq => ht (hemb_inj hEq).symm
                            simp [ht, hne]
                    _ = (b (emb t₀) : ℤ) := by simp
                · push Not at hex
                  have hany : ((List.range (2 ^ kMax)).any fun t =>
                      satTupleBitMatches Γ F[i].rel p 1 t &&
                        decide (col.1 = blpLIdx kMax m i t)) = false := by
                    rw [List.any_eq_false]
                    intro t ht_mem
                    simp only [Bool.and_eq_true, satTupleBitMatches_eq_and, decide_eq_true_eq,
                      not_and]
                    rintro ⟨hlt, hbit⟩ hcol_eq
                    rw [List.getD_eq_getElem _ _ hlt] at hbit
                    exact hex ⟨t, hlt⟩ (Fin.ext hcol_eq) (by simpa using hbit)
                  simp only [hany, Bool.false_eq_true, ↓reduceIte, zero_mul]
                  have h0 : ∑ t : Fin (satTuples Γ F[i].rel).length,
                      (if col = emb t ∧ (satTuples Γ F[i].rel)[t.1].getD p false = true then
                        (b col : ℤ) else 0) = 0 :=
                    Finset.sum_eq_zero fun t _ => by
                      split_ifs with hc
                      · exact absurd hc.2 (hex t hc.1)
                      · rfl
                  rw [h0, neg_zero]
        _ = (b cx : ℤ) - ∑ t : Fin (satTuples Γ F[i].rel).length,
              if (satTuples Γ F[i].rel)[t.1].getD p false = true then (b (emb t) : ℤ) else 0 := by
              rw [Finset.sum_sub_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases hbit : (satTuples Γ F[i].rel)[t.1].getD p false = true
              · simp only [hbit, and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
              · simp only [hbit, Bool.false_eq_true, and_false, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum, mul_zero] at h
    have heqZ : (b cx : ℤ) = ∑ t : Fin (satTuples Γ F[i].rel).length,
        if (satTuples Γ F[i].rel)[t.1].getD p false = true then (b (emb t) : ℤ) else 0 :=
      sub_eq_zero.1 h
    have heqCast : ((∑ t : Fin (satTuples Γ F[i].rel).length,
        if (satTuples Γ F[i].rel)[t.1].getD p false = true then b (emb t) else 0 : ℕ) : ℤ) =
        ∑ t : Fin (satTuples Γ F[i].rel).length,
          if (satTuples Γ F[i].rel)[t.1].getD p false = true then (b (emb t) : ℤ) else 0 := by
      push_cast; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
    rw [← heqCast] at heqZ
    exact_mod_cast heqZ
  let occurs (v : ℕ) : Prop :=
    ∃ (i : Fin m) (p : Fin (Γ.arity F[i.1].rel)), F[i.1].scope.getD p.1 0 = v
  let countTrue (v : ℕ) : ℕ :=
    if h : occurs v then
      let i := Classical.choose h
      let p := Classical.choose (Classical.choose_spec h)
      b ⟨blpXIdx kMax i.1 p.1 1, blpXIdx_lt_N i.2 (lt_of_lt_of_le p.2 (hk _)) (by omega)⟩
    else 0
  have hcountTrue : ∀ (i : Fin m) (p : Fin (Γ.arity F[i.1].rel)),
      countTrue (F[i.1].scope.getD p.1 0) =
        b ⟨blpXIdx kMax i.1 p.1 1, blpXIdx_lt_N i.2 (lt_of_lt_of_le p.2 (hk _)) (by omega)⟩ := by
    intro i p
    have hoc : occurs (F[i.1].scope.getD p.1 0) := ⟨i, p, rfl⟩
    simp only [countTrue, dite_eq_left hoc]
    let i0 := Classical.choose hoc
    let p0 := Classical.choose (Classical.choose_spec hoc)
    exact hb_xMatch i0.1 i.1 p0.1 p.1 i0.2 i.2 p0.2 p.2
      (Classical.choose_spec (Classical.choose_spec hoc))
  let σ : ℕ → Bool := fun v => f (fun k : Fin L => decide (k.1 < countTrue v))
  refine ⟨σ, ?_⟩
  simp only [CSP.eval, List.all_eq_true]
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hlen_sc : F[i].scope.length = Γ.arity F[i].rel := hWF F[i] (List.getElem_mem hi)
  let ts := satTuples Γ F[i].rel
  let counts : Fin ts.length → ℕ := fun t =>
    b ⟨blpLIdx kMax m i t.1, blpLIdx_lt_N hi (lt_of_lt_of_le t.2 (satTuples_length_le Γ hk _))⟩
  obtain ⟨slot, hslot⟩ := exists_partition_of_sum_eq counts (hb_lNorm i hi)
  let M_mat : Fin (Γ.arity F[i].rel) → Fin L → Bool := fun p k =>
    (ts[slot k]).getD p.1 false
  have hM_A : ∀ k : Fin L, Γ.semA F[i].rel (List.ofFn fun p => M_mat p k) = true := by
    intro k
    have hmem : ts[slot k] ∈ satTuples Γ F[i].rel := List.getElem_mem (slot k).2
    rw [mem_satTuples_iff] at hmem
    have heq : (List.ofFn fun p : Fin (Γ.arity F[i].rel) => M_mat p k) = ts[slot k] := by
      apply List.ext_getElem (by rw [List.length_ofFn, hmem.1])
      intro p hp₁ hp₂
      simp only [List.getElem_ofFn, M_mat, List.getD_eq_getElem _ _ hp₂]
    rw [heq]
    exact hmem.2
  have hM_B := hf_poly F[i].rel M_mat hM_A
  have hmap_eq : F[i].scope.map σ = List.ofFn fun p : Fin (Γ.arity F[i].rel) => f (M_mat p) := by
    apply List.ext_getElem (by simp [hlen_sc])
    intro p hp₁ hp₂
    simp only [List.getElem_map, List.getElem_ofFn]
    have hp_ar : p < Γ.arity F[i].rel := by rw [← hlen_sc]; simpa using hp₁
    have hp_sc : p < F[i].scope.length := by simpa using hp₁
    have hct : countTrue F[i].scope[p] =
        b ⟨blpXIdx kMax i p 1, blpXIdx_lt_N hi (lt_of_lt_of_le hp_ar (hk _)) (by omega)⟩ := by
      have := hcountTrue ⟨i, hi⟩ ⟨p, hp_ar⟩
      rwa [List.getD_eq_getElem _ _ hp_sc] at this
    have hct_le : countTrue F[i].scope[p] ≤ L := by
      rw [hct]
      have := hb_xNorm i p hi (lt_of_lt_of_le hp_ar (hk _))
      omega
    refine isSymmetric_eq_of_card_eq hf_sym ?_
    have hcard_lhs : (Finset.univ.filter fun k : Fin L =>
        decide (k.1 < countTrue F[i].scope[p]) = true).card = countTrue F[i].scope[p] := by
      have hbij : (Finset.univ.filter fun k : Fin L =>
          decide (k.1 < countTrue F[i].scope[p]) = true).card =
          (Finset.range (countTrue F[i].scope[p])).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk'
          exact Finset.mem_range.2 hk'
        · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
        · intro d hd
          rw [Finset.mem_range] at hd
          refine ⟨⟨d, lt_of_lt_of_le hd hct_le⟩, ?_, rfl⟩
          simp [hd]
      rw [hbij, Finset.card_range]
    have hcard_rhs : (Finset.univ.filter fun k : Fin L => M_mat ⟨p, hp_ar⟩ k = true).card =
        ∑ t : Fin ts.length, if ts[t.1].getD p false = true then counts t else 0 := by
      have hpart : (Finset.univ.filter fun k : Fin L => M_mat ⟨p, hp_ar⟩ k = true) =
          Finset.biUnion Finset.univ fun t : Fin ts.length =>
            Finset.univ.filter fun k : Fin L => slot k = t ∧ ts[t.1].getD p false = true := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, M_mat]
        exact ⟨fun h => ⟨slot k, rfl, h⟩, fun ⟨t, ht, h⟩ => ht ▸ h⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hbit : ts[t.1].getD p false = true
        · simp only [hbit, and_true, ↓reduceIte]; exact hslot t
        · simp only [hbit, Bool.false_eq_true, and_false, ↓reduceIte, Finset.filter_false,
            Finset.card_empty]
      · intro t₁ _ t₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact hne (hk₁.1.symm.trans hk₂.1)
    rw [hcard_lhs, hcard_rhs, hct]
    exact hb_marg i p hi hp_ar
  simp only [Constraint.eval, hmap_eq]
  exact hM_B

/-- Soundness of `blpAffineSolve`: if `Γ` admits symmetric polymorphisms of arbitrarily large
arities, then every well-formed instance accepted by `blpAffineSolve` is weak-satisfiable. -/
theorem blpAffineSolve_sound_of_symmetric {Rel : Type} (Γ : BooleanPCSPTemplate Rel) {kMax : ℕ}
    (hk : ∀ r : Rel, Γ.arity r ≤ kMax)
    (hsym : ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧ ∃ f : (Fin L → Bool) → Bool,
      Γ.IsPolymorphism f ∧ IsSymmetric f)
    {F : CSP Rel ℕ} (hWF : F.WellFormed Γ.arity) (hacc : blpAffineSolve Γ kMax F = true) :
    F.Satisfiable Γ.semB := by
  let m := F.length
  let N := blpNumVars kMax m
  let rows := blpEqRows Γ kMax F
  let suppMask := (List.range N).map fun j => lpFeasible (blpSupportLP rows N j)
  have hval : CSP.validArity Γ.arity F = true := (CSP.validArity_eq_true_iff Γ.arity F).2 hWF
  have hlen : ∀ r ∈ blpEqRows Γ kMax F, r.1.length = blpNumVars kMax F.length :=
    fun _ hr => blpEqRows_length Γ kMax F hr
  rw [blpAffineSolve_eq_ite] at hacc
  simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
  have hbase : lpFeasible (blpBaseLP rows N) = true := by
    by_contra h
    have hf : lpFeasible (blpBaseLP rows N) = false := Bool.eq_false_iff.2 h
    simp [rows, N, m, hf] at hacc
  have haff : intLinearFeasible (blpAffineSys rows N suppMask) = true := by
    simpa [rows, N, m, suppMask, hbase] using hacc
  rw [lpFeasible_iff, lpBase_iff hlen] at hbase
  obtain ⟨z₀, hz₀_nn, hz₀_eq⟩ := hbase
  rw [intLinearFeasible_iff, affineSys_iff] at haff
  obtain ⟨μ, hμ_eq, hμ_zero⟩ := haff
  let S : Finset (Fin N) := Finset.univ.filter fun j => suppMask.getD j.1 false = true
  have hex_supp : ∀ j : Fin N, j ∈ S →
      ∃ z : Fin N → ℚ, (∀ k, 0 ≤ z k) ∧ 0 < z j ∧
        ∀ r ∈ rows, ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * z col = r.2 := by
    intro j hj
    have hbit : suppMask.getD j.1 false = true := (Finset.mem_filter.1 hj).2
    rw [getD_map_range_blp _ false j.2, lpFeasible_iff, lpSupport_iff hlen j.2] at hbit
    exact hbit
  let zS : Fin N → Fin N → ℚ := fun j =>
    if h : j ∈ S then Classical.choose (hex_supp j h) else z₀
  have hzS_nn : ∀ j k : Fin N, 0 ≤ zS j k := fun j k => by
    dsimp only [zS]; split_ifs with h
    · exact (Classical.choose_spec (hex_supp j h)).1 k
    · exact hz₀_nn k
  have hzS_pos : ∀ j : Fin N, j ∈ S → 0 < zS j j := fun j hj => by
    dsimp only [zS]; rw [dite_eq_left hj]
    exact (Classical.choose_spec (hex_supp j hj)).2.1
  have hzS_eq : ∀ j : Fin N, ∀ r ∈ rows,
      ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * zS j col = r.2 := fun j r hr => by
    dsimp only [zS]; split_ifs with h
    · exact (Classical.choose_spec (hex_supp j h)).2.2 r hr
    · exact hz₀_eq r hr
  let denom : ℚ := 1 + (S.card : ℚ)
  have hdenom_pos : (0 : ℚ) < denom := by dsimp [denom]; positivity
  let zAvg : Fin N → ℚ := fun k => (z₀ k + ∑ j ∈ S, zS j k) / denom
  have hzAvg_nn : ∀ k : Fin N, 0 ≤ zAvg k := fun k =>
    div_nonneg (add_nonneg (hz₀_nn k) (Finset.sum_nonneg fun j _ => hzS_nn j k)) hdenom_pos.le
  have hzAvg_eq : ∀ r ∈ rows, ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * zAvg col = r.2 := by
    intro r hr
    have hnum : ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * (z₀ col + ∑ j ∈ S, zS j col) =
        (r.2 : ℚ) * denom := by
      calc _ = (∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * z₀ col) +
                ∑ col : Fin N, ∑ j ∈ S, (r.1.getD col.1 0 : ℚ) * zS j col := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        _ = (r.2 : ℚ) + ∑ j ∈ S, ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * zS j col := by
              rw [hz₀_eq r hr, Finset.sum_comm]
        _ = (r.2 : ℚ) + ∑ _j ∈ S, (r.2 : ℚ) := by
              congr 1; exact Finset.sum_congr rfl fun j _ => hzS_eq j r hr
        _ = (r.2 : ℚ) * denom := by simp [denom]; ring
    calc ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * zAvg col
        = (∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * (z₀ col + ∑ j ∈ S, zS j col)) / denom := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun col _ => by dsimp [zAvg]; ring
      _ = ((r.2 : ℚ) * denom) / denom := by rw [hnum]
      _ = (r.2 : ℚ) := mul_div_cancel_right₀ _ hdenom_pos.ne'
  have hzAvg_pos_of_mem : ∀ k : Fin N, k ∈ S → 0 < zAvg k := fun k hkS => by
    have hsum_pos : 0 < ∑ j ∈ S, zS j k :=
      lt_of_lt_of_le (hzS_pos k hkS)
        (Finset.single_le_sum (fun j _ => hzS_nn j k) hkS)
    exact div_pos (add_pos_of_nonneg_of_pos (hz₀_nn k) hsum_pos) hdenom_pos
  have hzAvg_zero_of_notMem : ∀ k : Fin N, k ∉ S → zAvg k = 0 := fun k hkS => by
    by_contra hne
    have hpos : 0 < zAvg k := lt_of_le_of_ne (hzAvg_nn k) (Ne.symm hne)
    have hfeas : lpFeasible (blpSupportLP rows N k.1) = true := by
      rw [lpFeasible_iff, lpSupport_iff hlen k.2]
      exact ⟨zAvg, hzAvg_nn, hpos, hzAvg_eq⟩
    exact hkS (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [getD_map_range_blp _ false k.2]; exact hfeas⟩)
  let M : ℕ := ∏ k : Fin N, (zAvg k).den
  have hM_pos : 0 < M := Finset.prod_pos fun k _ => (zAvg k).pos
  let w : Fin N → ℕ := fun k => (M / (zAvg k).den) * (zAvg k).num.toNat
  have hw_cast : ∀ k : Fin N, ((w k : ℕ) : ℚ) = (M : ℚ) * zAvg k := fun k => by
    have hdvd : (zAvg k).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have hnum_nn : 0 ≤ (zAvg k).num := Rat.num_nonneg.2 (hzAvg_nn k)
    have hmul_den : ((M / (zAvg k).den : ℕ) : ℚ) * ((zAvg k).den : ℚ) = (M : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc ((w k : ℕ) : ℚ)
        = ((M / (zAvg k).den : ℕ) : ℚ) * (((zAvg k).num.toNat : ℤ) : ℚ) := by
            dsimp only [w]; rw [Nat.cast_mul, Int.cast_natCast]
      _ = ((M / (zAvg k).den : ℕ) : ℚ) * ((zAvg k).num : ℚ) := by
            rw [Int.toNat_of_nonneg hnum_nn]
      _ = ((M / (zAvg k).den : ℕ) : ℚ) * (zAvg k * ((zAvg k).den : ℚ)) := by
            rw [Rat.mul_den_eq_num]
      _ = (((M / (zAvg k).den : ℕ) : ℚ) * ((zAvg k).den : ℚ)) * zAvg k := by ring
      _ = (M : ℚ) * zAvg k := by rw [hmul_den]
  have hw_pos : ∀ k : Fin N, k ∈ S → 1 ≤ w k := fun k hkS => by
    have hposQ : (0 : ℚ) < ((w k : ℕ) : ℚ) := by
      rw [hw_cast k]; exact mul_pos (Nat.cast_pos.2 hM_pos) (hzAvg_pos_of_mem k hkS)
    exact_mod_cast hposQ
  have hw_zero : ∀ k : Fin N, k ∉ S → w k = 0 := fun k hkS => by
    have hzQ : ((w k : ℕ) : ℚ) = 0 := by
      rw [hw_cast k, hzAvg_zero_of_notMem k hkS, mul_zero]
    exact_mod_cast hzQ
  have hw_eq : ∀ r ∈ rows, ∑ col : Fin N, r.1.getD col.1 0 * (w col : ℤ) = (M : ℤ) * r.2 := by
    intro r hr
    have hQ : (∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * ((w col : ℕ) : ℚ)) = (M : ℚ) * r.2 := by
      calc _ = ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * ((M : ℚ) * zAvg col) := by
              refine Finset.sum_congr rfl fun col _ => by rw [hw_cast col]
        _ = (M : ℚ) * ∑ col : Fin N, (r.1.getD col.1 0 : ℚ) * zAvg col := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
        _ = (M : ℚ) * r.2 := by rw [hzAvg_eq r hr]
    exact_mod_cast hQ
  let Kμ : ℕ := Finset.univ.sup fun k : Fin N => (μ k).natAbs
  obtain ⟨L, hL_ge, f, hf_poly, hf_sym⟩ := hsym (M * (M * Kμ + 1))
  let q := L / M
  let rem := L % M
  have hrem_lt : rem < M := Nat.mod_lt L hM_pos
  have hq_ge : M * Kμ + 1 ≤ q := (Nat.le_div_iff_mul_le hM_pos).2 (by rw [mul_comm]; exact hL_ge)
  have hqM_add : q * M + rem = L := by rw [mul_comm]; exact Nat.div_add_mod L M
  let bZ : Fin N → ℤ := fun k => (q : ℤ) * (w k : ℤ) + (rem : ℤ) * μ k
  have hbZ_nn : ∀ k : Fin N, 0 ≤ bZ k := fun k => by
    by_cases hkS : k ∈ S
    · have hw1 : (1 : ℤ) ≤ (w k : ℤ) := by exact_mod_cast hw_pos k hkS
      have hμ_le : (μ k).natAbs ≤ Kμ :=
        Finset.le_sup (f := fun j => (μ j).natAbs) (Finset.mem_univ k)
      have hμ_ge : -(Kμ : ℤ) ≤ μ k := by
        have := neg_abs_le (μ k)
        have habs : |μ k| = ((μ k).natAbs : ℤ) := Int.abs_eq_natAbs (μ k)
        have hK : ((μ k).natAbs : ℤ) ≤ (Kμ : ℤ) := by exact_mod_cast hμ_le
        linarith
      have hqw : (q : ℤ) ≤ (q : ℤ) * (w k : ℤ) := by nlinarith
      have hrμ : -((M : ℤ) * (Kμ : ℤ)) ≤ (rem : ℤ) * μ k := by
        have h1 : (rem : ℤ) * -(Kμ : ℤ) ≤ (rem : ℤ) * μ k :=
          mul_le_mul_of_nonneg_left hμ_ge (Nat.cast_nonneg _)
        have h2 : (rem : ℤ) * (Kμ : ℤ) ≤ (M : ℤ) * (Kμ : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hrem_lt.le) (Nat.cast_nonneg _)
        linarith
      have hq_geZ : (M : ℤ) * (Kμ : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast hq_ge
      dsimp only [bZ]; linarith
    · have hbit : suppMask.getD k.1 false = false := by
        cases hb : suppMask.getD k.1 false
        · rfl
        · exfalso; exact hkS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      simp [bZ, hw_zero k hkS, hμ_zero k hbit]
  let b : Fin N → ℕ := fun k => (bZ k).toNat
  have hb_cast : ∀ k : Fin N, (b k : ℤ) = bZ k := fun k => Int.toNat_of_nonneg (hbZ_nn k)
  have hb_eq : ∀ r ∈ rows, ∑ col : Fin N, r.1.getD col.1 0 * (b col : ℤ) = (L : ℤ) * r.2 := by
    intro r hr
    calc _ = ∑ col : Fin N,
              ((q : ℤ) * (r.1.getD col.1 0 * (w col : ℤ)) +
                (rem : ℤ) * (r.1.getD col.1 0 * μ col)) := by
            refine Finset.sum_congr rfl fun col _ => by rw [hb_cast col]; dsimp [bZ]; ring
      _ = (q : ℤ) * (∑ col : Fin N, r.1.getD col.1 0 * (w col : ℤ)) +
            (rem : ℤ) * (∑ col : Fin N, r.1.getD col.1 0 * μ col) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (q : ℤ) * ((M : ℤ) * r.2) + (rem : ℤ) * r.2 := by
            rw [hw_eq r hr, hμ_eq r hr]
      _ = ((q * M + rem : ℕ) : ℤ) * r.2 := by push_cast; ring
      _ = (L : ℤ) * r.2 := by rw [hqM_add]
  exact satisfiable_semB_of_nat_blp_solution Γ hk hWF hf_poly hf_sym b hb_eq

/-! ### Theorem 14 -/

/-- **Theorem 14** (Brakensiek--Guruswami--Sandeep, ICALP 2021):
If a finite Boolean Ordered PCSP template `Γ` has polymorphisms with arbitrarily small maximum
Shapley value, then `PCSP(Γ)` is solvable in deterministic polynomial time (`PromiseP`), via the
BLP + Affine algorithm. -/
theorem theorem14_algorithm {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    {Γ : BooleanPCSPTemplate Rel} (hOrd : Γ.IsOrdered)
    (hLow : ∀ ε > 0, ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      Γ.IsPolymorphism f ∧ ∀ i : Fin n, shapleyValue f i ≤ ε) :
    Γ.problem ∈ PromiseP (encCSP encRel encNat) := by
  let _ : Fintype Rel := Fintype.ofFinite Rel
  let kMax : ℕ := Finset.univ.sup Γ.arity
  have hk : ∀ r : Rel, Γ.arity r ≤ kMax := fun r => Finset.le_sup (Finset.mem_univ r)
  have hthr := (lowShapley_iff_threshold_polymorphisms hOrd).1 hLow
  have hsym : ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧ ∃ f : (Fin L → Bool) → Bool,
      Γ.IsPolymorphism f ∧ IsSymmetric f := by
    intro L₀
    obtain ⟨L, τ, hLL₀, _, hpoly⟩ := hthr L₀
    exact ⟨L, hLL₀, thresholdFn L τ, hpoly, isSymmetric_thresholdFn L τ⟩
  rw [mem_PromiseP_iff]
  refine ⟨blpAffineSolve Γ kMax, blpAffineSolve_computableInPolyTime encRel Γ kMax, ?_, ?_⟩
  · intro F hYes
    exact blpAffineSolve_complete Γ hk hYes.1 hYes.2
  · intro F hNo
    by_contra h
    have ht : blpAffineSolve Γ kMax F = true := Bool.eq_true_of_not_eq_false h
    exact hNo.2 (blpAffineSolve_sound_of_symmetric Γ hk hsym hNo.1 ht)

end

end Papers.lipics_icalp_2021_37
