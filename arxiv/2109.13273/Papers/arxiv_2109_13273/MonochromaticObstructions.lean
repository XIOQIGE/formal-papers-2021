module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alba Cervera-Lierta, Mario Krenn, Alán
   Aspuru-Guzik, "Design of quantum optical experiments with logic artificial intelligence",
   arXiv:2109.13273, https://arxiv.org/abs/2109.13273, DOI:
   https://doi.org/10.22331/q-2022-10-13-836. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_13273.LogicEncoding

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Papers.arxiv_2109_13273.BenchmarkStates

/-!
# Monochromatic Edge Obstructions and Unconditional GHZ Impossibility

Formalizes Section 3.3 (`main.tex:188-199`) of Cervera-Lierta, Krenn, and Aspuru-Guzik,
*"Design of quantum optical experiments with logic artificial intelligence"* (`arXiv:2109.13273`):
monochromatic unique-PM obstructions, unconditional SAT unsatisfiability for `n = 4, d ≥ 4` and
`n = 6, d ≥ 3`, the monochromatic GHZ conjecture, monotonicity in `d`, and sharpness witnesses.

## Main definitions

* `ghzSupport`: the `Finset` of constant (monochromatic) vertex colorings supporting `|GHZ_{n,d}⟩`.
* `MonochromaticGhzSatUnsatAt`: SAT unsatisfiability of `monoKlausCNF (ghzSupport n d)`.
* `MonochromaticGhzConjecture`: the paper's open conjecture (`main.tex:194-196`) as an explicit
  `Prop` hypothesis.

## Main results

* `subsingleton_monoMatchings_of_card_fiber_le_two`,
  `card_monoMatchings_eq_one_of_card_fiber_eq_two`, `no_rainbow_pm_of_eval_monoKlausProp`:
  uniqueness of `n / 2`-color monochromatic perfect matchings (`main.tex:190`).
* `monoKlausProp_not_satisfiable_four`, `not_exists_monoGeneratesState_ghz_four`: unconditional
  impossibility for `n = 4, d ≥ 4` (`main.tex:198`).
* `monoKlausProp_not_satisfiable_six`, `monoKlausCNF_not_satisfiable_six`,
  `not_exists_monoGeneratesState_ghz_six`: unconditional SAT unsatisfiability and quantum
  impossibility for `n = 6, d ≥ 3` (`main.tex:192`).
* `monochromaticGhzSatUnsatAt_mono`, `not_exists_monoGeneratesState_ghz_of_conjecture`:
  monotonicity in `d` and conditional quantum impossibility under `MonochromaticGhzConjecture`.
* `monoKlausProp_satisfiable_four_three`, `monoKlausProp_satisfiable_two`: sharpness witnesses
  showing both bounds (`d = 3` at `n = 4`, `d = 2` at all `n = 2m ≥ 2`) are tight.
-/

public section

open scoped BigOperators
open Cslib.Logic.PL
open TauCeti

namespace Papers.arxiv_2109_13273

/-! ### 1. GHZ Support and Monochromatic Unique-PM Obstructions (`main.tex:190`) -/

/-- The support of `|GHZ_{n,d}⟩`: all constant vertex colorings `c = fun _ ↦ k`. -/
def ghzSupport (n d : ℕ) : Finset (VertexColoring n d) :=
  Finset.univ.filter fun c ↦ ∃ k : Fin d, c = fun _ ↦ k

/-- Membership characterization for `ghzSupport`. -/
theorem mem_ghzSupport_iff {n d : ℕ} (c : VertexColoring n d) :
    c ∈ ghzSupport n d ↔ ∃ k : Fin d, c = fun _ ↦ k := by
  simp [ghzSupport]

/-- For `1 ≤ d`, `ghzSupport n d` is the exact support of `ghzState n d`. -/
theorem mem_ghzSupport_iff_ghzState_ne_zero {n d : ℕ} (hd : 1 ≤ d) (c : VertexColoring n d) :
    c ∈ ghzSupport n d ↔ ghzState n d c ≠ 0 := by
  rw [mem_ghzSupport_iff, ghzState_ne_zero_iff hd]

/-- Injectivity of the underlying involution of a `PerfectMatching`. -/
private theorem pm_inj {α : Type*} {P : PerfectMatching α} {x y : α} (h : P.val x = P.val y) :
    x = y := by
  rw [← P.apply_apply x, h, P.apply_apply y]

/-- If every color appears on at most `2` vertices under `c`, then at most one monochromatic
perfect matching is compatible with `c` (`main.tex:190`). -/
theorem subsingleton_monoMatchings_of_card_fiber_le_two {n d : ℕ} {c : VertexColoring n d}
    (hfib : ∀ k : Fin d, (Finset.univ.filter fun i : Fin n ↦ c i = k).card ≤ 2) :
    ∀ P ∈ monoMatchings c, ∀ Q ∈ monoMatchings c, P = Q := by
  intro P hP Q hQ
  rw [mem_monoMatchings_iff, isMonoCompatible_iff] at hP hQ
  apply PerfectMatching.ext
  intro i
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ c j = c i
  have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hPi : P.val i ∈ S.erase i :=
    Finset.mem_erase.2 ⟨P.apply_ne i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP i⟩⟩
  have hQi : Q.val i ∈ S.erase i :=
    Finset.mem_erase.2 ⟨Q.apply_ne i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ i⟩⟩
  have hcard : (S.erase i).card ≤ 1 := by
    have h1 := Finset.card_erase_of_mem hiS
    have h2 : S.card ≤ 2 := hfib (c i)
    omega
  exact Finset.card_le_one.1 hcard _ hPi _ hQi

/-- If every color appearing in `c` appears on exactly `2` vertices (the `n / 2`-color rainbow case
of `main.tex:190`), then `c` has a unique compatible monochromatic perfect matching. -/
theorem card_monoMatchings_eq_one_of_card_fiber_eq_two {n d : ℕ} {c : VertexColoring n d}
    (hfib : ∀ k : Fin d,
      (Finset.univ.filter fun i : Fin n ↦ c i = k).card = 0 ∨
      (Finset.univ.filter fun i : Fin n ↦ c i = k).card = 2) :
    (monoMatchings c).card = 1 := by
  let r : Fin d → ℕ := fun k ↦
    if (Finset.univ.filter fun i : Fin n ↦ c i = k).card = 0 then 0 else 1
  have hr_eq : ∀ k : Fin d,
      r k = if (Finset.univ.filter fun i : Fin n ↦ c i = k).card = 0 then 0 else 1 :=
    fun _ ↦ rfl
  have hcard : ∀ k : Fin d, (Finset.univ.filter fun i : Fin n ↦ c i = k).card = 2 * r k := by
    intro k
    rcases hfib k with h | h <;> rw [hr_eq k, h] <;> simp
  rw [card_monoMatchings_eq_prod_doubleFactorial c r hcard]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rcases hfib k with h | h <;> rw [hr_eq k, h] <;> simp

/-- **Rainbow perfect matching prohibition (`main.tex:190`)**: if `σ` satisfies `monoKlausProp` for
`GHZ(2m, d)` (`m ≥ 2`), then no rainbow monochromatic perfect matching (every color appearing on
at most `2` vertices) can have all its edges active under `σ`. -/
theorem no_rainbow_pm_of_eval_monoKlausProp {m d : ℕ} (hm : 2 ≤ m)
    {σ : MonochromaticEdge (2 * m) d → Bool}
    (hσ : (monoKlausProp (ghzSupport (2 * m) d)).eval σ = true)
    (P : PerfectMatching (Fin (2 * m))) (c : VertexColoring (2 * m) d)
    (hcompat : IsMonoCompatible P c)
    (hfib : ∀ k : Fin d, (Finset.univ.filter fun i : Fin (2 * m) ↦ c i = k).card ≤ 2) :
    (monoPmProp P c).eval σ = false := by
  have hnotmem : c ∉ ghzSupport (2 * m) d := by
    rw [mem_ghzSupport_iff]
    rintro ⟨k, rfl⟩
    have hcard : (Finset.univ.filter fun _ : Fin (2 * m) ↦ k = k).card = 2 * m := by simp
    have hle := hfib k
    rw [hcard] at hle
    omega
  rw [eval_monoKlausProp_eq_true_iff] at hσ
  have hne1 := hσ.2 c hnotmem
  rw [Bool.eq_false_iff]
  intro htrue
  have hfilt : ((monoMatchings c).filter fun Q ↦ (monoPmProp Q c).eval σ = true) = {P} := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hQM, _⟩
      exact subsingleton_monoMatchings_of_card_fiber_le_two hfib Q hQM P
        ((mem_monoMatchings_iff c P).2 hcompat)
    · rintro rfl
      exact ⟨(mem_monoMatchings_iff c Q).2 hcompat, htrue⟩
  rw [hfilt, Finset.card_singleton] at hne1
  exact hne1 rfl

/-! ### 2. Undirected Monochromatic Edge Helper and `(2m - 2) + 2` Obstruction -/

/-- Undirected active-edge predicate `hasMonoEdge σ k u v` for a monochromatic Boolean assignment
`σ`. -/
private def hasMonoEdge {n d : ℕ} (σ : MonochromaticEdge n d → Bool) (k : Fin d)
    (u v : Fin n) : Prop :=
  ∃ h : u ≠ v,
    if hlt : u < v then σ ⟨u, v, hlt, k⟩ = true
    else σ ⟨v, u, lt_of_le_of_ne (not_lt.1 hlt) h.symm, k⟩ = true

private theorem hasMonoEdge_ne {n d : ℕ} {σ : MonochromaticEdge n d → Bool} {k : Fin d}
    {u v : Fin n} (h : hasMonoEdge σ k u v) : u ≠ v :=
  h.1

private theorem hasMonoEdge_symm {n d : ℕ} {σ : MonochromaticEdge n d → Bool} {k : Fin d}
    {u v : Fin n} (h : hasMonoEdge σ k u v) : hasMonoEdge σ k v u := by
  obtain ⟨hne, hval⟩ := h
  refine ⟨hne.symm, ?_⟩
  by_cases hlt : u < v
  · have hnlt : ¬ v < u := not_lt.2 hlt.le
    simp only [hlt, ↓reduceDIte] at hval
    simp only [hnlt, ↓reduceDIte]
    exact hval
  · have hvlt : v < u := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    simp only [hlt, ↓reduceDIte] at hval
    simp only [hvlt, ↓reduceDIte]
    exact hval

private theorem hasMonoEdge_of_lt {n d : ℕ} {σ : MonochromaticEdge n d → Bool} {k : Fin d}
    {u v : Fin n} (hlt : u < v) (h : σ ⟨u, v, hlt, k⟩ = true) : hasMonoEdge σ k u v :=
  ⟨hlt.ne, by simp only [hlt, ↓reduceDIte]; exact h⟩

private theorem eval_of_hasMonoEdge_lt {n d : ℕ} {σ : MonochromaticEdge n d → Bool} {k : Fin d}
    {u v : Fin n} (hlt : u < v) (h : hasMonoEdge σ k u v) : σ ⟨u, v, hlt, k⟩ = true := by
  obtain ⟨_, hval⟩ := h
  simpa only [hlt, ↓reduceDIte] using hval

private theorem eval_monoPmProp_const_iff_forall_hasMonoEdge {n d : ℕ}
    (σ : MonochromaticEdge n d → Bool) (P : PerfectMatching (Fin n)) (k : Fin d) :
    (monoPmProp P (fun _ ↦ k)).eval σ = true ↔ ∀ x : Fin n, hasMonoEdge σ k x (P.val x) := by
  rw [eval_monoPmProp_eq_true_iff]
  constructor
  · intro h x
    have hne := P.apply_ne x
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hasMonoEdge_symm
      exact hasMonoEdge_of_lt hlt (h ⟨P.val x, x, hlt, k⟩
        ((mem_monoMatchingEdges_iff P _ _).2 ⟨P.apply_apply x, rfl, rfl⟩))
    · exact hasMonoEdge_of_lt hgt (h ⟨x, P.val x, hgt, k⟩
        ((mem_monoMatchingEdges_iff P _ _).2 ⟨rfl, rfl, rfl⟩))
  · intro h e he
    rw [mem_monoMatchingEdges_iff] at he
    obtain ⟨hP, hcol, _⟩ := he
    rcases e with ⟨i, j, hij, c⟩
    dsimp only at hP hcol
    subst hcol
    have hi := h i
    rw [hP] at hi
    exact eval_of_hasMonoEdge_lt hij hi

/-- **2-color `(2m - 2) + 2` completion lemma**: under `monoKlausProp (ghzSupport (2 * m) d)`
(`m ≥ 2`), if edge `{u, v}` is active in color `b ≠ a` and some perfect matching `P` pairs `u`
with `v` while using active color-`a` edges on `V \ {u, v}`, then there exists a SECOND distinct
perfect matching `Q ≠ P` that also pairs `u` with `v` and uses active color-`a` edges on
`V \ {u, v}`. -/
private theorem exists_second_matching_compl_edge {m d : ℕ} (hm : 2 ≤ m)
    {σ : MonochromaticEdge (2 * m) d → Bool}
    (hσ : (monoKlausProp (ghzSupport (2 * m) d)).eval σ = true)
    {a b : Fin d} (hab : a ≠ b) {u v : Fin (2 * m)} (huv : hasMonoEdge σ b u v)
    (P : PerfectMatching (Fin (2 * m))) (hPuv : P.val u = v)
    (hPrest : ∀ x : Fin (2 * m), x ≠ u → x ≠ v → hasMonoEdge σ a x (P.val x)) :
    ∃ Q : PerfectMatching (Fin (2 * m)),
      Q ≠ P ∧ Q.val u = v ∧ ∀ x : Fin (2 * m), x ≠ u → x ≠ v → hasMonoEdge σ a x (Q.val x) := by
  let c : VertexColoring (2 * m) d := fun x ↦ if x = u ∨ x = v then b else a
  have hc_notmem : c ∉ ghzSupport (2 * m) d := by
    rw [mem_ghzSupport_iff]
    rintro ⟨k, hk⟩
    have hcard_lt :
        ({u, v} : Finset (Fin (2 * m))).card < (Finset.univ : Finset (Fin (2 * m))).card := by
      have hle : ({u, v} : Finset (Fin (2 * m))).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hcu : c u = k := congrFun hk u
    have hcw : c w = k := congrFun hk w
    simp only [c, true_or, ↓reduceIte, hw.1, hw.2, or_self] at hcu hcw
    exact hab (hcw.trans hcu.symm)
  have hPvu : P.val v = u := P.apply_eq_of_apply_eq hPuv
  have hPcompat : IsMonoCompatible P c := by
    rw [isMonoCompatible_iff]
    intro x
    by_cases hx : x = u ∨ x = v
    · rcases hx with rfl | rfl
      · simp [c, hPuv]
      · simp [c, hPvu]
    · push Not at hx
      have hPx : P.val x ≠ u ∧ P.val x ≠ v := by
        refine ⟨fun h ↦ hx.2 ?_, fun h ↦ hx.1 ?_⟩
        · exact (P.apply_eq_of_apply_eq h).symm.trans hPuv
        · exact (P.apply_eq_of_apply_eq h).symm.trans hPvu
      simp [c, hx.1, hx.2, hPx.1, hPx.2]
  have hPactive : (monoPmProp P c).eval σ = true := by
    rw [eval_monoPmProp_eq_true_iff]
    rintro ⟨i, j, hij, col⟩ he
    rw [mem_monoMatchingEdges_iff] at he
    obtain ⟨hPij, hcoli, _⟩ := he
    dsimp only at hPij hcoli
    by_cases hi : i = u ∨ i = v
    · rcases hi with rfl | rfl
      · have hj : j = v := hPij.symm.trans hPuv
        subst hj
        have hc : col = b := by simpa [c] using hcoli
        subst hc
        exact eval_of_hasMonoEdge_lt hij huv
      · have hj : j = u := hPij.symm.trans hPvu
        subst hj
        have hc : col = b := by simpa [c] using hcoli
        subst hc
        exact eval_of_hasMonoEdge_lt hij (hasMonoEdge_symm huv)
    · push Not at hi
      have hc : col = a := by simpa [c, hi.1, hi.2] using hcoli
      subst hc
      have hrest := hPrest i hi.1 hi.2
      rw [hPij] at hrest
      exact eval_of_hasMonoEdge_lt hij hrest
  let S : Finset (PerfectMatching (Fin (2 * m))) :=
    (monoMatchings c).filter fun Q ↦ (monoPmProp Q c).eval σ = true
  have hPS : P ∈ S := Finset.mem_filter.2 ⟨(mem_monoMatchings_iff c P).2 hPcompat, hPactive⟩
  have hcard_pos : 0 < S.card := Finset.card_pos.2 ⟨P, hPS⟩
  rw [eval_monoKlausProp_eq_true_iff] at hσ
  have hne1 : S.card ≠ 1 := hσ.2 c hc_notmem
  have hgt1 : 1 < S.card := by omega
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hQ12⟩ := Finset.one_lt_card.1 hgt1
  obtain ⟨Q, hQS, hQne⟩ : ∃ Q ∈ S, Q ≠ P :=
    if h : Q₁ = P then ⟨Q₂, hQ₂, fun h2 ↦ hQ12 (h.trans h2.symm)⟩ else ⟨Q₁, hQ₁, h⟩
  obtain ⟨hQM, hQactive⟩ := Finset.mem_filter.1 hQS
  rw [mem_monoMatchings_iff, isMonoCompatible_iff] at hQM
  have hQuv : Q.val u = v := by
    have hcQu := hQM u
    simp only [c, true_or, ↓reduceIte] at hcQu
    by_contra hne
    have hne' : Q.val u ≠ u := Q.apply_ne u
    simp only [hne', hne, or_self, ↓reduceIte] at hcQu
    exact hab hcQu
  have hQvu : Q.val v = u := Q.apply_eq_of_apply_eq hQuv
  refine ⟨Q, hQne, hQuv, fun x hxu hxv ↦ ?_⟩
  have hQx : Q.val x ≠ u ∧ Q.val x ≠ v := by
    refine ⟨fun h ↦ hxv ?_, fun h ↦ hxu ?_⟩
    · exact (Q.apply_eq_of_apply_eq h).symm.trans hQuv
    · exact (Q.apply_eq_of_apply_eq h).symm.trans hQvu
  have hcx : c x = a := by simp [c, hxu, hxv]
  have hcQx : c (Q.val x) = a := by simp [c, hQx.1, hQx.2]
  rw [eval_monoPmProp_eq_true_iff] at hQactive
  rcases lt_or_gt_of_ne (Q.apply_ne x) with hlt | hgt
  · apply hasMonoEdge_symm
    exact hasMonoEdge_of_lt hlt (hQactive ⟨Q.val x, x, hlt, a⟩
      ((mem_monoMatchingEdges_iff Q c _).2 ⟨Q.apply_apply x, hcQx.symm, hcx.symm⟩))
  · exact hasMonoEdge_of_lt hgt (hQactive ⟨x, Q.val x, hgt, a⟩
      ((mem_monoMatchingEdges_iff Q c _).2 ⟨rfl, hcx.symm, hcQx.symm⟩))

/-! ### 3. Unconditional Impossibility for `n = 4, d ≥ 4` (`main.tex:198`) -/

/-- Two perfect matchings of `Fin 4` that agree on vertex `0` are identical. -/
private theorem perfectMatching_fin4_eq_of_apply_zero_eq {P Q : PerfectMatching (Fin 4)}
    (h0 : P.val 0 = Q.val 0) : P = Q := by
  apply PerfectMatching.ext
  intro x
  by_cases hx0 : x = 0
  · subst hx0; exact h0
  · by_cases hxp : x = P.val 0
    · subst hxp
      rw [P.apply_apply 0, h0, Q.apply_apply 0]
    · have hPx0 : P.val x ≠ 0 := fun h ↦ hxp ((P.apply_eq_of_apply_eq h).symm)
      have hPxp : P.val x ≠ P.val 0 := fun h ↦ hx0 (pm_inj h)
      have hPxx : P.val x ≠ x := P.apply_ne x
      have hQx0 : Q.val x ≠ 0 := fun h ↦ hxp ((Q.apply_eq_of_apply_eq h).symm.trans h0.symm)
      have hQxp : Q.val x ≠ P.val 0 := fun h ↦ hx0 (pm_inj (h.trans h0))
      have hQxx : Q.val x ≠ x := Q.apply_ne x
      have hS : (Finset.univ \ ({0, P.val 0, x} : Finset (Fin 4))).card ≤ 1 := by
        have hc3 : ({0, P.val 0, x} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hxp]
          · simp [Ne.symm (P.apply_ne 0), Ne.symm hx0]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc3]
      have hPmem : P.val x ∈ Finset.univ \ ({0, P.val 0, x} : Finset (Fin 4)) := by
        simp [hPx0, hPxp, hPxx]
      have hQmem : Q.val x ∈ Finset.univ \ ({0, P.val 0, x} : Finset (Fin 4)) := by
        simp [hQx0, hQxp, hQxx]
      exact Finset.card_le_one.1 hS _ hPmem _ hQmem

/-- **Unconditional `n = 4, d ≥ 4` monochromatic SAT unsatisfiability (`main.tex:198`)**:
`monoKlausProp (ghzSupport 4 d)` is unsatisfiable for every `d ≥ 4`. -/
theorem monoKlausProp_not_satisfiable_four {d : ℕ} (hd : 4 ≤ d) :
    ¬ ∃ σ : MonochromaticEdge 4 d → Bool, (monoKlausProp (ghzSupport 4 d)).eval σ = true := by
  rintro ⟨σ, hσ⟩
  have hS := (eval_monoKlausProp_eq_true_iff _ _).1 hσ |>.1
  have hex : ∀ k : Fin d, ∃ P : PerfectMatching (Fin 4),
      ∀ x : Fin 4, hasMonoEdge σ k x (P.val x) := by
    intro k
    obtain ⟨P, _, hP⟩ := hS (fun _ ↦ k) ((mem_ghzSupport_iff _).2 ⟨k, rfl⟩)
    exact ⟨P, (eval_monoPmProp_const_iff_forall_hasMonoEdge σ P k).1 hP⟩
  choose M hM using hex
  have hlt : Fintype.card (PerfectMatching (Fin 4)) < Fintype.card (Fin d) := by
    rw [card_perfectMatching_four, Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hMab⟩ := Fintype.exists_ne_map_eq_of_card_lt M hlt
  have h0b : hasMonoEdge σ b 0 ((M a).val 0) := by rw [hMab]; exact hM b 0
  obtain ⟨Q, hQne, hQ0, _⟩ := exists_second_matching_compl_edge (m := 2) (by omega) hσ hab h0b
    (M a) rfl (fun x _ _ ↦ hM a x)
  exact hQne (perfectMatching_fin4_eq_of_apply_zero_eq hQ0)

/-- **Unconditional `n = 4, d ≥ 4` monochromatic quantum impossibility (`main.tex:198`)**:
no monochromatic complex-weighted graph on `4` vertices can generate `|GHZ_{4,d}⟩` for `d ≥ 4`. -/
theorem not_exists_monoGeneratesState_ghz_four {d : ℕ} (hd : 4 ≤ d)
    (w : MonochromaticWeight 4 d) :
    ¬ MonoGeneratesState w (ghzState 4 d) := fun hgen ↦
  monoKlausProp_not_satisfiable_four hd
    ⟨monoSupportAssign w,
      eval_monoKlausProp_supportAssign_of_monoGeneratesState
        (mem_ghzSupport_iff_ghzState_ne_zero (by omega)) hgen⟩

/-! ### 4. Unconditional Impossibility for `n = 6, d ≥ 3` (`main.tex:192`) -/

/-- Helper: constructing a `PerfectMatching (Fin 6)` from three pairwise disjoint pairs covering
`Fin 6`, and forbidding any 3-color rainbow assignment on them under `monoKlausProp`. -/
private theorem not_rainbow_triple_six {d : ℕ} {σ : MonochromaticEdge 6 d → Bool}
    (hσ : (monoKlausProp (ghzSupport 6 d)).eval σ = true)
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {u₀ v₀ u₁ v₁ u₂ v₂ : Fin 6}
    (hcov : ∀ x : Fin 6, x = u₀ ∨ x = v₀ ∨ x = u₁ ∨ x = v₁ ∨ x = u₂ ∨ x = v₂)
    (hd01 : u₀ ≠ v₀) (hd02 : u₀ ≠ u₁) (hd03 : u₀ ≠ v₁) (hd04 : u₀ ≠ u₂) (hd05 : u₀ ≠ v₂)
    (hd12 : v₀ ≠ u₁) (hd13 : v₀ ≠ v₁) (hd14 : v₀ ≠ u₂) (hd15 : v₀ ≠ v₂)
    (hd23 : u₁ ≠ v₁) (hd24 : u₁ ≠ u₂) (hd25 : u₁ ≠ v₂)
    (hd34 : v₁ ≠ u₂) (hd35 : v₁ ≠ v₂)
    (hd45 : u₂ ≠ v₂)
    (he₀ : hasMonoEdge σ a u₀ v₀) (he₁ : hasMonoEdge σ b u₁ v₁) (he₂ : hasMonoEdge σ c u₂ v₂) :
    False := by
  let f : Fin 6 → Fin 6 := fun x ↦
    if x = u₀ then v₀
    else if x = v₀ then u₀
    else if x = u₁ then v₁
    else if x = v₁ then u₁
    else if x = u₂ then v₂
    else u₂
  have hf_u0 : f u₀ = v₀ := by simp [f]
  have hf_v0 : f v₀ = u₀ := by simp [f, hd01.symm]
  have hf_u1 : f u₁ = v₁ := by simp [f, hd02.symm, hd12.symm]
  have hf_v1 : f v₁ = u₁ := by simp [f, hd03.symm, hd13.symm, hd23.symm]
  have hf_u2 : f u₂ = v₂ := by simp [f, hd04.symm, hd14.symm, hd24.symm, hd34.symm]
  have hf_v2 : f v₂ = u₂ := by simp [f, hd05.symm, hd15.symm, hd25.symm, hd35.symm, hd45.symm]
  have hinv : Function.Involutive f := by
    intro x
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf_u0, hf_v0]
    · rw [hf_v0, hf_u0]
    · rw [hf_u1, hf_v1]
    · rw [hf_v1, hf_u1]
    · rw [hf_u2, hf_v2]
    · rw [hf_v2, hf_u2]
  have hne : ∀ x, f x ≠ x := by
    intro x
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf_u0]; exact hd01.symm
    · rw [hf_v0]; exact hd01
    · rw [hf_u1]; exact hd23.symm
    · rw [hf_v1]; exact hd23
    · rw [hf_u2]; exact hd45.symm
    · rw [hf_v2]; exact hd45
  let P : PerfectMatching (Fin 6) := PerfectMatching.ofInvolutive hinv hne
  have hP : ∀ x, P.val x = f x := fun x ↦ PerfectMatching.ofInvolutive_apply _ _ x
  let col : VertexColoring 6 d := fun x ↦
    if x = u₀ ∨ x = v₀ then a else if x = u₁ ∨ x = v₁ then b else c
  have hcol_u0 : col u₀ = a := by simp [col]
  have hcol_v0 : col v₀ = a := by simp [col]
  have hcol_u1 : col u₁ = b := by simp [col, hd02.symm, hd12.symm]
  have hcol_v1 : col v₁ = b := by simp [col, hd03.symm, hd13.symm]
  have hcol_u2 : col u₂ = c := by simp [col, hd04.symm, hd14.symm, hd24.symm, hd34.symm]
  have hcol_v2 : col v₂ = c := by simp [col, hd05.symm, hd15.symm, hd25.symm, hd35.symm]
  have hcompat : IsMonoCompatible P col := by
    rw [isMonoCompatible_iff]
    intro x
    rw [hP]
    rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf_u0, hcol_u0, hcol_v0]
    · rw [hf_v0, hcol_u0, hcol_v0]
    · rw [hf_u1, hcol_u1, hcol_v1]
    · rw [hf_v1, hcol_u1, hcol_v1]
    · rw [hf_u2, hcol_u2, hcol_v2]
    · rw [hf_v2, hcol_u2, hcol_v2]
  have hfib : ∀ k : Fin d, (Finset.univ.filter fun x : Fin 6 ↦ col x = k).card ≤ 2 := by
    intro k
    by_cases hk0 : k = a
    · subst hk0
      refine le_trans (Finset.card_le_card (s := _) (t := {u₀, v₀}) ?_) Finset.card_le_two
      intro x hx
      have hcx := (Finset.mem_filter.1 hx).2
      rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · rw [hcol_u1] at hcx; exact absurd hcx.symm hab
      · rw [hcol_v1] at hcx; exact absurd hcx.symm hab
      · rw [hcol_u2] at hcx; exact absurd hcx.symm hac
      · rw [hcol_v2] at hcx; exact absurd hcx.symm hac
    · by_cases hk1 : k = b
      · subst hk1
        refine le_trans (Finset.card_le_card (s := _) (t := {u₁, v₁}) ?_) Finset.card_le_two
        intro x hx
        have hcx := (Finset.mem_filter.1 hx).2
        rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hcol_u0] at hcx; exact absurd hcx hab
        · rw [hcol_v0] at hcx; exact absurd hcx hab
        · simp
        · simp
        · rw [hcol_u2] at hcx; exact absurd hcx.symm hbc
        · rw [hcol_v2] at hcx; exact absurd hcx.symm hbc
      · by_cases hk2 : k = c
        · subst hk2
          refine le_trans (Finset.card_le_card (s := _) (t := {u₂, v₂}) ?_) Finset.card_le_two
          intro x hx
          have hcx := (Finset.mem_filter.1 hx).2
          rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hcol_u0] at hcx; exact absurd hcx hac
          · rw [hcol_v0] at hcx; exact absurd hcx hac
          · rw [hcol_u1] at hcx; exact absurd hcx hbc
          · rw [hcol_v1] at hcx; exact absurd hcx hbc
          · simp
          · simp
        · have hemp : (Finset.univ.filter fun x : Fin 6 ↦ col x = k) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hcx := (Finset.mem_filter.1 hx).2
            rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hk0 (hcx.symm.trans hcol_u0)
            · exact hk0 (hcx.symm.trans hcol_v0)
            · exact hk1 (hcx.symm.trans hcol_u1)
            · exact hk1 (hcx.symm.trans hcol_v1)
            · exact hk2 (hcx.symm.trans hcol_u2)
            · exact hk2 (hcx.symm.trans hcol_v2)
          rw [hemp, Finset.card_empty]; omega
  have hfalse := no_rainbow_pm_of_eval_monoKlausProp (m := 3) (by omega) hσ P col hcompat hfib
  have htrue : (monoPmProp P col).eval σ = true := by
    rw [eval_monoPmProp_eq_true_iff]
    rintro ⟨i, j, hij, ck⟩ he
    rw [mem_monoMatchingEdges_iff] at he
    obtain ⟨hPij, hci, _⟩ := he
    dsimp only at hPij hci
    rw [hP] at hPij
    rcases hcov i with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf_u0] at hPij; subst hPij; rw [hcol_u0] at hci; subst hci
      exact eval_of_hasMonoEdge_lt hij he₀
    · rw [hf_v0] at hPij; subst hPij; rw [hcol_v0] at hci; subst hci
      exact eval_of_hasMonoEdge_lt hij (hasMonoEdge_symm he₀)
    · rw [hf_u1] at hPij; subst hPij; rw [hcol_u1] at hci; subst hci
      exact eval_of_hasMonoEdge_lt hij he₁
    · rw [hf_v1] at hPij; subst hPij; rw [hcol_v1] at hci; subst hci
      exact eval_of_hasMonoEdge_lt hij (hasMonoEdge_symm he₁)
    · rw [hf_u2] at hPij; subst hPij; rw [hcol_u2] at hci; subst hci
      exact eval_of_hasMonoEdge_lt hij he₂
    · rw [hf_v2] at hPij; subst hPij; rw [hcol_v2] at hci; subst hci
      exact eval_of_hasMonoEdge_lt hij (hasMonoEdge_symm he₂)
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Helper: given four distinct elements of `Fin 6`, enumerate the two remaining elements. -/
private theorem exists_two_compl_four {a b c d : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ x y : Fin 6, x ≠ y ∧
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧
      y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧
      ∀ z : Fin 6, z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = x ∨ z = y := by
  let S : Finset (Fin 6) := {a, b, c, d}
  have hScard : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hcompl_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.1 hcompl_card
  have hxS : x ∉ S := (Finset.mem_sdiff.1 (by rw [hpair]; simp)).2
  have hyS : y ∉ S := (Finset.mem_sdiff.1 (by rw [hpair]; simp)).2
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS hyS
  refine ⟨x, y, hxy, hxS.1, hxS.2.1, hxS.2.2.1, hxS.2.2.2,
    hyS.1, hyS.2.1, hyS.2.2.1, hyS.2.2.2, fun z ↦ ?_⟩
  by_cases hzS : z ∈ S
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl | rfl | rfl <;> simp
  · have hzC : z ∈ ({x, y} : Finset (Fin 6)) := by
      rw [← hpair]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hzS⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
    rcases hzC with rfl | rfl <;> simp

/-- Helper: given two distinct elements of `Fin 6`, enumerate the four remaining elements. -/
private theorem exists_four_compl_two {u v : Fin 6} (huv : u ≠ v) :
    ∃ a b c d : Fin 6,
      u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧
      v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ z : Fin 6, z = u ∨ z = v ∨ z = a ∨ z = b ∨ z = c ∨ z = d := by
  let S : Finset (Fin 6) := Finset.univ \ {u, v}
  have hS : S.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair huv]
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have hS1 : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hS]
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (S.erase a).card)
  have hS2 : ((S.erase a).erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hS1]
  obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.1 hS2
  have hc : c ∈ (S.erase a).erase b := by rw [hcd_eq]; simp
  have hd : d ∈ (S.erase a).erase b := by rw [hcd_eq]; simp
  obtain ⟨hba, hbS⟩ := Finset.mem_erase.1 hb
  obtain ⟨hcb, hc1⟩ := Finset.mem_erase.1 hc
  obtain ⟨hca, hcS⟩ := Finset.mem_erase.1 hc1
  obtain ⟨hdb, hd1⟩ := Finset.mem_erase.1 hd
  obtain ⟨hda, hdS⟩ := Finset.mem_erase.1 hd1
  have hnot (z : Fin 6) (hz : z ∈ S) : u ≠ z ∧ v ≠ z := by
    have h := (Finset.mem_sdiff.1 hz).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨Ne.symm h.1, Ne.symm h.2⟩
  obtain ⟨hua, hva⟩ := hnot a ha
  obtain ⟨hub, hvb⟩ := hnot b hbS
  obtain ⟨huc, hvc⟩ := hnot c hcS
  obtain ⟨hud, hvd⟩ := hnot d hdS
  refine ⟨a, b, c, d, hua, hub, huc, hud, hva, hvb, hvc, hvd,
    hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd, fun z ↦ ?_⟩
  by_cases hzu : z = u
  · exact Or.inl hzu
  · by_cases hzv : z = v
    · exact Or.inr (Or.inl hzv)
    · have hzS : z ∈ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp [hzu, hzv]⟩
      by_cases hza : z = a
      · exact Or.inr (Or.inr (Or.inl hza))
      · by_cases hzb : z = b
        · exact Or.inr (Or.inr (Or.inr (Or.inl hzb)))
        · have hz2 : z ∈ ({c, d} : Finset (Fin 6)) := by
            rw [← hcd_eq]
            exact Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hza, hzS⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with rfl | rfl <;> simp

/-- On a 4-element subset `{w₀, w₁, w₂, w₃}` paired off from `{u, v}`, any matching `P` with
`P.val u = v` induces one of the three exact pairings of `{w₀, w₁, w₂, w₃}`. -/
private theorem fin6_compl_two_cases {u v w₀ w₁ w₂ w₃ : Fin 6}
    (hcov : ∀ z : Fin 6, z = u ∨ z = v ∨ z = w₀ ∨ z = w₁ ∨ z = w₂ ∨ z = w₃)
    (_huv : u ≠ v) (hu0 : u ≠ w₀) (hu1 : u ≠ w₁) (hu2 : u ≠ w₂) (_hu3 : u ≠ w₃)
    (hv0 : v ≠ w₀) (hv1 : v ≠ w₁) (hv2 : v ≠ w₂) (_hv3 : v ≠ w₃)
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (_h03 : w₀ ≠ w₃) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃)
    (_h23 : w₂ ≠ w₃)
    (P : PerfectMatching (Fin 6)) (hPuv : P.val u = v) :
    (P.val w₀ = w₁ ∧ P.val w₂ = w₃) ∨
    (P.val w₀ = w₂ ∧ P.val w₁ = w₃) ∨
    (P.val w₀ = w₃ ∧ P.val w₁ = w₂) := by
  have hPvu : P.val v = u := P.apply_eq_of_apply_eq hPuv
  have hno_uv : ∀ x, x ≠ u → x ≠ v → P.val x ≠ u ∧ P.val x ≠ v := fun x hxu hxv ↦
    ⟨fun h ↦ hxv ((P.apply_eq_of_apply_eq h).symm.trans hPuv),
     fun h ↦ hxu ((P.apply_eq_of_apply_eq h).symm.trans hPvu)⟩
  have hne0 := hno_uv w₀ hu0.symm hv0.symm
  have hne1 := hno_uv w₁ hu1.symm hv1.symm
  have hne2 := hno_uv w₂ hu2.symm hv2.symm
  rcases hcov (P.val w₀) with h | h | h | h | h | h
  · exact absurd h hne0.1
  · exact absurd h hne0.2
  · exact absurd h (P.apply_ne w₀)
  · left
    refine ⟨h, ?_⟩
    rcases hcov (P.val w₂) with h' | h' | h' | h' | h' | h'
    · exact absurd h' hne2.1
    · exact absurd h' hne2.2
    · exact absurd ((P.apply_eq_of_apply_eq h').symm.trans h) h12.symm
    · exact absurd (pm_inj (h'.trans h.symm)) h02.symm
    · exact absurd h' (P.apply_ne w₂)
    · exact h'
  · right; left
    refine ⟨h, ?_⟩
    rcases hcov (P.val w₁) with h' | h' | h' | h' | h' | h'
    · exact absurd h' hne1.1
    · exact absurd h' hne1.2
    · exact absurd ((P.apply_eq_of_apply_eq h').symm.trans h) h12
    · exact absurd h' (P.apply_ne w₁)
    · exact absurd (pm_inj (h'.trans h.symm)) h01.symm
    · exact h'
  · right; right
    refine ⟨h, ?_⟩
    rcases hcov (P.val w₁) with h' | h' | h' | h' | h' | h'
    · exact absurd h' hne1.1
    · exact absurd h' hne1.2
    · exact absurd ((P.apply_eq_of_apply_eq h').symm.trans h) h13
    · exact absurd h' (P.apply_ne w₁)
    · exact h'
    · exact absurd (pm_inj (h'.trans h.symm)) h01.symm

/-- Two matchings on `Fin 6` that both pair `u ↔ v` and agree on `w₀` are equal. -/
private theorem fin6_eq_of_pair_and_point {u v w₀ w₁ w₂ w₃ : Fin 6}
    (hcov : ∀ z : Fin 6, z = u ∨ z = v ∨ z = w₀ ∨ z = w₁ ∨ z = w₂ ∨ z = w₃)
    (huv : u ≠ v) (hu0 : u ≠ w₀) (hu1 : u ≠ w₁) (hu2 : u ≠ w₂) (hu3 : u ≠ w₃)
    (hv0 : v ≠ w₀) (hv1 : v ≠ w₁) (hv2 : v ≠ w₂) (hv3 : v ≠ w₃)
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h03 : w₀ ≠ w₃) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    {P Q : PerfectMatching (Fin 6)} (hPuv : P.val u = v) (hQuv : Q.val u = v)
    (hw0 : P.val w₀ = Q.val w₀) : P = Q := by
  have hP := fin6_compl_two_cases hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23
    P hPuv
  have hQ := fin6_compl_two_cases hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23
    Q hQuv
  apply PerfectMatching.ext
  intro z
  rcases hP with ⟨hP0, hP2⟩ | ⟨hP0, hP1⟩ | ⟨hP0, hP1⟩ <;>
  rcases hQ with ⟨hQ0, hQ2⟩ | ⟨hQ0, hQ1⟩ | ⟨hQ0, hQ1⟩
  · rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPuv.trans hQuv.symm
    · exact (P.apply_eq_of_apply_eq hPuv).trans (Q.apply_eq_of_apply_eq hQuv).symm
    · exact hP0.trans hQ0.symm
    · exact (P.apply_eq_of_apply_eq hP0).trans (Q.apply_eq_of_apply_eq hQ0).symm
    · exact hP2.trans hQ2.symm
    · exact (P.apply_eq_of_apply_eq hP2).trans (Q.apply_eq_of_apply_eq hQ2).symm
  · exact absurd (hP0.symm.trans (hw0.trans hQ0)) h12
  · exact absurd (hP0.symm.trans (hw0.trans hQ0)) h13
  · exact absurd (hP0.symm.trans (hw0.trans hQ0)) h12.symm
  · rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPuv.trans hQuv.symm
    · exact (P.apply_eq_of_apply_eq hPuv).trans (Q.apply_eq_of_apply_eq hQuv).symm
    · exact hP0.trans hQ0.symm
    · exact hP1.trans hQ1.symm
    · exact (P.apply_eq_of_apply_eq hP0).trans (Q.apply_eq_of_apply_eq hQ0).symm
    · exact (P.apply_eq_of_apply_eq hP1).trans (Q.apply_eq_of_apply_eq hQ1).symm
  · exact absurd (hP0.symm.trans (hw0.trans hQ0)) h23
  · exact absurd (hP0.symm.trans (hw0.trans hQ0)) h13.symm
  · exact absurd (hP0.symm.trans (hw0.trans hQ0)) h23.symm
  · rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPuv.trans hQuv.symm
    · exact (P.apply_eq_of_apply_eq hPuv).trans (Q.apply_eq_of_apply_eq hQuv).symm
    · exact hP0.trans hQ0.symm
    · exact hP1.trans hQ1.symm
    · exact (P.apply_eq_of_apply_eq hP1).trans (Q.apply_eq_of_apply_eq hQ1).symm
    · exact (P.apply_eq_of_apply_eq hP0).trans (Q.apply_eq_of_apply_eq hQ0).symm

/-- Case 2 of the `n = 6, d ≥ 3` proof: if two of the three monochromatic perfect matchings share
an edge `{u, v}`, `monoKlausProp` yields a contradiction. -/
private theorem contradiction_of_shared_edge_six {d : ℕ} {σ : MonochromaticEdge 6 d → Bool}
    (hσ : (monoKlausProp (ghzSupport 6 d)).eval σ = true)
    {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (Ma Mb Mc : PerfectMatching (Fin 6))
    (hMa : ∀ x, hasMonoEdge σ a x (Ma.val x))
    (hMb : ∀ x, hasMonoEdge σ b x (Mb.val x))
    (hMc : ∀ x, hasMonoEdge σ c x (Mc.val x))
    (u : Fin 6) (hshare : Ma.val u = Mb.val u) : False := by
  let v := Ma.val u
  have huv : u ≠ v := (Ma.apply_ne u).symm
  have hMauv : Ma.val u = v := rfl
  have hMbuv : Mb.val u = v := hshare.symm
  have ha_uv : hasMonoEdge σ a u v := hMa u
  have hb_uv : hasMonoEdge σ b u v := hMbuv ▸ hMb u
  -- Produce second matchings `Ma' ≠ Ma` and `Mb' ≠ Mb` pairing `u ↔ v`.
  obtain ⟨Ma', hMa'_ne, hMa'_uv, hMa'_rest⟩ :=
    exists_second_matching_compl_edge (m := 3) (by omega) hσ hab hb_uv Ma hMauv
      (fun x _ _ ↦ hMa x)
  obtain ⟨Mb', hMb'_ne, hMb'_uv, hMb'_rest⟩ :=
    exists_second_matching_compl_edge (m := 3) (by omega) hσ hab.symm ha_uv Mb hMbuv
      (fun x _ _ ↦ hMb x)
  by_cases hc_uv : hasMonoEdge σ c u v
  · -- Subcase 2a: `{u, v}` is also active in color `c`.
    obtain ⟨w₀, w₁, w₂, w₃, hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3,
      h01, h02, h03, h12, h13, h23, hcov⟩ := exists_four_compl_two huv
    have hMa_c := fin6_compl_two_cases hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
      h01 h02 h03 h12 h13 h23 Ma hMauv
    have hMa'_c := fin6_compl_two_cases hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
      h01 h02 h03 h12 h13 h23 Ma' hMa'_uv
    have hMb_c := fin6_compl_two_cases hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
      h01 h02 h03 h12 h13 h23 Mb hMbuv
    have hMb'_c := fin6_compl_two_cases hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
      h01 h02 h03 h12 h13 h23 Mb' hMb'_uv
    -- Each of `{Ma, Ma'}` and `{Mb, Mb'}` uses 2 of the 3 pairings of `{w₀, w₁, w₂, w₃}`,
    -- so they must share a pairing.
    have hdiff_a : Ma.val w₀ ≠ Ma'.val w₀ := fun h ↦ hMa'_ne
      (fin6_eq_of_pair_and_point hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
        h01 h02 h03 h12 h13 h23 hMauv hMa'_uv h).symm
    have hdiff_b : Mb.val w₀ ≠ Mb'.val w₀ := fun h ↦ hMb'_ne
      (fin6_eq_of_pair_and_point hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
        h01 h02 h03 h12 h13 h23 hMbuv hMb'_uv h).symm
    -- Define the three pairings' availability in colors `a` and `b`.
    have ha_of (P : PerfectMatching (Fin 6)) (hP : P = Ma ∨ P = Ma')
        (x : Fin 6) (hxu : x ≠ u) (hxv : x ≠ v) : hasMonoEdge σ a x (P.val x) := by
      rcases hP with rfl | rfl
      · exact hMa x
      · exact hMa'_rest x hxu hxv
    have hb_of (P : PerfectMatching (Fin 6)) (hP : P = Mb ∨ P = Mb')
        (x : Fin 6) (hxu : x ≠ u) (hxv : x ≠ v) : hasMonoEdge σ b x (P.val x) := by
      rcases hP with rfl | rfl
      · exact hMb x
      · exact hMb'_rest x hxu hxv
    have hcommon : ∃ (Pa Pb : PerfectMatching (Fin 6)),
        (Pa = Ma ∨ Pa = Ma') ∧ (Pb = Mb ∨ Pb = Mb') ∧ Pa.val w₀ = Pb.val w₀ := by
      have hmem3 (P : PerfectMatching (Fin 6))
          (hP : (P.val w₀ = w₁ ∧ P.val w₂ = w₃) ∨ (P.val w₀ = w₂ ∧ P.val w₁ = w₃) ∨
            (P.val w₀ = w₃ ∧ P.val w₁ = w₂)) :
          P.val w₀ = w₁ ∨ P.val w₀ = w₂ ∨ P.val w₀ = w₃ := by
        rcases hP with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have ha1 := hmem3 Ma hMa_c
      have ha2 := hmem3 Ma' hMa'_c
      have hb1 := hmem3 Mb hMb_c
      have hb2 := hmem3 Mb' hMb'_c
      by_cases h11 : Ma.val w₀ = Mb.val w₀
      · exact ⟨Ma, Mb, Or.inl rfl, Or.inl rfl, h11⟩
      · by_cases h12' : Ma.val w₀ = Mb'.val w₀
        · exact ⟨Ma, Mb', Or.inl rfl, Or.inr rfl, h12'⟩
        · by_cases h21 : Ma'.val w₀ = Mb.val w₀
          · exact ⟨Ma', Mb, Or.inr rfl, Or.inl rfl, h21⟩
          · by_cases h22 : Ma'.val w₀ = Mb'.val w₀
            · exact ⟨Ma', Mb', Or.inr rfl, Or.inr rfl, h22⟩
            · -- Impossible: 4 values in `{w₁, w₂, w₃}` with `a1 ≠ a2`, `b1 ≠ b2`, and all cross ≠.
              have hcard_le :
                  ({Ma.val w₀, Ma'.val w₀, Mb.val w₀, Mb'.val w₀} : Finset (Fin 6)).card ≤
                  ({w₁, w₂, w₃} : Finset (Fin 6)).card := by
                refine Finset.card_le_card fun z hz ↦ ?_
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl | rfl | rfl <;> assumption
              have hc4 :
                  ({Ma.val w₀, Ma'.val w₀, Mb.val w₀, Mb'.val w₀} : Finset (Fin 6)).card = 4 := by
                simp [Finset.card_insert_of_notMem, hdiff_a, h11, h12', h21, h22, hdiff_b]
              have hc3 : ({w₁, w₂, w₃} : Finset (Fin 6)).card ≤ 3 :=
                le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
              omega
    obtain ⟨Pa, Pb, hPa, hPb, hagree⟩ := hcommon
    have hPauv : Pa.val u = v := by rcases hPa with rfl | rfl <;> assumption
    have hPbuv : Pb.val u = v := by rcases hPb with rfl | rfl <;> assumption
    have hPa_c := fin6_compl_two_cases hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
      h01 h02 h03 h12 h13 h23 Pa hPauv
    have hPb_eq : Pa = Pb := fin6_eq_of_pair_and_point hcov huv hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
      h01 h02 h03 h12 h13 h23 hPauv hPbuv hagree
    subst hPb_eq
    rcases hPa_c with ⟨hp0, hp2⟩ | ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
    · exact not_rainbow_triple_six hσ hab hac hbc
        (fun z ↦ by rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        h01 h02 h03 hu0.symm hv0.symm h12 h13 hu1.symm hv1.symm
        h23 hu2.symm hv2.symm hu3.symm hv3.symm huv
        (hp0 ▸ ha_of Pa hPa w₀ hu0.symm hv0.symm)
        (hp2 ▸ hb_of Pa hPb w₂ hu2.symm hv2.symm) hc_uv
    · exact not_rainbow_triple_six hσ hab hac hbc
        (fun z ↦ by rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        h02 h01 h03 hu0.symm hv0.symm h12.symm h23 hu2.symm hv2.symm
        h13 hu1.symm hv1.symm hu3.symm hv3.symm huv
        (hp0 ▸ ha_of Pa hPa w₀ hu0.symm hv0.symm)
        (hp1 ▸ hb_of Pa hPb w₁ hu1.symm hv1.symm) hc_uv
    · exact not_rainbow_triple_six hσ hab hac hbc
        (fun z ↦ by rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        h03 h01 h02 hu0.symm hv0.symm h13.symm h23.symm hu3.symm hv3.symm
        h12 hu1.symm hv1.symm hu2.symm hv2.symm huv
        (hp0 ▸ ha_of Pa hPa w₀ hu0.symm hv0.symm)
        (hp1 ▸ hb_of Pa hPb w₁ hu1.symm hv1.symm) hc_uv
  · -- Subcase 2b: `{u, v}` is NOT active in color `c`, so `Mc` matches `u ↦ z₀`, `v ↦ z₁`,
    -- and the remaining two vertices `y₀ ↔ y₁`.
    let z₀ := Mc.val u
    let z₁ := Mc.val v
    have huz0 : u ≠ z₀ := (Mc.apply_ne u).symm
    have hvz1 : v ≠ z₁ := (Mc.apply_ne v).symm
    have hvz0 : v ≠ z₀ := fun h ↦ hc_uv (h.symm ▸ hMc u)
    have huz1 : u ≠ z₁ := fun h ↦ hvz0 ((Mc.apply_eq_of_apply_eq h.symm).symm)
    have hz01 : z₀ ≠ z₁ := fun h ↦ huv (pm_inj h)
    obtain ⟨y₀, y₁, hy01, hy0u, hy0v, hy0z0, hy0z1, hy1u, hy1v, hy1z0, hy1z1, hcov⟩ :=
      exists_two_compl_four huv huz0 huz1 hvz0 hvz1 hz01
    have hMcy : Mc.val y₀ = y₁ := by
      rcases hcov (Mc.val y₀) with h | h | h | h | h | h
      · exact absurd ((Mc.apply_eq_of_apply_eq h).symm) hy0z0
      · exact absurd ((Mc.apply_eq_of_apply_eq h).symm) hy0z1
      · exact absurd (pm_inj h) hy0u
      · exact absurd (pm_inj h) hy0v
      · exact absurd h (Mc.apply_ne y₀)
      · exact h
    have hc_uz0 : hasMonoEdge σ c u z₀ := hMc u
    have hc_vz1 : hasMonoEdge σ c v z₁ := hMc v
    have hc_y01 : hasMonoEdge σ c y₀ y₁ := hMcy ▸ hMc y₀
    -- Neither color `a` nor color `b` can have edge `{z₀, z₁}`, else a rainbow triple arises
    -- with `{u, v}` and `{y₀, y₁}`.
    have hno_a_z01 : ¬ hasMonoEdge σ a z₀ z₁ := fun haz ↦
      not_rainbow_triple_six hσ hab hac hbc
        (fun z ↦ by rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        hz01 huz0.symm hvz0.symm hy0z0.symm hy1z0.symm
        huz1.symm hvz1.symm hy0z1.symm hy1z1.symm
        huv hy0u.symm hy1u.symm hy0v.symm hy1v.symm hy01
        haz hb_uv hc_y01
    have hno_b_z01 : ¬ hasMonoEdge σ b z₀ z₁ := fun hbz ↦
      not_rainbow_triple_six hσ hab hac hbc
        (fun z ↦ by rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        huv huz0 huz1 hy0u.symm hy1u.symm
        hvz0 hvz1 hy0v.symm hy1v.symm
        hz01 hy0z0.symm hy1z0.symm hy0z1.symm hy1z1.symm hy01
        ha_uv hbz hc_y01
    -- Both `{Ma, Ma'}` and `{Mb, Mb'}` avoid pairing `z₀ ↔ z₁`, so both colors `a` and `b`
    -- contain all four crossing edges between `{y₀, y₁}` and `{z₀, z₁}`.
    have hcov' : ∀ z : Fin 6, z = u ∨ z = v ∨ z = z₀ ∨ z = z₁ ∨ z = y₀ ∨ z = y₁ := fun z ↦ by
      rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hMa_c := fin6_compl_two_cases hcov' huv huz0 huz1 hy0u.symm hy1u.symm
      hvz0 hvz1 hy0v.symm hy1v.symm hz01 hy0z0.symm hy1z0.symm hy0z1.symm hy1z1.symm hy01 Ma hMauv
    have hMa'_c := fin6_compl_two_cases hcov' huv huz0 huz1 hy0u.symm hy1u.symm
      hvz0 hvz1 hy0v.symm hy1v.symm hz01 hy0z0.symm hy1z0.symm hy0z1.symm hy1z1.symm hy01
      Ma' hMa'_uv
    have hMb_c := fin6_compl_two_cases hcov' huv huz0 huz1 hy0u.symm hy1u.symm
      hvz0 hvz1 hy0v.symm hy1v.symm hz01 hy0z0.symm hy1z0.symm hy0z1.symm hy1z1.symm hy01 Mb hMbuv
    have hMb'_c := fin6_compl_two_cases hcov' huv huz0 huz1 hy0u.symm hy1u.symm
      hvz0 hvz1 hy0v.symm hy1v.symm hz01 hy0z0.symm hy1z0.symm hy0z1.symm hy1z1.symm hy01
      Mb' hMb'_uv
    have hdiff_a : Ma.val z₀ ≠ Ma'.val z₀ := fun h ↦ hMa'_ne
      (fin6_eq_of_pair_and_point hcov' huv huz0 huz1 hy0u.symm hy1u.symm
        hvz0 hvz1 hy0v.symm hy1v.symm hz01 hy0z0.symm hy1z0.symm hy0z1.symm hy1z1.symm hy01
        hMauv hMa'_uv h).symm
    have hdiff_b : Mb.val z₀ ≠ Mb'.val z₀ := fun h ↦ hMb'_ne
      (fin6_eq_of_pair_and_point hcov' huv huz0 huz1 hy0u.symm hy1u.symm
        hvz0 hvz1 hy0v.symm hy1v.symm hz01 hy0z0.symm hy1z0.symm hy0z1.symm hy1z1.symm hy01
        hMbuv hMb'_uv h).symm
    have hcross_a : hasMonoEdge σ a y₁ z₁ := by
      rcases hMa_c with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
      · exact absurd (h1 ▸ hMa z₀) hno_a_z01
      · exact hasMonoEdge_symm (h1 ▸ hMa z₁)
      · rcases hMa'_c with ⟨h2, _⟩ | ⟨_, h2⟩ | ⟨h2, _⟩
        · exact absurd (h2 ▸ hMa'_rest z₀ huz0.symm hvz0.symm) hno_a_z01
        · exact hasMonoEdge_symm (h2 ▸ hMa'_rest z₁ huz1.symm hvz1.symm)
        · exact absurd (h1.trans h2.symm) hdiff_a
    have hcross_b : hasMonoEdge σ b y₀ z₀ ∧ hasMonoEdge σ b y₀ z₁ := by
      rcases hMb_c with ⟨h1, _⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩
      · exact absurd (h1 ▸ hMb z₀) hno_b_z01
      · rcases hMb'_c with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, h2'⟩
        · exact absurd (h2 ▸ hMb'_rest z₀ huz0.symm hvz0.symm) hno_b_z01
        · exact absurd (h1.trans h2.symm) hdiff_b
        · exact ⟨hasMonoEdge_symm (h1 ▸ hMb z₀),
            hasMonoEdge_symm (h2' ▸ hMb'_rest z₁ huz1.symm hvz1.symm)⟩
      · rcases hMb'_c with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
        · exact absurd (h2 ▸ hMb'_rest z₀ huz0.symm hvz0.symm) hno_b_z01
        · exact ⟨hasMonoEdge_symm (h2 ▸ hMb'_rest z₀ huz0.symm hvz0.symm),
            hasMonoEdge_symm (h1' ▸ hMb z₁)⟩
        · exact absurd (h1.trans h2.symm) hdiff_b
    -- Construct `Q₀` pairing `(y₀, z₀)`, `(u, v)`, `(y₁, z₁)`; its off-`{y₀, z₀}` edges are in `a`.
    let f₀ : Fin 6 → Fin 6 := fun x ↦
      if x = y₀ then z₀ else if x = z₀ then y₀ else if x = u then v
      else if x = v then u else if x = y₁ then z₁ else y₁
    have hf₀_y0 : f₀ y₀ = z₀ := by simp [f₀]
    have hf₀_z0 : f₀ z₀ = y₀ := by simp [f₀, hy0z0.symm]
    have hf₀_u : f₀ u = v := by simp [f₀, hy0u.symm, huz0]
    have hf₀_v : f₀ v = u := by simp [f₀, hy0v.symm, hvz0, huv.symm]
    have hf₀_y1 : f₀ y₁ = z₁ := by simp [f₀, hy01.symm, hy1z0, hy1u, hy1v]
    have hf₀_z1 : f₀ z₁ = y₁ := by
      simp [f₀, hy0z1.symm, hz01.symm, huz1.symm, hvz1.symm, hy1z1.symm]
    let Q₀ : PerfectMatching (Fin 6) := PerfectMatching.ofInvolutive (f := f₀)
      (fun x ↦ by
        rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hf₀_u, hf₀_v]
        · rw [hf₀_v, hf₀_u]
        · rw [hf₀_z0, hf₀_y0]
        · rw [hf₀_z1, hf₀_y1]
        · rw [hf₀_y0, hf₀_z0]
        · rw [hf₀_y1, hf₀_z1])
      (fun x ↦ by
        rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hf₀_u]; exact huv.symm
        · rw [hf₀_v]; exact huv
        · rw [hf₀_z0]; exact hy0z0
        · rw [hf₀_z1]; exact hy1z1
        · rw [hf₀_y0]; exact hy0z0.symm
        · rw [hf₀_y1]; exact hy1z1.symm)
    have hQ₀ : ∀ x, Q₀.val x = f₀ x := fun x ↦ PerfectMatching.ofInvolutive_apply _ _ x
    have hQ₀_y0 : Q₀.val y₀ = z₀ := (hQ₀ y₀).trans hf₀_y0
    have hQ₀_rest : ∀ x, x ≠ y₀ → x ≠ z₀ → hasMonoEdge σ a x (Q₀.val x) := by
      intro x hxy hxz
      rw [hQ₀]
      rcases hcov x with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hf₀_u]; exact ha_uv
      · rw [hf₀_v]; exact hasMonoEdge_symm ha_uv
      · exact absurd rfl hxz
      · rw [hf₀_z1]; exact hasMonoEdge_symm hcross_a
      · exact absurd rfl hxy
      · rw [hf₀_y1]; exact hcross_a
    -- Apply 2-color completion to `(a, b, y₀, z₀, Q₀)` to get `Q₁ ≠ Q₀` pairing `y₀ ↔ z₀`.
    obtain ⟨Q₁, hQ₁_ne, hQ₁_y0, hQ₁_rest⟩ :=
      exists_second_matching_compl_edge (m := 3) (by omega) hσ hab hcross_b.1 Q₀ hQ₀_y0 hQ₀_rest
    have hcov_y : ∀ z : Fin 6, z = y₀ ∨ z = z₀ ∨ z = u ∨ z = v ∨ z = y₁ ∨ z = z₁ := fun z ↦ by
      rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hQ₁_c := fin6_compl_two_cases hcov_y hy0z0 hy0u hy0v hy01 hy0z1
      huz0.symm hvz0.symm hy1z0.symm hz01 huv hy1u.symm huz1 hy1v.symm hvz1 hy1z1 Q₁ hQ₁_y0
    rcases hQ₁_c with ⟨hQ1u, _⟩ | ⟨hQ1u, _⟩ | ⟨_, hQ1v⟩
    · -- `Q₁` matches `u ↔ v`, forcing `Q₁ = Q₀`!
      have heq : Q₁ = Q₀ := fin6_eq_of_pair_and_point hcov_y hy0z0 hy0u hy0v hy01 hy0z1
        huz0.symm hvz0.symm hy1z0.symm hz01 huv hy1u.symm huz1 hy1v.symm hvz1 hy1z1
        hQ₁_y0 hQ₀_y0 (hQ1u.trans ((hQ₀ u).trans hf₀_u).symm)
      exact hQ₁_ne heq
    · -- `Q₁` matches `u ↔ y₁` in `a`: rainbow `({u, y₁} in a, {y₀, z₀} in b, {v, z₁} in c)`.
      have ha_uy1 : hasMonoEdge σ a u y₁ := hQ1u ▸ hQ₁_rest u hy0u.symm huz0
      exact not_rainbow_triple_six hσ hab hac hbc
        (fun z ↦ by rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        hy1u.symm hy0u.symm huz0 huv huz1
        hy01.symm hy1z0 hy1v hy1z1
        hy0z0 hy0v hy0z1 hvz0.symm hz01 hvz1
        ha_uy1 hcross_b.1 hc_vz1
    · -- `Q₁` matches `v ↔ y₁` in `a`: rainbow `({v, y₁} in a, {y₀, z₁} in b, {u, z₀} in c)`.
      have ha_vy1 : hasMonoEdge σ a v y₁ := hQ1v ▸ hQ₁_rest v hy0v.symm hvz0
      exact not_rainbow_triple_six hσ hab hac hbc
        (fun z ↦ by rcases hcov z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        hy1v.symm hy0v.symm hvz1 huv.symm hvz0
        hy01.symm hy1z1 hy1u hy1z0
        hy0z1 hy0u hy0z0 huz1.symm hz01.symm huz0
        ha_vy1 hcross_b.2 hc_uz0

/-- **Unconditional `n = 6, d ≥ 3` monochromatic SAT unsatisfiability (`main.tex:192`)**:
`monoKlausProp (ghzSupport 6 d)` is unsatisfiable for every `d ≥ 3`. -/
theorem monoKlausProp_not_satisfiable_six {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ σ : MonochromaticEdge 6 d → Bool, (monoKlausProp (ghzSupport 6 d)).eval σ = true := by
  rintro ⟨σ, hσ⟩
  have hS := (eval_monoKlausProp_eq_true_iff _ _).1 hσ |>.1
  let c₀ : Fin d := ⟨0, by omega⟩
  let c₁ : Fin d := ⟨1, by omega⟩
  let c₂ : Fin d := ⟨2, by omega⟩
  have h01 : c₀ ≠ c₁ := by intro h; have h' := congrArg Fin.val h; dsimp [c₀, c₁] at h'; omega
  have h02 : c₀ ≠ c₂ := by intro h; have h' := congrArg Fin.val h; dsimp [c₀, c₂] at h'; omega
  have h12 : c₁ ≠ c₂ := by intro h; have h' := congrArg Fin.val h; dsimp [c₁, c₂] at h'; omega
  obtain ⟨M₀, _, hM₀_pm⟩ := hS (fun _ ↦ c₀) ((mem_ghzSupport_iff _).2 ⟨c₀, rfl⟩)
  obtain ⟨M₁, _, hM₁_pm⟩ := hS (fun _ ↦ c₁) ((mem_ghzSupport_iff _).2 ⟨c₁, rfl⟩)
  obtain ⟨M₂, _, hM₂_pm⟩ := hS (fun _ ↦ c₂) ((mem_ghzSupport_iff _).2 ⟨c₂, rfl⟩)
  have hM₀ := (eval_monoPmProp_const_iff_forall_hasMonoEdge σ M₀ c₀).1 hM₀_pm
  have hM₁ := (eval_monoPmProp_const_iff_forall_hasMonoEdge σ M₁ c₁).1 hM₁_pm
  have hM₂ := (eval_monoPmProp_const_iff_forall_hasMonoEdge σ M₂ c₂).1 hM₂_pm
  by_cases hs01 : ∃ x, M₀.val x = M₁.val x
  · obtain ⟨x, hx⟩ := hs01
    exact contradiction_of_shared_edge_six hσ h01 h02 h12 M₀ M₁ M₂ hM₀ hM₁ hM₂ x hx
  · by_cases hs02 : ∃ x, M₀.val x = M₂.val x
    · obtain ⟨x, hx⟩ := hs02
      exact contradiction_of_shared_edge_six hσ h02 h01 h12.symm M₀ M₂ M₁ hM₀ hM₂ hM₁ x hx
    · by_cases hs12 : ∃ x, M₁.val x = M₂.val x
      · obtain ⟨x, hx⟩ := hs12
        exact contradiction_of_shared_edge_six hσ h12 h01.symm h02.symm M₁ M₂ M₀ hM₁ hM₂ hM₀ x hx
      · -- Case 1: `M₀, M₁, M₂` are pairwise edge-disjoint, so `M₀ ∪ M₁` is an alternating 6-cycle.
        push Not at hs01 hs02 hs12
        let v₀ : Fin 6 := 0
        let v₁ : Fin 6 := M₀.val v₀
        let v₂ : Fin 6 := M₁.val v₁
        let v₃ : Fin 6 := M₀.val v₂
        let v₄ : Fin 6 := M₁.val v₃
        let v₅ : Fin 6 := M₀.val v₄
        have h01v : v₀ ≠ v₁ := (M₀.apply_ne v₀).symm
        have h12v : v₁ ≠ v₂ := (M₁.apply_ne v₁).symm
        have h02v : v₀ ≠ v₂ := fun h ↦ hs01 v₀ (M₁.apply_eq_of_apply_eq h.symm).symm
        have h23v : v₂ ≠ v₃ := (M₀.apply_ne v₂).symm
        have h13v : v₁ ≠ v₃ := fun h ↦ h02v (pm_inj h)
        have h03v : v₀ ≠ v₃ := fun h ↦ h12v (M₀.apply_eq_of_apply_eq h.symm)
        have h34v : v₃ ≠ v₄ := (M₁.apply_ne v₃).symm
        have h24v : v₂ ≠ v₄ := fun h ↦ h13v (pm_inj h)
        have h14v : v₁ ≠ v₄ := fun h ↦ h23v (M₁.apply_eq_of_apply_eq h.symm)
        have h04v : v₀ ≠ v₄ := by
          intro h
          -- If `v₄ = v₀`, then `{v₀, v₁, v₂, v₃}` is closed under both `M₀` and `M₁`, so the
          -- remaining two vertices must be paired by both `M₀` and `M₁`!
          obtain ⟨x, y, hxy, hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, hcov4⟩ :=
            exists_two_compl_four h01v h02v h03v h12v h13v h23v
          have hM0x : M₀.val x = y := by
            rcases hcov4 (M₀.val x) with heq | heq | heq | heq | heq | heq
            · exact absurd ((M₀.apply_eq_of_apply_eq heq).symm) hx1
            · exact absurd (pm_inj heq) hx0
            · exact absurd ((M₀.apply_eq_of_apply_eq heq).symm) hx3
            · exact absurd (pm_inj heq) hx2
            · exact absurd heq (M₀.apply_ne x)
            · exact heq
          have hM1x : M₁.val x = y := by
            rcases hcov4 (M₁.val x) with heq | heq | heq | heq | heq | heq
            · exact absurd (pm_inj (heq.trans h)) hx3
            · exact absurd ((M₁.apply_eq_of_apply_eq heq).symm) hx2
            · exact absurd (pm_inj heq) hx1
            · exact absurd ((M₁.apply_eq_of_apply_eq heq).symm.trans h.symm) hx0
            · exact absurd heq (M₁.apply_ne x)
            · exact heq
          exact hs01 x (hM0x.trans hM1x.symm)
        have h45v : v₄ ≠ v₅ := (M₀.apply_ne v₄).symm
        have h05v : v₀ ≠ v₅ := fun h ↦ h14v (M₀.apply_eq_of_apply_eq h.symm)
        have h15v : v₁ ≠ v₅ := fun h ↦ h04v (pm_inj h)
        have h25v : v₂ ≠ v₅ := fun h ↦ h34v (M₀.apply_eq_of_apply_eq h.symm)
        have h35v : v₃ ≠ v₅ := fun h ↦ h24v (pm_inj h)
        have hcov6 : ∀ z : Fin 6, z = v₀ ∨ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = v₄ ∨ z = v₅ := by
          let S : Finset (Fin 6) := {v₀, v₁, v₂, v₃, v₄, v₅}
          have hScard : S.card = 6 := by
            simp [S, Finset.card_insert_of_notMem, h01v, h02v, h03v, h04v, h05v,
              h12v, h13v, h14v, h15v, h23v, h24v, h25v, h34v, h35v, h45v]
          have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hScard])
          intro z
          have hz : z ∈ S := by rw [hSuniv]; exact Finset.mem_univ z
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
          exact hz
        have hM1_v5 : M₁.val v₅ = v₀ := by
          rcases hcov6 (M₁.val v₅) with h | h | h | h | h | h
          · exact h
          · exact absurd ((M₁.apply_eq_of_apply_eq h).symm) h25v.symm
          · exact absurd (pm_inj h) h15v.symm
          · exact absurd ((M₁.apply_eq_of_apply_eq h).symm) h45v.symm
          · exact absurd (pm_inj h) h35v.symm
          · exact absurd h (M₁.apply_ne v₅)
        -- `M₂` cannot map the 3-element set `{v₁, v₃, v₅}` into itself, so it contains a chord
        -- between `{v₁, v₃, v₅}` and `{v₀, v₂, v₄}` — which must be one of the 3 main diagonals!
        have hdiag : M₂.val v₀ = v₃ ∨ M₂.val v₁ = v₄ ∨ M₂.val v₂ = v₅ := by
          -- Every odd vertex `v₁, v₃, v₅` has `M₂.val` outside `M₀` and `M₁`.
          have h1_cases : M₂.val v₁ = v₃ ∨ M₂.val v₁ = v₅ ∨ M₂.val v₁ = v₄ := by
            rcases hcov6 (M₂.val v₁) with h | h | h | h | h | h
            · exact absurd ((M₀.apply_apply v₀).trans h.symm) (hs02 v₁)
            · exact absurd h (M₂.apply_ne v₁)
            · exact absurd h.symm (hs12 v₁)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
          have h3_cases : M₂.val v₃ = v₁ ∨ M₂.val v₃ = v₅ ∨ M₂.val v₃ = v₀ := by
            rcases hcov6 (M₂.val v₃) with h | h | h | h | h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
            · exact absurd ((M₀.apply_apply v₂).trans h.symm) (hs02 v₃)
            · exact absurd h (M₂.apply_ne v₃)
            · exact absurd h.symm (hs12 v₃)
            · exact Or.inr (Or.inl h)
          have h5_cases : M₂.val v₅ = v₁ ∨ M₂.val v₅ = v₃ ∨ M₂.val v₅ = v₂ := by
            rcases hcov6 (M₂.val v₅) with h | h | h | h | h | h
            · exact absurd (hM1_v5.trans h.symm) (hs12 v₅)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
            · exact absurd ((M₀.apply_apply v₄).trans h.symm) (hs02 v₅)
            · exact absurd h (M₂.apply_ne v₅)
          rcases h1_cases with h13 | h15 | h14
          · rcases h5_cases with h51 | h53 | h52
            · exact absurd (M₂.apply_eq_of_apply_eq h51 |> fun h ↦ h13.symm.trans h) h35v
            · exact absurd (pm_inj (h13.trans h53.symm)) h15v
            · exact Or.inr (Or.inr (M₂.apply_eq_of_apply_eq h52))
          · rcases h3_cases with h31 | h35 | h30
            · exact absurd (M₂.apply_eq_of_apply_eq h31 |> fun h ↦ h15.symm.trans h) h35v.symm
            · exact absurd (pm_inj (h15.trans h35.symm)) h13v
            · exact Or.inl (M₂.apply_eq_of_apply_eq h30)
          · exact Or.inr (Or.inl h14)
        rcases hdiag with hd03 | hd14 | hd25
        · -- Diagonal `(v₀, v₃)`: rainbow `({v₄, v₅} in c₀, {v₁, v₂} in c₁, {v₀, v₃} in c₂)`.
          exact not_rainbow_triple_six hσ h01 h02 h12
            (fun z ↦ by rcases hcov6 z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
            h45v h14v.symm h24v.symm h04v.symm h34v.symm
            h15v.symm h25v.symm h05v.symm h35v.symm
            h12v h01v.symm h13v h02v.symm h23v h03v
            (hM₀ v₄) (hM₁ v₁) (hd03 ▸ hM₂ v₀)
        · -- Diagonal `(v₁, v₄)`: rainbow `({v₂, v₃} in c₀, {v₅, v₀} in c₁, {v₁, v₄} in c₂)`.
          exact not_rainbow_triple_six hσ h01 h02 h12
            (fun z ↦ by rcases hcov6 z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
            h23v h25v h02v.symm h12v.symm h24v
            h35v h03v.symm h13v.symm h34v
            h05v.symm h15v.symm h45v.symm h01v h04v h14v
            (hM₀ v₂) (hM1_v5 ▸ hM₁ v₅) (hd14 ▸ hM₂ v₁)
        · -- Diagonal `(v₂, v₅)`: rainbow `({v₀, v₁} in c₀, {v₃, v₄} in c₁, {v₂, v₅} in c₂)`.
          exact not_rainbow_triple_six hσ h01 h02 h12
            (fun z ↦ by rcases hcov6 z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
            h01v h03v h04v h02v h05v
            h13v h14v h12v h15v
            h34v h23v.symm h35v h24v.symm h45v h25v
            (hM₀ v₀) (hM₁ v₃) (hd25 ▸ hM₂ v₂)

/-- **Unconditional `n = 6, d ≥ 3` Tseitin 3-CNF unsatisfiability (`main.tex:192`)**. -/
theorem monoKlausCNF_not_satisfiable_six {d : ℕ} (hd : 3 ≤ d) :
    ¬ (monoKlausCNF (ghzSupport 6 d)).Satisfiable := fun hsat ↦
  monoKlausProp_not_satisfiable_six hd ((satisfiable_monoKlausCNF_iff _).1 hsat)

/-- **Unconditional `n = 6, d ≥ 3` monochromatic quantum impossibility (`main.tex:192`)**:
no monochromatic complex-weighted graph on `6` vertices can generate `|GHZ_{6,d}⟩` for `d ≥ 3`. -/
theorem not_exists_monoGeneratesState_ghz_six {d : ℕ} (hd : 3 ≤ d)
    (w : MonochromaticWeight 6 d) :
    ¬ MonoGeneratesState w (ghzState 6 d) := fun hgen ↦
  monoKlausProp_not_satisfiable_six hd
    ⟨monoSupportAssign w,
      eval_monoKlausProp_supportAssign_of_monoGeneratesState
        (mem_ghzSupport_iff_ghzState_ne_zero (by omega)) hgen⟩

/-! ### 5. Monochromatic GHZ Conjecture, Monotonicity, and Sharpness (`main.tex:194-198`) -/

/-- The monochromatic SAT unsatisfiability property at `(n, d)` (`main.tex:192`). -/
def MonochromaticGhzSatUnsatAt (n d : ℕ) : Prop :=
  ¬ (monoKlausCNF (ghzSupport n d)).Satisfiable

/-- **Monochromatic GHZ Conjecture (`main.tex:194-196`)**: kept strictly as an explicit `Prop`
hypothesis (never an axiom). -/
def MonochromaticGhzConjecture : Prop :=
  ∀ m d : ℕ, 3 ≤ m → m ≤ d → MonochromaticGhzSatUnsatAt (2 * m) d

/-- **Monotonicity in `d`**: for any `n ≥ 1`, if `monoKlausCNF (ghzSupport n d)` is unsatisfiable,
then `monoKlausCNF (ghzSupport n d')` is unsatisfiable for every `d' ≥ d`. -/
theorem monochromaticGhzSatUnsatAt_mono {n d d' : ℕ} (hn : 1 ≤ n) (hdd : d ≤ d')
    (h : MonochromaticGhzSatUnsatAt n d) : MonochromaticGhzSatUnsatAt n d' := by
  intro hsat'
  apply h
  obtain ⟨σ', hσ'⟩ := (satisfiable_monoKlausCNF_iff _).1 hsat'
  rw [satisfiable_monoKlausCNF_iff]
  let liftEdge : MonochromaticEdge n d → MonochromaticEdge n d' :=
    fun e ↦ ⟨e.src, e.dst, e.lt, Fin.castLE hdd e.color⟩
  let σ : MonochromaticEdge n d → Bool := fun e ↦ σ' (liftEdge e)
  refine ⟨σ, ?_⟩
  rw [eval_monoKlausProp_eq_true_iff] at hσ' ⊢
  have hlift_compat (P : PerfectMatching (Fin n)) (col : VertexColoring n d) :
      IsMonoCompatible P (fun i ↦ Fin.castLE hdd (col i)) ↔ IsMonoCompatible P col := by
    simp only [isMonoCompatible_iff, Fin.castLE_inj]
  have hlift_pm (P : PerfectMatching (Fin n)) (col : VertexColoring n d) :
      (monoPmProp P col).eval σ = true ↔
        (monoPmProp P (fun i ↦ Fin.castLE hdd (col i))).eval σ' = true := by
    rw [eval_monoPmProp_eq_true_iff, eval_monoPmProp_eq_true_iff]
    constructor
    · intro hP e he
      rw [mem_monoMatchingEdges_iff] at he
      obtain ⟨hPij, hci, hcj⟩ := he
      let e₀ : MonochromaticEdge n d := ⟨e.src, e.dst, e.lt, col e.src⟩
      have he₀ : e₀ ∈ monoMatchingEdges P col := by
        rw [mem_monoMatchingEdges_iff]
        refine ⟨hPij, rfl, ?_⟩
        exact Fin.castLE_injective hdd (hci.symm.trans hcj)
      have heq : liftEdge e₀ = e := MonochromaticEdge.ext rfl rfl hci.symm
      rw [← heq]
      exact hP e₀ he₀
    · intro hP e he
      rw [mem_monoMatchingEdges_iff] at he
      have hmem : liftEdge e ∈ monoMatchingEdges P (fun i ↦ Fin.castLE hdd (col i)) := by
        rw [mem_monoMatchingEdges_iff]
        exact ⟨he.1, congrArg (Fin.castLE hdd) he.2.1, congrArg (Fin.castLE hdd) he.2.2⟩
      exact hP (liftEdge e) hmem
  refine ⟨fun c hc ↦ ?_, fun o ho ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (mem_ghzSupport_iff c).1 hc
    obtain ⟨P, hPM, hP⟩ := hσ'.1 (fun _ ↦ Fin.castLE hdd k)
      ((mem_ghzSupport_iff _).2 ⟨Fin.castLE hdd k, rfl⟩)
    refine ⟨P,
      (mem_monoMatchings_iff _ _).2 ((hlift_compat P _).1 ((mem_monoMatchings_iff _ _).1 hPM)),
      (hlift_pm P _).2 hP⟩
  · have ho' : (fun i ↦ Fin.castLE hdd (o i)) ∉ ghzSupport n d' := by
      rw [mem_ghzSupport_iff]
      rintro ⟨k', hk'⟩
      have h0 : 0 < n := by omega
      have hk : k' = Fin.castLE hdd (o ⟨0, h0⟩) := (congrFun hk' ⟨0, h0⟩).symm
      apply ho
      rw [mem_ghzSupport_iff]
      refine ⟨o ⟨0, h0⟩, funext fun i ↦ ?_⟩
      exact Fin.castLE_injective hdd ((congrFun hk' i).trans hk)
    have hfilt : ((monoMatchings o).filter fun P ↦ (monoPmProp P o).eval σ = true) =
        ((monoMatchings (fun i ↦ Fin.castLE hdd (o i))).filter
          fun P ↦ (monoPmProp P (fun i ↦ Fin.castLE hdd (o i))).eval σ' = true) := by
      ext P
      simp only [Finset.mem_filter, mem_monoMatchings_iff, hlift_compat, hlift_pm]
    rw [hfilt]
    exact hσ'.2 _ ho'

/-- Conditional quantum impossibility under `MonochromaticGhzConjecture` (`main.tex:194-198`):
assuming `MonochromaticGhzConjecture`, no monochromatic complex-weighted graph generates
`|GHZ_{2m, d}⟩` for any `m ≥ 3` and `d ≥ m`. -/
theorem not_exists_monoGeneratesState_ghz_of_conjecture (hconj : MonochromaticGhzConjecture)
    {m d : ℕ} (hm : 3 ≤ m) (hmd : m ≤ d) (w : MonochromaticWeight (2 * m) d) :
    ¬ MonoGeneratesState w (ghzState (2 * m) d) := fun hgen ↦
  hconj m d hm hmd ((satisfiable_monoKlausCNF_iff _).2
    ⟨monoSupportAssign w,
      eval_monoKlausProp_supportAssign_of_monoGeneratesState
        (mem_ghzSupport_iff_ghzState_ne_zero (by omega)) hgen⟩)

/-- **Sharpness at `n = 4, d = 3` (`main.tex:198`)**: `monoKlausProp (ghzSupport 4 3)` IS
satisfiable (witnessed by the constructive `|GHZ_{4,3}⟩` graph). -/
theorem monoKlausProp_satisfiable_four_three :
    ∃ σ : MonochromaticEdge 4 3 → Bool, (monoKlausProp (ghzSupport 4 3)).eval σ = true := by
  obtain ⟨w, hw⟩ := exists_monoGeneratesState_ghz_four_three
  exact ⟨monoSupportAssign w,
    eval_monoKlausProp_supportAssign_of_monoGeneratesState
      (mem_ghzSupport_iff_ghzState_ne_zero (by omega)) hw⟩

/-- **Sharpness at `d = 2` (`main.tex:192, 331-332`)**: for every `m ≥ 1`,
`monoKlausProp (ghzSupport (2 * m) 2)` IS satisfiable (witnessed by the alternating `2m`-cycle). -/
theorem monoKlausProp_satisfiable_two {m : ℕ} (hm : 1 ≤ m) :
    ∃ σ : MonochromaticEdge (2 * m) 2 → Bool,
      (monoKlausProp (ghzSupport (2 * m) 2)).eval σ = true := by
  obtain ⟨w, hw⟩ := exists_monoGeneratesState_ghz_two hm
  exact ⟨monoSupportAssign w,
    eval_monoKlausProp_supportAssign_of_monoGeneratesState
      (mem_ghzSupport_iff_ghzState_ne_zero (by omega)) hw⟩

end Papers.arxiv_2109_13273
