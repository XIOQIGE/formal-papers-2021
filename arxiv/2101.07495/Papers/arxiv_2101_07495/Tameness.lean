module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.Locality

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Essentially-`V` Stamps and Tameness (`arXiv:2101.07495`, Sections 3.2–3.3)

Under standard Lean axioms, this module formalizes Sections 3.2 and 3.3 of `arXiv:2101.07495`:

* **Proposition 3.7 (`\label{ptn:Closure_P(V)_essentially-V}`, `essentially_subset_prog`)**:
  for every non-trivial variety of finite monoids `V` (`V ≠ MonoidVariety.trivial`),
  `L(EV) ⊆ P(V)`.
* **Proposition 3.9 (`isTame_of_isSpVariety`)**: every `sp`-variety of finite monoids is tame.
* **Proposition 3.10 (`\label{prop-tame-quasi-essentially}`,
  `isTame_iff_prog_inter_reg_subset_quasi_essentially`)**: a variety `V` of finite monoids is tame
  if and only if `P(V) ∩ Reg ⊆ L(QEV)`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 1. Proposition 3.7: `L(EV) ⊆ P(V)` for Non-Trivial `V` -/

/-- Exact-length language `{w | w.length = m}` belongs to `P(V)` for every variety `V`. -/
theorem progVariety_exact_length (V : MonoidVariety) (α : Type*) (m : ℕ) :
    ({w : List α | w.length = m} : _root_.Language α) ∈ ProgVariety α V := by
  let L₀ : _root_.Language α := {w : List α | w.length = m}
  change L₀ ∈ ProgVariety α V
  refine ⟨Unit, inferInstance, inferInstance, V.contains_of_subsingleton Unit, fun _ ↦ 0,
    polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ ↦ Nat.zero_le _⟩, fun n ↦ ?_⟩
  refine ⟨1, if n = m then Set.univ else ∅, fun x ↦ ?_, Nat.zero_le _⟩
  rw [Language.slice_eq_true_iff]
  change (List.ofFn x).length = m ↔ (1 : MonoidProgram (Fin n) α Unit).eval x ∈ _
  simp only [List.length_ofFn, MonoidProgram.eval_one]
  split_ifs with hnm <;> simp [hnm]

/-- For `V ≠ MonoidVariety.trivial`, testing `w[k] = a` belongs to `P(V)`. -/
theorem progVariety_letter_at {V : MonoidVariety} (hV : V ≠ MonoidVariety.trivial)
    (α : Type*) (k : ℕ) (a : α) :
    ({w : List α | ∃ h : k < w.length, w[k]'h = a} : _root_.Language α) ∈ ProgVariety α V := by
  classical
  obtain ⟨M₀, _, _, hVM₀, z, hz⟩ := exists_ne_one_of_ne_trivial hV
  let L₀ : _root_.Language α := {w : List α | ∃ h : k < w.length, w[k]'h = a}
  change L₀ ∈ ProgVariety α V
  refine ⟨M₀, inferInstance, inferInstance, hVM₀, fun _ ↦ 1,
    polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ ↦ by simp⟩, fun n ↦ ?_⟩
  by_cases hkn : k < n
  · let P : MonoidProgram (Fin n) α M₀ :=
      FreeMonoid.of ⟨⟨k, hkn⟩, fun b ↦ if b = a then z else 1⟩
    refine ⟨P, {z}, fun x ↦ ?_, by simp [P]⟩
    rw [Language.slice_eq_true_iff]
    change (∃ h : k < (List.ofFn x).length, (List.ofFn x)[k]'h = a) ↔ P.eval x ∈ {z}
    have hPeval : P.eval x = if x ⟨k, hkn⟩ = a then z else 1 := by simp [P]
    rw [hPeval, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hEq⟩
      rw [List.getElem_ofFn] at hEq
      simp [hEq]
    · intro hEq
      refine ⟨by simp only [List.length_ofFn]; exact hkn, ?_⟩
      rw [List.getElem_ofFn]
      by_contra hne
      simp only [hne, ↓reduceIte] at hEq
      exact hz hEq.symm
  · refine ⟨1, ∅, fun x ↦ ?_, Nat.zero_le _⟩
    rw [Language.slice_eq_true_iff]
    change (∃ h : k < (List.ofFn x).length, (List.ofFn x)[k]'h = a) ↔ _
    simp only [MonoidProgram.eval_one, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, _⟩
    rw [List.length_ofFn] at h
    exact hkn h

/-- For `V ≠ MonoidVariety.trivial` and `k < d`, testing `w[w.length - d + k] = a` belongs to
`P(V)`. -/
theorem progVariety_letter_from_end {V : MonoidVariety} (hV : V ≠ MonoidVariety.trivial)
    (α : Type*) (d k : ℕ) (hkd : k < d) (a : α) :
    ({w : List α | ∃ h : d ≤ w.length, w[w.length - d + k]'(by omega) = a} :
      _root_.Language α) ∈ ProgVariety α V := by
  classical
  obtain ⟨M₀, _, _, hVM₀, z, hz⟩ := exists_ne_one_of_ne_trivial hV
  let L₀ : _root_.Language α :=
    {w : List α | ∃ h : d ≤ w.length, w[w.length - d + k]'(by omega) = a}
  change L₀ ∈ ProgVariety α V
  refine ⟨M₀, inferInstance, inferInstance, hVM₀, fun _ ↦ 1,
    polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ ↦ by simp⟩, fun n ↦ ?_⟩
  by_cases hdn : d ≤ n
  · let P : MonoidProgram (Fin n) α M₀ :=
      FreeMonoid.of ⟨⟨n - d + k, by omega⟩, fun b ↦ if b = a then z else 1⟩
    refine ⟨P, {z}, fun x ↦ ?_, by simp [P]⟩
    rw [Language.slice_eq_true_iff]
    change (∃ h : d ≤ (List.ofFn x).length,
      (List.ofFn x)[(List.ofFn x).length - d + k]'(by omega) = a) ↔ P.eval x ∈ {z}
    have hPeval : P.eval x = if x ⟨n - d + k, by omega⟩ = a then z else 1 := by simp [P]
    rw [hPeval, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hEq⟩
      simp only [List.getElem_ofFn, List.length_ofFn] at hEq
      simp [hEq]
    · intro hEq
      refine ⟨by simp only [List.length_ofFn]; exact hdn, ?_⟩
      simp only [List.getElem_ofFn, List.length_ofFn]
      by_contra hne
      simp only [hne, ↓reduceIte] at hEq
      exact hz hEq.symm
  · refine ⟨1, ∅, fun x ↦ ?_, Nat.zero_le _⟩
    rw [Language.slice_eq_true_iff]
    change (∃ h : d ≤ (List.ofFn x).length, _) ↔ _
    simp only [MonoidProgram.eval_one, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h, _⟩
    rw [List.length_ofFn] at h
    exact hdn h

/-- For `V ≠ MonoidVariety.trivial`, every singleton language `{w₀}` belongs to `P(V)`. -/
theorem progVariety_singleton {V : MonoidVariety} (hV : V ≠ MonoidVariety.trivial)
    {α : Type*} (w₀ : List α) :
    ({w₀} : _root_.Language α) ∈ ProgVariety α V := by
  have hcl := lemma_simple_closure_P V
  have hEq : ({w₀} : _root_.Language α) =
      ({w : List α | w.length = w₀.length} : _root_.Language α) ⊓
        ⨅ i : Fin w₀.length,
          ({w : List α | ∃ h : i.val < w.length, w[i.val]'h = w₀[i]} : _root_.Language α) := by
    refine Set.ext fun w ↦ ?_
    have hiInf : (w ∈ (⨅ i : Fin w₀.length,
        ({w : List α | ∃ h : i.val < w.length, w[i.val]'h = w₀[i]} : _root_.Language α))) ↔
        ∀ i : Fin w₀.length, ∃ h : i.val < w.length, w[i.val]'h = w₀[i] := Set.mem_iInter
    change w = w₀ ↔ w.length = w₀.length ∧ w ∈ _
    rw [hiInf]
    constructor
    · rintro rfl
      exact ⟨rfl, fun i ↦ ⟨i.isLt, rfl⟩⟩
    · rintro ⟨hlen, hall⟩
      refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
      obtain ⟨_, hEq_i⟩ := hall ⟨i, hi₂⟩
      exact hEq_i
  rw [hEq]
  exact hcl.2.2.2.1 α (progVariety_exact_length V α w₀.length)
    (progVariety_iInf fun i ↦ progVariety_letter_at hV α i.val w₀[i])

private lemma progVariety_middle_stamp {V : MonoidVariety} {α N : Type} [Monoid N] [Finite N]
    (hVN : V.Contains N) (μ : Stamp α N) (s : ℕ) (m : N) :
    ({w : List α | 2 * s ≤ w.length ∧
      μ.evalList ((w.drop s).take (w.length - 2 * s)) = m} : _root_.Language α) ∈
      ProgVariety α V := by
  let L₀ : _root_.Language α :=
    {w : List α | 2 * s ≤ w.length ∧ μ.evalList ((w.drop s).take (w.length - 2 * s)) = m}
  change L₀ ∈ ProgVariety α V
  refine ⟨N, inferInstance, inferInstance, hVN, id,
    polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩, fun n ↦ ?_⟩
  by_cases h2s : 2 * s ≤ n
  · let P : MonoidProgram (Fin n) α N :=
      FreeMonoid.ofList (List.ofFn fun j : Fin (n - 2 * s) ↦
        (⟨⟨s + j.val, by omega⟩, fun a ↦ μ.evalList [a]⟩ : Instruction (Fin n) α N))
    refine ⟨P, {m}, fun x ↦ ?_, by simp [P]⟩
    rw [Language.slice_eq_true_iff]
    change (2 * s ≤ (List.ofFn x).length ∧
      μ.evalList (((List.ofFn x).drop s).take ((List.ofFn x).length - 2 * s)) = m) ↔
      P.eval x ∈ {m}
    have hsub : ((List.ofFn x).drop s).take (n - 2 * s) =
        List.ofFn (fun j : Fin (n - 2 * s) ↦ x ⟨s + j.val, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj₁ hj₂
        simp
    have hprod : ∀ z : List α, μ.evalList z = (z.map fun a ↦ μ.evalList [a]).prod := by
      intro z
      induction z with
      | nil => simp
      | cons a z ih =>
        rw [← List.singleton_append, Stamp.evalList_append, ih,
          List.singleton_append, List.map_cons, List.prod_cons]
    have hPeval : P.eval x = μ.evalList (((List.ofFn x).drop s).take (n - 2 * s)) := by
      rw [hsub, hprod, MonoidProgram.eval_eq_prod]
      simp [P, Function.comp_def]
    simp only [List.length_ofFn, h2s, true_and, hPeval, Set.mem_singleton_iff]
  · refine ⟨1, ∅, fun x ↦ ?_, Nat.zero_le _⟩
    rw [Language.slice_eq_true_iff]
    change (2 * s ≤ (List.ofFn x).length ∧ _) ↔ _
    simp only [List.length_ofFn, h2s, false_and, MonoidProgram.eval_one,
      Set.mem_empty_iff_false]

/-- **Proposition 3.7 (`\label{ptn:Closure_P(V)_essentially-V}`)**: for any non-trivial variety
of finite monoids `V` (`V ≠ MonoidVariety.trivial`) and any finite alphabet `α`,
`L(EV) ⊆ P(V)`. -/
theorem essentially_subset_prog {V : MonoidVariety} (hV : V ≠ MonoidVariety.trivial)
    (α : Type) [Finite α] :
    EssentiallyLang α V ⊆ ProgVariety α V := by
  rintro L ⟨M, _, _, φ, ⟨N, _, _, hVN, μ, hEss⟩, F, rfl⟩
  classical
  let s := φ.stabilityIndex
  have hs : 0 < s := φ.stabilityIndex_pos
  have hcl := lemma_simple_closure_P V
  let L₀ : _root_.Language α := (φ.hom ∘ FreeMonoid.ofList) ⁻¹' F
  change L₀ ∈ ProgVariety α V
  let ShortIdx := {u : BoundedWord α (2 * s - 1) // u.1 ∈ L₀}
  have _ : Finite ShortIdx := Subtype.finite
  let Triple := BlockAlphabet α s × N × BlockAlphabet α s
  have _ : Finite Triple := inferInstance
  let GoodTriple :=
    {t : Triple // ∃ u : List α, μ.evalList u = t.2.1 ∧ t.1.1 ++ u ++ t.2.2.1 ∈ L₀}
  have _ : Finite GoodTriple := Subtype.finite
  let L_triple : Triple → _root_.Language α := fun t ↦
    (⨅ i : Fin s,
      ({w : List α | ∃ h : i.val < w.length,
        w[i.val]'h = t.1.1[i.val]'(by rw [t.1.2]; exact i.isLt)} : _root_.Language α)) ⊓
    ((⨅ i : Fin s,
      ({w : List α | ∃ h : s ≤ w.length,
        w[w.length - s + i.val]'(by omega) = t.2.2.1[i.val]'(by rw [t.2.2.2]; exact i.isLt)} :
        _root_.Language α)) ⊓
      ({w : List α | 2 * s ≤ w.length ∧
        μ.evalList ((w.drop s).take (w.length - 2 * s)) = t.2.1} : _root_.Language α))
  have hL_triple_prog : ∀ t : Triple, L_triple t ∈ ProgVariety α V := fun t ↦
    hcl.2.2.2.1 α
      (progVariety_iInf fun i ↦
        progVariety_letter_at hV α i.val (t.1.1[i.val]'(by rw [t.1.2]; exact i.isLt)))
      (hcl.2.2.2.1 α
        (progVariety_iInf fun i ↦
          progVariety_letter_from_end hV α s i.val i.isLt
            (t.2.2.1[i.val]'(by rw [t.2.2.2]; exact i.isLt)))
        (progVariety_middle_stamp hVN μ s t.2.1))
  have hL_triple_mem : ∀ (t : Triple) (w : List α),
      w ∈ L_triple t ↔
        ∃ u : List α, w = t.1.1 ++ u ++ t.2.2.1 ∧ μ.evalList u = t.2.1 := fun t w ↦ by
    have hi₁ : (w ∈ (⨅ i : Fin s,
        ({w : List α | ∃ h : i.val < w.length,
          w[i.val]'h = t.1.1[i.val]'(by rw [t.1.2]; exact i.isLt)} : _root_.Language α))) ↔
        ∀ i : Fin s, ∃ h : i.val < w.length,
          w[i.val]'h = t.1.1[i.val]'(by rw [t.1.2]; exact i.isLt) := Set.mem_iInter
    have hi₂ : (w ∈ (⨅ i : Fin s,
        ({w : List α | ∃ h : s ≤ w.length,
          w[w.length - s + i.val]'(by omega) =
            t.2.2.1[i.val]'(by rw [t.2.2.2]; exact i.isLt)} : _root_.Language α))) ↔
        ∀ i : Fin s, ∃ h : s ≤ w.length,
          w[w.length - s + i.val]'(by omega) =
            t.2.2.1[i.val]'(by rw [t.2.2.2]; exact i.isLt) := Set.mem_iInter
    have hmem_def : w ∈ L_triple t ↔
        w ∈ (⨅ i : Fin s,
          ({w : List α | ∃ h : i.val < w.length,
            w[i.val]'h = t.1.1[i.val]'(by rw [t.1.2]; exact i.isLt)} : _root_.Language α)) ∧
        (w ∈ (⨅ i : Fin s,
          ({w : List α | ∃ h : s ≤ w.length,
            w[w.length - s + i.val]'(by omega) =
              t.2.2.1[i.val]'(by rw [t.2.2.2]; exact i.isLt)} : _root_.Language α)) ∧
        (2 * s ≤ w.length ∧
          μ.evalList ((w.drop s).take (w.length - 2 * s)) = t.2.1)) := Iff.rfl
    rw [hmem_def, hi₁, hi₂]
    constructor
    · rintro ⟨hpref, hsuff, hlen2s, hmid⟩
      let u := (w.drop s).take (w.length - 2 * s)
      refine ⟨u, ?_, hmid⟩
      have htake_eq : w.take s = t.1.1 := by
        refine List.ext_getElem (by simp [t.1.2]; omega) fun i hi₁' hi₂' ↦ ?_
        rw [List.getElem_take]
        obtain ⟨_, hEq_i⟩ := hpref ⟨i, by rw [← t.1.2]; exact hi₂'⟩
        exact hEq_i
      have hdrop_eq : w.drop (w.length - s) = t.2.2.1 := by
        refine List.ext_getElem (by simp [t.2.2.2]; omega) fun i hi₁' hi₂' ↦ ?_
        rw [List.getElem_drop]
        obtain ⟨_, hEq_i⟩ := hsuff ⟨i, by rw [← t.2.2.2]; exact hi₂'⟩
        exact hEq_i
      have hsplit1 : w = w.take s ++ w.drop s := (List.take_append_drop s w).symm
      have hsplit2 : w.drop s = u ++ w.drop (w.length - s) := by
        have h := (List.take_append_drop (w.length - 2 * s) (w.drop s)).symm
        rw [List.drop_drop, show s + (w.length - 2 * s) = w.length - s by omega] at h
        exact h
      rw [hsplit1, hsplit2, htake_eq, hdrop_eq, List.append_assoc]
    · rintro ⟨u, rfl, hmu⟩
      have hlen_w : (t.1.1 ++ u ++ t.2.2.1).length = s + u.length + s := by
        simp [t.1.2, t.2.2.2, Nat.add_assoc]
      refine ⟨fun i ↦ ⟨by omega, ?_⟩, fun i ↦ ⟨by omega, ?_⟩, by omega, ?_⟩
      · rw [List.getElem_append_left (by simp [t.1.2]; omega),
          List.getElem_append_left (by rw [t.1.2]; exact i.isLt)]
      · have hidx : (t.1.1 ++ u ++ t.2.2.1).length - s + i.val = (t.1.1 ++ u).length + i.val := by
          simp [t.1.2, t.2.2.2]; omega
        have hlt_w : (t.1.1 ++ u).length + i.val < (t.1.1 ++ u ++ t.2.2.1).length := by
          simp [t.1.2, t.2.2.2]; have := i.isLt; omega
        have hEq_get : (t.1.1 ++ u ++ t.2.2.1)[(t.1.1 ++ u ++ t.2.2.1).length - s + i.val]'(by
            omega) = (t.1.1 ++ u ++ t.2.2.1)[(t.1.1 ++ u).length + i.val]'hlt_w := by
          congr 1
        rw [hEq_get, List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      · have hdrop1 : (t.1.1 ++ u ++ t.2.2.1).drop s = u ++ t.2.2.1 := by
          rw [List.append_assoc, List.drop_left' t.1.2]
        rw [hdrop1, hlen_w, show s + u.length + s - 2 * s = u.length by omega, List.take_left]
        exact hmu
  have hDecomp : L₀ =
      (⨆ w : ShortIdx, ({w.1.1} : _root_.Language α)) +
        (⨆ t : GoodTriple, L_triple t.1) := by
    refine Set.ext fun w ↦ ?_
    have hi₁ : (w ∈ (⨆ x : ShortIdx, ({x.1.1} : _root_.Language α))) ↔
        ∃ x : ShortIdx, w = x.1.1 := Set.mem_iUnion
    have hi₂ : (w ∈ (⨆ t : GoodTriple, L_triple t.1)) ↔
        ∃ t : GoodTriple, w ∈ L_triple t.1 := Set.mem_iUnion
    have hadd : (w ∈ ((⨆ x : ShortIdx, ({x.1.1} : _root_.Language α)) +
        (⨆ t : GoodTriple, L_triple t.1))) ↔
        (∃ x : ShortIdx, w = x.1.1) ∨ (∃ t : GoodTriple, w ∈ L_triple t.1) :=
      (Set.mem_union _ _ _).trans (or_congr hi₁ hi₂)
    refine Iff.trans ?_ hadd.symm
    constructor
    · intro hwL
      by_cases hlt : w.length < 2 * s
      · exact Or.inl ⟨⟨⟨w, by omega⟩, hwL⟩, rfl⟩
      · have hge : 2 * s ≤ w.length := Nat.not_lt.mp hlt
        let bx : BlockAlphabet α s := ⟨w.take s, by simp; omega⟩
        let by_ : BlockAlphabet α s := ⟨w.drop (w.length - s), by simp; omega⟩
        let u := (w.drop s).take (w.length - 2 * s)
        have hw_eq : w = bx.1 ++ u ++ by_.1 := by
          have h1 : w = w.take s ++ w.drop s := (List.take_append_drop s w).symm
          have h2 : w.drop s = u ++ w.drop (w.length - s) := by
            have h := (List.take_append_drop (w.length - 2 * s) (w.drop s)).symm
            rw [List.drop_drop, show s + (w.length - 2 * s) = w.length - s by omega] at h
            exact h
          conv_lhs => rw [h1, h2]
          exact (List.append_assoc bx.1 u by_.1).symm
        let gt : GoodTriple := ⟨(bx, μ.evalList u, by_), u, rfl, hw_eq ▸ hwL⟩
        exact Or.inr ⟨gt, (hL_triple_mem gt.1 w).mpr ⟨u, hw_eq, rfl⟩⟩
    · rintro (⟨⟨_, hxL⟩, rfl⟩ | ⟨⟨t, u₀, hu₀, hL₀⟩, hwT⟩)
      · exact hxL
      · obtain ⟨u, rfl, hu⟩ := (hL_triple_mem t w).mp hwT
        have hEq_eval : φ.evalList (t.1.1 ++ u ++ t.2.2.1) =
            φ.evalList (t.1.1 ++ u₀ ++ t.2.2.1) :=
          hEss u u₀ (hu.trans hu₀.symm) t.1.1 t.2.2.1 t.1.2 t.2.2.2
        change φ.evalList (t.1.1 ++ u ++ t.2.2.1) ∈ F
        rw [hEq_eval]
        exact hL₀
  rw [hDecomp]
  exact hcl.2.2.1 α (progVariety_iSup fun w ↦ progVariety_singleton hV w.1.1)
    (progVariety_iSup fun t ↦ hL_triple_prog t.1)

/-! ### 2. Propositions 3.9 and 3.10: Tameness, `sp`-Varieties, and `L(QEV)` -/

/-- **Proposition 3.9**: every `sp`-variety of finite monoids is tame
(Section 3.3, p. 9). -/
theorem isTame_of_isSpVariety {V : MonoidVariety} (hsp : IsSpVariety V) : IsTame V := by
  intro α _ _ M _ _ φ hstab hW
  classical
  have hs1 : φ.stabilityIndex = 1 := (φ.isStable_iff_stabilityIndex_eq_one).mp hstab
  let S := φ.stableSubsemigroup
  have _ : Nonempty S := inferInstance
  have _ : Finite S := Subtype.finite
  have hmemS_letter : ∀ a : α, φ.evalList [a] ∈ S := fun a ↦ by
    rw [Stamp.mem_stableSubsemigroup_iff, hs1]
    exact ⟨[a], rfl, rfl⟩
  have hmemS_ne : ∀ {w : List α}, w ≠ [] → φ.evalList w ∈ S := by
    intro w hw
    induction w with
    | nil => exact absurd rfl hw
    | cons a rest ih =>
      rcases rest with _ | ⟨b, rest'⟩
      · exact hmemS_letter a
      · rw [← List.singleton_append, Stamp.evalList_append]
        exact S.mul_mem (hmemS_letter a) (ih (List.cons_ne_nil b rest'))
  have hrep : ∀ x : S, ∃ a : α, φ.evalList [a] = x.1 := fun x ↦ by
    have hx : x.1 ∈ φ.imageLength 1 := by
      rw [← hs1]
      exact (Stamp.mem_stableSubsemigroup_iff φ x.1).mp x.2
    rcases hx with ⟨w, hw1, hEq⟩
    rcases List.length_eq_one_iff.mp hw1 with ⟨a, rfl⟩
    exact ⟨a, hEq⟩
  let ρ : S → α := fun x ↦ Classical.choose (hrep x)
  have hρ : ∀ x : S, φ.evalList [ρ x] = x.1 := fun x ↦ Classical.choose_spec (hrep x)
  let f : _root_.Language.Hom S α := _root_.Language.Hom.lift (fun x ↦ [ρ x])
  have hf_lm : IsLmMorphism f := ⟨1, fun x ↦ by change ([ρ x] ++ []).length = 1; rfl⟩
  have hf_ne : ∀ {w : List S}, w ≠ [] → f w ≠ [] := by
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons x rest =>
      change ρ x :: f rest ≠ []
      exact List.cons_ne_nil _ _
  have hf_eval : ∀ {w : List S} (hw : w ≠ []),
      SemigroupWithOne.evalMorph S (FreeMonoid.ofList w) =
        SemigroupWithOne.coeHom S ⟨φ.evalList (f w), hmemS_ne (hf_ne hw)⟩ := by
    intro w hw
    induction w with
    | nil => exact absurd rfl hw
    | cons x rest ih =>
      rcases rest with _ | ⟨y, rest'⟩
      · have h1 : FreeMonoid.ofList [x] = FreeMonoid.of x := rfl
        rw [h1, SemigroupWithOne.evalMorph_of]
        congr 1
        ext
        change x.1 = φ.evalList ([ρ x] ++ [])
        rw [List.append_nil, hρ x]
      · have hne : y :: rest' ≠ [] := List.cons_ne_nil y rest'
        have h1 : FreeMonoid.ofList (x :: y :: rest') =
            FreeMonoid.of x * FreeMonoid.ofList (y :: rest') := rfl
        rw [h1, map_mul, SemigroupWithOne.evalMorph_of, ih hne,
          ← map_mul (SemigroupWithOne.coeHom S)]
        congr 1
        ext
        change x.1 * φ.evalList (f (y :: rest')) = φ.evalList (f ([x] ++ (y :: rest')))
        rw [_root_.Language.Hom.map_append, Stamp.evalList_append]
        have hx1 : f [x] = [ρ x] := List.append_nil [ρ x]
        rw [hx1, hρ x]
  have hWS : semigroupWordProblems S ⊆ ProgVariety S V := by
    rintro K ⟨F, rfl⟩
    let F_M : Set M := {m : M | ∃ hm : m ∈ S, SemigroupWithOne.coeHom S ⟨m, hm⟩ ∈ F}
    have hL_M : ((φ.hom ∘ FreeMonoid.ofList) ⁻¹' F_M : _root_.Language α) ∈ ProgVariety α V :=
      hW ⟨F_M, rfl⟩
    have hcl := lemma_simple_closure_P V
    have hpre : (((φ.hom ∘ FreeMonoid.ofList) ⁻¹' F_M : _root_.Language α)).preimage f ∈
        ProgVariety S V :=
      hcl.2.2.2.2.2 S α hf_lm hL_M
    rcases hpre with ⟨N₀, _, _, hVN₀, hpreN₀⟩
    refine ⟨N₀, inferInstance, inferInstance, hVN₀, progMonoid_modify_nil hpreN₀ fun w hw ↦ ?_⟩
    change SemigroupWithOne.evalMorph S (FreeMonoid.ofList w) ∈ F ↔
      ∃ hm : φ.evalList (f w) ∈ S, SemigroupWithOne.coeHom S ⟨φ.evalList (f w), hm⟩ ∈ F
    rw [hf_eval hw]
    exact ⟨fun h ↦ ⟨hmemS_ne (hf_ne hw), h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hVS1 : V.Contains (SemigroupWithOne S) := hsp S hWS
  let μ_hom : FreeMonoid α →* SemigroupWithOne S :=
    FreeMonoid.lift fun a ↦ SemigroupWithOne.coeHom S ⟨φ.evalList [a], hmemS_letter a⟩
  have hμ_ne : ∀ {w : List α} (hw : w ≠ []),
      μ_hom (FreeMonoid.ofList w) =
        SemigroupWithOne.coeHom S ⟨φ.evalList w, hmemS_ne hw⟩ := by
    intro w hw
    induction w with
    | nil => exact absurd rfl hw
    | cons a rest ih =>
      rcases rest with _ | ⟨b, rest'⟩
      · exact FreeMonoid.lift_eval_of _ a
      · have hne : b :: rest' ≠ [] := List.cons_ne_nil b rest'
        have h1 : FreeMonoid.ofList (a :: b :: rest') =
            FreeMonoid.of a * FreeMonoid.ofList (b :: rest') := rfl
        rw [h1, map_mul, FreeMonoid.lift_eval_of, ih hne,
          ← map_mul (SemigroupWithOne.coeHom S)]
        congr 1
        ext
        change φ.evalList [a] * φ.evalList (b :: rest') = φ.evalList ([a] ++ (b :: rest'))
        rw [Stamp.evalList_append]
  have hμ_surj : Function.Surjective μ_hom := fun q ↦ by
    by_cases hId : HasIdentity S
    · rcases Option.ne_none_iff_exists'.mp (q.valid hId) with ⟨s, hs⟩
      have hq : q = SemigroupWithOne.coeHom S s := SemigroupWithOne.ext hs
      rw [hq]
      refine ⟨FreeMonoid.of (ρ s), ?_⟩
      rw [FreeMonoid.lift_eval_of]
      congr 1
      ext
      exact hρ s
    · rcases q with ⟨v, hv⟩
      cases v with
      | none =>
        refine ⟨1, ?_⟩
        rw [map_one]
        exact SemigroupWithOne.ext (SemigroupWithOne.val_one_of_not_hasIdentity hId)
      | some s =>
        refine ⟨FreeMonoid.of (ρ s), ?_⟩
        rw [FreeMonoid.lift_eval_of]
        ext
        simp [hρ s]
  let μ : Stamp α (SemigroupWithOne S) := ⟨μ_hom, hμ_surj⟩
  refine ⟨SemigroupWithOne S, inferInstance, inferInstance, hVS1, μ, ?_⟩
  intro u v huv x y hx hy
  rw [hs1] at hx hy
  have hxS : φ.evalList x ∈ S := hmemS_ne (by intro h; simp [h] at hx)
  have hyS : φ.evalList y ∈ S := hmemS_ne (by intro h; simp [h] at hy)
  by_cases hId : HasIdentity S
  · let e : S := Classical.choose hId
    have he : ∀ s : S, e * s = s ∧ s * e = s := Classical.choose_spec hId
    have h1_eq : (1 : SemigroupWithOne S) = SemigroupWithOne.coeHom S e :=
      SemigroupWithOne.one_eq_coeHom_of_isIdentity he
    have hμ_all : ∀ w : List α,
        ∃ s : S, μ.evalList w = SemigroupWithOne.coeHom S s ∧
          φ.evalList x * s.1 * φ.evalList y = φ.evalList (x ++ w ++ y) := fun w ↦ by
      by_cases hw : w = []
      · subst hw
        refine ⟨e, ?_, ?_⟩
        · change μ_hom 1 = SemigroupWithOne.coeHom S e
          rw [map_one, h1_eq]
        · have hxe : φ.evalList x * e.1 = φ.evalList x :=
            congrArg Subtype.val (he ⟨φ.evalList x, hxS⟩).2
          rw [hxe, List.append_nil, Stamp.evalList_append]
      · refine ⟨⟨φ.evalList w, hmemS_ne hw⟩, hμ_ne hw, ?_⟩
        simp [Stamp.evalList_append, mul_assoc]
    obtain ⟨su, hsu₁, hsu₂⟩ := hμ_all u
    obtain ⟨sv, hsv₁, hsv₂⟩ := hμ_all v
    have hsEq : su = sv := SemigroupWithOne.coeHom_injective (hsu₁.symm.trans (huv.trans hsv₁))
    rw [← hsu₂, ← hsv₂, hsEq]
  · by_cases hu : u = []
    · subst hu
      have hv : v = [] := by
        by_contra hv
        have hbad : (μ.evalList []).val = (μ.evalList v).val :=
          congrArg SemigroupWithOne.val huv
        have h1 : (μ.evalList []).val = none := by
          change (μ_hom 1).val = none
          rw [map_one]
          exact SemigroupWithOne.val_one_of_not_hasIdentity hId
        have h2 : (μ.evalList v).val = some ⟨φ.evalList v, hmemS_ne hv⟩ := by
          change (μ_hom (FreeMonoid.ofList v)).val = _
          rw [hμ_ne hv]
          rfl
        rw [h1, h2] at hbad
        cases hbad
      subst hv
      rfl
    · have hv : v ≠ [] := by
        intro hv
        subst hv
        have hbad : (μ.evalList u).val = (μ.evalList []).val :=
          congrArg SemigroupWithOne.val huv
        have h1 : (μ.evalList u).val = some ⟨φ.evalList u, hmemS_ne hu⟩ := by
          change (μ_hom (FreeMonoid.ofList u)).val = _
          rw [hμ_ne hu]
          rfl
        have h2 : (μ.evalList []).val = none := by
          change (μ_hom 1).val = none
          rw [map_one]
          exact SemigroupWithOne.val_one_of_not_hasIdentity hId
        rw [h1, h2] at hbad
        cases hbad
      have hEqS : (⟨φ.evalList u, hmemS_ne hu⟩ : S) = ⟨φ.evalList v, hmemS_ne hv⟩ := by
        apply SemigroupWithOne.coeHom_injective
        rw [← hμ_ne hu, ← hμ_ne hv]
        exact huv
      have hEqM : φ.evalList u = φ.evalList v := congrArg Subtype.val hEqS
      simp [Stamp.evalList_append, hEqM]

/-- **Proposition 3.10 (`\label{prop-tame-quasi-essentially}`)**: a variety of finite monoids `V`
is tame if and only if `P(V) ∩ Reg ⊆ L(QEV)` over every finite alphabet `α`
(Section 3.3, p. 10). -/
theorem isTame_iff_prog_inter_reg_subset_quasi_essentially {V : MonoidVariety} :
    IsTame V ↔
      ∀ (α : Type) [Finite α], ProgVariety α V ∩ {L | L.IsRegular} ⊆ QuasiEssentiallyLang α V := by
  constructor
  · intro htame α _ L ⟨hprog, hreg⟩
    refine ⟨hreg, ?_⟩
    let _ : Finite L.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
    let η := syntacticStamp L
    let s := η.stabilityIndex
    let η' := η.stableStamp
    by_cases hα : Nonempty α
    · have _ : Nonempty α := hα
      have hcl := lemma_simple_closure_P V
      have hW' : recognizedLanguages η'.hom ⊆ ProgVariety (BlockAlphabet α s) V := by
        rintro K ⟨F, rfl⟩
        classical
        have _ : Finite F := Set.toFinite F
        have hUnion : ((η'.hom ∘ FreeMonoid.ofList) ⁻¹' F :
            _root_.Language (BlockAlphabet α s)) =
            ⨆ m : F,
              (((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {m.1.1} :
                _root_.Language α).preimage (blockFlattenHom α s)) := by
          refine Set.ext fun W ↦ ?_
          have hiSup : (W ∈ (⨆ m : F,
              (((L.homSyntacticMonoid ∘ FreeMonoid.ofList) ⁻¹' {m.1.1} :
                _root_.Language α).preimage (blockFlattenHom α s)))) ↔
              ∃ m : F, η.evalList (blockFlattenHom α s W) = m.1.1 := Set.mem_iUnion
          refine Iff.trans ?_ hiSup.symm
          change η'.evalList W ∈ F ↔ ∃ m : F, η.evalList (blockFlattenHom α s W) = m.1.1
          rw [← η.val_stableStamp_evalList W]
          exact ⟨fun h ↦ ⟨⟨η'.evalList W, h⟩, rfl⟩,
            fun ⟨⟨m, hm⟩, hEq⟩ ↦ Subtype.ext hEq ▸ hm⟩
        rw [hUnion]
        exact progVariety_iSup fun m ↦
          hcl.2.2.2.2.2 _ α (isLmMorphism_blockFlattenHom α s)
            (progVariety_preimage_homSyntacticMonoid_singleton hprog hreg m.1.1)
      exact htame (BlockAlphabet α s) η.stableSubmonoid η' η.isStable_stableStamp hW'
    · have hEmpty : IsEmpty α := not_nonempty_iff.mp hα
      have hsubSyn : Subsingleton L.SyntacticMonoid := ⟨fun q₁ q₂ ↦ by
        obtain ⟨w₁, rfl⟩ := Con.mk'_surjective q₁
        obtain ⟨w₂, rfl⟩ := Con.mk'_surjective q₂
        have hw₁ : w₁.toList = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hEmpty.false a
        have hw₂ : w₂.toList = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hEmpty.false a
        rw [FreeMonoid.toListEquiv.injective hw₁, FreeMonoid.toListEquiv.injective hw₂]⟩
      have _ : Subsingleton η.stableSubmonoid :=
        ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      let μ_triv : Stamp (BlockAlphabet α s) Unit :=
        { hom := 1, surjective := fun () ↦ ⟨1, rfl⟩ }
      exact ⟨Unit, inferInstance, inferInstance, V.contains_of_subsingleton Unit, μ_triv,
        fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
  · intro hsub α _ _ M _ _ φ hstab hW
    classical
    have hs1 : φ.stabilityIndex = 1 := (φ.isStable_iff_stabilityIndex_eq_one).mp hstab
    let toBlk : α → BlockAlphabet α 1 := fun a ↦ ⟨[a], rfl⟩
    have htoBlk_surj : Function.Surjective toBlk := fun b ↦ by
      rcases List.length_eq_one_iff.mp b.2 with ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha.symm⟩
    have hper_m : ∀ m : M, ∃ (N_m : Type) (_ : Monoid N_m) (_ : Finite N_m),
        V.Contains N_m ∧ ∃ μ_m : Stamp α N_m,
          ∀ u v : List α, μ_m.evalList u = μ_m.evalList v →
            ∀ x y : List α, x.length = 1 → y.length = 1 →
              ((φ.evalList (x ++ u ++ y) = m) ↔ (φ.evalList (x ++ v ++ y) = m)) := fun m ↦ by
      let L_m : _root_.Language α := (φ.hom ∘ FreeMonoid.ofList) ⁻¹' {m}
      have hprog_m : L_m ∈ ProgVariety α V := hW ⟨{m}, rfl⟩
      have hreg_m : L_m.IsRegular := _root_.Language.IsRegular.of_finite_monoid φ.hom {m}
      obtain ⟨_, hQEV⟩ := hsub α ⟨hprog_m, hreg_m⟩
      let _ : Finite L_m.SyntacticMonoid :=
        (_root_.Language.IsRegular.iff_finite_syntacticMonoid L_m).mp hreg_m
      let η_m := syntacticStamp L_m
      have hfactor : ∀ u v : List α, φ.evalList u = φ.evalList v →
          η_m.evalList u = η_m.evalList v := fun u v huv ↦ by
        change L_m.homSyntacticMonoid (FreeMonoid.ofList u) =
          L_m.homSyntacticMonoid (FreeMonoid.ofList v)
        rw [_root_.Language.homSyntacticMonoid_iff_myhillCongruence]
        intro x y
        change φ.evalList (x ++ u ++ y) = m ↔ φ.evalList (x ++ v ++ y) = m
        simp only [Stamp.evalList_append, huv]
      have hstab_m : η_m.IsStable := by
        ext q
        rw [Stamp.mem_imageLength_iff, Stamp.mem_imageLength_iff]
        constructor
        · rintro ⟨w, hw2, rfl⟩
          have hmem : φ.evalList w ∈ φ.imageLength 2 := ⟨w, hw2, rfl⟩
          rw [hstab] at hmem
          rcases hmem with ⟨z, hz1, hzEq⟩
          exact ⟨z, hz1, hfactor z w hzEq⟩
        · rintro ⟨z, hz1, rfl⟩
          have hmem : φ.evalList z ∈ φ.imageLength 1 := ⟨z, hz1, rfl⟩
          rw [← hstab] at hmem
          rcases hmem with ⟨w, hw2, hwEq⟩
          exact ⟨w, hw2, hfactor w z hwEq⟩
      have hs1_m : η_m.stabilityIndex = 1 := (η_m.isStable_iff_stabilityIndex_eq_one).mp hstab_m
      rcases hQEV with ⟨N_m, instM_m, instF_m, hVN_m, μ'_m, hEss_m⟩
      let castBlk : BlockAlphabet α 1 → BlockAlphabet α η_m.stabilityIndex :=
        fun b ↦ ⟨b.1, b.2.trans hs1_m.symm⟩
      have hcastBlk_surj : Function.Surjective castBlk := fun b ↦
        ⟨⟨b.1, b.2.trans hs1_m⟩, rfl⟩
      let mapHom : FreeMonoid α →* FreeMonoid (BlockAlphabet α η_m.stabilityIndex) :=
        FreeMonoid.map (castBlk ∘ toBlk)
      have hmapHom_surj : Function.Surjective mapHom := fun W ↦ by
        rcases W with ⟨L⟩
        obtain ⟨w, hw⟩ := List.map_surjective_iff.mpr (hcastBlk_surj.comp htoBlk_surj) L
        refine ⟨FreeMonoid.ofList w, ?_⟩
        simpa [mapHom, FreeMonoid.ofList_map] using congrArg FreeMonoid.ofList hw
      let μ_m : Stamp α N_m :=
        { hom := μ'_m.hom.comp mapHom
          surjective := μ'_m.surjective.comp hmapHom_surj }
      have hstab'_1 : η_m.stableStamp.stabilityIndex = 1 :=
        (η_m.stableStamp.isStable_iff_stabilityIndex_eq_one).mp η_m.isStable_stableStamp
      have hflat_cast : ∀ w : List α,
          blockFlattenHom α η_m.stabilityIndex (w.map (castBlk ∘ toBlk)) = w := fun w ↦ by
        induction w with
        | nil => exact _root_.Language.Hom.map_nil _
        | cons a w ih =>
          rw [List.map_cons, ← List.singleton_append, _root_.Language.Hom.map_append,
            blockFlattenHom_singleton, ih]
          rfl
      refine ⟨N_m, instM_m, instF_m, hVN_m, μ_m, fun u v huv x y hx hy ↦ ?_⟩
      have hμ_m_eval : ∀ w : List α,
          μ_m.evalList w = μ'_m.evalList (w.map (castBlk ∘ toBlk)) := fun w ↦ by
        induction w with
        | nil => simp
        | cons a w ih =>
          rw [← List.singleton_append, Stamp.evalList_append, List.map_append,
            Stamp.evalList_append, ih]
          rfl
      have huv' : μ'_m.evalList (u.map (castBlk ∘ toBlk)) =
          μ'_m.evalList (v.map (castBlk ∘ toBlk)) := by
        rwa [← hμ_m_eval u, ← hμ_m_eval v]
      have hEq' := hEss_m (u.map (castBlk ∘ toBlk)) (v.map (castBlk ∘ toBlk)) huv'
        (x.map (castBlk ∘ toBlk)) (y.map (castBlk ∘ toBlk))
        (by rw [List.length_map, hx, hstab'_1]) (by rw [List.length_map, hy, hstab'_1])
      have hval := congrArg Subtype.val hEq'
      rw [η_m.val_stableStamp_evalList, η_m.val_stableStamp_evalList] at hval
      rw [← List.map_append, ← List.map_append, hflat_cast, ← List.map_append, ← List.map_append,
        hflat_cast] at hval
      have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp hval) [] []
      simp only [List.nil_append, List.append_nil] at hmy
      exact hmy
    let N_fam : M → Type := fun m ↦ Classical.choose (hper_m m)
    let _ : ∀ m : M, Monoid (N_fam m) := fun m ↦
      Classical.choose (Classical.choose_spec (hper_m m))
    let _ : ∀ m : M, Finite (N_fam m) := fun m ↦
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hper_m m)))
    have hVN_fam : ∀ m : M, V.Contains (N_fam m) := fun m ↦
      (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hper_m m)))).1
    let μ_fam : ∀ m : M, Stamp α (N_fam m) := fun m ↦
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hper_m m)))).2
    have hμ_fam_spec : ∀ (m : M) (u v : List α),
        (μ_fam m).evalList u = (μ_fam m).evalList v →
        ∀ x y : List α, x.length = 1 → y.length = 1 →
          ((φ.evalList (x ++ u ++ y) = m) ↔ (φ.evalList (x ++ v ++ y) = m)) := fun m ↦
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hper_m m)))).2)
    let P := ∀ m : M, N_fam m
    have hVP : V.Contains P := V.contains_pi hVN_fam
    let rawHom : FreeMonoid α →* P :=
      FreeMonoid.lift fun a m ↦ (μ_fam m).hom (FreeMonoid.of a)
    have hrawHom_apply : ∀ (w : List α) (m : M),
        rawHom (FreeMonoid.ofList w) m = (μ_fam m).evalList w := by
      intro w m
      induction w with
      | nil =>
        change rawHom 1 m = (μ_fam m).hom 1
        rw [map_one, map_one]
        rfl
      | cons a w ih =>
        have h1 : FreeMonoid.ofList (a :: w) = FreeMonoid.of a * FreeMonoid.ofList w := rfl
        change rawHom (FreeMonoid.ofList (a :: w)) m = (μ_fam m).hom (FreeMonoid.ofList (a :: w))
        rw [h1, map_mul, map_mul, Pi.mul_apply, FreeMonoid.lift_eval_of, ih]
        rfl
    let U : Submonoid P :=
      { carrier := Set.range rawHom
        one_mem' := ⟨1, map_one rawHom⟩
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul rawHom a b⟩ }
    have _ : Finite U := Subtype.finite
    have hVU : V.Contains U :=
      V.contains_of_divides hVP (MonoidDivides.of_injective U.subtype Subtype.coe_injective)
    let rawRestrict : FreeMonoid α →* U :=
      { toFun := fun x ↦ ⟨rawHom x, x, rfl⟩
        map_one' := Subtype.ext (map_one rawHom)
        map_mul' := fun x y ↦ Subtype.ext (map_mul rawHom x y) }
    have hrawRestrict_surj : Function.Surjective rawRestrict := by
      rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
    let μ : Stamp α U := ⟨rawRestrict, hrawRestrict_surj⟩
    refine ⟨U, inferInstance, inferInstance, hVU, μ, fun u v huv x y hx hy ↦ ?_⟩
    rw [hs1] at hx hy
    let m₀ := φ.evalList (x ++ u ++ y)
    have huv_m₀ : (μ_fam m₀).evalList u = (μ_fam m₀).evalList v := by
      have h1 := congrFun (congrArg Subtype.val huv) m₀
      simpa [μ, rawRestrict, hrawHom_apply] using h1
    exact ((hμ_fam_spec m₀ u v huv_m₀ x y hx hy).mp rfl).symm

end Papers.arxiv_2101_07495
