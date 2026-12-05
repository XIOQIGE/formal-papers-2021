module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2106_06864.PathExistence
import Mathlib.Tactic

/-!
# Distinct Reflection Vector Counts for Three Plates

This module formalizes the second part of Section 5 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating
Words"* (`arXiv:2106.06864v1`), under standard Lean axioms.

Using the even-weight and odd-weight path-existence characterizations established in
`Papers.arxiv_2106_06864.PathExistence`, we derive closed-form formulas for the number `b³_m`
of distinct reflection vectors of total weight `m` on three parallel glass plates, together with
non-degenerate intended-domain witnesses.

## Main declarations

* `Papers.arxiv_2106_06864.distinctVecCount_three_even`,
  `Papers.arxiv_2106_06864.distinctVecCount_three_odd`,
  `Papers.arxiv_2106_06864.distinctVecCount_three_zero`,
  `Papers.arxiv_2106_06864.distinctVecCount_three_one`: closed-form formulas for `b³_{2n}` and
  `b³_{2n+1}` (`n ≥ 1`) as well as base values `b³_0 = 1` and `b³_1 = 2`.
* `Papers.arxiv_2106_06864.intended_domain_nonvacuity_witness`: non-degenerate witnesses on
  `3` and `4` glass plates with strictly positive reflection counts at every plate.

## Source correspondence

* Section 5, Theorem 5.6: `distinctVecCount_three_even`, `distinctVecCount_three_odd`,
  `distinctVecCount_three_zero`, `distinctVecCount_three_one`.
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Closed-Form Counts `b³_{2n}` and `b³_{2n+1}` of Distinct Reflection Vectors -/

private def trianglePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.1 + p.2 ≤ n

private lemma mem_trianglePairs_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ trianglePairs n ↔ p.1 + p.2 ≤ n := by
  simp only [trianglePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma card_trianglePairs {n : ℕ} (hn : 1 ≤ n) :
    (trianglePairs n).card = Nat.choose (n + 2) 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    let diag : Finset (ℕ × ℕ) :=
      (Finset.range (m + 2)).image fun c₁ ↦ (c₁, m + 1 - c₁)
    have hpart : trianglePairs (m + 1) = trianglePairs m ∪ diag := by
      ext ⟨c₁, c₂⟩
      simp only [Finset.mem_union, mem_trianglePairs_iff, diag, Finset.mem_image,
        Finset.mem_range]
      constructor
      · intro hle
        by_cases hlt : c₁ + c₂ ≤ m
        · exact Or.inl hlt
        · exact Or.inr ⟨c₁, by omega, Prod.mk.injEq _ _ _ _ |>.mpr ⟨rfl, by omega⟩⟩
      · rintro (hle | ⟨x, hx, heq⟩)
        · omega
        · cases heq; omega
    have hdisj : Disjoint (trianglePairs m) diag := by
      rw [Finset.disjoint_left]
      rintro ⟨c₁, c₂⟩ h1 h2
      rw [mem_trianglePairs_iff] at h1
      simp only [diag, Finset.mem_image, Finset.mem_range] at h2
      rcases h2 with ⟨x, hx, heq⟩
      cases heq
      omega
    have hcard_diag : diag.card = m + 2 := by
      rw [Finset.card_image_of_injective _ (fun x y h ↦ congr_arg Prod.fst h), Finset.card_range]
    rw [hpart, Finset.card_union_of_disjoint hdisj, ih, hcard_diag]
    have hstep :
        Nat.choose (m + 1 + 2) 2 = Nat.choose (m + 2) 1 + Nat.choose (m + 2) 2 :=
      Nat.choose_succ_succ (m + 2) 1
    rw [Nat.choose_one_right] at hstep
    omega

private lemma nonneg_of_correspondsToVec {n : ℕ} {P : GlassPath n} {v : Fin n → ℤ}
    (hP : P.CorrespondsToVec v) (k : Fin n) : 0 ≤ v k := by
  rcases (GlassPath.correspondsToVec_iff P v).mp hP with ⟨_, rfl⟩
  exact P.reflectionVec_nonneg k

private lemma mem_even_distinctVec_iff (n : ℕ) (v : Fin 3 → ℤ) :
    ((∃ P : GlassPath 3, P.CorrespondsToVec v) ∧ ∑ k, v k = ((2 * n : ℕ) : ℤ)) ↔
      (0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 ≤ (n : ℤ) ∧ v 1 ≤ (n : ℤ) ∧
        (n : ℤ) ≤ v 0 + v 1 ∧ v 2 = 2 * (n : ℤ) - v 0 - v 1) := by
  rw [Fin.sum_univ_three]
  constructor
  · rintro ⟨⟨P, hP⟩, hsum⟩
    have hv0 := nonneg_of_correspondsToVec hP 0
    have hv1 := nonneg_of_correspondsToVec hP 1
    have hv2 := nonneg_of_correspondsToVec hP 2
    have hev : Even (v 0 + v 1 + v 2) := ⟨(n : ℤ), by push_cast at hsum; omega⟩
    have hP' : P.CorrespondsToVec (![v 0, v 1, v 2] : Fin 3 → ℤ) := by rwa [← vec3_eq v]
    have htri := (exists_path_three_even_iff hv0 hv1 hv2 hev).mp ⟨P, hP'⟩
    push_cast at hsum
    omega
  · rintro ⟨hv0, hv1, hle0, hle1, hge, hv2_eq⟩
    have hv2 : 0 ≤ v 2 := by omega
    have hev : Even (v 0 + v 1 + v 2) := ⟨(n : ℤ), by omega⟩
    rcases (exists_path_three_even_iff hv0 hv1 hv2 hev).mpr (by omega) with ⟨P, hP⟩
    rw [← vec3_eq v] at hP
    exact ⟨⟨P, hP⟩, by push_cast; omega⟩

/-- Base value `b³_0 = 1`: the zero vector is the unique reflection vector of weight `0`. -/
theorem distinctVecCount_three_zero : distinctVecCount 3 0 = 1 := by
  rw [distinctVecCount_def]
  have _ : Unique {v : Fin 3 → ℤ //
      (∃ P : GlassPath 3, P.CorrespondsToVec v) ∧ ∑ k, v k = ((0 : ℕ) : ℤ)} :=
    { default := ⟨0, ⟨GlassPath.empty 3, by
          rw [GlassPath.correspondsToVec_iff]
          exact ⟨GlassPath.startsAtFirstPlate_empty 3, GlassPath.reflectionVec_empty 3⟩⟩, by simp⟩
      uniq := fun ⟨v, ⟨P, hP⟩, hsum⟩ ↦ by
        apply Subtype.ext
        have hv0 := nonneg_of_correspondsToVec hP 0
        have hv1 := nonneg_of_correspondsToVec hP 1
        have hv2 := nonneg_of_correspondsToVec hP 2
        rw [Fin.sum_univ_three] at hsum
        ext k; fin_cases k <;> simp <;> omega }
  exact Nat.card_unique

/-- Base value `b³_1 = 2`: the weight-`1` reflection vectors realized by paths starting at the
first plate are `![0, 1, 0]` and `![0, 0, 1]`. -/
theorem distinctVecCount_three_one : distinctVecCount 3 1 = 2 := by
  rw [distinctVecCount_def]
  let S : Finset (Fin 3 → ℤ) := {![0, 1, 0], ![0, 0, 1]}
  have e : {v : Fin 3 → ℤ //
      (∃ P : GlassPath 3, P.CorrespondsToVec v) ∧ ∑ k, v k = ((1 : ℕ) : ℤ)} ≃
      {v : Fin 3 → ℤ // v ∈ S} :=
    Equiv.subtypeEquivRight fun v ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rw [Fin.sum_univ_three]
      constructor
      · rintro ⟨⟨P, hP⟩, hsum⟩
        have hv0 := nonneg_of_correspondsToVec hP 0
        have hv1 := nonneg_of_correspondsToVec hP 1
        have hv2 := nonneg_of_correspondsToVec hP 2
        have hodd : Odd (v 0 + v 1 + v 2) := ⟨0, by omega⟩
        have hP' : P.CorrespondsToVec (![v 0, v 1, v 2] : Fin 3 → ℤ) := by rwa [← vec3_eq v]
        rcases (exists_path_three_odd_iff hv0 hv1 hv2 hodd).mp ⟨P, hP'⟩ with
          htri | ⟨α, hα, hvec⟩ | h3
        · omega
        · left
          have h0 := congr_fun hvec 0
          have h1 := congr_fun hvec 1
          have h2 := congr_fun hvec 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
          ext k; fin_cases k <;> simp <;> omega
        · right
          ext k; fin_cases k <;> simp <;> omega
      · rintro (rfl | rfl)
        · refine ⟨⟨GlassPath.singleton 1, ?_⟩, by decide⟩
          rw [GlassPath.correspondsToVec_iff]
          refine ⟨by simp, ?_⟩
          ext k; fin_cases k <;> simp
        · refine ⟨⟨GlassPath.singleton 2, ?_⟩, by decide⟩
          rw [GlassPath.correspondsToVec_iff]
          refine ⟨by simp, ?_⟩
          ext k; fin_cases k <;> simp
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- Closed-form formula for the even-weight distinct vector count on `3` glass plates:
for every `n ≥ 1`, `b³_{2n} = C(n + 2, 2)`. -/
theorem distinctVecCount_three_even {n : ℕ} (hn : 1 ≤ n) :
    distinctVecCount 3 (2 * n) = Nat.choose (n + 2) 2 := by
  rw [distinctVecCount_def]
  have e : {v : Fin 3 → ℤ //
      (∃ P : GlassPath 3, P.CorrespondsToVec v) ∧ ∑ k, v k = ((2 * n : ℕ) : ℤ)} ≃
      {p : ℕ × ℕ // p ∈ trianglePairs n} :=
    { toFun := fun ⟨v, hv⟩ ↦
        have hm := (mem_even_distinctVec_iff n v).mp hv
        ⟨(((n : ℤ) - v 0).toNat, ((n : ℤ) - v 1).toNat), by
          rw [mem_trianglePairs_iff]; dsimp; omega⟩
      invFun := fun ⟨⟨c₁, c₂⟩, hp⟩ ↦
        have hle : c₁ + c₂ ≤ n := mem_trianglePairs_iff.mp hp
        ⟨![(n : ℤ) - (c₁ : ℤ), (n : ℤ) - (c₂ : ℤ), (c₁ : ℤ) + (c₂ : ℤ)], by
          rw [mem_even_distinctVec_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        have hm := (mem_even_distinctVec_iff n v).mp hv
        apply Subtype.ext
        ext k
        fin_cases k <;> simp <;> omega
      right_inv := fun ⟨⟨c₁, c₂⟩, _⟩ ↦ by
        apply Subtype.ext
        ext <;> simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_trianglePairs hn

private lemma mem_odd_distinctVec_iff (n : ℕ) (v : Fin 3 → ℤ) :
    ((∃ P : GlassPath 3, P.CorrespondsToVec v) ∧ ∑ k, v k = ((2 * n + 1 : ℕ) : ℤ)) ↔
      v = ![(n : ℤ), (n : ℤ) + 1, 0] ∨
        (0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 ≤ (n : ℤ) ∧ v 1 ≤ (n : ℤ) ∧
          (n : ℤ) ≤ v 0 + v 1 ∧ v 2 = 2 * (n : ℤ) + 1 - v 0 - v 1) := by
  rw [Fin.sum_univ_three]
  constructor
  · rintro ⟨⟨P, hP⟩, hsum⟩
    have hv0 := nonneg_of_correspondsToVec hP 0
    have hv1 := nonneg_of_correspondsToVec hP 1
    have hv2 := nonneg_of_correspondsToVec hP 2
    push_cast at hsum
    have hodd : Odd (v 0 + v 1 + v 2) := ⟨(n : ℤ), by omega⟩
    have hP' : P.CorrespondsToVec (![v 0, v 1, v 2] : Fin 3 → ℤ) := by rwa [← vec3_eq v]
    rcases (exists_path_three_odd_iff hv0 hv1 hv2 hodd).mp ⟨P, hP'⟩ with
      htri | ⟨α, hα, hvec⟩ | h3
    · exact Or.inr (by omega)
    · left
      have h0 := congr_fun hvec 0
      have h1 := congr_fun hvec 1
      have h2 := congr_fun hvec 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      ext k; fin_cases k <;> simp <;> omega
    · exact Or.inr (by omega)
  · rintro (rfl | ⟨hv0, hv1, hle0, hle1, hge, hv2_eq⟩)
    · refine ⟨?_, by simp; ring⟩
      rcases exists_path_three_branch_two n with ⟨P, hP⟩
      exact ⟨P, hP⟩
    · have hv2 : 0 ≤ v 2 := by omega
      have hodd : Odd (v 0 + v 1 + v 2) := ⟨(n : ℤ), by omega⟩
      have hcond : (v 0 + v 1 ≥ v 2 ∧ v 1 + v 2 ≥ v 0 ∧ v 2 + v 0 ≥ v 1) ∨
          (∃ α : ℤ, 0 ≤ α ∧ (![v 0, v 1, v 2] : Fin 3 → ℤ) = ![α, α + 1, 0]) ∨
          v 0 + v 1 + 1 = v 2 := by
        by_cases heq : v 0 + v 1 = (n : ℤ)
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl (by omega)
      rcases (exists_path_three_odd_iff hv0 hv1 hv2 hodd).mpr hcond with ⟨P, hP⟩
      rw [← vec3_eq v] at hP
      exact ⟨⟨P, hP⟩, by push_cast; omega⟩

/-- Closed-form formula for the odd-weight distinct vector count on `3` glass plates:
for every `n ≥ 1`, `b³_{2n+1} = C(n + 2, 2) + 1`. -/
theorem distinctVecCount_three_odd {n : ℕ} (hn : 1 ≤ n) :
    distinctVecCount 3 (2 * n + 1) = Nat.choose (n + 2) 2 + 1 := by
  classical
  rw [distinctVecCount_def]
  have e : {v : Fin 3 → ℤ //
      (∃ P : GlassPath 3, P.CorrespondsToVec v) ∧ ∑ k, v k = ((2 * n + 1 : ℕ) : ℤ)} ≃
      Option {p : ℕ × ℕ // p ∈ trianglePairs n} :=
    { toFun := fun ⟨v, hv⟩ ↦
        if hv2 : v 2 = 0 then none
        else
          some ⟨(((n : ℤ) - v 0).toNat, ((n : ℤ) - v 1).toNat), by
            rcases (mem_odd_distinctVec_iff n v).mp hv with rfl | hm
            · simp at hv2
            · rw [mem_trianglePairs_iff]; dsimp; omega⟩
      invFun := fun o ↦
        match o with
        | none =>
          ⟨![(n : ℤ), (n : ℤ) + 1, 0],
            (mem_odd_distinctVec_iff n _).mpr (Or.inl rfl)⟩
        | some ⟨⟨c₁, c₂⟩, hp⟩ =>
          have hle : c₁ + c₂ ≤ n := mem_trianglePairs_iff.mp hp
          ⟨![(n : ℤ) - (c₁ : ℤ), (n : ℤ) - (c₂ : ℤ), (c₁ : ℤ) + (c₂ : ℤ) + 1], by
            rw [mem_odd_distinctVec_iff]
            right
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            omega⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases (mem_odd_distinctVec_iff n v).mp hv with rfl | hm
        · simp
        · have hv2_ne : v 2 ≠ 0 := by omega
          simp only [hv2_ne, ↓reduceDIte]
          apply Subtype.ext
          ext k
          fin_cases k <;> simp <;> omega
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some p =>
          rcases p with ⟨⟨c₁, c₂⟩, _⟩
          have hne : ((c₁ : ℤ) + (c₂ : ℤ) + 1) ≠ 0 := by omega
          simp only [Matrix.cons_val, hne, ↓reduceDIte, Option.some.injEq]
          apply Subtype.ext
          ext <;> simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
  rw [card_trianglePairs hn]

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate intended-domain witness across `n = 3` (both even length `6` and odd length `7`)
and `n = 4` (length `6` via `connectPaths`), where every plate is visited strictly positively and
all theorem hypotheses and conclusions are simultaneously inhabited. -/
theorem intended_domain_nonvacuity_witness :
    (∃ P₃e : GlassPath 3,
      P₃e.length = 6 ∧
      (∀ k : Fin 3, 0 < P₃e.reflectionVec k) ∧
      P₃e.CorrespondsToVec (![2, 2, 2] : Fin 3 → ℤ) ∧
      distinctVecCount 3 6 = 10) ∧
    (∃ P₃o : GlassPath 3,
      P₃o.length = 7 ∧
      (∀ k : Fin 3, 0 < P₃o.reflectionVec k) ∧
      P₃o.CorrespondsToVec (![2, 2, 3] : Fin 3 → ℤ) ∧
      distinctVecCount 3 7 = 11) ∧
    (∃ P₄ : GlassPath 4,
      P₄.length = 6 ∧
      (∀ k : Fin 4, 0 < P₄.reflectionVec k) ∧
      P₄.CorrespondsToVec (![2, 1, 1, 2] : Fin 4 → ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · let P₃e := connectPaths path21 (connectPaths path32 path31 connectable_path32_path31)
      (by
        rw [connectable_iff]
        simp only [path21_plates, path32_plates, path31_plates, connectPaths_plates,
          List.cons_append, List.nil_append]
        decide)
    have hplates : P₃e.plates = [1, 0, 2, 1, 2, 0] := by simp [P₃e]
    have hvec : P₃e.reflectionVec = (![2, 2, 2] : Fin 3 → ℤ) := by
      ext k
      rw [GlassPath.reflectionVec_apply, hplates]
      fin_cases k <;> decide
    refine ⟨P₃e, by simp [P₃e], ?_, ?_, ?_⟩
    · intro k; rw [hvec]; fin_cases k <;> decide
    · rw [GlassPath.correspondsToVec_iff]
      refine ⟨?_, hvec⟩
      rw [GlassPath.startsAtFirstPlate_def, hplates]
      decide
    · have h6 := distinctVecCount_three_even (n := 3) (by decide)
      norm_num at h6
      exact h6
  · let P₃o : GlassPath 3 := pathOfWord [1, 0, 2, 1, 2, 0, 2] (by decide)
    have hplates : P₃o.plates = [1, 0, 2, 1, 2, 0, 2] := by simp [P₃o]
    have hvec : P₃o.reflectionVec = (![2, 2, 3] : Fin 3 → ℤ) := by
      ext k
      rw [GlassPath.reflectionVec_apply, hplates]
      fin_cases k <;> decide
    refine ⟨P₃o, by simp [P₃o], ?_, ?_, ?_⟩
    · intro k; rw [hvec]; fin_cases k <;> decide
    · rw [GlassPath.correspondsToVec_iff]
      refine ⟨?_, hvec⟩
      rw [GlassPath.startsAtFirstPlate_def, hplates]
      decide
    · have h7 := distinctVecCount_three_odd (n := 3) (by decide)
      norm_num at h7
      exact h7
  · let Q₁ : GlassPath 4 := pathOfWord [2, 0] (by decide)
    let Q₂ : GlassPath 4 := pathOfWord [3, 1, 3, 0] (by decide)
    let P₄ : GlassPath 4 := connectPaths Q₁ Q₂
      (by
        rw [connectable_iff]
        simp only [Q₁, Q₂, pathOfWord_plates, List.cons_append, List.nil_append]
        decide)
    have hplates : P₄.plates = [2, 0, 3, 1, 3, 0] := by simp [P₄, Q₁, Q₂]
    have hvec : P₄.reflectionVec = (![2, 1, 1, 2] : Fin 4 → ℤ) := by
      ext k
      rw [GlassPath.reflectionVec_apply, hplates]
      fin_cases k <;> decide
    refine ⟨P₄, by simp [P₄, Q₁, Q₂], ?_, ?_⟩
    · intro k; rw [hvec]; fin_cases k <;> decide
    · rw [GlassPath.correspondsToVec_iff]
      refine ⟨?_, hvec⟩
      rw [GlassPath.startsAtFirstPlate_def, hplates]
      decide

end Papers.arxiv_2106_06864
