module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02608.LehmanSearch
public import Papers.arxiv_2102_02608.ErrorErasureReduction

/-!
# The Lehman–Lehman Separation on $G_{3,2}$ and Error-Code Nonlinear Advantage

This module formalizes Proposition 3 (`\label{prop:gap}`) and Corollary 2 (Section
`\label{sec:connection}`) from Gonen, Langberg, and Sprintson, *Minimizing the alphabet size in
codes with restricted error sets*, establishing the separation between linear and nonlinear minimum
alphabet sizes on $G_{3,2}$ ($q_{2,\mathrm{lin}}(G_{3,2}) = [\chi_2(G_{3,2}) - 1]_{\mathrm{pp}} = 5
> 3 \ge q_2(G_{3,2})$) and transporting it via Theorem 2 to error-correcting hypergraphs
($p_{2,\mathrm{lin}}(G) = 5$ and $p_2(G) = 3$).

## Main declarations

* `Papers.«arxiv-2102.02608».kChromaticNumber_extremalHypergraph_three_two_le`:
  $\chi_2(G_{3,2}) \le 6$.
* `Papers.«arxiv-2102.02608».erasureMinAlphabet_extremalHypergraph_three_two`:
  $q_2(G_{3,2}) = 3$.
* `Papers.«arxiv-2102.02608».exists_adjacent_extremalHypergraph_three_two`:
  every vertex of $G_{3,2}$ lies in at least one 2-edge.
* `Papers.«arxiv-2102.02608».five_le_linearErasureMinAlphabet_of_six_le_strongChromaticNumber`:
  projective-line strong coloring bound $\chi(G_{3,2}) \le q_{2,\mathrm{lin}}(G_{3,2}) + 1$.
* `Papers.«arxiv-2102.02608».kChromaticNumber_extremalHypergraph_three_two`:
  the Lehman–Lehman identity $\chi_2(G_{3,2}) = 6$.
* `Papers.«arxiv-2102.02608».propositionThree_lehmanGap`:
  $q_{2,\mathrm{lin}}(G_{3,2}) = [\chi_2(G_{3,2}) - 1]_{\mathrm{pp}} = 5 > 3 \ge q_2(G_{3,2})$.
* `Papers.«arxiv-2102.02608».corollaryTwo_nonlinear_outperforms_linear`:
  existence of a finite hypergraph $G$ with $p_{2,\mathrm{lin}}(G) = 5$ and $p_2(G) = 3$.

## Source correspondence

* `CodedCooperative31.tex`:
  `\label{prop:gap}` (`kChromaticNumber_extremalHypergraph_three_two`,
  `erasureMinAlphabet_extremalHypergraph_three_two`, `propositionThree_lehmanGap`),
  Section `\label{sec:connection}` lines 787–790 (`corollaryTwo_nonlinear_outperforms_linear`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02608

open Hypergraph

section BasicProperties

/-- Upper bound $\chi_2(G_{3,2}) \le 6$ from the extremal strong chromatic upper bound. -/
theorem kChromaticNumber_extremalHypergraph_three_two_le :
    kChromaticNumber (extremalHypergraph 3 2) 2 ≤ 6 := by
  have hp3 : IsPrimePow 3 := (by decide : Nat.Prime 3).isPrimePow
  have hle := strongChromaticNumber_extremalHypergraph_le hp3 (by decide : 2 ≤ 2)
  have hchoose : (3 ^ (2 - 1) + 1).choose (3 ^ (2 - 2) + 1) = 6 := by decide
  rw [hchoose] at hle
  rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform (extremalHypergraph_isUniform 3 2),
    ← natCast_strongChromaticNumber, show (6 : ℕ∞) = ((6 : ℕ) : ℕ∞) from rfl]
  exact Nat.cast_le.mpr hle


private def gridEquiv : Fin 3 × Fin 3 ≃ Fin (3 ^ 2) :=
  (finProdFinEquiv).trans (finCongr (by decide))

private def linVert0 : Fin (3 ^ 2) → Fin 3 := fun i ↦ (gridEquiv.symm i).1
private def linVert1 : Fin (3 ^ 2) → Fin 3 := fun i ↦ (gridEquiv.symm i).2
private def linVert2 : Fin (3 ^ 2) → Fin 3 :=
  fun i ↦ (gridEquiv.symm i).1 + (gridEquiv.symm i).2
private def linVert3 : Fin (3 ^ 2) → Fin 3 :=
  fun i ↦ (gridEquiv.symm i).1 + 2 * (gridEquiv.symm i).2

private lemma linVert_balanced_and_clique :
    isBalancedVec 3 2 linVert0 ∧ isBalancedVec 3 2 linVert1 ∧
    isBalancedVec 3 2 linVert2 ∧ isBalancedVec 3 2 linVert3 ∧
    AreAdjacentThreeTwo linVert0 linVert1 ∧ AreAdjacentThreeTwo linVert0 linVert2 ∧
    AreAdjacentThreeTwo linVert0 linVert3 ∧ AreAdjacentThreeTwo linVert1 linVert2 ∧
    AreAdjacentThreeTwo linVert1 linVert3 ∧ AreAdjacentThreeTwo linVert2 linVert3 := by
  have hbal : ∀ (f : Fin 3 × Fin 3 → Fin 3),
      (∀ j : Fin 3, (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ f p = j).card = 3) →
      isBalancedVec 3 2 (fun i ↦ f (gridEquiv.symm i)) := by
    intro f hf j
    have hset : {i : Fin (3 ^ 2) | f (gridEquiv.symm i) = j} =
        gridEquiv '' {p : Fin 3 × Fin 3 | f p = j} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h ↦ ⟨gridEquiv.symm i, h, gridEquiv.apply_symm_apply i⟩,
        fun ⟨p, hp, hpi⟩ ↦ by rw [← hpi, gridEquiv.symm_apply_apply]; exact hp⟩
    rw [hset, Set.ncard_image_of_injective _ gridEquiv.injective]
    have hcoe : ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ f p = j : Finset _) :
        Set (Fin 3 × Fin 3)) = {p : Fin 3 × Fin 3 | f p = j} := by
      ext p; simp
    rw [← hcoe, Set.ncard_coe_finset]
    exact (hf j).trans (by decide)
  have hadj : ∀ (f g : Fin 3 × Fin 3 → Fin 3),
      Function.Surjective (fun p : Fin 3 × Fin 3 ↦ (f p, g p)) →
      AreAdjacentThreeTwo (fun i ↦ f (gridEquiv.symm i)) (fun i ↦ g (gridEquiv.symm i)) := by
    intro f g hfg
    rw [areAdjacentThreeTwo_iff_surjective]
    intro ab; obtain ⟨p, hp⟩ := hfg ab
    exact ⟨gridEquiv p, by simpa [gridEquiv.symm_apply_apply] using hp⟩
  refine ⟨hbal (fun p ↦ p.1) (by decide), hbal (fun p ↦ p.2) (by decide),
    hbal (fun p ↦ p.1 + p.2) (by decide), hbal (fun p ↦ p.1 + 2 * p.2) (by decide),
    hadj (fun p ↦ p.1) (fun p ↦ p.2) (by decide),
    hadj (fun p ↦ p.1) (fun p ↦ p.1 + p.2) (by decide),
    hadj (fun p ↦ p.1) (fun p ↦ p.1 + 2 * p.2) (by decide),
    hadj (fun p ↦ p.2) (fun p ↦ p.1 + p.2) (by decide),
    hadj (fun p ↦ p.2) (fun p ↦ p.1 + 2 * p.2) (by decide),
    hadj (fun p ↦ p.1 + p.2) (fun p ↦ p.1 + 2 * p.2) (by decide)⟩

private lemma bool_four_pigeonhole (a0 a1 a2 a3 b0 b1 b2 b3 : Bool)
    (ha01 : (!(a0 && a1)) = true) (ha02 : (!(a0 && a2)) = true) (ha03 : (!(a0 && a3)) = true)
    (ha12 : (!(a1 && a2)) = true) (ha13 : (!(a1 && a3)) = true) (ha23 : (!(a2 && a3)) = true)
    (hb01 : (!(b0 && b1)) = true) (hb02 : (!(b0 && b2)) = true) (hb03 : (!(b0 && b3)) = true)
    (hb12 : (!(b1 && b2)) = true) (hb13 : (!(b1 && b3)) = true) (hb23 : (!(b2 && b3)) = true)
    (hab01 : (!((a0 == b0) && (a1 == b1))) = true)
    (hab02 : (!((a0 == b0) && (a2 == b2))) = true)
    (hab03 : (!((a0 == b0) && (a3 == b3))) = true)
    (hab12 : (!((a1 == b1) && (a2 == b2))) = true)
    (hab13 : (!((a1 == b1) && (a3 == b3))) = true)
    (hab23 : (!((a2 == b2) && (a3 == b3))) = true) :
    False := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp_all

private lemma fin2_beq_eq_beq_iff (a b c : Fin 2) :
    ((a == c) == (b == c)) = true ↔ a = b := by
  rcases a with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;> rcases c with ⟨_ | _ | _, _⟩ <;>
    first | omega | (constructor <;> intro h <;> first | rfl | cases h)

/-- Lower and upper bound $q_2(G_{3,2}) = 3$. -/
theorem erasureMinAlphabet_extremalHypergraph_three_two :
    erasureMinAlphabet (extremalHypergraph 3 2) 2 = 3 := by
  refine le_antisymm (erasureMinAlphabet_extremalHypergraph_le (by decide) (by decide)) ?_
  change ((3 : ℕ) : ℕ∞) ≤ erasureMinAlphabet (extremalHypergraph 3 2) 2
  rw [erasureMinAlphabet_def, le_sInf_image_natCast_iff]
  rintro q ⟨hq2, C, hC⟩
  by_contra hlt
  have hq_eq : q = 2 := by omega
  subst hq_eq
  obtain ⟨hb0, hb1, hb2, hb3, ha01, ha02, ha03, ha12, ha13, ha23⟩ := linVert_balanced_and_clique
  let v0 : V(extremalHypergraph 3 2) := ⟨linVert0, hb0⟩
  let v1 : V(extremalHypergraph 3 2) := ⟨linVert1, hb1⟩
  let v2 : V(extremalHypergraph 3 2) := ⟨linVert2, hb2⟩
  let v3 : V(extremalHypergraph 3 2) := ⟨linVert3, hb3⟩
  have hinj := (isGoodErasureEncoder_iff_injective _ 2 C).mp hC
  have h_pair : ∀ (a b : V(extremalHypergraph 3 2)),
      ({a.1, b.1} : Set (Fin (3 ^ 2) → Fin 3)) ∈ E(extremalHypergraph 3 2) →
      ∀ m₁ m₂ : Fin 2 → Fin 2, C m₁ a = C m₂ a → C m₁ b = C m₂ b → m₁ = m₂ := by
    intro a b hab m₁ m₂ ha hb
    apply hinj _ hab
    ext x
    rcases x with ⟨x, hx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · have hxa : x = a := Subtype.ext hx
      subst hxa; exact congrArg Fin.val ha
    · have hxb : x = b := Subtype.ext hx
      subst hxb; exact congrArg Fin.val hb
  have he01 := pair_mem_edgeSet_extremalHypergraph_three_two (u := v0) (v := v1) ha01
  have he02 := pair_mem_edgeSet_extremalHypergraph_three_two (u := v0) (v := v2) ha02
  have he03 := pair_mem_edgeSet_extremalHypergraph_three_two (u := v0) (v := v3) ha03
  have he12 := pair_mem_edgeSet_extremalHypergraph_three_two (u := v1) (v := v2) ha12
  have he13 := pair_mem_edgeSet_extremalHypergraph_three_two (u := v1) (v := v3) ha13
  have he23 := pair_mem_edgeSet_extremalHypergraph_three_two (u := v2) (v := v3) ha23
  let f1 : Fin 2 → Fin 2 := ![0, 1]
  let f2 : Fin 2 → Fin 2 := ![1, 0]
  have hne10 : f1 ≠ 0 := by intro h; exact absurd (congrFun h 1) (by decide)
  have hne20 : f2 ≠ 0 := by intro h; exact absurd (congrFun h 0) (by decide)
  have hne12 : f1 ≠ f2 := by intro h; exact absurd (congrFun h 0) (by decide)
  have hz_pair : ∀ (m : Fin 2 → Fin 2) (hm : m ≠ 0)
      (u v : V(extremalHypergraph 3 2)),
      ({u.1, v.1} : Set (Fin (3 ^ 2) → Fin 3)) ∈ E(extremalHypergraph 3 2) →
      (!((C m u == C 0 u) && (C m v == C 0 v))) = true := by
    intro m hm u v he
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hCu : C m u = C 0 u
    · right
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      intro hCv
      exact hm (h_pair u v he m 0 hCu hCv)
    · left
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      exact hCu
  have hdiff_pair : ∀ (u v : V(extremalHypergraph 3 2)),
      ({u.1, v.1} : Set (Fin (3 ^ 2) → Fin 3)) ∈ E(extremalHypergraph 3 2) →
      (!(((C f1 u == C 0 u) == (C f2 u == C 0 u)) &&
         ((C f1 v == C 0 v) == (C f2 v == C 0 v)))) = true := by
    intro u v he
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hCu : C f1 u = C f2 u
    · right
      rw [Bool.eq_false_iff, ne_eq, fin2_beq_eq_beq_iff]
      intro hCv
      exact hne12 (h_pair u v he f1 f2 hCu hCv)
    · left
      rw [Bool.eq_false_iff, ne_eq, fin2_beq_eq_beq_iff]
      exact hCu
  exact bool_four_pigeonhole
    (C f1 v0 == C 0 v0) (C f1 v1 == C 0 v1) (C f1 v2 == C 0 v2) (C f1 v3 == C 0 v3)
    (C f2 v0 == C 0 v0) (C f2 v1 == C 0 v1) (C f2 v2 == C 0 v2) (C f2 v3 == C 0 v3)
    (hz_pair f1 hne10 v0 v1 he01) (hz_pair f1 hne10 v0 v2 he02) (hz_pair f1 hne10 v0 v3 he03)
    (hz_pair f1 hne10 v1 v2 he12) (hz_pair f1 hne10 v1 v3 he13) (hz_pair f1 hne10 v2 v3 he23)
    (hz_pair f2 hne20 v0 v1 he01) (hz_pair f2 hne20 v0 v2 he02) (hz_pair f2 hne20 v0 v3 he03)
    (hz_pair f2 hne20 v1 v2 he12) (hz_pair f2 hne20 v1 v3 he13) (hz_pair f2 hne20 v2 v3 he23)
    (hdiff_pair v0 v1 he01) (hdiff_pair v0 v2 he02) (hdiff_pair v0 v3 he03)
    (hdiff_pair v1 v2 he12) (hdiff_pair v1 v3 he13) (hdiff_pair v2 v3 he23)

/-- Every vertex `u` of `extremalHypergraph 3 2` belongs to at least one edge `{u, v}`. -/
theorem exists_adjacent_extremalHypergraph_three_two (u : V(extremalHypergraph 3 2)) :
    ∃ v : V(extremalHypergraph 3 2), AreAdjacentThreeTwo u.1 v.1 := by
  classical
  have hfib : ∀ j : Fin 3, (Finset.univ.filter fun i : Fin (3 ^ 2) ↦ u.1 i = j).card = 3 := by
    intro j
    have hcoe : ((Finset.univ.filter fun i : Fin (3 ^ 2) ↦ u.1 i = j : Finset _) :
        Set (Fin (3 ^ 2))) = {i : Fin (3 ^ 2) | u.1 i = j} := by
      ext i; simp
    rw [← Set.ncard_coe_finset, hcoe]
    exact (u.2 j).trans (by decide)
  let e0 : Fin 3 ≃ {i : Fin (3 ^ 2) // u.1 i = 0} :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_subtype]; exact hfib 0)).symm
  let e1 : Fin 3 ≃ {i : Fin (3 ^ 2) // u.1 i = 1} :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_subtype]; exact hfib 1)).symm
  let e2 : Fin 3 ≃ {i : Fin (3 ^ 2) // u.1 i = 2} :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_subtype]; exact hfib 2)).symm
  let v : Fin (3 ^ 2) → Fin 3 := fun i ↦
    if h0 : u.1 i = 0 then (e0.symm ⟨i, h0⟩)
    else if h1 : u.1 i = 1 then (e1.symm ⟨i, h1⟩)
    else (e2.symm ⟨i, by have := (u.1 i).2; omega⟩)
  have hadj : AreAdjacentThreeTwo u.1 v := by
    rw [areAdjacentThreeTwo_iff_surjective]
    rintro ⟨a, b⟩
    fin_cases a
    · refine ⟨(e0 b).1, Prod.ext (e0 b).2 ?_⟩
      simp [v, (e0 b).2]
    · refine ⟨(e1 b).1, Prod.ext (e1 b).2 ?_⟩
      simp [v, (e1 b).2]
    · refine ⟨(e2 b).1, Prod.ext (e2 b).2 ?_⟩
      simp [v, (e2 b).2]
  have hv_bal : isBalancedVec 3 2 v := by
    intro b
    have hset : {i : Fin (3 ^ 2) | v i = b} = {(e0 b).1, (e1 b).1, (e2 b).1} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hvi
        by_cases h0 : u.1 i = 0
        · left; have hb' : e0.symm ⟨i, h0⟩ = b := by simpa [v, h0] using hvi
          exact congrArg Subtype.val (e0.symm_apply_eq.mp hb')
        · by_cases h1 : u.1 i = 1
          · right; left; have hb' : e1.symm ⟨i, h1⟩ = b := by simpa [v, h0, h1] using hvi
            exact congrArg Subtype.val (e1.symm_apply_eq.mp hb')
          · right; right
            have h2 : u.1 i = 2 := by have := (u.1 i).2; omega
            have hb' : e2.symm ⟨i, h2⟩ = b := by simpa [v, h0, h1] using hvi
            exact congrArg Subtype.val (e2.symm_apply_eq.mp hb')
      · rintro (rfl | rfl | rfl)
        · simp [v, (e0 b).2]
        · simp [v, (e1 b).2]
        · simp [v, (e2 b).2]
    rw [hset, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · norm_num
    · intro h12; have h1 := (e1 b).2; have h2 := (e2 b).2; rw [h12] at h1; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h01 ↦ by have h0 := (e0 b).2; have h1 := (e1 b).2; rw [h01] at h0; omega,
        fun h02 ↦ by have h0 := (e0 b).2; have h2 := (e2 b).2; rw [h02] at h0; omega⟩
  exact ⟨⟨v, hv_bal⟩, hadj⟩

/-- **Projective-line strong coloring bound**:
if `6 ≤ strongChromaticNumber (extremalHypergraph 3 2)`,
then `5 ≤ linearErasureMinAlphabet (extremalHypergraph 3 2) 2`. -/
theorem five_le_linearErasureMinAlphabet_of_six_le_strongChromaticNumber
    (hchi : 6 ≤ strongChromaticNumber (extremalHypergraph 3 2)) :
    5 ≤ linearErasureMinAlphabet (extremalHypergraph 3 2) 2 := by
  change ((5 : ℕ) : ℕ∞) ≤ linearErasureMinAlphabet (extremalHypergraph 3 2) 2
  rw [linearErasureMinAlphabet_def, le_sInf_image_natCast_iff]
  rintro q ⟨F, hF, hFin, rfl, C, hC⟩
  let _ : Field F := hF
  let _ : Fintype F := hFin
  classical
  have hinj := (isGoodErasureEncoder_iff_injective _ 2 C).mp hC
  let e0 : Fin 2 → F := ![1, 0]
  let e1 : Fin 2 → F := ![0, 1]
  let col : V(extremalHypergraph 3 2) → Option F :=
    fun u ↦ if C e0 u = 0 then none else some (C e1 u / C e0 u)
  have hstrong : IsStrongColoring (extremalHypergraph 3 2) col := by
    intro e he u hu v hv hcol
    by_contra huv
    have hadj := areAdjacentThreeTwo_of_mem_edgeSet huv he hu hv
    have hedge := pair_mem_edgeSet_extremalHypergraph_three_two hadj
    have hpair_inj : ∀ m₁ m₂ : Fin 2 → F, C m₁ u = C m₂ u → C m₁ v = C m₂ v → m₁ = m₂ := by
      intro m₁ m₂ hmu hmv
      apply hinj _ hedge
      ext w
      rcases w with ⟨w, hw⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw | hw
      · have hwu : w = u := Subtype.ext hw
        subst hwu; exact hmu
      · have hwv : w = v := Subtype.ext hw
        subst hwv; exact hmv
    by_cases hu0 : C e0 u = 0
    · have hv0 : C e0 v = 0 := by
        by_contra hv0'
        simp only [col, hu0, hv0', ↓reduceIte] at hcol
        cases hcol
      have hm_eq := hpair_inj e0 0
        (by rw [hu0, map_zero, Pi.zero_apply])
        (by rw [hv0, map_zero, Pi.zero_apply])
      exact absurd (congrFun hm_eq 0) (by simp [e0])
    · have hv0 : C e0 v ≠ 0 := by
        intro hv0'
        simp only [col, hu0, hv0', ↓reduceIte] at hcol
        cases hcol
      have hdiv : C e1 u / C e0 u = C e1 v / C e0 v := by
        simp only [col, hu0, hv0, ↓reduceIte] at hcol
        exact Option.some.inj hcol
      set r : F := C e1 u / C e0 u
      let m : Fin 2 → F := ![ -r, 1 ]
      have hm_expand : m = (-r) • e0 + e1 := by
        ext j; fin_cases j <;> simp [m, e0, e1]
      have hCu : C m u = 0 := by
        rw [hm_expand, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          neg_mul, div_mul_cancel₀ _ hu0, neg_add_cancel]
      have hCv : C m v = 0 := by
        rw [hm_expand, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hr_v : r = C e1 v / C e0 v := hdiv
        rw [hr_v, neg_mul, div_mul_cancel₀ _ hv0, neg_add_cancel]
      have hm_eq := hpair_inj m 0
        (by rw [hCu, map_zero, Pi.zero_apply])
        (by rw [hCv, map_zero, Pi.zero_apply])
      exact absurd (congrFun hm_eq 1) (by simp [m])
  let _ : Fintype V(extremalHypergraph 3 2) := Fintype.ofFinite _
  have hle_opt :
      strongChromaticNumber (extremalHypergraph 3 2) ≤ Fintype.card (Option F) := by
    rw [strongChromaticNumber_le_iff]
    refine ⟨(Fintype.equivFin (Option F)) ∘ col,
      hstrong.comp_injective (Fintype.equivFin (Option F)).injective⟩
  rw [Fintype.card_option] at hle_opt
  omega

end BasicProperties

section GapTheorems

/-- Conditional separation between linear and nonlinear erasure alphabet sizes on
`extremalHypergraph 3 2`: given $\chi_2(G_{3,2}) = 6$, we have
$q_{2,\mathrm{lin}}(G_{3,2}) = [\chi_2(G_{3,2}) - 1]_{\mathrm{pp}} = 5 > 3 \ge q_2(G_{3,2})$. -/
theorem propositionThree_lehmanGap_of_kChromaticNumber_eq_six
    (hchi : kChromaticNumber (extremalHypergraph 3 2) 2 = 6) :
    linearErasureMinAlphabet (extremalHypergraph 3 2) 2 = 5 ∧
      enextPrimePowSubOne (kChromaticNumber (extremalHypergraph 3 2) 2) = 5 ∧
      (5 : ℕ∞) > 3 ∧ (3 : ℕ∞) ≥ erasureMinAlphabet (extremalHypergraph 3 2) 2 := by
  have hera : erasureMinAlphabet (extremalHypergraph 3 2) 2 = 3 :=
    erasureMinAlphabet_extremalHypergraph_three_two
  have hera_lt : erasureMinAlphabet (extremalHypergraph 3 2) 2 < ⊤ := by
    rw [hera]; exact ENat.natCast_lt_top 3
  have hpp : enextPrimePowSubOne (kChromaticNumber (extremalHypergraph 3 2) 2) = 5 := by
    rw [hchi, show (6 : ℕ∞) = ((6 : ℕ) : ℕ∞) from rfl, enextPrimePowSubOne_natCast]
    norm_num
  have hstrong6 : 6 ≤ strongChromaticNumber (extremalHypergraph 3 2) := by
    have h1 := hchi
    rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform (extremalHypergraph_isUniform 3 2),
      ← natCast_strongChromaticNumber, show (6 : ℕ∞) = ((6 : ℕ) : ℕ∞) from rfl,
      Nat.cast_inj] at h1
    omega
  have hlin_ge : 5 ≤ linearErasureMinAlphabet (extremalHypergraph 3 2) 2 :=
    five_le_linearErasureMinAlphabet_of_six_le_strongChromaticNumber hstrong6
  have hlin_le : linearErasureMinAlphabet (extremalHypergraph 3 2) 2 ≤ 5 :=
    (erasureMinAlphabet_le_enextPrimePowSubOne hera_lt).2.trans_eq hpp
  exact ⟨le_antisymm hlin_le hlin_ge, hpp, by decide, le_of_eq hera⟩

/-- Transport of `erasureMinAlphabet` and `linearErasureMinAlphabet` along a vertex bijection
`e : V₁ ≃ V₂`. -/
private def mapHypergraphEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (G : Hypergraph V₁) :
    Hypergraph V₂ where
  vertexSet := e '' V(G)
  edgeSet := (fun s ↦ e '' s) '' E(G)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨s, hs, rfl⟩
    exact Set.image_mono (G.subset_vertexSet_of_mem_edgeSet hs)

private def mapVertexSubtypeEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (G : Hypergraph V₁) :
    V(G) ≃ V(mapHypergraphEquiv e G) where
  toFun v := ⟨e v.1, Set.mem_image_of_mem e v.2⟩
  invFun w := ⟨e.symm w.1, by
    rcases w.2 with ⟨x, hx, hxw⟩
    simpa [← hxw] using hx⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

private lemma erasureMinAlphabet_mapHypergraphEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (G : Hypergraph V₁) (k : ℕ) :
    erasureMinAlphabet (mapHypergraphEquiv e G) k = erasureMinAlphabet G k := by
  let vEq := mapVertexSubtypeEquiv e G
  have hiff : ∀ q : ℕ, 2 ≤ q → ((∃ C : (Fin k → Fin q) → (V(mapHypergraphEquiv e G) → Fin q),
      IsGoodErasureEncoder (mapHypergraphEquiv e G) k C) ↔
      (∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodErasureEncoder G k C)) := by
    intro q hq2
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨fun m v ↦ C m (vEq v), (isGoodErasureEncoder_iff_injective G k _).mpr fun s hs ↦ ?_⟩
      intro m₁ m₂ hm
      apply (isGoodErasureEncoder_iff_injective (mapHypergraphEquiv e G) k C).mp hC
        (e '' s) ⟨s, hs, rfl⟩
      ext w
      rcases w.2 with ⟨x, hxs, hwx⟩
      have hw_eq : (w : V(mapHypergraphEquiv e G)) =
          vEq ⟨x, G.mem_vertexSet_of_mem_edgeSet hs hxs⟩ := Subtype.ext hwx.symm
      dsimp only at hm ⊢
      rw [hw_eq]
      exact congrArg Fin.val (congrFun hm ⟨⟨x, G.mem_vertexSet_of_mem_edgeSet hs hxs⟩, hxs⟩)
    · rintro ⟨C, hC⟩
      refine ⟨fun m w ↦ C m (vEq.symm w),
        (isGoodErasureEncoder_iff_injective (mapHypergraphEquiv e G) k _).mpr fun f hf ↦ ?_⟩
      rcases hf with ⟨s, hs, rfl⟩
      intro m₁ m₂ hm
      apply (isGoodErasureEncoder_iff_injective G k C).mp hC s hs
      ext v
      dsimp only at hm
      have h := congrFun hm ⟨vEq v.1, Set.mem_image_of_mem e v.2⟩
      exact congrArg Fin.val (by simpa only [Equiv.symm_apply_apply] using h)
  simp only [erasureMinAlphabet_def]
  congr 2; ext q
  exact ⟨fun ⟨hq2, h⟩ ↦ ⟨hq2, (hiff q hq2).mp h⟩, fun ⟨hq2, h⟩ ↦ ⟨hq2, (hiff q hq2).mpr h⟩⟩

private lemma linearErasureMinAlphabet_mapHypergraphEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (G : Hypergraph V₁) (k : ℕ) :
    linearErasureMinAlphabet (mapHypergraphEquiv e G) k = linearErasureMinAlphabet G k := by
  let vEq := mapVertexSubtypeEquiv e G
  have hiff : ∀ q : ℕ, (∃ (F : Type) (hF : Field F) (hFin : Fintype F),
      @Fintype.card F hFin = q ∧
      ∃ C : (Fin k → F) →ₗ[F] (V(mapHypergraphEquiv e G) → F),
        IsGoodErasureEncoder (mapHypergraphEquiv e G) k C) ↔
      (∃ (F : Type) (hF : Field F) (hFin : Fintype F),
        @Fintype.card F hFin = q ∧
        ∃ C : (Fin k → F) →ₗ[F] (V(G) → F), IsGoodErasureEncoder G k C) := by
    intro q
    constructor
    · rintro ⟨F, hF, hFin, hcard, C, hC⟩
      let _ : Field F := hF
      let _ : Fintype F := hFin
      let C' : (Fin k → F) →ₗ[F] (V(G) → F) :=
        { toFun := fun m v ↦ C m (vEq v)
          map_add' := fun m₁ m₂ ↦ funext fun v ↦ congrFun (C.map_add m₁ m₂) (vEq v)
          map_smul' := fun a m ↦ funext fun v ↦ congrFun (C.map_smul a m) (vEq v) }
      refine ⟨F, hF, hFin, hcard, C', (isGoodErasureEncoder_iff_injective G k _).mpr fun s hs ↦ ?_⟩
      intro m₁ m₂ hm
      apply (isGoodErasureEncoder_iff_injective (mapHypergraphEquiv e G) k C).mp hC
        (e '' s) ⟨s, hs, rfl⟩
      ext w
      rcases w.2 with ⟨x, hxs, hwx⟩
      have hw_eq : (w : V(mapHypergraphEquiv e G)) =
          vEq ⟨x, G.mem_vertexSet_of_mem_edgeSet hs hxs⟩ := Subtype.ext hwx.symm
      dsimp only [C', LinearMap.coe_mk, AddHom.coe_mk] at hm ⊢
      rw [hw_eq]
      exact congrFun hm ⟨⟨x, G.mem_vertexSet_of_mem_edgeSet hs hxs⟩, hxs⟩
    · rintro ⟨F, hF, hFin, hcard, C, hC⟩
      let _ : Field F := hF
      let _ : Fintype F := hFin
      let C' : (Fin k → F) →ₗ[F] (V(mapHypergraphEquiv e G) → F) :=
        { toFun := fun m w ↦ C m (vEq.symm w)
          map_add' := fun m₁ m₂ ↦ funext fun w ↦ congrFun (C.map_add m₁ m₂) (vEq.symm w)
          map_smul' := fun a m ↦ funext fun w ↦ congrFun (C.map_smul a m) (vEq.symm w) }
      refine ⟨F, hF, hFin, hcard, C',
        (isGoodErasureEncoder_iff_injective (mapHypergraphEquiv e G) k _).mpr fun f hf ↦ ?_⟩
      rcases hf with ⟨s, hs, rfl⟩
      intro m₁ m₂ hm
      apply (isGoodErasureEncoder_iff_injective G k C).mp hC s hs
      ext v
      dsimp only [C', LinearMap.coe_mk, AddHom.coe_mk] at hm
      have h := congrFun hm ⟨vEq v.1, Set.mem_image_of_mem e v.2⟩
      simpa only [Equiv.symm_apply_apply] using h
  simp only [linearErasureMinAlphabet_def]
  congr 2; ext q
  exact hiff q


/-- Exact `2`-chromatic number of `extremalHypergraph 3 2`: $\chi_2(G_{3,2}) = 6$. -/
theorem kChromaticNumber_extremalHypergraph_three_two :
    kChromaticNumber (extremalHypergraph 3 2) 2 = 6 := by
  refine le_antisymm kChromaticNumber_extremalHypergraph_three_two_le ?_
  rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform (extremalHypergraph_isUniform 3 2),
    ← natCast_strongChromaticNumber, show (6 : ℕ∞) = ((6 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
  exact six_le_strongChromaticNumber_extremalHypergraph_three_two

/-- Unconditional separation between linear and nonlinear erasure alphabet sizes on
`extremalHypergraph 3 2`: for $q = 3$ and $k = 2$,
$q_{2,\mathrm{lin}}(G_{3,2}) = [\chi_2(G_{3,2}) - 1]_{\mathrm{pp}} = 5 > 3 \ge q_2(G_{3,2})$. -/
theorem propositionThree_lehmanGap :
    linearErasureMinAlphabet (extremalHypergraph 3 2) 2 = 5 ∧
      enextPrimePowSubOne (kChromaticNumber (extremalHypergraph 3 2) 2) = 5 ∧
      (5 : ℕ∞) > 3 ∧ (3 : ℕ∞) ≥ erasureMinAlphabet (extremalHypergraph 3 2) 2 :=
  propositionThree_lehmanGap_of_kChromaticNumber_eq_six
    kChromaticNumber_extremalHypergraph_three_two

private lemma errorToErasure_mapHypergraphEquiv {V₁ V₂ : Type*} (e : V₁ ≃ V₂)
    (G : Hypergraph V₁) :
    errorToErasure (mapHypergraphEquiv e G) = mapHypergraphEquiv e (errorToErasure G) := by
  ext x
  · simp [errorToErasure_vertexSet, mapHypergraphEquiv]
  · simp only [mem_errorToErasure_edgeSet, mapHypergraphEquiv, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨e₁, he₁, rfl⟩, _, ⟨e₂, he₂, rfl⟩, rfl⟩
      refine ⟨V(G) \ (e₁ ∪ e₂), ⟨e₁, he₁, e₂, he₂, rfl⟩, ?_⟩
      rw [← Set.image_union, ← Set.image_sdiff e.injective]
    · rintro ⟨_, ⟨e₁, he₁, e₂, he₂, rfl⟩, rfl⟩
      refine ⟨e '' e₁, ⟨e₁, he₁, rfl⟩, e '' e₂, ⟨e₂, he₂, rfl⟩, ?_⟩
      rw [← Set.image_union, ← Set.image_sdiff e.injective]

/-- Nonlinear error-correcting alphabet-size advantage over linear codes at $k = 2$: there exists a
finite hypergraph $G$ with $p_{2,\mathrm{lin}}(G) = 5$ and $p_2(G) = 3$. -/
theorem corollaryTwo_nonlinear_outperforms_linear :
    ∃ (N : ℕ) (G : Hypergraph (Fin N)),
      linearErrorMinAlphabet G 2 = 5 ∧ errorMinAlphabet G 2 = 3 := by
  let _ : Fintype V(extremalHypergraph 3 2) := Fintype.ofFinite _
  let eAmb : (Fin (3 ^ 2) → Fin 3) ≃ Fin (Fintype.card (Fin (3 ^ 2) → Fin 3)) :=
    Fintype.equivFin _
  let G₀ : Hypergraph (Fin (Fintype.card (Fin (3 ^ 2) → Fin 3))) :=
    mapHypergraphEquiv eAmb (extremalHypergraph 3 2)
  have hn_amb : 2 + 2 ≤ Fintype.card (Fin (3 ^ 2) → Fin 3) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide
  obtain ⟨hlin5, _, _, _⟩ := propositionThree_lehmanGap
  have hera3 : erasureMinAlphabet (extremalHypergraph 3 2) 2 = 3 :=
    erasureMinAlphabet_extremalHypergraph_three_two
  have heraG₀ : erasureMinAlphabet G₀ 2 = 3 :=
    (erasureMinAlphabet_mapHypergraphEquiv eAmb (extremalHypergraph 3 2) 2).trans hera3
  have hlinG₀ : linearErasureMinAlphabet G₀ 2 = 5 :=
    (linearErasureMinAlphabet_mapHypergraphEquiv eAmb (extremalHypergraph 3 2) 2).trans hlin5
  obtain ⟨G_err, -, -, hp_eq, hplin_eq, -⟩ :=
    exists_errorHypergraph_eq_erasureMinAlphabet hn_amb G₀
      (by rw [heraG₀]; exact ENat.natCast_lt_top 3)
  let N := Fintype.card (Fin (Fintype.card (Fin (3 ^ 2) → Fin 3)) ⊕
    Fin (Fintype.card (Fin (3 ^ 2) → Fin 3) - 2))
  let eN := Fintype.equivFin (Fin (Fintype.card (Fin (3 ^ 2) → Fin 3)) ⊕
    Fin (Fintype.card (Fin (3 ^ 2) → Fin 3) - 2))
  refine ⟨N, mapHypergraphEquiv eN G_err, ?_, ?_⟩
  · rw [linearErrorMinAlphabet_eq_errorToErasure, errorToErasure_mapHypergraphEquiv,
      linearErasureMinAlphabet_mapHypergraphEquiv, ← linearErrorMinAlphabet_eq_errorToErasure,
      hplin_eq, hlinG₀]
  · rw [errorMinAlphabet_eq_errorToErasure, errorToErasure_mapHypergraphEquiv,
      erasureMinAlphabet_mapHypergraphEquiv, ← errorMinAlphabet_eq_errorToErasure,
      hp_eq, heraG₀]

end GapTheorems

end Papers.arxiv_2102_02608
