module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Qinghui Liu, Zhiyi Tang
- Title: "A note on circular wirelength for hypercubes"
- Source: arXiv:2108.08177 (v1), https://arxiv.org/abs/2108.08177
  (published DOI: 10.1007/s10473-023-0223-3)
- Copyright: Copyright (c) 2021 Qinghui Liu, Zhiyi Tang (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer: Provided without warranties of any kind (see CC BY 4.0 Section 5,
  Disclaimer of Warranties and Limitation of Liability).
- Modifications: This Lean 4 formalization is an AI-generated adaptation modified
  from the arXiv preprint above.
- Non-endorsement: Nothing in this formalization implies endorsement by the
  original authors or licensors.
-/

public import Papers.arxiv_2108_08177.Isoperimetric
public import Papers.arxiv_2108_08177.Takagi

/-!
# Low-Dimensional Big-Type Edge-Boundary Bounds on Hypercubes ($n = 3, 4, 5$)

This module establishes the low-dimensional edge-boundary lower bounds for subsets of large
half-plane type on the hypercubes $Q_3$, $Q_4$, and $Q_5$, formalizing the $n = 5$ base case
(Table 1) of Guu's big-type quadratic bound and the small-dimension ($n = 3, 4$) big-type
isoperimetric bounds from Qinghui Liu and Zhiyi Tang, *A note on circular wirelength for
hypercubes* (`arXiv:2108.08177v1`).

Rather than enumerating subsets of $Q_5$, the proofs proceed combinatorially by inductive
coordinate-slice decompositions from $Q_2$ through $Q_5$, combining the multi-cut and single-cut
identities (`Papers.arxiv_2108_08177.hypercubeTheta_eq_sum_card_symmDiff`,
`Papers.arxiv_2108_08177.hypercubeTheta_eq_add_card_symmDiff`) with the slice-type
subadditivity bounds (`Papers.arxiv_2108_08177.hypercubeType_le_two_mul_add_sdiff_left`,
`Papers.arxiv_2108_08177.hypercubeType_le_two_mul_add_sdiff_right`), complement-type symmetry
(`Papers.arxiv_2108_08177.hypercubeType_compl`), and exact values of
`Papers.arxiv_2108_08177.thetaRec`.

## Main declarations

* `Papers.arxiv_2108_08177.hypercubeTheta_three_ge_six`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_three_big`:
  every $4$-element subset $S \subseteq V(Q_3)$ with $\mathrm{Type}(S) \ge 1$ satisfies
  $\theta(3, S) \ge 6$, giving $\theta(3, 4, t) \ge 6$ for $1 < t \le 2$.
* `Papers.arxiv_2108_08177.hypercubeTheta_four_le_eight_ge_twelve`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_four_big`:
  every subset $T \subseteq V(Q_4)$ with $5 \le |T| \le 8$ and $\mathrm{Type}(T) \ge 1$ satisfies
  $\theta(4, T) \ge 12$, giving $\theta(4, 8, t) \ge 12$ for $2 < t \le 4$.
* `Papers.arxiv_2108_08177.hypercubeTheta_five_ge_twentyFour`:
  every subset $S \subseteq V(Q_5)$ with $|S| \le 16$ and $\mathrm{Type}(S) \ge 5$ satisfies
  $\theta(5, S) \ge 24$.
* `Papers.arxiv_2108_08177.minHypercubeThetaOfType_five_ge_guuQuadratic`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_small_dim`:
  Guu's quadratic lower bound $\theta(n, k, t) \ge 2^n f(2^{-n} k)$ in the big-type regime
  $2^{-n} t > \frac{1}{24} + \frac{7}{64}$ with $0 < t$ and $2t \le k \le 2^{n-1}$ for $n = 5$
  and for $n \in \{3, 4\}$.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`):
  * Section 1 (`\label{kerineq}`, line 180) and Section 4 (lines 1185--1187):
    `Papers.arxiv_2108_08177.minHypercubeThetaOfType_three_big`,
    `Papers.arxiv_2108_08177.minHypercubeThetaOfType_four_big`,
    `Papers.arxiv_2108_08177.minHypercubeThetaOfType_ge_guuQuadratic_small_dim`.
  * Section 1 (`\label{thm16}`, lines 216--224) and Section 4 (`\label{table}`,
    lines 1017--1035): `Papers.arxiv_2108_08177.hypercubeTheta_five_ge_twentyFour`,
    `Papers.arxiv_2108_08177.minHypercubeThetaOfType_five_ge_guuQuadratic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08177

open Finset

/-! ### 1. Cardinality, Symmetric-Difference, and Slice Helpers -/

private lemma card_sdiff_and_symmDiff_identities {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card + (B \ A).card = (symmDiff A B).card ∧
      A.card + (B \ A).card = B.card + (A \ B).card ∧
      2 * (A ∩ B).card + (symmDiff A B).card = A.card + B.card := by
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (mem_sdiff.mp hx2).2 (mem_sdiff.mp hx1).1
  have hsym : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext x; simp only [mem_symmDiff, mem_union, mem_sdiff]
  have hcard_sym : (A \ B).card + (B \ A).card = (symmDiff A B).card := by
    rw [hsym, card_union_of_disjoint hdisj]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  exact ⟨hcard_sym, by omega, by omega⟩

private lemma hypercubeType_le_card_coordSlicePreimage {m : ℕ}
    (S : Finset (Fin (m + 1) → Bool)) (i : Fin (m + 1)) (b : Bool) :
    hypercubeType S ≤ (coordSlicePreimage i b S).card := by
  rw [card_coordSlicePreimage_eq_card_inter_hypercubeSlice]
  exact hypercubeType_le_card_inter (mem_halfPlanes_iff.mpr ⟨i, b, rfl⟩)

private lemma minHypercubeTheta_two_eval :
    minHypercubeTheta 2 1 = 2 ∧ minHypercubeTheta 2 2 = 2 ∧ minHypercubeTheta 2 3 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [minHypercubeTheta_eq_thetaRec (by decide)] <;> decide

private lemma minHypercubeTheta_three_eval :
    minHypercubeTheta 3 1 = 3 ∧ minHypercubeTheta 3 2 = 4 ∧ minHypercubeTheta 3 3 = 5 ∧
      minHypercubeTheta 3 4 = 4 ∧ minHypercubeTheta 3 5 = 5 ∧ minHypercubeTheta 3 6 = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [minHypercubeTheta_eq_thetaRec (by decide)] <;> decide

/-! ### 2. Inductive Edge-Boundary Bounds on $Q_2$ and $Q_3$ -/

private lemma hypercubeTheta_two_ge_four {A : Finset (Fin 2 → Bool)}
    (hcard : A.card = 2) (ht : 1 ≤ hypercubeType A) :
    4 ≤ hypercubeTheta 2 A := by
  by_cases hall : ∀ i : Fin 2,
      2 ≤ (symmDiff (coordSlicePreimage i false A) (coordSlicePreimage i true A)).card
  · rw [hypercubeTheta_eq_sum_card_symmDiff]
    exact le_trans (by decide : 4 ≤ ∑ _i : Fin 2, 2) (Finset.sum_le_sum fun i _ ↦ hall i)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    set B₀ := coordSlicePreimage i false A
    set B₁ := coordSlicePreimage i true A
    have hc0 : 1 ≤ B₀.card := ht.trans (hypercubeType_le_card_coordSlicePreimage A i false)
    have hc1 : 1 ≤ B₁.card := ht.trans (hypercubeType_le_card_coordSlicePreimage A i true)
    have hsum : B₀.card + B₁.card = 2 := (card_coordSlicePreimage_false_add_true i A).trans hcard
    obtain ⟨_, _, hpar⟩ := card_sdiff_and_symmDiff_identities B₀ B₁
    have hd0 : (symmDiff B₀ B₁).card = 0 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show B₀.card = 1 by omega)
    have hB1_eq : B₁ = {x} := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by
        by_contra hne
        have hy_sd : y ∈ symmDiff B₀ B₁ := mem_symmDiff.mpr (Or.inr ⟨hy, by simp [hx, hne]⟩)
        have hpos : 0 < (symmDiff B₀ B₁).card := Finset.card_pos.mpr ⟨y, hy_sd⟩
        omega)
      (by simp [show B₁.card = 1 by omega])
    let j : Fin 2 := i.succAbove 0
    have hAH : A ∩ Subcube.hypercubeSlice j (!(x 0)) = ∅ := by
      ext z
      simp only [mem_inter, notMem_empty, iff_false, not_and, Subcube.mem_hypercubeSlice_iff]
      intro hzA
      have hz_proj : ∀ b : Bool, z i = b → (fun q ↦ z (i.succAbove q)) ∈ coordSlicePreimage i b A :=
        fun b hzb ↦ mem_coordSlicePreimage_iff.mpr (by
          convert hzA using 1
          ext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨q, rfl⟩ <;> simp [hzb])
      rcases Bool.dichotomy (z i) with hzi | hzi
      · have hz' := hz_proj false hzi
        rw [show coordSlicePreimage i false A = B₀ from rfl, hx, mem_singleton] at hz'
        have hz0 := congrFun hz' 0; dsimp only [j] at hz0 ⊢
        rw [hz0]; exact (Bool.not_ne_self (x 0)).symm
      · have hz' := hz_proj true hzi
        rw [show coordSlicePreimage i true A = B₁ from rfl, hB1_eq, mem_singleton] at hz'
        have hz0 := congrFun hz' 0; dsimp only [j] at hz0 ⊢
        rw [hz0]; exact (Bool.not_ne_self (x 0)).symm
    have hle := hypercubeType_le_card_inter (S := A) (mem_halfPlanes_iff.mpr ⟨j, !(x 0), rfl⟩)
    rw [hAH, card_empty] at hle; omega

private lemma hypercubeTheta_three_card_three_ge_seven {B : Finset (Fin 3 → Bool)}
    (hBc : B.card = 3) (hBt : 1 ≤ hypercubeType B) :
    7 ≤ hypercubeTheta 3 B := by
  by_cases hall3 : ∀ j : Fin 3,
      3 ≤ (symmDiff (coordSlicePreimage j false B) (coordSlicePreimage j true B)).card
  · rw [hypercubeTheta_eq_sum_card_symmDiff]
    exact le_trans (by decide : 7 ≤ ∑ _j : Fin 3, 3) (Finset.sum_le_sum fun j _ ↦ hall3 j)
  · push Not at hall3
    obtain ⟨j, hj⟩ := hall3
    set C₀ := coordSlicePreimage j false B
    set C₁ := coordSlicePreimage j true B
    have hC0 : 1 ≤ C₀.card := hBt.trans (hypercubeType_le_card_coordSlicePreimage B j false)
    have hC1 : 1 ≤ C₁.card := hBt.trans (hypercubeType_le_card_coordSlicePreimage B j true)
    have hCsum : C₀.card + C₁.card = 3 := (card_coordSlicePreimage_false_add_true j B).trans hBc
    obtain ⟨hsd, hbal, hpar⟩ := card_sdiff_and_symmDiff_identities C₀ C₁
    have hbt0 := hypercubeType_le_two_mul_add_sdiff_left (m := 1) B j
    have hbt1 := hypercubeType_le_two_mul_add_sdiff_right (m := 1) B j
    change hypercubeType B ≤ 2 * hypercubeType C₀ + (C₁ \ C₀).card at hbt0
    change hypercubeType B ≤ 2 * hypercubeType C₁ + (C₀ \ C₁).card at hbt1
    obtain ⟨h21, _, _⟩ := minHypercubeTheta_two_eval
    rw [hypercubeTheta_eq_add_card_symmDiff B j]
    change 7 ≤ hypercubeTheta 2 C₀ + hypercubeTheta 2 C₁ + (symmDiff C₀ C₁).card
    rcases (by omega : (C₀.card = 1 ∧ C₁.card = 2) ∨ (C₀.card = 2 ∧ C₁.card = 1)) with
        ⟨hc0_eq, hc1_eq⟩ | ⟨hc0_eq, hc1_eq⟩
    · have h0 := minHypercubeTheta_le_hypercubeTheta hc0_eq
      have hth1 := hypercubeTheta_two_ge_four hc1_eq (by omega)
      omega
    · have hth0 := hypercubeTheta_two_ge_four hc0_eq (by omega)
      have h1 := minHypercubeTheta_le_hypercubeTheta hc1_eq
      omega

/-- Every $4$-element subset `S` of $Q_3$ with `1 ≤ hypercubeType S` has edge boundary at least
`6`. -/
theorem hypercubeTheta_three_ge_six {S : Finset (Fin 3 → Bool)}
    (hcard : S.card = 4) (ht : 1 ≤ hypercubeType S) :
    6 ≤ hypercubeTheta 3 S := by
  have hge := hypercubeTheta_ge_of_hypercubeType (by decide : 1 ≤ 3) S
  have hut := two_mul_hypercubeType_le_card (by decide : 1 ≤ 3) S
  obtain ⟨h21, _, h23⟩ := minHypercubeTheta_two_eval
  by_cases hu1 : hypercubeType S = 1
  · rw [hcard, hu1] at hge
    change minHypercubeTheta 2 1 + minHypercubeTheta 2 3 + 2 ≤ hypercubeTheta 3 S at hge
    omega
  · have hu2 : 2 ≤ hypercubeType S := by omega
    by_cases hall : ∀ i : Fin 3,
        2 ≤ (symmDiff (coordSlicePreimage i false S) (coordSlicePreimage i true S)).card
    · rw [hypercubeTheta_eq_sum_card_symmDiff]
      exact le_trans (by decide : 6 ≤ ∑ _i : Fin 3, 2) (Finset.sum_le_sum fun i _ ↦ hall i)
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      set A₀ := coordSlicePreimage i false S
      set A₁ := coordSlicePreimage i true S
      have hc0 : 2 ≤ A₀.card := hu2.trans (hypercubeType_le_card_coordSlicePreimage S i false)
      have hc1 : 2 ≤ A₁.card := hu2.trans (hypercubeType_le_card_coordSlicePreimage S i true)
      have hsum : A₀.card + A₁.card = 4 := (card_coordSlicePreimage_false_add_true i S).trans hcard
      obtain ⟨hsd, _, hpar⟩ := card_sdiff_and_symmDiff_identities A₀ A₁
      have ht0 := hypercubeType_le_two_mul_add_sdiff_left (m := 1) S i
      have ht1 := hypercubeType_le_two_mul_add_sdiff_right (m := 1) S i
      change hypercubeType S ≤ 2 * hypercubeType A₀ + (A₁ \ A₀).card at ht0
      change hypercubeType S ≤ 2 * hypercubeType A₁ + (A₀ \ A₁).card at ht1
      have hth0 := hypercubeTheta_two_ge_four (A := A₀) (by omega) (by omega)
      have hth1 := hypercubeTheta_two_ge_four (A := A₁) (by omega) (by omega)
      rw [hypercubeTheta_eq_add_card_symmDiff S i]
      change 6 ≤ hypercubeTheta 2 A₀ + hypercubeTheta 2 A₁ + (symmDiff A₀ A₁).card
      omega

/-- Big-type half-cube edge-boundary bound on $Q_3$: for `1 < t ≤ 2`,
`6 ≤ minHypercubeThetaOfType 3 4 t` (`3 * 2 ^ (3 - 2) = 6`). -/
theorem minHypercubeThetaOfType_three_big {t : ℕ} (ht1 : 1 < t) (ht2 : t ≤ 2) :
    6 ≤ minHypercubeThetaOfType 3 4 t := by
  obtain ⟨S, hScard, hStype, hStheta⟩ :=
    exists_minHypercubeThetaOfType_eq (by decide : 1 ≤ 3) (by omega : 2 * t ≤ 4)
      (by decide : 4 ≤ 2 ^ (3 - 1))
  rw [← hStheta]
  exact hypercubeTheta_three_ge_six hScard (by omega)

/-! ### 3. Edge-Boundary Bounds on $Q_4$ -/

private lemma eq_filter_of_card_four_type_zero {A : Finset (Fin 3 → Bool)}
    (hcard : A.card = 4) (ht0 : hypercubeType A = 0) :
    ∃ (j : Fin 3) (c : Bool), A = Finset.univ.filter (fun x : Fin 3 → Bool ↦ x j = c) := by
  obtain ⟨H, hH, hAH⟩ := exists_mem_halfPlanes_card_inter_eq (by decide : 1 ≤ 3) A
  obtain ⟨j, b, rfl⟩ := mem_halfPlanes_iff.mp hH
  have hsub : A ⊆ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x j = !b) := fun x hx ↦ by
    rw [mem_filter]
    refine ⟨mem_univ x, ?_⟩
    by_contra hneq
    have hxb : x j = b := by cases hxj : x j <;> cases b <;> simp_all
    have hpos : 0 < (A ∩ Subcube.hypercubeSlice j b).card :=
      Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, Subcube.mem_hypercubeSlice_iff.mpr hxb⟩⟩
    omega
  have hsc : ∀ (q : Fin 3) (d : Bool),
      (Finset.univ.filter (fun x : Fin 3 → Bool ↦ x q = d)).card = 4 := by decide
  exact ⟨j, !b, Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hsc])⟩

private lemma hypercubeTheta_four_card_eight_ge_twelve {T : Finset (Fin 4 → Bool)}
    (hcard : T.card = 8) (ht : 1 ≤ hypercubeType T) :
    12 ≤ hypercubeTheta 4 T := by
  by_cases hall : ∀ i : Fin 4,
      3 ≤ (symmDiff (coordSlicePreimage i false T) (coordSlicePreimage i true T)).card
  · rw [hypercubeTheta_eq_sum_card_symmDiff]
    exact le_trans (by decide : 12 ≤ ∑ _i : Fin 4, 3) (Finset.sum_le_sum fun i _ ↦ hall i)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    set A₀ := coordSlicePreimage i false T
    set A₁ := coordSlicePreimage i true T
    have hsum : A₀.card + A₁.card = 8 := (card_coordSlicePreimage_false_add_true i T).trans hcard
    obtain ⟨hsd, hbal, hpar⟩ := card_sdiff_and_symmDiff_identities A₀ A₁
    obtain ⟨_, _, h33, h34, h35, _⟩ := minHypercubeTheta_three_eval
    rw [hypercubeTheta_eq_add_card_symmDiff T i]
    change 12 ≤ hypercubeTheta 3 A₀ + hypercubeTheta 3 A₁ + (symmDiff A₀ A₁).card
    rcases (by omega :
        (A₀.card = 3 ∧ A₁.card = 5) ∨ (A₀.card = 5 ∧ A₁.card = 3) ∨
          (A₀.card = 4 ∧ A₁.card = 4)) with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · have h0 := minHypercubeTheta_le_hypercubeTheta hc0
      have h1 := minHypercubeTheta_le_hypercubeTheta hc1
      omega
    · have h0 := minHypercubeTheta_le_hypercubeTheta hc0
      have h1 := minHypercubeTheta_le_hypercubeTheta hc1
      omega
    · have ht0 := hypercubeType_le_two_mul_add_sdiff_left (m := 2) T i
      have ht1 := hypercubeType_le_two_mul_add_sdiff_right (m := 2) T i
      change hypercubeType T ≤ 2 * hypercubeType A₀ + (A₁ \ A₀).card at ht0
      change hypercubeType T ≤ 2 * hypercubeType A₁ + (A₀ \ A₁).card at ht1
      rcases (by omega : (symmDiff A₀ A₁).card = 0 ∨ (symmDiff A₀ A₁).card = 2) with hd0 | hd2
      · have hth0 := hypercubeTheta_three_ge_six hc0 (by omega)
        have hth1 := hypercubeTheta_three_ge_six hc1 (by omega)
        omega
      · by_cases htype0 : 1 ≤ hypercubeType A₀
        · have hth0 := hypercubeTheta_three_ge_six hc0 htype0
          have h1 := minHypercubeTheta_le_hypercubeTheta hc1
          omega
        · by_cases htype1 : 1 ≤ hypercubeType A₁
          · have h0 := minHypercubeTheta_le_hypercubeTheta hc0
            have hth1 := hypercubeTheta_three_ge_six hc1 htype1
            omega
          · obtain ⟨j₀, c₀, hA₀_eq⟩ := eq_filter_of_card_four_type_zero hc0 (by omega)
            obtain ⟨j₁, c₁, hA₁_eq⟩ := eq_filter_of_card_four_type_zero hc1 (by omega)
            have hnot_two : ∀ (q₀ q₁ : Fin 3) (d₀ d₁ : Bool),
                (symmDiff (Finset.univ.filter (fun x : Fin 3 → Bool ↦ x q₀ = d₀))
                  (Finset.univ.filter (fun x : Fin 3 → Bool ↦ x q₁ = d₁))).card ≠ 2 := by decide
            exact absurd (hA₀_eq ▸ hA₁_eq ▸ hd2) (hnot_two j₀ j₁ c₀ c₁)

private lemma hypercubeTheta_four_of_slice_four {T : Finset (Fin 4 → Bool)}
    (i₀ : Fin 4) (b : Bool)
    (hb : (coordSlicePreimage i₀ b T).card = hypercubeType T)
    (hnb : (coordSlicePreimage i₀ (!b) T).card = 4)
    (h12 : hypercubeType T = 1 ∨ hypercubeType T = 2) :
    12 ≤ hypercubeTheta 4 T := by
  obtain ⟨h31, h32, _, h34, _, _⟩ := minHypercubeTheta_three_eval
  set Ab := coordSlicePreimage i₀ b T
  set Anb := coordSlicePreimage i₀ (!b) T
  have hdecomp : hypercubeTheta 4 T =
      hypercubeTheta 3 Ab + hypercubeTheta 3 Anb + (symmDiff Ab Anb).card := by
    rw [hypercubeTheta_eq_add_card_symmDiff T i₀]
    cases b <;> simp [Ab, Anb, symmDiff_comm, Nat.add_comm]
  have hAb_min := minHypercubeTheta_le_hypercubeTheta hb
  by_cases htype_nb : 1 ≤ hypercubeType Anb
  · have hAnb_6 := hypercubeTheta_three_ge_six hnb htype_nb
    obtain ⟨hsd, hbal, _⟩ := card_sdiff_and_symmDiff_identities Ab Anb
    rcases h12 with hu | hu <;> rw [hu] at hb hAb_min <;> omega
  · have hAnb_min := minHypercubeTheta_le_hypercubeTheta hnb
    obtain ⟨H', hH', hAnbH'⟩ := exists_mem_halfPlanes_card_inter_eq (by decide : 1 ≤ 3) Anb
    obtain ⟨j, c, rfl⟩ := mem_halfPlanes_iff.mp hH'
    have hAnb_zero : (Anb ∩ Subcube.hypercubeSlice j c).card = 0 := by omega
    let H_lift := Subcube.hypercubeSlice (i₀.succAbove j) c
    have hT_lift : hypercubeType T ≤ (T ∩ H_lift).card :=
      hypercubeType_le_card_inter (mem_halfPlanes_iff.mpr ⟨i₀.succAbove j, c, rfl⟩)
    have hsplit_lift : (T ∩ H_lift).card =
        (Ab ∩ Subcube.hypercubeSlice j c).card + (Anb ∩ Subcube.hypercubeSlice j c).card := by
      have hs := card_coordSlicePreimage_false_add_true i₀ (T ∩ H_lift)
      have hslice : ∀ d : Bool, coordSlicePreimage i₀ d (T ∩ H_lift) =
          coordSlicePreimage i₀ d T ∩ Subcube.hypercubeSlice j c := fun d ↦ by ext x; simp [H_lift]
      rw [hslice false, hslice true] at hs
      cases b <;> simpa [Ab, Anb, Nat.add_comm] using hs.symm
    have hdisj_Ab_Anb : (Ab ∩ Anb).card = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨hxAb, hxAnb⟩ := mem_inter.mp hx
      have hxnot : x ∉ Subcube.hypercubeSlice j c := fun hxc ↦ by
        have hp : 0 < (Anb ∩ Subcube.hypercubeSlice j c).card :=
          Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨hxAnb, hxc⟩⟩
        omega
      have hle_card : insert x (Ab ∩ Subcube.hypercubeSlice j c) ⊆ Ab := fun y hy ↦ by
        rcases mem_insert.mp hy with rfl | hy'
        · exact hxAb
        · exact (mem_inter.mp hy').1
      have hcard_ins : (insert x (Ab ∩ Subcube.hypercubeSlice j c)).card =
          (Ab ∩ Subcube.hypercubeSlice j c).card + 1 :=
        card_insert_of_notMem fun hm ↦ hxnot (mem_inter.mp hm).2
      have hcard_le := Finset.card_le_card hle_card
      omega
    obtain ⟨_, _, hpar⟩ := card_sdiff_and_symmDiff_identities Ab Anb
    rcases h12 with hu | hu <;> rw [hu] at hb hAb_min <;> omega

/-- Every subset `T` of $Q_4$ with `5 ≤ T.card ≤ 8` and `1 ≤ hypercubeType T` has edge boundary
at least `12`. -/
theorem hypercubeTheta_four_le_eight_ge_twelve {T : Finset (Fin 4 → Bool)}
    (hlo : 5 ≤ T.card) (hhi : T.card ≤ 8) (ht : 1 ≤ hypercubeType T) :
    12 ≤ hypercubeTheta 4 T := by
  rcases eq_or_lt_of_le hhi with hc8 | hlt8
  · exact hypercubeTheta_four_card_eight_ge_twelve hc8 ht
  · obtain ⟨H, hH, hTH⟩ := exists_mem_halfPlanes_card_inter_eq (by decide : 1 ≤ 4) T
    obtain ⟨i₀, b₀, rfl⟩ := mem_halfPlanes_iff.mp hH
    rw [← card_coordSlicePreimage_eq_card_inter_hypercubeSlice] at hTH
    have hsum_i₀ := card_coordSlicePreimage_false_add_true i₀ T
    have hge := hypercubeTheta_ge_of_hypercubeType (by decide : 1 ≤ 4) T
    have hut := two_mul_hypercubeType_le_card (by decide : 1 ≤ 4) T
    obtain ⟨h31, h32, h33, h34, h35, h36⟩ := minHypercubeTheta_three_eval
    let i : Fin 4 := 0
    set A₀ := coordSlicePreimage i false T
    set A₁ := coordSlicePreimage i true T
    have hc0_t : hypercubeType T ≤ A₀.card := hypercubeType_le_card_coordSlicePreimage T i false
    have hc1_t : hypercubeType T ≤ A₁.card := hypercubeType_le_card_coordSlicePreimage T i true
    have hsum_i : A₀.card + A₁.card = T.card := card_coordSlicePreimage_false_add_true i T
    obtain ⟨hsd, hbal, hpar⟩ := card_sdiff_and_symmDiff_identities A₀ A₁
    have ht0 := hypercubeType_le_two_mul_add_sdiff_left (m := 2) T i
    have ht1 := hypercubeType_le_two_mul_add_sdiff_right (m := 2) T i
    change hypercubeType T ≤ 2 * hypercubeType A₀ + (A₁ \ A₀).card at ht0
    change hypercubeType T ≤ 2 * hypercubeType A₁ + (A₀ \ A₁).card at ht1
    rcases (by omega :
        (T.card = 5 ∧ hypercubeType T = 1) ∨ (T.card = 5 ∧ hypercubeType T = 2) ∨
        (T.card = 6 ∧ hypercubeType T = 1) ∨ (T.card = 6 ∧ hypercubeType T = 2) ∨
        (T.card = 6 ∧ hypercubeType T = 3) ∨ (T.card = 7 ∧ hypercubeType T = 1) ∨
        (T.card = 7 ∧ hypercubeType T = 2) ∨ (T.card = 7 ∧ hypercubeType T = 3)) with
        ⟨hc, hu⟩ | ⟨hc, hu⟩ | ⟨hc, hu⟩ | ⟨hc, hu⟩ | ⟨hc, hu⟩ | ⟨hc, hu⟩ | ⟨hc, hu⟩ | ⟨hc, hu⟩
    · exact hypercubeTheta_four_of_slice_four i₀ b₀ hTH
        (by cases b₀ <;> simp at hsum_i₀ ⊢ <;> omega) (Or.inl hu)
    · rw [hypercubeTheta_eq_add_card_symmDiff T i]
      change 12 ≤ hypercubeTheta 3 A₀ + hypercubeTheta 3 A₁ + (symmDiff A₀ A₁).card
      rcases (by omega : (A₀.card = 2 ∧ A₁.card = 3) ∨ (A₀.card = 3 ∧ A₁.card = 2)) with
          ⟨hc0_eq, hc1_eq⟩ | ⟨hc0_eq, hc1_eq⟩
      · have h0 := minHypercubeTheta_le_hypercubeTheta hc0_eq
        have h1 := minHypercubeTheta_le_hypercubeTheta hc1_eq
        by_cases hd3 : 3 ≤ (symmDiff A₀ A₁).card
        · omega
        · have h7 := hypercubeTheta_three_card_three_ge_seven hc1_eq (by omega); omega
      · have h0 := minHypercubeTheta_le_hypercubeTheta hc0_eq
        have h1 := minHypercubeTheta_le_hypercubeTheta hc1_eq
        by_cases hd3 : 3 ≤ (symmDiff A₀ A₁).card
        · omega
        · have h7 := hypercubeTheta_three_card_three_ge_seven hc0_eq (by omega); omega
    · rw [hc, hu, show (4 - 1 : ℕ) = 3 from rfl, h31, h35] at hge; omega
    · exact hypercubeTheta_four_of_slice_four i₀ b₀ hTH
        (by cases b₀ <;> simp at hsum_i₀ ⊢ <;> omega) (Or.inr hu)
    · have hut0 := two_mul_hypercubeType_le_card (by decide : 1 ≤ 3) A₀
      have h0 := minHypercubeTheta_le_hypercubeTheta (S := A₀) (k := 3) (by omega)
      have h1 := minHypercubeTheta_le_hypercubeTheta (S := A₁) (k := 3) (by omega)
      rw [hypercubeTheta_eq_add_card_symmDiff T i]
      change 12 ≤ hypercubeTheta 3 A₀ + hypercubeTheta 3 A₁ + (symmDiff A₀ A₁).card
      omega
    · rw [hc, hu, show (4 - 1 : ℕ) = 3 from rfl, h31, h36] at hge; omega
    · rw [hc, hu, show (4 - 1 : ℕ) = 3 from rfl, h32, h35] at hge; omega
    · rw [hypercubeTheta_eq_add_card_symmDiff T i]
      change 12 ≤ hypercubeTheta 3 A₀ + hypercubeTheta 3 A₁ + (symmDiff A₀ A₁).card
      rcases (by omega : (A₀.card = 3 ∧ A₁.card = 4) ∨ (A₀.card = 4 ∧ A₁.card = 3)) with
          ⟨hc0_eq, hc1_eq⟩ | ⟨hc0_eq, hc1_eq⟩
      · have h0 := minHypercubeTheta_le_hypercubeTheta hc0_eq
        have h1 := minHypercubeTheta_le_hypercubeTheta hc1_eq
        by_cases hd3 : 3 ≤ (symmDiff A₀ A₁).card
        · omega
        · have hth1 := hypercubeTheta_three_ge_six hc1_eq (by omega); omega
      · have h0 := minHypercubeTheta_le_hypercubeTheta hc0_eq
        have h1 := minHypercubeTheta_le_hypercubeTheta hc1_eq
        by_cases hd3 : 3 ≤ (symmDiff A₀ A₁).card
        · omega
        · have hth0 := hypercubeTheta_three_ge_six hc0_eq (by omega); omega

private lemma hypercubeTheta_four_ge_twelve_of_sdiff_bound {T : Finset (Fin 4 → Bool)}
    (hlo : 5 ≤ T.card) (hhi : T.card ≤ 11)
    (ht : T.card - 7 ≤ hypercubeType T) (ht1 : 1 ≤ hypercubeType T) :
    12 ≤ hypercubeTheta 4 T := by
  by_cases hle8 : T.card ≤ 8
  · exact hypercubeTheta_four_le_eight_ge_twelve hlo hle8 ht1
  · have hcard_compl : (Tᶜ).card + T.card = 16 := by
      have h := card_compl_add_card T
      have huniv : Fintype.card (Fin 4 → Bool) = 16 := by decide
      omega
    have ht_compl := hypercubeType_compl (by decide : 1 ≤ 4) (S := T) (by omega)
    rw [show (2 ^ (4 - 1) : ℕ) = 8 by decide] at ht_compl
    rw [← hypercubeTheta_compl]
    exact hypercubeTheta_four_le_eight_ge_twelve (by omega) (by omega) (by omega)

/-- Big-type half-cube edge-boundary bound on $Q_4$: for `2 < t ≤ 4`,
`12 ≤ minHypercubeThetaOfType 4 8 t` (`3 * 2 ^ (4 - 2) = 12`). -/
theorem minHypercubeThetaOfType_four_big {t : ℕ} (ht1 : 2 < t) (ht2 : t ≤ 4) :
    12 ≤ minHypercubeThetaOfType 4 8 t := by
  obtain ⟨S, hScard, hStype, hStheta⟩ :=
    exists_minHypercubeThetaOfType_eq (by decide : 1 ≤ 4) (by omega : 2 * t ≤ 8)
      (by decide : 8 ≤ 2 ^ (4 - 1))
  rw [← hStheta]
  exact hypercubeTheta_four_le_eight_ge_twelve (by omega) (by omega) (by omega)

/-! ### 4. Base Case $n = 5$ of Guu's Big-Type Quadratic Inequality -/

/-- Every subset `S` of $Q_5$ with `S.card ≤ 16` and `5 ≤ hypercubeType S` has edge boundary at
least `24`. -/
theorem hypercubeTheta_five_ge_twentyFour {S : Finset (Fin 5 → Bool)}
    (hS : S.card ≤ 16) (ht : 5 ≤ hypercubeType S) :
    24 ≤ hypercubeTheta 5 S := by
  by_cases hall : ∀ i : Fin 5,
      5 ≤ (symmDiff (coordSlicePreimage i false S) (coordSlicePreimage i true S)).card
  · rw [hypercubeTheta_eq_sum_card_symmDiff]
    exact le_trans (by decide : 24 ≤ ∑ _i : Fin 5, 5) (Finset.sum_le_sum fun i _ ↦ hall i)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    set S₀ := coordSlicePreimage i false S
    set S₁ := coordSlicePreimage i true S
    have hc0 : 5 ≤ S₀.card := ht.trans (hypercubeType_le_card_coordSlicePreimage S i false)
    have hc1 : 5 ≤ S₁.card := ht.trans (hypercubeType_le_card_coordSlicePreimage S i true)
    have hsum : S₀.card + S₁.card = S.card := card_coordSlicePreimage_false_add_true i S
    obtain ⟨hsd, hbal, _⟩ := card_sdiff_and_symmDiff_identities S₀ S₁
    have ht0 := hypercubeType_le_two_mul_add_sdiff_left (m := 3) S i
    have ht1 := hypercubeType_le_two_mul_add_sdiff_right (m := 3) S i
    change hypercubeType S ≤ 2 * hypercubeType S₀ + (S₁ \ S₀).card at ht0
    change hypercubeType S ≤ 2 * hypercubeType S₁ + (S₀ \ S₁).card at ht1
    have hth0 := hypercubeTheta_four_ge_twelve_of_sdiff_bound
      (T := S₀) hc0 (by omega) (by omega) (by omega)
    have hth1 := hypercubeTheta_four_ge_twelve_of_sdiff_bound
      (T := S₁) hc1 (by omega) (by omega) (by omega)
    rw [hypercubeTheta_eq_add_card_symmDiff S i]
    change 24 ≤ hypercubeTheta 4 S₀ + hypercubeTheta 4 S₁ + (symmDiff S₀ S₁).card
    omega

/-- Dimension-$5$ base case of Guu's big-type quadratic lower bound: for integers `k, t` with
`0 < t`, `2 * t ≤ k ≤ 16`, and `1 / 24 + 7 / 64 < 2 ^ (-5 : ℤ) * t`, we have
`2 ^ 5 * Papers.arxiv_2108_08177.guuQuadratic (2 ^ (-5 : ℤ) * k) ≤
minHypercubeThetaOfType 5 k t`. -/
theorem minHypercubeThetaOfType_five_ge_guuQuadratic {k t : ℕ} (ht0 : 0 < t)
    (htk : 2 * t ≤ k) (hk : k ≤ 16)
    (ht_big : (1 : ℝ) / 24 + 7 / 64 < (2 : ℝ) ^ (-(5 : ℤ)) * (t : ℝ)) :
    (2 : ℝ) ^ 5 * guuQuadratic ((2 : ℝ) ^ (-(5 : ℤ)) * (k : ℝ)) ≤
      (minHypercubeThetaOfType 5 k t : ℝ) := by
  have ht5_real : (4 : ℝ) < (t : ℝ) := by norm_num at ht_big; linarith
  have ht5_lt : 4 < t := by exact_mod_cast ht5_real
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.mul_pos (by decide) ht0) htk
  have hk_pow : k ≤ 2 ^ (5 - 1) := by
    have h16 : (2 ^ (5 - 1) : ℕ) = 16 := by decide
    omega
  obtain ⟨S, hScard, hStype, hStheta⟩ :=
    exists_minHypercubeThetaOfType_eq (by decide : 1 ≤ 5) htk hk_pow
  have h24 : 24 ≤ minHypercubeThetaOfType 5 k t := by
    rw [← hStheta]
    exact hypercubeTheta_five_ge_twentyFour (by omega) (by omega)
  have h24_real : (24 : ℝ) ≤ (minHypercubeThetaOfType 5 k t : ℝ) := by exact_mod_cast h24
  have hquad := guuQuadratic_le_three_fourths ((2 : ℝ) ^ (-(5 : ℤ)) * (k : ℝ))
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  norm_num
  linarith

/-- Small-dimension ($n \in \{3, 4\}$) counterpart of Guu's big-type quadratic lower bound: for
`n = 3` or `n = 4` and integers `k, t` with `0 < t`, `2 * t ≤ k ≤ 2 ^ (n - 1)`, and
`1 / 24 + 7 / 64 < 2 ^ (-(n : ℤ)) * t`, we have
`2 ^ n * Papers.arxiv_2108_08177.guuQuadratic (2 ^ (-(n : ℤ)) * k) ≤
minHypercubeThetaOfType n k t`. -/
theorem minHypercubeThetaOfType_ge_guuQuadratic_small_dim {n k t : ℕ}
    (hn : n = 3 ∨ n = 4) (ht0 : 0 < t) (htk : 2 * t ≤ k) (hk : k ≤ 2 ^ (n - 1))
    (ht_big : (1 : ℝ) / 24 + 7 / 64 < (2 : ℝ) ^ (-(n : ℤ)) * (t : ℝ)) :
    (2 : ℝ) ^ n * guuQuadratic ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ)) ≤
      (minHypercubeThetaOfType n k t : ℝ) := by
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.mul_pos (by decide) ht0) htk
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  rcases hn with rfl | rfl
  · have ht_real : (1 : ℝ) < (t : ℝ) := by norm_num at ht_big; linarith
    have ht_gt : 1 < t := by exact_mod_cast ht_real
    have hpow_three : (2 ^ (3 - 1) : ℕ) = 4 := by decide
    have hk_eq : k = 4 := by omega
    subst hk_eq
    have h6 : (6 : ℝ) ≤ (minHypercubeThetaOfType 3 4 t : ℝ) := by
      exact_mod_cast minHypercubeThetaOfType_three_big ht_gt (by omega)
    have hquad := guuQuadratic_le_three_fourths ((2 : ℝ) ^ (-(3 : ℤ)) * (4 : ℝ))
    norm_num at hquad ⊢
    linarith
  · have ht_real : (2 : ℝ) < (t : ℝ) := by norm_num at ht_big; linarith
    have ht_gt : 2 < t := by exact_mod_cast ht_real
    have hpow_four : (2 ^ (4 - 1) : ℕ) = 8 := by decide
    obtain ⟨S, hScard, hStype, hStheta⟩ :=
      exists_minHypercubeThetaOfType_eq (by decide : 1 ≤ 4) htk hk
    have h12 : 12 ≤ minHypercubeThetaOfType 4 k t := by
      rw [← hStheta]
      exact hypercubeTheta_four_le_eight_ge_twelve (by omega) (by omega) (by omega)
    have h12_real : (12 : ℝ) ≤ (minHypercubeThetaOfType 4 k t : ℝ) := by exact_mod_cast h12
    have hquad := guuQuadratic_le_three_fourths ((2 : ℝ) ^ (-(4 : ℤ)) * (k : ℝ))
    norm_num at hquad ⊢
    linarith

end Papers.arxiv_2108_08177
