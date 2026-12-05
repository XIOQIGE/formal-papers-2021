module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nart Shalqini, "N-sociable Heronian
   Triangles", arXiv:2112.05517 (v1), https://arxiv.org/abs/2112.05517. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05517.BoundedCandidates
public import Papers.arxiv_2112_05517.AreaClassifications

import Mathlib.Data.List.Perm.Basic

/-!
# Classification of All $N$-Sociable Heronian Cycles

This module formalizes **Theorem 3 (`\label{thm3}`, `thepaper.tex:142-149`)**, the Conclusion
(`thepaper.tex:151-177`), and the explicit cycle families of **Figures 1–3**:

* `unique_area_lt_perimeter_in_isSociableCycle`: $(3, 25, 26)$ is the unique Heronian triangle
  with $A < p$ occurring in any $n$-sociable Heronian cycle.
* `mem_isSociableCycle_iff_congruent_uvw`: every Heronian triangle in an $n$-sociable cycle is
  congruent to $(9, 12, 15)$, $(3, 25, 26)$, or $(9, 10, 17)$ (**Theorem 3**).
* `isSociableCycle_iff_block_word`: an $n$-sociable cycle is composed exclusively of amicable
  pairs $[(9, 12, 15), (3, 25, 26)]$ and equable triangles $(9, 10, 17)$, with at least one
  amicable pair.
* `unique_two_sociable_cycle`, `unique_three_sociable_cycle`: uniqueness (up to cyclic rotation
  and congruence) of the 2-sociable and 3-sociable cycles (**Figure 1**).
* `canonicalCycle`, `blockCycle`, `blockCycle_isSociableCycle`,
  `blockCycle_not_isCycleCongruent`: existence of $n$-sociable cycles for every $n \ge 2$ and
  pairwise non-congruence of the $\lfloor n/2 \rfloor$ block cycles
  $[(9, 12, 15), (3, 25, 26)]^k [(9, 10, 17)]^{n - 2k}$ ($1 \le k \le \lfloor n/2 \rfloor$).
* `replace_amicable_with_equable`, `replace_equable_with_amicable`: local block substitution
  $[(9, 12, 15), (3, 25, 26)] \leftrightarrow [(9, 10, 17), (9, 10, 17)]$ (**Figure 2**).
* `five_sociable_cycles_classification`: complete classification of all $5$-sociable Heronian
  cycles into the two non-congruent cycles $[(9, 12, 15), (3, 25, 26), (9, 10, 17), (9, 10, 17),
  (9, 10, 17)]$ and $[(9, 12, 15), (3, 25, 26), (9, 12, 15), (3, 25, 26), (9, 10, 17)]$
  (**Figure 3**).
-/

@[expose] public section

namespace Papers.arxiv_2112_05517

open EuclideanGeometry

/-! ### Theorem 3: Unique triangle with $A < p$ and the three building-block triangles -/

/-- A Heronian triangle is one of the three canonical building blocks $u = (9, 12, 15)$,
$v = (3, 25, 26)$, or $w = (9, 10, 17)$ up to congruence. -/
def IsBuildingBlock (H : HeronianTriangle) : Prop :=
  H.AreCongruent triNineTwelveFifteen ∨
  H.AreCongruent triThreeTwentyFiveTwentySix ∨
  H.AreCongruent triNineTenSeventeen

/-- **Theorem 3 (`\label{thm3}`, part 1)**: Every triangle $H$ with $A(H) < p(H)$ in an
$n$-sociable Heronian cycle is congruent to $(3, 25, 26)$. -/
theorem unique_area_lt_perimeter_in_isSociableCycle {L : List HeronianTriangle}
    (hL : IsSociableCycle L) {H : HeronianTriangle} (hH : H ∈ L)
    (hlt : H.area < H.perimeter) :
    H.AreCongruent triThreeTwentyFiveTwentySix := by
  rcases candidate_triangles_of_area_lt_perimeter hL hH hlt with h1 | h2 | h3 | h4
  · exfalso
    have hp12 : H.perimeter = 12 := by rw [h1.perimeter_eq]; decide
    obtain ⟨H₁, hH₁, hA₁⟩ := hL.exists_pred hH
    rw [hp12] at hA₁
    rcases heronian_area_twelve_imp_perimeter H₁ hA₁ with hp18 | hp16
    · obtain ⟨H₂, _, hA₂⟩ := hL.exists_pred hH₁
      exact no_heronian_area_eighteen H₂ (hA₂.trans hp18)
    · obtain ⟨H₂, _, hA₂⟩ := hL.exists_pred hH₁
      exact no_heronian_area_sixteen H₂ (hA₂.trans hp16)
  · exfalso
    have hp18 : H.perimeter = 18 := by rw [h2.perimeter_eq]; decide
    obtain ⟨H₁, _, hA₁⟩ := hL.exists_pred hH
    exact no_heronian_area_eighteen H₁ (hA₁.trans hp18)
  · exact h3
  · exfalso
    have hp1734 : H.perimeter = 1734 := by rw [h4.perimeter_eq]; decide
    obtain ⟨H₁, hH₁, hA₁⟩ := hL.exists_pred hH
    have hc₁ : H₁.AreCongruent triFiftyOneSixtyEightEightyFive :=
      (heronian_area_oneThousandSevenHundredThirtyFour_iff H₁).mp (hA₁.trans hp1734)
    have hp204 : H₁.perimeter = 204 := by rw [hc₁.perimeter_eq]; decide
    obtain ⟨H₂, hH₂, hA₂⟩ := hL.exists_pred hH₁
    have hc₂ : H₂.AreCongruent triSeventeenTwentyFiveTwentySix :=
      (heronian_area_twoHundredFour_iff H₂).mp (hA₂.trans hp204)
    have hp68 : H₂.perimeter = 68 := by rw [hc₂.perimeter_eq]; decide
    obtain ⟨H₃, _, hA₃⟩ := hL.exists_pred hH₂
    exact no_heronian_area_sixtyeight H₃ (hA₃.trans hp68)

private theorem pred_isBuildingBlock {H H' : HeronianTriangle}
    (hH' : IsBuildingBlock H') (hstep : H.area = H'.perimeter) :
    IsBuildingBlock H := by
  rcases hH' with hu | hv | hw
  · have hp : H'.perimeter = 36 := by rw [hu.perimeter_eq]; decide
    rcases (heronian_area_thirtySix_iff H).mp (hstep.trans hp) with hv' | hw'
    · exact Or.inr (Or.inl hv')
    · exact Or.inr (Or.inr hw')
  · have hp : H'.perimeter = 54 := by rw [hv.perimeter_eq]; decide
    exact Or.inl ((heronian_area_fiftyFour_iff H).mp (hstep.trans hp))
  · have hp : H'.perimeter = 36 := by rw [hw.perimeter_eq]; decide
    rcases (heronian_area_thirtySix_iff H).mp (hstep.trans hp) with hv' | hw'
    · exact Or.inr (Or.inl hv')
    · exact Or.inr (Or.inr hw')

/-- **Theorem 3 (`\label{thm3}`, part 2)**: Every triangle in an $n$-sociable Heronian cycle is
congruent to $(9, 12, 15)$, $(3, 25, 26)$, or $(9, 10, 17)$. -/
theorem mem_isSociableCycle_isBuildingBlock {L : List HeronianTriangle}
    (hL : IsSociableCycle L) {H : HeronianTriangle} (hH : H ∈ L) :
    IsBuildingBlock H := by
  obtain ⟨H₀, hH₀, hlt₀⟩ := exists_area_lt_perimeter_of_isSociableCycle hL
  have hv₀ : IsBuildingBlock H₀ :=
    Or.inr (Or.inl (unique_area_lt_perimeter_in_isSociableCycle hL hH₀ hlt₀))
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hH₀
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
  have hlen : 0 < L.length := by omega
  have hback : ∀ (k j : ℕ) (hj : j < L.length),
      IsBuildingBlock (L[(j + k) % L.length]'(Nat.mod_lt _ hlen)) →
      IsBuildingBlock L[j] := by
    intro k
    induction k with
    | zero =>
      intro j hj h
      have hidx : (j + 0) % L.length = j := by simp [Nat.mod_eq_of_lt hj]
      simp only [hidx] at h
      exact h
    | succ k ih =>
      intro j hj h
      have hj1 : (j + 1) % L.length < L.length := Nat.mod_lt _ hlen
      have hidx : ((j + 1) % L.length + k) % L.length = (j + (k + 1)) % L.length := by
        rw [Nat.add_mod ((j + 1) % L.length) k, Nat.mod_mod, ← Nat.add_mod]
        ring_nf
      have h' : IsBuildingBlock (L[((j + 1) % L.length + k) % L.length]'(Nat.mod_lt _ hlen)) := by
        convert h using 2
      exact pred_isBuildingBlock (ih _ hj1 h') (hL.2 j hj)
  let k := (i₀ + L.length - i) % L.length
  have hreach : (i + k) % L.length = i₀ := by
    dsimp only [k]
    rw [Nat.add_mod i ((i₀ + L.length - i) % L.length), Nat.mod_mod, ← Nat.add_mod]
    have hsum : i + (i₀ + L.length - i) = i₀ + L.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
  apply hback k i hi
  convert hv₀ using 2

/-! ### Transition rules among $u = (9, 12, 15)$, $v = (3, 25, 26)$, and $w = (9, 10, 17)$ -/

/-- In any $n$-sociable cycle, every copy of $(9, 12, 15)$ is immediately followed by a copy of
$(3, 25, 26)$. -/
theorem succ_of_congruent_u {L : List HeronianTriangle} (hL : IsSociableCycle L)
    {i : ℕ} (hi : i < L.length) (hu : L[i].AreCongruent triNineTwelveFifteen) :
    (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).AreCongruent
      triThreeTwentyFiveTwentySix := by
  have hlen : 0 < L.length := by omega
  let H' := L[(i + 1) % L.length]'(Nat.mod_lt _ hlen)
  have hstep : H'.perimeter = 54 := by
    rw [← hL.2 i hi, hu.area_eq]
    decide
  rcases mem_isSociableCycle_isBuildingBlock hL (List.getElem_mem (Nat.mod_lt _ hlen)) with
    hu' | hv' | hw'
  · exfalso; rw [hu'.perimeter_eq] at hstep; revert hstep; decide
  · exact hv'
  · exfalso; rw [hw'.perimeter_eq] at hstep; revert hstep; decide

/-- In any $n$-sociable cycle, every copy of $(3, 25, 26)$ or $(9, 10, 17)$ is immediately followed
by a copy of $(9, 12, 15)$ or $(9, 10, 17)$. -/
theorem succ_of_congruent_v_or_w {L : List HeronianTriangle} (hL : IsSociableCycle L)
    {i : ℕ} (hi : i < L.length)
    (hvw : L[i].AreCongruent triThreeTwentyFiveTwentySix ∨
      L[i].AreCongruent triNineTenSeventeen) :
    (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).AreCongruent triNineTwelveFifteen ∨
    (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).AreCongruent triNineTenSeventeen := by
  have hlen : 0 < L.length := by omega
  let H' := L[(i + 1) % L.length]'(Nat.mod_lt _ hlen)
  have hstep : H'.perimeter = 36 := by
    rw [← hL.2 i hi]
    rcases hvw with hv | hw
    · rw [hv.area_eq]; decide
    · rw [hw.area_eq]; decide
  rcases mem_isSociableCycle_isBuildingBlock hL (List.getElem_mem (Nat.mod_lt _ hlen)) with
    hu' | hv' | hw'
  · exact Or.inl hu'
  · exfalso; rw [hv'.perimeter_eq] at hstep; revert hstep; decide
  · exact Or.inr hw'

/-- Conversely, any list of triangles congruent to $u, v, w$ containing at least one copy of $v$
and obeying the transition laws $u \to v$ and $\{v, w\} \to \{u, w\}$ is an $n$-sociable cycle. -/
theorem isSociableCycle_of_transitions {L : List HeronianTriangle}
    (hv_exists : ∃ H ∈ L, H.AreCongruent triThreeTwentyFiveTwentySix)
    (hblock : ∀ H ∈ L, IsBuildingBlock H)
    (htrans_u : ∀ (i : ℕ) (hi : i < L.length),
      L[i].AreCongruent triNineTwelveFifteen →
      (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).AreCongruent
        triThreeTwentyFiveTwentySix)
    (htrans_vw : ∀ (i : ℕ) (hi : i < L.length),
      (L[i].AreCongruent triThreeTwentyFiveTwentySix ∨ L[i].AreCongruent triNineTenSeventeen) →
      (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).AreCongruent triNineTwelveFifteen ∨
      (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))).AreCongruent triNineTenSeventeen) :
    IsSociableCycle L := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, hH, hv⟩ := hv_exists
    refine ⟨H, hH, fun heq ↦ ?_⟩
    have ha : H.area = 36 := by rw [hv.area_eq]; decide
    have hp : H.perimeter = 54 := by rw [hv.perimeter_eq]; decide
    rw [HeronianTriangle.isEquable_def] at heq
    omega
  · intro i hi
    have hlen : 0 < L.length := by omega
    rcases hblock L[i] (List.getElem_mem hi) with hu | hv | hw
    · have hv' := htrans_u i hi hu
      rw [hu.area_eq, hv'.perimeter_eq]
      decide
    · rcases htrans_vw i hi (Or.inl hv) with hu' | hw'
      · rw [hv.area_eq, hu'.perimeter_eq]; decide
      · rw [hv.area_eq, hw'.perimeter_eq]; decide
    · rcases htrans_vw i hi (Or.inr hw) with hu' | hw'
      · rw [hw.area_eq, hu'.perimeter_eq]; decide
      · rw [hw.area_eq, hw'.perimeter_eq]; decide

/-! ### Uniqueness for $n = 2$ and $n = 3$ (**Figure 1**) -/

/-- **Figure 1 (left)**: Up to cyclic rotation and triangle congruence,
$[(9, 12, 15), (3, 25, 26)]$ is the unique $2$-sociable Heronian cycle. -/
theorem unique_two_sociable_cycle {L : List HeronianTriangle}
    (hL : IsSociableCycle L) (hlen : L.length = 2) :
    IsCycleCongruent L [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] := by
  rcases L with _ | ⟨H₀, _ | ⟨H₁, _ | _⟩⟩ <;> simp at hlen
  have h0_mem : H₀ ∈ [H₀, H₁] := by simp
  have h1_mem : H₁ ∈ [H₀, H₁] := by simp
  rcases mem_isSociableCycle_isBuildingBlock hL h0_mem with hu0 | hv0 | hw0
  · have hv1 : H₁.AreCongruent triThreeTwentyFiveTwentySix := by
      simpa using succ_of_congruent_u hL (i := 0) (by simp) hu0
    refine List.isRotated_iff_mod.mpr ⟨0, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.rotate_zero, List.cons.injEq, and_true]
    exact ⟨hu0, hv1⟩
  · have hu1 : H₁.AreCongruent triNineTwelveFifteen := by
      have hstep : H₁.area = 54 := by
        have h : H₁.area = H₀.perimeter := by simpa using hL.2 1 (by simp)
        rw [h, hv0.perimeter_eq]
        decide
      exact (heronian_area_fiftyFour_iff H₁).mp hstep
    refine List.isRotated_iff_mod.mpr ⟨1, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.rotate_cons_succ, List.rotate_zero,
      List.cons_append, List.nil_append, List.cons.injEq, and_true]
    exact ⟨hu1, hv0⟩
  · exfalso
    obtain ⟨H, hH, hlt⟩ := exists_area_lt_perimeter_of_isSociableCycle hL
    have hv := unique_area_lt_perimeter_in_isSociableCycle hL hH hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl
    · rw [HeronianTriangle.areCongruent_def] at hv hw0; rw [hw0] at hv; revert hv; decide
    · have hstep0 : H₀.area = H.perimeter := by
        simpa using hL.2 0 (by simp)
      rw [hw0.area_eq, hv.perimeter_eq] at hstep0
      revert hstep0; decide

/-- **Figure 1 (right)**: Up to cyclic rotation and triangle congruence,
$[(9, 12, 15), (3, 25, 26), (9, 10, 17)]$ is the unique $3$-sociable Heronian cycle. -/
theorem unique_three_sociable_cycle {L : List HeronianTriangle}
    (hL : IsSociableCycle L) (hlen : L.length = 3) :
    IsCycleCongruent L
      [triNineTwelveFifteen, triThreeTwentyFiveTwentySix, triNineTenSeventeen] := by
  rcases L with _ | ⟨H₀, _ | ⟨H₁, _ | ⟨H₂, _ | _⟩⟩⟩ <;> simp at hlen
  have hstep0 : H₀.area = H₁.perimeter := by simpa using hL.2 0 (by simp)
  have hstep1 : H₁.area = H₂.perimeter := by simpa using hL.2 1 (by simp)
  have hstep2 : H₂.area = H₀.perimeter := by simpa using hL.2 2 (by simp)
  have h0 := mem_isSociableCycle_isBuildingBlock hL (by simp : H₀ ∈ [H₀, H₁, H₂])
  have h1 := mem_isSociableCycle_isBuildingBlock hL (by simp : H₁ ∈ [H₀, H₁, H₂])
  have h2 := mem_isSociableCycle_isBuildingBlock hL (by simp : H₂ ∈ [H₀, H₁, H₂])
  rcases h0 with hu0 | hv0 | hw0 <;>
    rcases h1 with hu1 | hv1 | hw1 <;>
    (try (exfalso; first
      | (rw [hu0.area_eq, hu1.perimeter_eq] at hstep0; revert hstep0; decide)
      | (rw [hu0.area_eq, hw1.perimeter_eq] at hstep0; revert hstep0; decide)
      | (rw [hv0.area_eq, hv1.perimeter_eq] at hstep0; revert hstep0; decide)
      | (rw [hw0.area_eq, hv1.perimeter_eq] at hstep0; revert hstep0; decide))) <;>
    rcases h2 with hu2 | hv2 | hw2 <;>
    (try (exfalso; first
      | (rw [hu1.area_eq, hu2.perimeter_eq] at hstep1; revert hstep1; decide)
      | (rw [hu1.area_eq, hw2.perimeter_eq] at hstep1; revert hstep1; decide)
      | (rw [hv1.area_eq, hv2.perimeter_eq] at hstep1; revert hstep1; decide)
      | (rw [hw1.area_eq, hv2.perimeter_eq] at hstep1; revert hstep1; decide)
      | (rw [hu2.area_eq, hu0.perimeter_eq] at hstep2; revert hstep2; decide)
      | (rw [hu2.area_eq, hw0.perimeter_eq] at hstep2; revert hstep2; decide)
      | (rw [hv2.area_eq, hv0.perimeter_eq] at hstep2; revert hstep2; decide)
      | (rw [hw2.area_eq, hv0.perimeter_eq] at hstep2; revert hstep2; decide)))
  · refine List.isRotated_iff_mod.mpr ⟨0, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.rotate_zero, List.cons.injEq, and_true]
    exact ⟨hu0, hv1, hw2⟩
  · refine List.isRotated_iff_mod.mpr ⟨2, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.rotate_cons_succ, List.rotate_zero,
      List.cons_append, List.nil_append, List.cons.injEq, and_true]
    exact ⟨hu2, hv0, hw1⟩
  · refine List.isRotated_iff_mod.mpr ⟨1, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.rotate_cons_succ, List.rotate_zero,
      List.cons_append, List.nil_append, List.cons.injEq, and_true]
    exact ⟨hu1, hv2, hw0⟩
  · exfalso
    obtain ⟨H, hH, hlt⟩ := exists_area_lt_perimeter_of_isSociableCycle hL
    have hv := unique_area_lt_perimeter_in_isSociableCycle hL hH hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl
    · rw [HeronianTriangle.areCongruent_def] at hv hw0; rw [hw0] at hv; revert hv; decide
    · rw [HeronianTriangle.areCongruent_def] at hv hw1; rw [hw1] at hv; revert hv; decide
    · rw [HeronianTriangle.areCongruent_def] at hv hw2; rw [hw2] at hv; revert hv; decide

/-! ### General $n$-sociable families, $\lfloor n/2 \rfloor$ distinct cycles, and Figures 2–3 -/

/-- The canonical $n$-sociable Heronian cycle $[(9, 12, 15), (3, 25, 26), (9, 10, 17), \dots,
(9, 10, 17)]$ of length $n \ge 2$ (`thepaper.tex:151-156`). -/
def canonicalCycle (n : ℕ) : List HeronianTriangle :=
  [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
    List.replicate (n - 2) triNineTenSeventeen

/-- The $k$-block $n$-sociable Heronian cycle consisting of $k$ copies of the amicable pair
$[(9, 12, 15), (3, 25, 26)]$ followed by $n - 2k$ copies of the equable triangle $(9, 10, 17)$
(`thepaper.tex:157-169`). -/
def blockCycle (n k : ℕ) : List HeronianTriangle :=
  (List.replicate k [triNineTwelveFifteen, triThreeTwentyFiveTwentySix]).flatten ++
    List.replicate (n - 2 * k) triNineTenSeventeen

theorem blockCycle_length {n k : ℕ} (hk : 2 * k ≤ n) :
    (blockCycle n k).length = n := by
  simp only [blockCycle, List.length_append, List.length_flatten, List.map_replicate,
    List.length_cons, List.length_nil, List.sum_replicate, smul_eq_mul, List.length_replicate]
  omega

theorem canonicalCycle_eq_blockCycle_one (n : ℕ) :
    canonicalCycle n = blockCycle n 1 := by
  simp [canonicalCycle, blockCycle]

private theorem replicate_pair_flatten_length (k : ℕ) :
    ((List.replicate k [triNineTwelveFifteen, triThreeTwentyFiveTwentySix]).flatten).length =
      2 * k := by
  simp only [List.length_flatten, List.map_replicate, List.length_cons, List.length_nil,
    List.sum_replicate, smul_eq_mul]
  omega

private theorem getElem_replicate_pair_flatten (k j : ℕ) (hj : j < 2 * k) :
    ((List.replicate k [triNineTwelveFifteen, triThreeTwentyFiveTwentySix]).flatten)[j]'(by
      rw [replicate_pair_flatten_length]; exact hj) =
      if j % 2 = 0 then triNineTwelveFifteen else triThreeTwentyFiveTwentySix := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases j with _ | _ | j
    · simp [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    · simp [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    · simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
        List.getElem_cons_succ]
      have hmod : (j + 2) % 2 = j % 2 := by omega
      rw [hmod]
      exact ih j (by omega)

/-- Every `blockCycle n k` with $1 \le k$ and $2k \le n$ is an $n$-sociable Heronian cycle. -/
theorem blockCycle_isSociableCycle {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    IsSociableCycle (blockCycle n k) := by
  have hlen : (blockCycle n k).length = n := blockCycle_length hk2
  have hget_prefix : ∀ (j : ℕ) (hj : j < 2 * k),
      (blockCycle n k)[j]'(by omega) =
        if j % 2 = 0 then triNineTwelveFifteen else triThreeTwentyFiveTwentySix := by
    intro j hj
    simp only [blockCycle,
      List.getElem_append_left (by rw [replicate_pair_flatten_length]; exact hj)]
    exact getElem_replicate_pair_flatten k j hj
  have hget_suffix : ∀ (j : ℕ) (hj1 : 2 * k ≤ j) (hj2 : j < n),
      (blockCycle n k)[j]'(by omega) = triNineTenSeventeen := by
    intro j hj1 hj2
    have hplen :
        ((List.replicate k [triNineTwelveFifteen, triThreeTwentyFiveTwentySix]).flatten).length ≤
          j := by
      rw [replicate_pair_flatten_length]
      exact hj1
    simp only [blockCycle, List.getElem_append_right hplen, List.getElem_replicate]
  apply isSociableCycle_of_transitions
  · refine ⟨(blockCycle n k)[1]'(by omega), List.getElem_mem _, ?_⟩
    rw [hget_prefix 1 (by omega)]
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte]
    exact HeronianTriangle.AreCongruent.refl _
  · intro H hH
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hH
    by_cases hlt : j < 2 * k
    · rw [hget_prefix j hlt]
      split_ifs
      · exact Or.inl (HeronianTriangle.AreCongruent.refl _)
      · exact Or.inr (Or.inl (HeronianTriangle.AreCongruent.refl _))
    · rw [hget_suffix j (by omega) (by omega)]
      exact Or.inr (Or.inr (HeronianTriangle.AreCongruent.refl _))
  · intro i hi hu
    have hlt : i < 2 * k := by
      by_contra hge
      rw [hget_suffix i (by omega) (by omega)] at hu
      rw [HeronianTriangle.areCongruent_def] at hu; revert hu; decide
    rw [hget_prefix i hlt] at hu
    have heven : i % 2 = 0 := by
      by_contra hodd
      simp only [hodd, ↓reduceIte] at hu
      rw [HeronianTriangle.areCongruent_def] at hu; revert hu; decide
    have hi1 : i + 1 < 2 * k := by omega
    have hmod : (i + 1) % (blockCycle n k).length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    rw [hget_prefix (i + 1) hi1]
    have hodd1 : (i + 1) % 2 ≠ 0 := by omega
    simp only [hodd1, ↓reduceIte]
    exact HeronianTriangle.AreCongruent.refl _
  · intro i hi hvw
    have hlen_pos : 0 < (blockCycle n k).length := by rw [hlen]; omega
    have hmod_lt : (i + 1) % (blockCycle n k).length < n := by
      have h := Nat.mod_lt (i + 1) hlen_pos
      omega
    by_cases hlt : (i + 1) % (blockCycle n k).length < 2 * k
    · rw [hget_prefix _ hlt]
      have heven : ((i + 1) % (blockCycle n k).length) % 2 = 0 := by
        by_cases hi_last : i + 1 = n
        · have h0 : (i + 1) % (blockCycle n k).length = 0 := by rw [hlen, hi_last, Nat.mod_self]
          simp [h0]
        · have h0 : (i + 1) % (blockCycle n k).length = i + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h0] at hlt ⊢
          have hi_lt : i < 2 * k := by omega
          rw [hget_prefix i hi_lt] at hvw
          by_cases hie : i % 2 = 0
          · exfalso
            simp only [hie, ↓reduceIte] at hvw
            rcases hvw with h | h <;>
              (rw [HeronianTriangle.areCongruent_def] at h; revert h; decide)
          · omega
      simp only [heven, ↓reduceIte]
      exact Or.inl (HeronianTriangle.AreCongruent.refl _)
    · rw [hget_suffix _ (by omega) hmod_lt]
      exact Or.inr (HeronianTriangle.AreCongruent.refl _)

theorem canonicalCycle_isSociableCycle {n : ℕ} (hn : 2 ≤ n) :
    IsSociableCycle (canonicalCycle n) := by
  rw [canonicalCycle_eq_blockCycle_one]
  exact blockCycle_isSociableCycle (by decide) (by omega)

/-- Number of triangles in $L$ congruent to $(3, 25, 26)$. -/
def countV (L : List HeronianTriangle) : ℕ :=
  ((L.map HeronianTriangle.sortedSides).filter
    (fun s ↦ decide (s = triThreeTwentyFiveTwentySix.sortedSides))).length

theorem IsCycleCongruent.countV_eq {L₁ L₂ : List HeronianTriangle}
    (hc : IsCycleCongruent L₁ L₂) : countV L₁ = countV L₂ :=
  (hc.perm.filter _).length_eq

theorem blockCycle_countV {n k : ℕ} (hk : 2 * k ≤ n) :
    countV (blockCycle n k) = k := by
  simp only [countV, blockCycle, List.map_append, List.map_flatten, List.map_replicate,
    List.map_cons, List.map_nil, List.filter_append, List.length_append]
  have h1 : (((List.replicate k [triNineTwelveFifteen.sortedSides,
      triThreeTwentyFiveTwentySix.sortedSides]).flatten).filter
        (fun s ↦ decide (s = triThreeTwentyFiveTwentySix.sortedSides))).length = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.filter_cons, List.filter_append,
        List.length_append]
      rw [ih (by omega)]
      have hd1 : decide (triNineTwelveFifteen.sortedSides =
          triThreeTwentyFiveTwentySix.sortedSides) = false := by decide
      simp [hd1, Nat.add_comm]
  have h2 : ((List.replicate (n - 2 * k) triNineTenSeventeen.sortedSides).filter
      (fun s ↦ decide (s = triThreeTwentyFiveTwentySix.sortedSides))).length = 0 := by
    induction (n - 2 * k) with
    | zero => simp
    | succ m ih =>
      simp only [List.replicate_succ, List.filter_cons]
      have hd : decide (triNineTenSeventeen.sortedSides =
          triThreeTwentyFiveTwentySix.sortedSides) = false := by decide
      rw [hd]
      exact ih
  omega

/-- The $\lfloor n/2 \rfloor$ cycles `blockCycle n k` for $1 \le k \le \lfloor n/2 \rfloor$ are
pairwise non-congruent even up to cyclic rotation. -/
theorem blockCycle_not_isCycleCongruent {n k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    (hk₁ : 2 * k₁ ≤ n) (hk₂ : 2 * k₂ ≤ n) :
    ¬ IsCycleCongruent (blockCycle n k₁) (blockCycle n k₂) := by
  intro hc
  have h := hc.countV_eq
  rw [blockCycle_countV hk₁, blockCycle_countV hk₂] at h
  exact hne h

private theorem getElem_append_pair_append (L₁ L₂ : List HeronianTriangle)
    (a b : HeronianTriangle) (j : ℕ) (hj : j < (L₁ ++ [a, b] ++ L₂).length) :
    (L₁ ++ [a, b] ++ L₂)[j] =
      if h1 : j < L₁.length then L₁[j]
      else if h2 : j = L₁.length then a
      else if h3 : j = L₁.length + 1 then b
      else L₂[j - (L₁.length + 2)]'(by simp at hj; omega) := by
  by_cases h1 : j < L₁.length
  · simp [List.append_assoc, List.getElem_append_left h1, h1]
  · by_cases h2 : j = L₁.length
    · subst h2
      simp [List.append_assoc]
    · by_cases h3 : j = L₁.length + 1
      · subst h3
        simp [List.append_assoc]
      · simp only [List.append_assoc, List.getElem_append_right (Nat.not_lt.mp h1),
          dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
        rw [List.getElem_append_right (by simp; omega)]
        simp [Nat.sub_sub]

/-- **Figure 2 (`\label{eq}`, forward)**: Replacing an amicable pair $[(9, 12, 15), (3, 25, 26)]$
in an $n$-sociable cycle by two equable triangles $[(9, 10, 17), (9, 10, 17)]$ preserves the
$n$-sociable cycle property whenever at least one non-equable triangle remains. -/
theorem replace_amicable_with_equable {L₁ L₂ : List HeronianTriangle}
    (hL : IsSociableCycle (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂))
    (hrem : ∃ H ∈ L₁ ++ L₂, ¬ H.IsEquable) :
    IsSociableCycle (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, hH, hneq⟩ := hrem
    refine ⟨H, ?_, hneq⟩
    simp only [List.mem_append] at hH ⊢
    rcases hH with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2
  · intro i hi
    have hlen : (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length =
        (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length := by simp
    have hperim_ne : ∀ (j : ℕ)
        (hj : j < (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length),
        j ≠ L₁.length + 1 →
        (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂)[j].perimeter =
          ((L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
            L₂)[j]'(hlen ▸ hj)).perimeter := by
      intro j hj hne
      rw [getElem_append_pair_append, getElem_append_pair_append]
      split_ifs with h1 h2
      · rfl
      · decide
      · rfl
    by_cases hi0 : i = L₁.length
    · subst hi0
      have hi1 : L₁.length + 1 <
          (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length := by
        simp at hi ⊢
      have hmod : (L₁.length + 1) %
          (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length = L₁.length + 1 :=
        Nat.mod_eq_of_lt hi1
      simp only [hmod]
      rw [getElem_append_pair_append, getElem_append_pair_append]
      simp only [lt_self_iff_false, ↓reduceDIte, add_lt_iff_neg_left, not_lt_zero,
        dite_eq_right (by omega : L₁.length + 1 ≠ L₁.length)]
      decide
    · have harea : (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂)[i].area =
          ((L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
            L₂)[i]'(hlen ▸ hi)).area := by
        rw [getElem_append_pair_append, getElem_append_pair_append]
        split_ifs with h1 h2
        · rfl
        · decide
        · rfl
      have hstep := hL.2 i (hlen ▸ hi)
      have hidx :
          (i + 1) % (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length =
          (i + 1) % (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length := by
        simp
      have hj_ne : (i + 1) % (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length ≠
          L₁.length + 1 := by
        have hlen_gt : L₁.length + 1 <
            (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length := by
          simp at hi ⊢
        by_cases hlast : i + 1 = (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hp := hperim_ne
        ((i + 1) % (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length)
        (Nat.mod_lt _ (by omega)) hj_ne
      calc (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂)[i].area
          = ((L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
              L₂)[i]'(hlen ▸ hi)).area := harea
        _ = ((L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
              L₂)[(i + 1) % (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
                L₂).length]'(Nat.mod_lt _ (by omega))).perimeter := hstep
        _ = ((L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
              L₂)[(i + 1) % (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++
                L₂).length]'(hlen ▸ Nat.mod_lt _ (by omega))).perimeter := by
              simp only [hidx]
        _ = ((L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++
              L₂)[(i + 1) % (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++
                L₂).length]'(Nat.mod_lt _ (by omega))).perimeter := hp.symm

/-- **Figure 2 (`\label{eq}`, converse)**: Replacing two equable triangles
$[(9, 10, 17), (9, 10, 17)]$ in an $n$-sociable cycle by the amicable pair
$[(9, 12, 15), (3, 25, 26)]$ always yields an $n$-sociable cycle. -/
theorem replace_equable_with_amicable {L₁ L₂ : List HeronianTriangle}
    (hL : IsSociableCycle (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂)) :
    IsSociableCycle (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂) := by
  refine ⟨?_, ?_⟩
  · refine ⟨triThreeTwentyFiveTwentySix, ?_, ?_⟩
    · simp
    · rw [HeronianTriangle.isEquable_def]; decide
  · intro i hi
    have hlen : (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length =
        (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length := by simp
    have hperim_ne : ∀ (j : ℕ)
        (hj : j < (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length),
        j ≠ L₁.length + 1 →
        (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂)[j].perimeter =
          ((L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂)[j]'(hlen ▸ hj)).perimeter := by
      intro j hj hne
      rw [getElem_append_pair_append, getElem_append_pair_append]
      split_ifs with h1 h2
      · rfl
      · decide
      · rfl
    by_cases hi0 : i = L₁.length
    · subst hi0
      have hi1 : L₁.length + 1 <
          (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length := by
        simp at hi ⊢
      have hmod : (L₁.length + 1) %
          (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length =
            L₁.length + 1 :=
        Nat.mod_eq_of_lt hi1
      simp only [hmod]
      rw [getElem_append_pair_append, getElem_append_pair_append]
      simp only [lt_self_iff_false, ↓reduceDIte, add_lt_iff_neg_left, not_lt_zero,
        dite_eq_right (by omega : L₁.length + 1 ≠ L₁.length)]
      decide
    · have harea : (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂)[i].area =
          ((L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂)[i]'(hlen ▸ hi)).area := by
        rw [getElem_append_pair_append, getElem_append_pair_append]
        split_ifs with h1 h2
        · rfl
        · decide
        · rfl
      have hstep := hL.2 i (hlen ▸ hi)
      have hidx : (i + 1) % (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++ L₂).length =
          (i + 1) % (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length := by
        simp
      have hj_ne :
          (i + 1) % (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length ≠
            L₁.length + 1 := by
        have hlen_gt : L₁.length + 1 <
            (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length := by
          simp at hi ⊢
        by_cases hlast : i + 1 =
            (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hp := hperim_ne
        ((i + 1) % (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂).length)
        (Nat.mod_lt _ (by omega)) hj_ne
      calc (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++ L₂)[i].area
          = ((L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++
              L₂)[i]'(hlen ▸ hi)).area := harea
        _ = ((L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++
              L₂)[(i + 1) % (L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++
                L₂).length]'(Nat.mod_lt _ (by omega))).perimeter := hstep
        _ = ((L₁ ++ [triNineTenSeventeen, triNineTenSeventeen] ++
              L₂)[(i + 1) % (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
                L₂).length]'(hlen ▸ Nat.mod_lt _ (by omega))).perimeter := by
              simp only [hidx]
        _ = ((L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
              L₂)[(i + 1) % (L₁ ++ [triNineTwelveFifteen, triThreeTwentyFiveTwentySix] ++
                L₂).length]'(Nat.mod_lt _ (by omega))).perimeter := hp.symm

/-- **Figure 3**: Up to cyclic rotation and triangle congruence, there are
precisely two $5$-sociable Heronian cycles: `blockCycle 5 1` ($[(9, 12, 15), (3, 25, 26),
(9, 10, 17), (9, 10, 17), (9, 10, 17)]$) and `blockCycle 5 2` ($[(9, 12, 15), (3, 25, 26),
(9, 12, 15), (3, 25, 26), (9, 10, 17)]$). -/
theorem five_sociable_cycles_classification {L : List HeronianTriangle} (hlen : L.length = 5) :
    IsSociableCycle L ↔
      IsCycleCongruent L (blockCycle 5 1) ∨ IsCycleCongruent L (blockCycle 5 2) := by
  constructor
  · intro hL
    rcases L with _ | ⟨H₀, _ | ⟨H₁, _ | ⟨H₂, _ | ⟨H₃, _ | ⟨H₄, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    have hstep0 : H₀.area = H₁.perimeter := by simpa using hL.2 0 (by simp)
    have hstep1 : H₁.area = H₂.perimeter := by simpa using hL.2 1 (by simp)
    have hstep2 : H₂.area = H₃.perimeter := by simpa using hL.2 2 (by simp)
    have hstep3 : H₃.area = H₄.perimeter := by simpa using hL.2 3 (by simp)
    have hstep4 : H₄.area = H₀.perimeter := by simpa using hL.2 4 (by simp)
    have h0 := mem_isSociableCycle_isBuildingBlock hL (by simp : H₀ ∈ [H₀, H₁, H₂, H₃, H₄])
    have h1 := mem_isSociableCycle_isBuildingBlock hL (by simp : H₁ ∈ [H₀, H₁, H₂, H₃, H₄])
    have h2 := mem_isSociableCycle_isBuildingBlock hL (by simp : H₂ ∈ [H₀, H₁, H₂, H₃, H₄])
    have h3 := mem_isSociableCycle_isBuildingBlock hL (by simp : H₃ ∈ [H₀, H₁, H₂, H₃, H₄])
    have h4 := mem_isSociableCycle_isBuildingBlock hL (by simp : H₄ ∈ [H₀, H₁, H₂, H₃, H₄])
    rcases h0 with hu0 | hv0 | hw0 <;>
      rcases h1 with hu1 | hv1 | hw1 <;>
      (try (exfalso; first
        | (rw [hu0.area_eq, hu1.perimeter_eq] at hstep0; revert hstep0; decide)
        | (rw [hu0.area_eq, hw1.perimeter_eq] at hstep0; revert hstep0; decide)
        | (rw [hv0.area_eq, hv1.perimeter_eq] at hstep0; revert hstep0; decide)
        | (rw [hw0.area_eq, hv1.perimeter_eq] at hstep0; revert hstep0; decide))) <;>
      rcases h2 with hu2 | hv2 | hw2 <;>
      (try (exfalso; first
        | (rw [hu1.area_eq, hu2.perimeter_eq] at hstep1; revert hstep1; decide)
        | (rw [hu1.area_eq, hw2.perimeter_eq] at hstep1; revert hstep1; decide)
        | (rw [hv1.area_eq, hv2.perimeter_eq] at hstep1; revert hstep1; decide)
        | (rw [hw1.area_eq, hv2.perimeter_eq] at hstep1; revert hstep1; decide))) <;>
      rcases h3 with hu3 | hv3 | hw3 <;>
      (try (exfalso; first
        | (rw [hu2.area_eq, hu3.perimeter_eq] at hstep2; revert hstep2; decide)
        | (rw [hu2.area_eq, hw3.perimeter_eq] at hstep2; revert hstep2; decide)
        | (rw [hv2.area_eq, hv3.perimeter_eq] at hstep2; revert hstep2; decide)
        | (rw [hw2.area_eq, hv3.perimeter_eq] at hstep2; revert hstep2; decide))) <;>
      rcases h4 with hu4 | hv4 | hw4 <;>
      (try (exfalso; first
        | (rw [hu3.area_eq, hu4.perimeter_eq] at hstep3; revert hstep3; decide)
        | (rw [hu3.area_eq, hw4.perimeter_eq] at hstep3; revert hstep3; decide)
        | (rw [hv3.area_eq, hv4.perimeter_eq] at hstep3; revert hstep3; decide)
        | (rw [hw3.area_eq, hv4.perimeter_eq] at hstep3; revert hstep3; decide)
        | (rw [hu4.area_eq, hu0.perimeter_eq] at hstep4; revert hstep4; decide)
        | (rw [hu4.area_eq, hw0.perimeter_eq] at hstep4; revert hstep4; decide)
        | (rw [hv4.area_eq, hv0.perimeter_eq] at hstep4; revert hstep4; decide)
        | (rw [hw4.area_eq, hv0.perimeter_eq] at hstep4; revert hstep4; decide)))
    · right; refine List.isRotated_iff_mod.mpr ⟨0, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu0, hv1, hu2, hv3, hw4⟩
    · right; refine List.isRotated_iff_mod.mpr ⟨3, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu3, hv4, hu0, hv1, hw2⟩
    · left; refine List.isRotated_iff_mod.mpr ⟨0, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu0, hv1, hw2, hw3, hw4⟩
    · right; refine List.isRotated_iff_mod.mpr ⟨4, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu4, hv0, hu1, hv2, hw3⟩
    · right; refine List.isRotated_iff_mod.mpr ⟨2, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu2, hv3, hu4, hv0, hw1⟩
    · left; refine List.isRotated_iff_mod.mpr ⟨4, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu4, hv0, hw1, hw2, hw3⟩
    · right; refine List.isRotated_iff_mod.mpr ⟨1, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu1, hv2, hu3, hv4, hw0⟩
    · left; refine List.isRotated_iff_mod.mpr ⟨1, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu1, hv2, hw3, hw4, hw0⟩
    · left; refine List.isRotated_iff_mod.mpr ⟨2, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu2, hv3, hw4, hw0, hw1⟩
    · left; refine List.isRotated_iff_mod.mpr ⟨3, by simp, ?_⟩
      simp only [blockCycle, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.rotate_cons_succ, List.rotate_zero, List.cons.injEq, and_true]
      exact ⟨hu3, hv4, hw0, hw1, hw2⟩
    · exfalso
      obtain ⟨H, hH, hlt⟩ := exists_area_lt_perimeter_of_isSociableCycle hL
      have hv := unique_area_lt_perimeter_in_isSociableCycle hL hH hlt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl | rfl | rfl | rfl
      · rw [HeronianTriangle.areCongruent_def] at hv hw0; rw [hw0] at hv; revert hv; decide
      · rw [HeronianTriangle.areCongruent_def] at hv hw1; rw [hw1] at hv; revert hv; decide
      · rw [HeronianTriangle.areCongruent_def] at hv hw2; rw [hw2] at hv; revert hv; decide
      · rw [HeronianTriangle.areCongruent_def] at hv hw3; rw [hw3] at hv; revert hv; decide
      · rw [HeronianTriangle.areCongruent_def] at hv hw4; rw [hw4] at hv; revert hv; decide
  · rintro (hc | hc)
    · exact (blockCycle_isSociableCycle (n := 5) (k := 1) (by decide) (by decide)).isCycleCongruent
        hc.symm
    · exact (blockCycle_isSociableCycle (n := 5) (k := 2) (by decide) (by decide)).isCycleCongruent
        hc.symm

end Papers.arxiv_2112_05517
