module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.CyclicCounting
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Triangles in Cyclic Symmetric Configurations $v_3$

Formalization in Lean under standard Lean axioms of the complete classification of triangle counts
in cyclic connected symmetric configurations $v_3$ and concrete attainment families for every
admissible value from Section 4 (``) of Erskine, Griggs, and Širáň, *"Fragments
in symmetric configurations with block size 3"* (`arXiv:2108.06795v1`, `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.cyctri`, `Papers.arxiv_2108_06795.cyctri_of_collineation`,
  `Papers.arxiv_2108_06795.cyctri_rat`, `Papers.arxiv_2108_06795.cyctri_real`:
  complete classification of the triangle count `t = triangleCount P L` for every cyclic connected
  symmetric configuration $v_3$: `4v` if `v = 7`, `3v` if `v = 8`, `3t = 7v` (`7v / 3`) if
  `v = 9`, and `t = v`, `3t = 4v` (`4v / 3`), or `t = 2v` if `v ≥ 10`.
- `Papers.arxiv_2108_06795.cyclic_witness_v7`, `Papers.arxiv_2108_06795.cyclic_witness_v8`,
  `Papers.arxiv_2108_06795.cyclic_witness_v9`,
  `Papers.arxiv_2108_06795.cyclic_witness_two_mul`,
  `Papers.arxiv_2108_06795.cyclic_witness_one_mul`,
  `Papers.arxiv_2108_06795.cyclic_witness_four_thirds`:
  concrete cyclic symmetric configuration witnesses attaining `t = 28` (`v = 7`), `t = 24`
  (`v = 8`), `t = 21` (`v = 9`), `t = 2v` (`v ≥ 10`), `t = v` (`v ≥ 13`), and `3t = 4v`
  (`v = 3k`, `k ≥ 4`).

## Source correspondence

- `Fragments.tex`:
  - Section ``, Theorem `` (lines 200–211): classification of
    triangle counts in cyclic symmetric configurations $v_3$ for $v = 7, 8, 9$ and $v \geq 10$,
    including the doubling case $b = 2a$ / $c = 2a$, the `3`-torsion case $a = v / 3$ /
    $2v / 3$, and simultaneous-case disconnection for $v \geq 10$.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section CyclicTriangleClassification

private lemma zmod_coe_ne_zero_of_pos_lt {v x : ℕ} (hx0 : 1 ≤ x) (hxv : x < v) :
    (x : ZMod v) ≠ 0 := by
  have : NeZero v := ⟨by omega⟩
  intro h
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff x v).mp h)
  omega

private lemma cyclicLine_solCard_v7 (a b : ZMod 7)
    (hD : ({0, a, a + b} : Finset (ZMod 7)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod 7) (Configuration.CyclicLine 7 {0, a, a + b})) :
    ((cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
      fun x : ZMod 7 × ZMod 7 × ZMod 7 ↦ x.1 + x.2.1 + x.2.2 = 0).card = 30 := by
  obtain ⟨h0S, hcard, _⟩ := cyclicSymmDiffSet_properties a b hD hPL
  have heq : cyclicSymmDiffSet a b = Finset.univ.erase (0 : ZMod 7) :=
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ h0S (h ▸ hx), Finset.mem_univ x⟩)
      (by rw [hcard]; decide)
  rw [heq]; decide

private lemma cyclicLine_solCard_v8 (a b : ZMod 8)
    (hD : ({0, a, a + b} : Finset (ZMod 8)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod 8) (Configuration.CyclicLine 8 {0, a, a + b})) :
    ((cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
      fun x : ZMod 8 × ZMod 8 × ZMod 8 ↦ x.1 + x.2.1 + x.2.2 = 0).card = 24 := by
  obtain ⟨h0S, hcard, _, htwo, _⟩ := cyclicSymmDiffSet_properties a b hD hPL
  have h4S : (4 : ZMod 8) ∉ cyclicSymmDiffSet a b := fun h4 ↦ htwo 4 h4 (by decide)
  have heq : cyclicSymmDiffSet a b = (Finset.univ.erase (0 : ZMod 8)).erase 4 :=
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ h4S (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h ↦ h0S (h ▸ hx), Finset.mem_univ x⟩⟩)
      (by rw [hcard]; decide)
  rw [heq]; decide

private lemma cyclicLine_solCard_v9 (a b : ZMod 9)
    (hD : ({0, a, a + b} : Finset (ZMod 9)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod 9) (Configuration.CyclicLine 9 {0, a, a + b})) :
    ((cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
      fun x : ZMod 9 × ZMod 9 × ZMod 9 ↦ x.1 + x.2.1 + x.2.2 = 0).card = 20 := by
  obtain ⟨_, hcard, _⟩ := cyclicSymmDiffSet_properties a b hD hPL
  have hall : ∀ x y : ZMod 9,
      ({x, -x, y, -y, -(x + y), x + y} : Finset (ZMod 9)).card = 6 →
      ((({x, -x, y, -y, -(x + y), x + y} : Finset (ZMod 9)) ×ˢ
        ({x, -x, y, -y, -(x + y), x + y} : Finset (ZMod 9)) ×ˢ
        ({x, -x, y, -y, -(x + y), x + y} : Finset (ZMod 9))).filter
        fun t : ZMod 9 × ZMod 9 × ZMod 9 ↦ t.1 + t.2.1 + t.2.2 = 0).card = 20 := by decide
  rw [cyclicSymmDiffSet_def] at hcard ⊢
  exact hall a b hcard

private def cyclicRepeatSet {v : ℕ} (a b : ZMod v) : Finset (ZMod v) :=
  (cyclicSymmDiffSet a b).filter fun u ↦ -2 * u ∈ cyclicSymmDiffSet a b

private lemma isUnit_of_levi_connected {v : ℕ} [NeZero v] (a b : ZMod v)
    (hConn :
      (Configuration.leviGraph (ZMod v) (Configuration.CyclicLine v {0, a, a + b})).Connected)
    {u : ZMod v} (ha : ∃ k₀ : ℤ, a = k₀ * u) (hb : ∃ k₁ : ℤ, b = k₁ * u) :
    IsUnit u := by
  let D : Finset (ZMod v) := {0, a, a + b}
  let R : ZMod v ⊕ Configuration.CyclicLine v D → Prop :=
    Sum.elim (fun p ↦ ∃ c₀ c₁ : ℤ, p = c₀ * a + c₁ * b)
      (fun l ↦ ∃ c₀ c₁ : ℤ, l.shift = c₀ * a + c₁ * b)
  have hR_adj : ∀ {x y : ZMod v ⊕ Configuration.CyclicLine v D},
      (Configuration.leviGraph (ZMod v) (Configuration.CyclicLine v D)).Adj x y →
      (R x ↔ R y) := by
    have hmem : ∀ {p : ZMod v} {l : Configuration.CyclicLine v D},
        p ∈ l → (R (Sum.inl p) ↔ R (Sum.inr l)) := fun {p l} hpl ↦ by
      rw [Configuration.CyclicLine.mem_iff] at hpl
      have hd : ∃ e₀ e₁ : ℤ, p - l.shift = e₀ * a + e₁ * b := by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hpl
        rcases hpl with h | h | h
        · exact ⟨0, 0, by rw [h]; simp⟩
        · exact ⟨1, 0, by rw [h]; simp⟩
        · exact ⟨1, 1, by rw [h]; simp⟩
      obtain ⟨e₀, e₁, he⟩ := hd
      refine ⟨fun ⟨c₀, c₁, hp⟩ ↦ ⟨c₀ - e₀, c₁ - e₁, by push_cast; linear_combination hp - he⟩,
        fun ⟨c₀, c₁, hl⟩ ↦ ⟨c₀ + e₀, c₁ + e₁, by push_cast; linear_combination hl + he⟩⟩
    rintro (p | l) (q | m) hadj
    · exact False.elim hadj
    · exact hmem hadj
    · exact (hmem hadj).symm
    · exact False.elim hadj
  have hR_walk : ∀ {x y : ZMod v ⊕ Configuration.CyclicLine v D},
      (Configuration.leviGraph (ZMod v) (Configuration.CyclicLine v D)).Walk x y →
      (R x ↔ R y) := fun w ↦ by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hR_adj h).trans ih
  obtain ⟨w01⟩ := hConn.preconnected (Sum.inl (0 : ZMod v)) (Sum.inl (1 : ZMod v))
  obtain ⟨c₀, c₁, h1⟩ := (hR_walk w01).mp ⟨0, 0, by simp⟩
  obtain ⟨k₀, rfl⟩ := ha
  obtain ⟨k₁, rfl⟩ := hb
  exact IsUnit.of_mul_eq_one (c₀ * k₀ + c₁ * k₁ : ZMod v) (by linear_combination -h1)

private lemma cyclicSymmDiffSet_eq_six_mul {v : ℕ} (a b u : ZMod v)
    (hu0 : u ≠ 0) (hu3 : 3 * u ≠ 0)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b}))
    (huS : u ∈ cyclicSymmDiffSet a b) (hu2S : -2 * u ∈ cyclicSymmDiffSet a b) :
    cyclicSymmDiffSet a b = {u, -u, 2 * u, -2 * u, 3 * u, -3 * u} := by
  obtain ⟨_, d02, _, d04, _, _, d13, _, d15, _, d24, _, _, d35, _⟩ :=
    cyclicSymmDiffSet_distinct a b hD hPL
  have htriple : ∃ v₁ v₂ : ZMod v, u + v₁ + v₂ = 0 ∧ u ≠ v₁ ∧ u ≠ v₂ ∧
      cyclicSymmDiffSet a b = {u, -u, v₁, -v₁, v₂, -v₂} := by
    rw [mem_cyclicSymmDiffSet] at huS
    rcases huS with h | h | h | h | h | h <;> rw [h]
    · refine ⟨b, -(a + b), by ring, d02, d04, ?_⟩
      ext x; simp only [cyclicSymmDiffSet_def, Finset.mem_insert, Finset.mem_singleton, neg_neg]
    · refine ⟨-b, a + b, by ring, d13, d15, ?_⟩
      ext x; simp only [cyclicSymmDiffSet_def, Finset.mem_insert, Finset.mem_singleton, neg_neg]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [eq_self, true_or, or_true]
    · refine ⟨-(a + b), a, by ring, d24, d02.symm, ?_⟩
      ext x; simp only [cyclicSymmDiffSet_def, Finset.mem_insert, Finset.mem_singleton, neg_neg]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [eq_self, true_or, or_true]
    · refine ⟨a + b, -a, by ring, d35, d13.symm, ?_⟩
      ext x; simp only [cyclicSymmDiffSet_def, Finset.mem_insert, Finset.mem_singleton, neg_neg]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [eq_self, true_or, or_true]
    · refine ⟨a, b, by ring, d04.symm, d24.symm, ?_⟩
      ext x; simp only [cyclicSymmDiffSet_def, Finset.mem_insert, Finset.mem_singleton, neg_neg]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [eq_self, true_or, or_true]
    · refine ⟨-a, -b, by ring, d15.symm, d35.symm, ?_⟩
      ext x; simp only [cyclicSymmDiffSet_def, Finset.mem_insert, Finset.mem_singleton, neg_neg]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [eq_self, true_or, or_true]
  obtain ⟨v₁, v₂, hsum, huv1, huv2, hSeq⟩ := htriple
  rw [hSeq] at hu2S ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu2S
  rcases hu2S with h | h | h | h | h | h
  · exact absurd (by linear_combination -h : 3 * u = 0) hu3
  · exact absurd (by linear_combination -h : u = 0) hu0
  · exact absurd (by linear_combination -(hsum + h) : u = v₂) huv2
  · have hv1_eq : v₁ = 2 * u := by linear_combination h
    have hv2_eq : v₂ = -3 * u := by linear_combination hsum - hv1_eq
    rw [hv1_eq, hv2_eq]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, neg_mul, neg_neg]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [eq_self, true_or, or_true]
  · exact absurd (by linear_combination -(hsum + h) : u = v₁) huv1
  · have hv2_eq : v₂ = 2 * u := by linear_combination h
    have hv1_eq : v₁ = -3 * u := by linear_combination hsum - hv2_eq
    rw [hv1_eq, hv2_eq]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, neg_mul, neg_neg]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [eq_self, true_or, or_true]

private lemma cyclicRepeatSet_case_three_ne {v : ℕ} (hv10 : 10 ≤ v) [NeZero v] (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b}))
    (hConn :
      (Configuration.leviGraph (ZMod v) (Configuration.CyclicLine v {0, a, a + b})).Connected)
    {u : ZMod v} (hu : u ∈ cyclicRepeatSet a b) (hu3 : 3 * u ≠ 0) :
    cyclicRepeatSet a b = {u, -u} ∧
    ((cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
      fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0).card = 18 := by
  obtain ⟨h0S, _, hneg, htwo, _⟩ := cyclicSymmDiffSet_properties a b hD hPL
  rw [cyclicRepeatSet, Finset.mem_filter] at hu
  obtain ⟨huS, hu2S⟩ := hu
  have hu0 : u ≠ 0 := fun h ↦ h0S (h ▸ huS)
  have hS_eq : cyclicSymmDiffSet a b = {u, -u, 2 * u, -2 * u, 3 * u, -3 * u} :=
    cyclicSymmDiffSet_eq_six_mul a b u hu0 hu3 hD hPL huS hu2S
  have hcomb : ∀ x ∈ cyclicSymmDiffSet a b, ∃ k : ℤ, -3 ≤ k ∧ k ≤ 3 ∧ k ≠ 0 ∧ x = k * u :=
    fun x hx ↦ by
      rw [hS_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by omega, by omega, by simp⟩
      · exact ⟨-1, by omega, by omega, by omega, by simp⟩
      · exact ⟨2, by omega, by omega, by omega, by simp⟩
      · exact ⟨-2, by omega, by omega, by omega, by simp⟩
      · exact ⟨3, by omega, by omega, by omega, by simp⟩
      · exact ⟨-3, by omega, by omega, by omega, by simp⟩
  have hu_unit : IsUnit u := isUnit_of_levi_connected a b hConn
    (let ⟨k, _, _, _, hk⟩ := hcomb a (by simp); ⟨k, hk⟩)
    (let ⟨k, _, _, _, hk⟩ := hcomb b (by simp); ⟨k, hk⟩)
  have hint_ne :
      ∀ k : ℤ, k ≠ 0 → -9 ≤ k → k ≤ 9 → (k : ZMod v) * u ≠ 0 := fun k hk0 hk1 hk2 h ↦ by
    have hz : (k : ZMod v) = 0 := hu_unit.mul_left_eq_zero.mp h
    have hlt : k.natAbs < v := by omega
    have hne := zmod_coe_ne_zero_of_pos_lt (Int.natAbs_pos.mpr hk0) hlt
    rcases Int.natAbs_eq k with hk | hk
    · exact hne (by rw [← Int.cast_natCast, ← hk, hz])
    · exact hne (by
        rw [← Int.cast_natCast, show (k.natAbs : ℤ) = -k by omega, Int.cast_neg, hz, neg_zero])
  have hH_eq : cyclicRepeatSet a b = {u, -u} := by
    ext y
    rw [cyclicRepeatSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hyS, hy2S⟩
      obtain ⟨m, hm1, hm2, _, hm_eq⟩ := hcomb (-2 * y) hy2S
      rw [hS_eq] at hyS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hcast : ((-4 - m : ℤ) : ZMod v) * u = 0 := by push_cast; linear_combination hm_eq
        exact absurd hcast (hint_ne (-4 - m) (by omega) (by omega) (by omega))
      · have hcast : ((4 - m : ℤ) : ZMod v) * u = 0 := by push_cast; linear_combination hm_eq
        exact absurd hcast (hint_ne (4 - m) (by omega) (by omega) (by omega))
      · have hcast : ((-6 - m : ℤ) : ZMod v) * u = 0 := by push_cast; linear_combination hm_eq
        exact absurd hcast (hint_ne (-6 - m) (by omega) (by omega) (by omega))
      · have hcast : ((6 - m : ℤ) : ZMod v) * u = 0 := by push_cast; linear_combination hm_eq
        exact absurd hcast (hint_ne (6 - m) (by omega) (by omega) (by omega))
    · rintro (rfl | rfl)
      · exact ⟨huS, hu2S⟩
      · exact ⟨hneg u huS, by rw [show -2 * -u = -(-2 * u) by ring]; exact hneg _ hu2S⟩
  refine ⟨hH_eq, ?_⟩
  let Sol := (cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
    fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0
  let Extra : Finset (ZMod v × ZMod v × ZMod v) :=
    {(u, u, -2 * u), (u, -2 * u, u), (-2 * u, u, u),
     (-u, -u, 2 * u), (-u, 2 * u, -u), (2 * u, -u, -u)}
  have hExtra_eq : Sol \ cyclicBaseTriples a b = Extra := by
    ext ⟨x₀, x₁, x₂⟩
    rw [mem_sol_sdiff_baseTriples_iff a b hD hPL]
    constructor
    · rintro ⟨hx₀, hx₁, hx₂, hsum, hrep⟩
      have hmem_of_rep :
          ∀ {y z : ZMod v}, y ∈ cyclicSymmDiffSet a b → z ∈ cyclicSymmDiffSet a b →
            y + y + z = 0 → y = u ∨ y = -u := fun {y z} hyS hzS hyz ↦ by
        have hyH : y ∈ cyclicRepeatSet a b :=
          Finset.mem_filter.mpr ⟨hyS, (by linear_combination hyz : z = -2 * y) ▸ hzS⟩
        rwa [hH_eq, Finset.mem_insert, Finset.mem_singleton] at hyH
      simp only [Extra, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hrep with rfl | rfl | rfl
      · rcases hmem_of_rep hx₀ hx₂ hsum with rfl | rfl
        · left; exact ⟨rfl, rfl, by linear_combination hsum⟩
        · right; right; right; left; exact ⟨rfl, rfl, by linear_combination hsum⟩
      · rcases hmem_of_rep hx₀ hx₁ (by linear_combination hsum) with rfl | rfl
        · right; left; exact ⟨rfl, by linear_combination hsum, rfl⟩
        · right; right; right; right; left; exact ⟨rfl, by linear_combination hsum, rfl⟩
      · rcases hmem_of_rep hx₁ hx₀ (by linear_combination hsum) with rfl | rfl
        · right; right; left; exact ⟨by linear_combination hsum, rfl, rfl⟩
        · right; right; right; right; right; exact ⟨by linear_combination hsum, rfl, rfl⟩
    · intro hmem
      have hu_neg : -u ∈ cyclicSymmDiffSet a b := hneg u huS
      have h2u : 2 * u ∈ cyclicSymmDiffSet a b := by
        rw [show 2 * u = -(-2 * u) by ring]; exact hneg _ hu2S
      simp only [Extra, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        refine ⟨?_, ?_, ?_, by ring, by tauto⟩ <;> assumption
  have hne1 : u ≠ -u := fun h ↦ htwo u huS (by linear_combination h)
  have hne2 : u ≠ -2 * u := fun h ↦ hu3 (by linear_combination h)
  have hne3 : u ≠ 2 * u := fun h ↦ hu0 (by linear_combination -h)
  have hne4 : -u ≠ -2 * u := fun h ↦ hu0 (by linear_combination h)
  have hne5 : -u ≠ 2 * u := fun h ↦ hu3 (by linear_combination -h)
  have hne6 : -2 * u ≠ 2 * u := fun h ↦
    hint_ne 4 (by omega) (by omega) (by omega) (by push_cast; linear_combination -h)
  have hExtra_card : Extra.card = 6 := by
    dsimp [Extra]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h ↦ hne5 (Prod.mk.inj h).1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hne5 (Prod.mk.inj (Prod.mk.inj h).2).1, fun h ↦ hne5 (Prod.mk.inj h).1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hne4 (Prod.mk.inj h).1.symm, fun h ↦ hne4 (Prod.mk.inj h).1.symm,
        fun h ↦ hne6 (Prod.mk.inj h).1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hne2 (Prod.mk.inj h).1, fun h ↦ hne1 (Prod.mk.inj h).1,
        fun h ↦ hne1 (Prod.mk.inj h).1, fun h ↦ hne3 (Prod.mk.inj h).1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hne2 (Prod.mk.inj (Prod.mk.inj h).2).1, fun h ↦ hne2 (Prod.mk.inj h).1,
        fun h ↦ hne1 (Prod.mk.inj h).1, fun h ↦ hne1 (Prod.mk.inj h).1,
        fun h ↦ hne3 (Prod.mk.inj h).1⟩
  have hadd := Finset.card_sdiff_add_card_eq_card (cyclicBaseTriples_subset_sol a b)
  change (Sol \ cyclicBaseTriples a b).card + (cyclicBaseTriples a b).card = Sol.card at hadd
  rw [hExtra_eq, hExtra_card, cyclicBaseTriples_card a b hD hPL] at hadd
  exact hadd.symm

private lemma cyclicRepeatSet_case_empty {v : ℕ} (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b}))
    (hH : cyclicRepeatSet a b = ∅) :
    ((cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
      fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0).card = 12 := by
  let Sol := (cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
    fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0
  have hsdiff : Sol \ cyclicBaseTriples a b = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x₀, x₁, x₂⟩ hmem
    rw [mem_sol_sdiff_baseTriples_iff a b hD hPL] at hmem
    rcases hmem with ⟨hx₀, hx₁, hx₂, hsum, hrep⟩
    have hmemH : ∀ {y z : ZMod v}, y ∈ cyclicSymmDiffSet a b → z ∈ cyclicSymmDiffSet a b →
        y + y + z = 0 → False := fun {y z} hyS hzS hyz ↦ by
      have hyH : y ∈ cyclicRepeatSet a b :=
        Finset.mem_filter.mpr ⟨hyS, (by linear_combination hyz : z = -2 * y) ▸ hzS⟩
      rw [hH] at hyH; simp at hyH
    rcases hrep with rfl | rfl | rfl
    · exact hmemH hx₀ hx₂ hsum
    · exact hmemH hx₀ hx₁ (by linear_combination hsum)
    · exact hmemH hx₁ hx₀ (by linear_combination hsum)
  have hadd := Finset.card_sdiff_add_card_eq_card (cyclicBaseTriples_subset_sol a b)
  change (Sol \ cyclicBaseTriples a b).card + (cyclicBaseTriples a b).card = Sol.card at hadd
  rw [hsdiff, Finset.card_empty, zero_add, cyclicBaseTriples_card a b hD hPL] at hadd
  exact hadd.symm

private lemma cyclicRepeatSet_case_all_three_eq {v : ℕ} [NeZero v] (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b}))
    (hne : (cyclicRepeatSet a b).Nonempty)
    (hall : ∀ u ∈ cyclicRepeatSet a b, 3 * u = 0) :
    ((cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
      fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0).card = 14 := by
  obtain ⟨h0S, _, hneg, htwo, _⟩ := cyclicSymmDiffSet_properties a b hD hPL
  obtain ⟨u, huH⟩ := hne
  have hu3 : 3 * u = 0 := hall u huH
  have huS : u ∈ cyclicSymmDiffSet a b := (Finset.mem_filter.mp huH).1
  have hu0 : u ≠ 0 := fun h ↦ h0S (h ▸ huS)
  have hH_eq : cyclicRepeatSet a b = {u, -u} := by
    ext y
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hyH
      have hy3 : 3 * y = 0 := hall y hyH
      have hyS : y ∈ cyclicSymmDiffSet a b := (Finset.mem_filter.mp hyH).1
      have hy0 : y ≠ 0 := fun h ↦ h0S (h ▸ hyS)
      have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦
        hu0 (by rw [← ZMod.natCast_zmod_val u, h, Nat.cast_zero])
      have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h ↦
        hy0 (by rw [← ZMod.natCast_zmod_val y, h, Nat.cast_zero])
      have hu_lt : u.val < v := ZMod.val_lt u
      have hy_lt : y.val < v := ZMod.val_lt y
      obtain ⟨ku, hku⟩ := (ZMod.natCast_eq_zero_iff (3 * u.val) v).mp (by simpa using hu3)
      obtain ⟨ky, hky⟩ := (ZMod.natCast_eq_zero_iff (3 * y.val) v).mp (by simpa using hy3)
      have hneg_eq : u.val + y.val = v → y = -u := fun hsum_val ↦ by
        have hsum_z : y + u = 0 := by
          have : ((u.val + y.val : ℕ) : ZMod v) = 0 := by rw [hsum_val, ZMod.natCast_self]
          push_cast at this; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
          linear_combination this
        exact eq_neg_of_add_eq_zero_left hsum_z
      have hku_pos : 0 < ku := Nat.pos_of_mul_pos_left (by omega : 0 < v * ku)
      have hku_lt : ku < 3 := Nat.lt_of_mul_lt_mul_left (by omega : v * ku < v * 3)
      have hky_pos : 0 < ky := Nat.pos_of_mul_pos_left (by omega : 0 < v * ky)
      have hky_lt : ky < 3 := Nat.lt_of_mul_lt_mul_left (by omega : v * ky < v * 3)
      rcases (by omega : ku = 1 ∨ ku = 2) with rfl | rfl <;>
        rcases (by omega : ky = 1 ∨ ky = 2) with rfl | rfl
      · exact Or.inl (ZMod.val_injective v (by omega : y.val = u.val))
      · exact Or.inr (hneg_eq (by omega))
      · exact Or.inr (hneg_eq (by omega))
      · exact Or.inl (ZMod.val_injective v (by omega : y.val = u.val))
    · rintro (rfl | rfl)
      · exact huH
      · rw [cyclicRepeatSet, Finset.mem_filter] at huH ⊢
        exact ⟨hneg u huH.1, by rw [show -2 * -u = -(-2 * u) by ring]; exact hneg _ huH.2⟩
  let Sol := (cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
    fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0
  let Extra : Finset (ZMod v × ZMod v × ZMod v) := {(u, u, u), (-u, -u, -u)}
  have hExtra_eq : Sol \ cyclicBaseTriples a b = Extra := by
    ext ⟨x₀, x₁, x₂⟩
    rw [mem_sol_sdiff_baseTriples_iff a b hD hPL]
    constructor
    · rintro ⟨hx₀, hx₁, hx₂, hsum, hrep⟩
      have hmem_of_rep :
          ∀ {y z : ZMod v}, y ∈ cyclicSymmDiffSet a b → z ∈ cyclicSymmDiffSet a b →
            y + y + z = 0 → y = z ∧ (y = u ∨ y = -u) := fun {y z} hyS hzS hyz ↦ by
        have hyH : y ∈ cyclicRepeatSet a b :=
          Finset.mem_filter.mpr ⟨hyS, (by linear_combination hyz : z = -2 * y) ▸ hzS⟩
        have hy3 : 3 * y = 0 := hall y hyH
        have hyz_eq : y = z := by linear_combination hy3 - hyz
        rw [hH_eq, Finset.mem_insert, Finset.mem_singleton] at hyH
        exact ⟨hyz_eq, hyH⟩
      simp only [Extra, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hrep with rfl | rfl | rfl
      · obtain ⟨rfl, hy⟩ := hmem_of_rep hx₀ hx₂ hsum
        rcases hy with rfl | rfl <;> simp
      · obtain ⟨rfl, hy⟩ := hmem_of_rep hx₀ hx₁ (by linear_combination hsum)
        rcases hy with rfl | rfl <;> simp
      · obtain ⟨rfl, hy⟩ := hmem_of_rep hx₁ hx₀ (by linear_combination hsum)
        rcases hy with rfl | rfl <;> simp
    · intro hmem
      simp only [Extra, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨huS, huS, huS, by linear_combination hu3, Or.inl rfl⟩
      · exact ⟨hneg u huS, hneg u huS, hneg u huS, by linear_combination -hu3, Or.inl rfl⟩
  have hne_uuu : (u, u, u) ≠ (-u, -u, -u) := fun h ↦
    htwo u huS (by linear_combination (Prod.mk.inj h).1)
  have hadd := Finset.card_sdiff_add_card_eq_card (cyclicBaseTriples_subset_sol a b)
  change (Sol \ cyclicBaseTriples a b).card + (cyclicBaseTriples a b).card = Sol.card at hadd
  rw [hExtra_eq, Finset.card_pair hne_uuu, cyclicBaseTriples_card a b hD hPL] at hadd
  exact hadd.symm

private lemma cyclicLine_triangleCount_classification {v : ℕ} [NeZero v] (a b : ZMod v)
    (hConn : IsConnectedSymmetricConfig (ZMod v) (Configuration.CyclicLine v {0, a, a + b})) :
    let t := triangleCount (ZMod v) (Configuration.CyclicLine v {0, a, a + b})
    (v = 7 → t = 4 * v) ∧ (v = 8 → t = 3 * v) ∧ (v = 9 → 3 * t = 7 * v) ∧
      (10 ≤ v → t = v ∨ 3 * t = 4 * v ∨ t = 2 * v) := by
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have hD : ({0, a, a + b} : Finset (ZMod v)).card = 3 := by
    have hpc := Configuration.IsLineRegular.pointCount_eq
      (P := ZMod v) (k := 3) (⟨0⟩ : Configuration.CyclicLine v {0, a, a + b})
    rwa [Configuration.CyclicLine.pointCount_eq] at hpc
  have h6 := cyclicLine_six_mul_triangleCount_eq a b hD hConn.partialLinear
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [cyclicLine_solCard_v7 a b hD hConn.partialLinear] at h6; omega
  · rintro rfl; rw [cyclicLine_solCard_v8 a b hD hConn.partialLinear] at h6; omega
  · rintro rfl; rw [cyclicLine_solCard_v9 a b hD hConn.partialLinear] at h6; omega
  · intro hv10
    by_cases hex : ∃ u ∈ cyclicRepeatSet a b, 3 * u ≠ 0
    · obtain ⟨u, huH, hu3⟩ := hex
      rw [(cyclicRepeatSet_case_three_ne hv10 a b hD hConn.partialLinear
        hConn.connected_leviGraph huH hu3).2] at h6
      right; right; omega
    · push Not at hex
      by_cases hemp : cyclicRepeatSet a b = ∅
      · rw [cyclicRepeatSet_case_empty a b hD hConn.partialLinear hemp] at h6
        left; omega
      · rw [cyclicRepeatSet_case_all_three_eq a b hD hConn.partialLinear
          (Finset.nonempty_iff_ne_empty.mpr hemp) hex] at h6
        right; left; omega

/-- Collineation-hypothesis form of the cyclic triangle-count classification. -/
theorem cyctri_of_collineation {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (hConn : IsConnectedSymmetricConfig P L) {σ : Configuration.Collineation P L}
    (hord : orderOf σ = Fintype.card P) :
    (Fintype.card P = 7 → triangleCount P L = 4 * Fintype.card P) ∧
    (Fintype.card P = 8 → triangleCount P L = 3 * Fintype.card P) ∧
    (Fintype.card P = 9 → 3 * triangleCount P L = 7 * Fintype.card P) ∧
    (10 ≤ Fintype.card P →
      triangleCount P L = Fintype.card P ∨
      3 * triangleCount P L = 4 * Fintype.card P ∨
      triangleCount P L = 2 * Fintype.card P) := by
  have _ := hConn.partialLinear
  have _ := hConn.isSymmetricConfig
  have : Nonempty P := hConn.nonempty_points
  have hv7 : 7 ≤ Fintype.card P := (seven_le_card_points (P := P) (L := L)).1
  have : NeZero (Fintype.card P) := ⟨by omega⟩
  obtain ⟨a, b, _, _, ⟨iso⟩⟩ := exists_iso_cyclicLine hConn hord
  rw [Iso.triangleCount_eq iso]
  exact cyclicLine_triangleCount_classification a b
    ((Iso.isConnectedSymmetricConfig_iff iso).mp hConn)

/-- Complete classification of triangle counts for any cyclic connected symmetric configuration
`(P, L)` with `v = Fintype.card P` points and `t = triangleCount P L` triangles:
- if `v = 7`, then `t = 4 * v`;
- if `v = 8`, then `t = 3 * v`;
- if `v = 9`, then `3 * t = 7 * v`;
- if `10 ≤ v`, then `t = v`, `3 * t = 4 * v`, or `t = 2 * v`. -/
theorem cyctri {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (hCyc : IsCyclicConfig P L) :
    (Fintype.card P = 7 → triangleCount P L = 4 * Fintype.card P) ∧
    (Fintype.card P = 8 → triangleCount P L = 3 * Fintype.card P) ∧
    (Fintype.card P = 9 → 3 * triangleCount P L = 7 * Fintype.card P) ∧
    (10 ≤ Fintype.card P →
      triangleCount P L = Fintype.card P ∨
      3 * triangleCount P L = 4 * Fintype.card P ∨
      triangleCount P L = 2 * Fintype.card P) :=
  cyctri_of_collineation hCyc.isConnectedSymmetricConfig (isCyclicConfig_iff.mp hCyc).2.choose_spec

/-- Rational form of the cyclic triangle-count classification over `ℚ`. -/
theorem cyctri_rat {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (hCyc : IsCyclicConfig P L) :
    (Fintype.card P = 7 → (triangleCount P L : ℚ) = 4 * Fintype.card P) ∧
    (Fintype.card P = 8 → (triangleCount P L : ℚ) = 3 * Fintype.card P) ∧
    (Fintype.card P = 9 → (triangleCount P L : ℚ) = 7 * (Fintype.card P : ℚ) / 3) ∧
    (10 ≤ Fintype.card P →
      (triangleCount P L : ℚ) = Fintype.card P ∨
      (triangleCount P L : ℚ) = 4 * (Fintype.card P : ℚ) / 3 ∨
      (triangleCount P L : ℚ) = 2 * Fintype.card P) := by
  obtain ⟨h7, h8, h9, h10⟩ := cyctri hCyc
  refine ⟨fun h ↦ by exact_mod_cast h7 h, fun h ↦ by exact_mod_cast h8 h, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h9' : (3 : ℚ) * triangleCount P L = 7 * Fintype.card P := by exact_mod_cast h9 h
    linarith
  · rcases h10 h with h1 | h2 | h3
    · left; exact_mod_cast h1
    · right; left
      have h2' : (3 : ℚ) * triangleCount P L = 4 * Fintype.card P := by exact_mod_cast h2
      linarith
    · right; right; exact_mod_cast h3

/-- Real form of the cyclic triangle-count classification over `ℝ`. -/
theorem cyctri_real {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] (hCyc : IsCyclicConfig P L) :
    (Fintype.card P = 7 → (triangleCount P L : ℝ) = 4 * Fintype.card P) ∧
    (Fintype.card P = 8 → (triangleCount P L : ℝ) = 3 * Fintype.card P) ∧
    (Fintype.card P = 9 → (triangleCount P L : ℝ) = 7 * (Fintype.card P : ℝ) / 3) ∧
    (10 ≤ Fintype.card P →
      (triangleCount P L : ℝ) = Fintype.card P ∨
      (triangleCount P L : ℝ) = 4 * (Fintype.card P : ℝ) / 3 ∨
      (triangleCount P L : ℝ) = 2 * Fintype.card P) := by
  obtain ⟨h7, h8, h9, h10⟩ := cyctri hCyc
  refine ⟨fun h ↦ by exact_mod_cast h7 h, fun h ↦ by exact_mod_cast h8 h, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h9' : (3 : ℝ) * triangleCount P L = 7 * Fintype.card P := by exact_mod_cast h9 h
    linarith
  · rcases h10 h with h1 | h2 | h3
    · left; exact_mod_cast h1
    · right; left
      have h2' : (3 : ℝ) * triangleCount P L = 4 * Fintype.card P := by exact_mod_cast h2
      linarith
    · right; right; exact_mod_cast h3

end CyclicTriangleClassification

section CyclicWitnesses

private def cyclicShiftCollineation (v : ℕ) (D : Finset (ZMod v)) :
    Configuration.Collineation (ZMod v) (Configuration.CyclicLine v D) where
  pointEquiv := Equiv.addRight 1
  lineEquiv :=
    { toFun := fun l ↦ ⟨l.shift + 1⟩
      invFun := fun l ↦ ⟨l.shift - 1⟩
      left_inv := fun l ↦ by ext; simp
      right_inv := fun l ↦ by ext; simp }
  mem_iff' {p l} := by
    change (p + 1) - (l.shift + 1) ∈ D ↔ p - l.shift ∈ D
    rw [show (p + 1) - (l.shift + 1) = p - l.shift by ring]

private lemma orderOf_cyclicShiftCollineation (v : ℕ) (D : Finset (ZMod v)) :
    orderOf (cyclicShiftCollineation v D) = v := by
  have hxp : ∀ (n : ℕ) (y : ZMod v),
      (cyclicShiftCollineation v D ^ n).pointEquiv y = y + (n : ZMod v) := fun n y ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Configuration.Collineation.mul_pointEquiv, Equiv.Perm.mul_apply, ih]
      change y + (n : ZMod v) + 1 = y + ((n + 1 : ℕ) : ZMod v)
      push_cast; ring
  have hxl : ∀ (n : ℕ) (l : Configuration.CyclicLine v D),
      (cyclicShiftCollineation v D ^ n).lineEquiv l = ⟨l.shift + (n : ZMod v)⟩ := fun n l ↦ by
    induction n with
    | zero => ext; simp
    | succ n ih =>
      rw [pow_succ', Configuration.Collineation.mul_lineEquiv, Equiv.Perm.mul_apply, ih]
      ext; change l.shift + (n : ZMod v) + 1 = l.shift + ((n + 1 : ℕ) : ZMod v)
      push_cast; ring
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · ext x
    · simp only [Configuration.Collineation.one_pointEquiv]
      rw [hxp, ZMod.natCast_self, add_zero]; rfl
    · simp only [Configuration.Collineation.one_lineEquiv]
      rw [hxl, ZMod.natCast_self, add_zero]; rfl
  · have h0 := congrArg
      (fun σ : Configuration.Collineation (ZMod v) (Configuration.CyclicLine v D) ↦
        σ.pointEquiv 0)
      (pow_orderOf_eq_one (cyclicShiftCollineation v D))
    rw [hxp, zero_add] at h0
    exact (ZMod.natCast_eq_zero_iff _ v).mp h0

private lemma isCyclicConfig_of_cyclicDiff {v a b c : ℕ} [NeZero v]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c = v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha2 : 2 * a ≠ v) (hb2 : 2 * b ≠ v) (hc2 : 2 * c ≠ v)
    (hgcd : Nat.gcd a (Nat.gcd b c) = 1) :
    IsCyclicConfig (ZMod v)
      (Configuration.CyclicLine v {0, (a : ZMod v), (a + b : ZMod v)}) := by
  rw [isCyclicConfig_iff]
  refine ⟨(cyclicDiffConfig_valid ha hb hc hsum).mpr
    ⟨by omega, by omega, by omega, hab, hac, hbc, ha2, hb2, hc2, hgcd⟩,
    cyclicShiftCollineation v {0, (a : ZMod v), (a + b : ZMod v)}, ?_⟩
  rw [orderOf_cyclicShiftCollineation, ZMod.card]

/-- Attainment witness for `v = 7`: `(ZMod 7, Configuration.CyclicLine 7 {0, 1, 3})` is a cyclic
connected symmetric configuration `7_3` with `28` triangles. -/
theorem cyclic_witness_v7 :
    IsCyclicConfig (ZMod 7) (Configuration.CyclicLine 7 {0, 1, 3}) ∧
      Fintype.card (ZMod 7) = 7 ∧
      triangleCount (ZMod 7) (Configuration.CyclicLine 7 {0, 1, 3}) = 28 := by
  have hcyc : IsCyclicConfig (ZMod 7) (Configuration.CyclicLine 7 {0, 1, 3}) := by
    have h := isCyclicConfig_of_cyclicDiff (v := 7) (a := 1) (b := 2) (c := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hset :
        ({0, ((1 : ℕ) : ZMod 7), ((1 : ℕ) : ZMod 7) + ((2 : ℕ) : ZMod 7)} : Finset (ZMod 7)) =
          {0, 1, 3} := by decide
    rw [hset] at h; exact h
  exact ⟨hcyc, ZMod.card 7, (cyctri hcyc).1 (ZMod.card 7)⟩

/-- Attainment witness for `v = 8`: `(ZMod 8, Configuration.CyclicLine 8 {0, 1, 3})` is a cyclic
connected symmetric configuration `8_3` with `24` triangles. -/
theorem cyclic_witness_v8 :
    IsCyclicConfig (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3}) ∧
      Fintype.card (ZMod 8) = 8 ∧
      triangleCount (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3}) = 24 := by
  have hcyc : IsCyclicConfig (ZMod 8) (Configuration.CyclicLine 8 {0, 1, 3}) := by
    have h := isCyclicConfig_of_cyclicDiff (v := 8) (a := 1) (b := 2) (c := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hset :
        ({0, ((1 : ℕ) : ZMod 8), ((1 : ℕ) : ZMod 8) + ((2 : ℕ) : ZMod 8)} : Finset (ZMod 8)) =
          {0, 1, 3} := by decide
    rw [hset] at h; exact h
  exact ⟨hcyc, ZMod.card 8, (cyctri hcyc).2.1 (ZMod.card 8)⟩

/-- Attainment witness for `v = 9`: `(ZMod 9, Configuration.CyclicLine 9 {0, 1, 3})` is a cyclic
connected symmetric configuration `9_3` with `21` triangles. -/
theorem cyclic_witness_v9 :
    IsCyclicConfig (ZMod 9) (Configuration.CyclicLine 9 {0, 1, 3}) ∧
      Fintype.card (ZMod 9) = 9 ∧
      triangleCount (ZMod 9) (Configuration.CyclicLine 9 {0, 1, 3}) = 21 := by
  have hcyc : IsCyclicConfig (ZMod 9) (Configuration.CyclicLine 9 {0, 1, 3}) := by
    have h := isCyclicConfig_of_cyclicDiff (v := 9) (a := 1) (b := 2) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hset :
        ({0, ((1 : ℕ) : ZMod 9), ((1 : ℕ) : ZMod 9) + ((2 : ℕ) : ZMod 9)} : Finset (ZMod 9)) =
          {0, 1, 3} := by decide
    rw [hset] at h; exact h
  have h3 := (cyctri hcyc).2.2.1 (ZMod.card 9)
  rw [ZMod.card] at h3
  exact ⟨hcyc, ZMod.card 9, by omega⟩

/-- Attainment family for `t = 2v` (`v ≥ 10`): `(ZMod v, Configuration.CyclicLine v {0, 1, 3})` is
a cyclic connected symmetric configuration `v_3` with `2 * v` triangles. -/
theorem cyclic_witness_two_mul {v : ℕ} (hv : 10 ≤ v) :
    let _ : NeZero v := ⟨by omega⟩
    IsCyclicConfig (ZMod v) (Configuration.CyclicLine v {0, 1, 3}) ∧
      triangleCount (ZMod v) (Configuration.CyclicLine v {0, 1, 3}) = 2 * v := by
  have : NeZero v := ⟨by omega⟩
  have hcyc : IsCyclicConfig (ZMod v) (Configuration.CyclicLine v {0, 1, 3}) := by
    have h := isCyclicConfig_of_cyclicDiff (v := v) (a := 1) (b := 2) (c := v - 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp)
    have hset :
        ({0, ((1 : ℕ) : ZMod v), ((1 : ℕ) : ZMod v) + ((2 : ℕ) : ZMod v)} : Finset (ZMod v)) =
          {0, 1, 3} := by norm_num
    rw [hset] at h; exact h
  have h123 : (3 : ZMod v) = 1 + 2 := by ring
  have hConn' : IsConnectedSymmetricConfig (ZMod v)
      (Configuration.CyclicLine v {0, (1 : ZMod v), (1 : ZMod v) + 2}) := by
    have h := hcyc.isConnectedSymmetricConfig
    rw [h123] at h
    exact h
  have _ := hConn'.partialLinear
  have _ := hConn'.isSymmetricConfig
  have hD : ({0, (1 : ZMod v), (1 : ZMod v) + 2} : Finset (ZMod v)).card = 3 := by
    have hpc := Configuration.IsLineRegular.pointCount_eq
      (P := ZMod v) (k := 3) (⟨0⟩ : Configuration.CyclicLine v {0, (1 : ZMod v), (1 : ZMod v) + 2})
    rwa [Configuration.CyclicLine.pointCount_eq] at hpc
  have huH : (1 : ZMod v) ∈ cyclicRepeatSet (1 : ZMod v) 2 := by
    rw [cyclicRepeatSet, Finset.mem_filter]
    refine ⟨by simp, ?_⟩
    rw [show -2 * (1 : ZMod v) = -2 by ring]
    simp
  have hu3 : 3 * (1 : ZMod v) ≠ 0 := by
    simpa using zmod_coe_ne_zero_of_pos_lt (v := v) (x := 3) (by decide) (by omega)
  have hsol := (cyclicRepeatSet_case_three_ne hv (1 : ZMod v) 2
    hD hConn'.partialLinear hConn'.connected_leviGraph huH hu3).2
  have h6 := cyclicLine_six_mul_triangleCount_eq (1 : ZMod v) 2 hD hConn'.partialLinear
  rw [hsol, ← h123] at h6
  exact ⟨hcyc, by omega⟩

/-- Attainment family for `t = v` (`v ≥ 13`): `(ZMod v, Configuration.CyclicLine v {0, 1, 4})` is
a cyclic connected symmetric configuration `v_3` with `v` triangles. -/
theorem cyclic_witness_one_mul {v : ℕ} (hv : 13 ≤ v) :
    let _ : NeZero v := ⟨by omega⟩
    IsCyclicConfig (ZMod v) (Configuration.CyclicLine v {0, 1, 4}) ∧
      triangleCount (ZMod v) (Configuration.CyclicLine v {0, 1, 4}) = v := by
  have : NeZero v := ⟨by omega⟩
  have hcyc : IsCyclicConfig (ZMod v) (Configuration.CyclicLine v {0, 1, 4}) := by
    have h := isCyclicConfig_of_cyclicDiff (v := v) (a := 1) (b := 3) (c := v - 4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp)
    have hset :
        ({0, ((1 : ℕ) : ZMod v), ((1 : ℕ) : ZMod v) + ((3 : ℕ) : ZMod v)} : Finset (ZMod v)) =
          {0, 1, 4} := by norm_num
    rw [hset] at h; exact h
  have h134 : (4 : ZMod v) = 1 + 3 := by ring
  have hConn' : IsConnectedSymmetricConfig (ZMod v)
      (Configuration.CyclicLine v {0, (1 : ZMod v), (1 : ZMod v) + 3}) := by
    have h := hcyc.isConnectedSymmetricConfig
    rw [h134] at h
    exact h
  have _ := hConn'.partialLinear
  have _ := hConn'.isSymmetricConfig
  have hD : ({0, (1 : ZMod v), (1 : ZMod v) + 3} : Finset (ZMod v)).card = 3 := by
    have hpc := Configuration.IsLineRegular.pointCount_eq
      (P := ZMod v) (k := 3) (⟨0⟩ : Configuration.CyclicLine v {0, (1 : ZMod v), (1 : ZMod v) + 3})
    rwa [Configuration.CyclicLine.pointCount_eq] at hpc
  let C : Finset ℤ := {1, -1, 3, -3, -4, 4}
  have hC_mem : ∀ x ∈ cyclicSymmDiffSet (1 : ZMod v) 3, ∃ k ∈ C, x = (k : ZMod v) := by
    intro x hx
    rw [mem_cyclicSymmDiffSet, ← h134] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by simp⟩
    · exact ⟨-1, by decide, by simp⟩
    · exact ⟨3, by decide, by simp⟩
    · exact ⟨-3, by decide, by simp⟩
    · exact ⟨-4, by decide, by simp⟩
    · exact ⟨4, by decide, by simp⟩
  have hC_ne : ∀ k₁ ∈ C, ∀ k₂ ∈ C, -2 * k₁ - k₂ ≠ 0 ∧ (-2 * k₁ - k₂).natAbs ≤ 12 := by decide
  have hH_empty : cyclicRepeatSet (1 : ZMod v) 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [cyclicRepeatSet, Finset.mem_filter] at hu
    obtain ⟨k₁, hk₁, rfl⟩ := hC_mem u hu.1
    obtain ⟨k₂, hk₂, hk₂eq⟩ := hC_mem (-2 * (k₁ : ZMod v)) hu.2
    obtain ⟨hne0, hle12⟩ := hC_ne k₁ hk₁ k₂ hk₂
    set m := -2 * k₁ - k₂
    have hm0 : (m : ZMod v) = 0 := by push_cast [m]; linear_combination hk₂eq
    have hm_lt : m.natAbs < v := by omega
    have hne := zmod_coe_ne_zero_of_pos_lt (Int.natAbs_pos.mpr hne0) hm_lt
    rcases Int.natAbs_eq m with hm | hm
    · exact hne (by rw [← Int.cast_natCast, ← hm, hm0])
    · exact hne (by
        rw [← Int.cast_natCast, show (m.natAbs : ℤ) = -m by omega, Int.cast_neg, hm0, neg_zero])
  have hsol := cyclicRepeatSet_case_empty (1 : ZMod v) 3 hD hConn'.partialLinear hH_empty
  have h6 := cyclicLine_six_mul_triangleCount_eq (1 : ZMod v) 3 hD hConn'.partialLinear
  rw [hsol, ← h134] at h6
  exact ⟨hcyc, by omega⟩

/-- Attainment family for `3t = 4v` (`v = 3k`, `k ≥ 4`):
`(ZMod (3 * k), Configuration.CyclicLine (3 * k) {0, 1, (k : ZMod (3 * k)) + 1})` is a cyclic
connected symmetric configuration `(3k)_3` with `4 * k` triangles (`3 * t = 4 * v`). -/
theorem cyclic_witness_four_thirds {k : ℕ} (hk : 4 ≤ k) :
    let _ : NeZero (3 * k) := ⟨by omega⟩
    IsCyclicConfig (ZMod (3 * k))
        (Configuration.CyclicLine (3 * k) {0, 1, (k : ZMod (3 * k)) + 1}) ∧
      triangleCount (ZMod (3 * k))
        (Configuration.CyclicLine (3 * k) {0, 1, (k : ZMod (3 * k)) + 1}) = 4 * k ∧
      3 * triangleCount (ZMod (3 * k))
        (Configuration.CyclicLine (3 * k) {0, 1, (k : ZMod (3 * k)) + 1}) =
        4 * Fintype.card (ZMod (3 * k)) := by
  have : NeZero (3 * k) := ⟨by omega⟩
  have hcyc : IsCyclicConfig (ZMod (3 * k))
      (Configuration.CyclicLine (3 * k) {0, 1, (k : ZMod (3 * k)) + 1}) := by
    have h := isCyclicConfig_of_cyclicDiff (v := 3 * k) (a := 1) (b := k) (c := 2 * k - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by simp)
    have hset : ({0, ((1 : ℕ) : ZMod (3 * k)), ((1 : ℕ) : ZMod (3 * k)) + (k : ZMod (3 * k))} :
        Finset (ZMod (3 * k))) = {0, 1, (k : ZMod (3 * k)) + 1} := by
      simp [add_comm]
    rw [hset] at h; exact h
  have h1k : (k : ZMod (3 * k)) + 1 = 1 + k := by ring
  have hConn' : IsConnectedSymmetricConfig (ZMod (3 * k))
      (Configuration.CyclicLine (3 * k) {0, (1 : ZMod (3 * k)), (1 : ZMod (3 * k)) + k}) := by
    have h := hcyc.isConnectedSymmetricConfig
    rw [h1k] at h
    exact h
  have _ := hConn'.partialLinear
  have _ := hConn'.isSymmetricConfig
  have hD : ({0, (1 : ZMod (3 * k)), (1 : ZMod (3 * k)) + k} : Finset (ZMod (3 * k))).card = 3 := by
    have hpc := Configuration.IsLineRegular.pointCount_eq
      (P := ZMod (3 * k)) (k := 3)
      (⟨0⟩ : Configuration.CyclicLine (3 * k) {0, (1 : ZMod (3 * k)), (1 : ZMod (3 * k)) + k})
    rwa [Configuration.CyclicLine.pointCount_eq] at hpc
  have h3k : 3 * (k : ZMod (3 * k)) = 0 := by
    have hcast : ((3 * k : ℕ) : ZMod (3 * k)) = 0 := ZMod.natCast_self (3 * k)
    push_cast at hcast
    exact hcast
  have hk_mem : (k : ZMod (3 * k)) ∈ cyclicRepeatSet (1 : ZMod (3 * k)) k := by
    rw [cyclicRepeatSet, Finset.mem_filter]
    refine ⟨by simp, ?_⟩
    rw [show -2 * (k : ZMod (3 * k)) = k by linear_combination -h3k]
    simp
  have hall : ∀ u ∈ cyclicRepeatSet (1 : ZMod (3 * k)) k, 3 * u = 0 := fun u hu ↦ by
    by_contra hu3
    have hH := (cyclicRepeatSet_case_three_ne (by omega : 10 ≤ 3 * k)
      (1 : ZMod (3 * k)) k hD hConn'.partialLinear hConn'.connected_leviGraph hu hu3).1
    rw [hH, Finset.mem_insert, Finset.mem_singleton] at hk_mem
    rcases hk_mem with h | h
    · exact hu3 (by rw [← h, h3k])
    · exact hu3 (by linear_combination -h3k + 3 * h)
  have hsol := cyclicRepeatSet_case_all_three_eq (1 : ZMod (3 * k)) k hD hConn'.partialLinear
    ⟨(k : ZMod (3 * k)), hk_mem⟩ hall
  have h6 := cyclicLine_six_mul_triangleCount_eq (1 : ZMod (3 * k)) k hD hConn'.partialLinear
  rw [hsol, ← h1k] at h6
  have htri : triangleCount (ZMod (3 * k))
      (Configuration.CyclicLine (3 * k) {0, 1, (k : ZMod (3 * k)) + 1}) = 4 * k := by omega
  refine ⟨hcyc, htri, ?_⟩
  rw [htri, ZMod.card]; ring

end CyclicWitnesses

end Papers.arxiv_2108_06795

end
