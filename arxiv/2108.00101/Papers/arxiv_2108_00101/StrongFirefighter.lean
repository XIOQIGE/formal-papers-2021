module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margaret-Ellen Messinger, Spencer Yarnell,
   "The Pyro game: a slow intelligent fire", arXiv:2108.00101, https://arxiv.org/abs/2108.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00101.Defs

import Mathlib.Tactic.FinCases

/-!
# The Firefighter Problem on the Infinite Strong Grid

Formalizes the sharp firefighter threshold on the infinite 2D strong grid `intStarGraph 2`:
three firefighters per step cannot contain a fire starting at the origin, whereas four
firefighters per step suffice (`arXiv:2108.00101`, Section 4.2).

## Main declarations

- `Papers.arxiv_2108_00101.not_firefighterCanContain_intStar2_three`: three firefighters per
  step cannot contain a fire on `intStarGraph 2`.
- `Papers.arxiv_2108_00101.fourFFStrategy`: explicit eight-step four-firefighter strategy on
  `intStarGraph 2` enclosing the fire inside $[-1, 4] \times [-7, 0]$.
- `Papers.arxiv_2108_00101.fourFFStrategy_contained`,
  `Papers.arxiv_2108_00101.firefighterCanContain_intStar2_four`: containment proof for four
  firefighters per step on `intStarGraph 2`.

## Source correspondence

- `NewFFandPyro.tex` (`arXiv:2108.00101`):
  - Theorem (lines 255-283): `not_firefighterCanContain_intStar2_three`
  - Corollary and Figure `\label{fig:4ff}` (lines 285-295): `fourFFStrategy`,
    `fourFFStrategy_contained`, `firefighterCanContain_intStar2_four`

## Formalization Notes

- In the proof of the three-firefighter impossibility theorem (`NewFFandPyro.tex`, lines 259-277),
  the "popping a corner" step replaces a protected vertex $(x, y)$ at its protection round by
  $(x + 1, y + 1)$ assuming $(x, y + 1)$ and $(x + 1, y)$ are eventually protected (with minor
  coordinate typos on lines 274, 277, and 281); when $(x, y + 1)$ or $(x + 1, y)$ is protected at
  a later round than $(x, y)$, letting $(x, y)$ burn earlier can infect that neighbor before its
  scheduled protection round. Here `not_firefighterCanContain_intStar2_three` is proved directly
  by tracking outer-shell and half-space strong-neighborhood growth up to the first round at which
  at least two bounding-box extents stop growing.
-/

public section

namespace Papers.arxiv_2108_00101

open Combinatorics.Grid

section CoordinateHelpers

private def emb2 : ℤ × ℤ ↪ (Fin 2 → ℤ) :=
  ⟨fun p ↦ pt2 p.1 p.2, fun _ _ h ↦
    Prod.ext (pt2_inj.mp h).1 (pt2_inj.mp h).2⟩

private lemma emb2_apply (p : ℤ × ℤ) : emb2 p = pt2 p.1 p.2 := rfl

private def unemb2 : (Fin 2 → ℤ) ↪ ℤ × ℤ :=
  ⟨fun v ↦ (v 0, v 1), fun u v h ↦ by
    have h0 : u 0 = v 0 := congrArg Prod.fst h
    have h1 : u 1 = v 1 := congrArg Prod.snd h
    ext i; fin_cases i <;> assumption⟩

private lemma unemb2_apply (v : Fin 2 → ℤ) : unemb2 v = (v 0, v 1) := rfl

@[simp] private lemma emb2_unemb2 (v : Fin 2 → ℤ) : emb2 (unemb2 v) = v := pt2_eta v

@[simp] private lemma unemb2_emb2 (p : ℤ × ℤ) : unemb2 (emb2 p) = p := by
  rw [unemb2_apply, emb2_apply]
  simp

@[simp] private lemma emb2_zero : emb2 (0, 0) = (0 : Fin 2 → ℤ) := by
  ext i; fin_cases i <;> simp [emb2_apply]

private def box3 (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (p.1 - 1) (p.1 + 1) ×ˢ Finset.Icc (p.2 - 1) (p.2 + 1)

@[simp] private lemma mem_box3 {p q : ℤ × ℤ} :
    q ∈ box3 p ↔ p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1 := by
  simp only [box3, Finset.mem_product, Finset.mem_Icc]
  tauto

private lemma self_mem_box3 (p : ℤ × ℤ) : p ∈ box3 p := by
  rw [mem_box3]; omega

private lemma adj_emb2_iff {p q : ℤ × ℤ} :
    (intStarGraph 2).Adj (emb2 p) (emb2 q) ↔ p ≠ q ∧ q ∈ box3 p := by
  rw [intStarGraph_adj_iff, mem_box3]
  have hle : intLInfDist (emb2 p) (emb2 q) ≤ 1 ↔
      (p.1 - q.1).natAbs ≤ 1 ∧ (p.2 - q.2).natAbs ≤ 1 := by
    rw [intLInfDist_le_iff, Fin.forall_fin_two]
    simp [emb2_apply]
  have hzero : intLInfDist (emb2 p) (emb2 q) = 0 ↔ p = q := by
    rw [intLInfDist_eq_zero_iff, emb2.apply_eq_iff_eq]
  constructor
  · intro h
    have h1 : intLInfDist (emb2 p) (emb2 q) ≤ 1 := h.le
    have h0 : intLInfDist (emb2 p) (emb2 q) ≠ 0 := by omega
    rw [hle] at h1
    rw [Ne, hzero] at h0
    exact ⟨h0, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hne, h1, h2, h3, h4⟩
    have hle' : intLInfDist (emb2 p) (emb2 q) ≤ 1 :=
      hle.mpr ⟨by omega, by omega⟩
    have h0' : intLInfDist (emb2 p) (emb2 q) ≠ 0 := mt hzero.mp hne
    omega

private def closedNbrs (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.biUnion box3

@[simp] private lemma mem_closedNbrs {S : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ closedNbrs S ↔ ∃ p ∈ S, q ∈ box3 p :=
  Finset.mem_biUnion

private lemma subset_closedNbrs (S : Finset (ℤ × ℤ)) : S ⊆ closedNbrs S :=
  fun p hp ↦ mem_closedNbrs.mpr ⟨p, hp, self_mem_box3 p⟩

private lemma closedNbrs_mono {S T : Finset (ℤ × ℤ)} (h : S ⊆ T) :
    closedNbrs S ⊆ closedNbrs T :=
  fun _ hq ↦ let ⟨p, hp, hpq⟩ := mem_closedNbrs.mp hq; mem_closedNbrs.mpr ⟨p, h hp, hpq⟩

private def expand1D (A : Finset ℤ) : Finset ℤ :=
  A.biUnion fun z ↦ Finset.Icc (z - 1) (z + 1)

private lemma card_expand1D_ge {A : Finset ℤ} (hA : A.Nonempty) :
    A.card + 2 ≤ (expand1D A).card := by
  let lo := A.min' hA
  let hi := A.max' hA
  have hlo_mem : lo ∈ A := A.min'_mem hA
  have hhi_mem : hi ∈ A := A.max'_mem hA
  have hlo_le_hi : lo ≤ hi := A.min'_le hi hhi_mem
  have hlo_not : lo - 1 ∉ A := fun hm ↦ by have := A.min'_le (lo - 1) hm; omega
  have hhi_not : hi + 1 ∉ A := fun hm ↦ by have := A.le_max' (hi + 1) hm; omega
  have hne : lo - 1 ≠ hi + 1 := by omega
  have hsub : insert (lo - 1) (insert (hi + 1) A) ⊆ expand1D A := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    simp only [expand1D, Finset.mem_biUnion, Finset.mem_Icc]
    rcases hx with rfl | rfl | hxA
    · exact ⟨lo, hlo_mem, by omega, by omega⟩
    · exact ⟨hi, hhi_mem, by omega, by omega⟩
    · exact ⟨x, hxA, by omega, by omega⟩
  have hcard : (insert (lo - 1) (insert (hi + 1) A)).card = A.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hlo_not]),
      Finset.card_insert_of_notMem hhi_not]
  exact hcard ▸ Finset.card_le_card hsub

private def liftVert (c' : ℤ) (D : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  D.biUnion fun p ↦ ({c'} : Finset ℤ) ×ˢ Finset.Icc (p.2 - 1) (p.2 + 1)

private lemma mem_liftVert {c' : ℤ} {D : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ liftVert c' D ↔ q.1 = c' ∧ ∃ p ∈ D, p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1 := by
  simp only [liftVert, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_Icc]
  constructor
  · rintro ⟨p, hp, rfl, h1, h2⟩; exact ⟨rfl, p, hp, h1, h2⟩
  · rintro ⟨hq1, p, hp, h1, h2⟩; exact ⟨p, hp, hq1, h1, h2⟩

private lemma card_liftVert_ge {c c' : ℤ} {D : Finset (ℤ × ℤ)}
    (hD_line : ∀ p ∈ D, p.1 = c) (hD_ne : D.Nonempty) :
    D.card + 2 ≤ (liftVert c' D).card := by
  let A : Finset ℤ := D.image Prod.snd
  have hA_ne : A.Nonempty := hD_ne.image _
  have hD_card : D.card = A.card := by
    symm
    exact Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦
      Prod.ext ((hD_line p₁ hp₁).trans (hD_line p₂ hp₂).symm) heq
  have hU_eq : liftVert c' D = ({c'} : Finset ℤ) ×ˢ expand1D A := by
    ext q
    simp only [A, mem_liftVert, expand1D, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hq1, p, hp, h1, h2⟩
      exact ⟨hq1, p.2, ⟨p, hp, rfl⟩, h1, h2⟩
    · rintro ⟨hq1, _, ⟨p, hp, rfl⟩, h1, h2⟩
      exact ⟨hq1, p, hp, h1, h2⟩
  rw [hD_card, hU_eq, Finset.card_product, Finset.card_singleton, one_mul]
  exact card_expand1D_ge hA_ne

private lemma card_filter_liftVert_ge {B : Finset (ℤ × ℤ)} {e e' c c' : ℤ}
    (hle : e ≤ e') (hle1 : e' ≤ e + 1)
    (hiff : e' = e + 1 ↔ ∃ p ∈ B, p.1 = c) :
    (((B.filter fun p ↦ p.1 = c).card : ℤ) + 2 * (e' - e)) ≤
      ((liftVert c' (B.filter fun p ↦ p.1 = c)).card : ℤ) := by
  set D := B.filter fun p ↦ p.1 = c
  by_cases h : e' = e + 1
  · obtain ⟨p, hp, hp1⟩ := hiff.mp h
    have hge : D.card + 2 ≤ (liftVert c' D).card :=
      card_liftVert_ge (c := c) (c' := c') (D := D)
        (fun q hq ↦ (Finset.mem_filter.mp hq).2) ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩⟩
    omega
  · have hD : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      h (hiff.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
    have h0 : D.card = 0 := by simp [hD]
    omega

private def liftHoriz (c' : ℤ) (D : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  D.biUnion fun p ↦ Finset.Icc (p.1 - 1) (p.1 + 1) ×ˢ ({c'} : Finset ℤ)

private lemma mem_liftHoriz {c' : ℤ} {D : Finset (ℤ × ℤ)} {q : ℤ × ℤ} :
    q ∈ liftHoriz c' D ↔ q.2 = c' ∧ ∃ p ∈ D, p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 := by
  simp only [liftHoriz, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_Icc]
  constructor
  · rintro ⟨p, hp, ⟨h1, h2⟩, rfl⟩; exact ⟨rfl, p, hp, h1, h2⟩
  · rintro ⟨hq2, p, hp, h1, h2⟩; exact ⟨p, hp, ⟨h1, h2⟩, hq2⟩

private lemma card_liftHoriz_ge {c c' : ℤ} {D : Finset (ℤ × ℤ)}
    (hD_line : ∀ p ∈ D, p.2 = c) (hD_ne : D.Nonempty) :
    D.card + 2 ≤ (liftHoriz c' D).card := by
  let A : Finset ℤ := D.image Prod.fst
  have hA_ne : A.Nonempty := hD_ne.image _
  have hD_card : D.card = A.card := by
    symm
    exact Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦
      Prod.ext heq ((hD_line p₁ hp₁).trans (hD_line p₂ hp₂).symm)
  have hU_eq : liftHoriz c' D = expand1D A ×ˢ ({c'} : Finset ℤ) := by
    ext q
    simp only [A, mem_liftHoriz, expand1D, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hq2, p, hp, h1, h2⟩
      exact ⟨⟨p.1, ⟨p, hp, rfl⟩, h1, h2⟩, hq2⟩
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, h1, h2⟩, hq2⟩
      exact ⟨hq2, p, hp, h1, h2⟩
  rw [hD_card, hU_eq, Finset.card_product, Finset.card_singleton, mul_one]
  exact card_expand1D_ge hA_ne

private lemma card_filter_liftHoriz_ge {B : Finset (ℤ × ℤ)} {e e' c c' : ℤ}
    (hle : e ≤ e') (hle1 : e' ≤ e + 1)
    (hiff : e' = e + 1 ↔ ∃ p ∈ B, p.2 = c) :
    (((B.filter fun p ↦ p.2 = c).card : ℤ) + 2 * (e' - e)) ≤
      ((liftHoriz c' (B.filter fun p ↦ p.2 = c)).card : ℤ) := by
  set D := B.filter fun p ↦ p.2 = c
  by_cases h : e' = e + 1
  · obtain ⟨p, hp, hp2⟩ := hiff.mp h
    have hge : D.card + 2 ≤ (liftHoriz c' D).card :=
      card_liftHoriz_ge (c := c) (c' := c') (D := D)
        (fun q hq ↦ (Finset.mem_filter.mp hq).2) ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩⟩
    omega
  · have hD : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      h (hiff.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
    have h0 : D.card = 0 := by simp [hD]
    omega

private lemma card_sub_singleton_le_of_imp {α β : Type*} {A : Finset α} {B : Finset β}
    (a₀ : α) (ha : A ⊆ {a₀}) (himp : a₀ ∈ A → B.Nonempty) :
    A.card ≤ B.card := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Nat.zero_le _
  · have hx0 : x = a₀ := Finset.mem_singleton.mp (ha hx)
    subst hx0
    have hA1 : A.card ≤ 1 := (Finset.card_le_card ha).trans (by simp)
    have hB1 : 1 ≤ B.card := Finset.card_pos.mpr (himp hx)
    exact hA1.trans hB1

private lemma card_four_union_inter {α : Type*} [DecidableEq α]
    {A B C D : Finset α} (hAB : Disjoint A B) (hCD : Disjoint C D) :
    (A ∪ B ∪ C ∪ D).card +
        ((A ∩ C).card + (A ∩ D).card + (B ∩ C).card + (B ∩ D).card) =
      A.card + B.card + C.card + D.card := by
  have h1 : A ∪ B ∪ C ∪ D = (A ∪ B) ∪ (C ∪ D) := by simp [Finset.union_assoc]
  have h2 : (A ∪ B) ∩ (C ∪ D) = ((A ∩ C) ∪ (A ∩ D)) ∪ ((B ∩ C) ∪ (B ∩ D)) := by
    ext x; simp; tauto
  have hdAC_AD : Disjoint (A ∩ C) (A ∩ D) :=
    hCD.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdBC_BD : Disjoint (B ∩ C) (B ∩ D) :=
    hCD.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdA_B : Disjoint ((A ∩ C) ∪ (A ∩ D)) ((B ∩ C) ∪ (B ∩ D)) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have hxA : x ∈ A := by simp only [Finset.mem_union, Finset.mem_inter] at hx1; tauto
    have hxB : x ∈ B := by simp only [Finset.mem_union, Finset.mem_inter] at hx2; tauto
    exact Finset.disjoint_left.mp hAB hxA hxB
  have h_inter : ((A ∪ B) ∩ (C ∪ D)).card =
      (A ∩ C).card + (A ∩ D).card + (B ∩ C).card + (B ∩ D).card := by
    rw [h2, Finset.card_union_of_disjoint hdA_B,
      Finset.card_union_of_disjoint hdAC_AD, Finset.card_union_of_disjoint hdBC_BD]
    omega
  have h_main := Finset.card_union_add_card_inter (A ∪ B) (C ∪ D)
  rw [← h1, h_inter, Finset.card_union_of_disjoint hAB,
    Finset.card_union_of_disjoint hCD] at h_main
  omega

end CoordinateHelpers

section ThreeFirefighterImpossibility

private lemma intLInfNorm_le_of_intStar_walk {a b : Fin 2 → ℤ}
    (w : (intStarGraph 2).Walk a b) : intLInfNorm b ≤ intLInfNorm a + w.length := by
  induction w with
  | nil => simp
  | @cons x y z hadj rest ih =>
    have hstep : intLInfNorm y ≤ intLInfNorm x + 1 := by
      have htri := intLInfDist_triangle (0 : Fin 2 → ℤ) x y
      rw [intLInfDist_zero_left, intLInfDist_zero_left, intStarGraph_adj_iff.mp hadj] at htri
      exact htri
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma burned_mem_intLInfBall {k : ℕ} (σ : FirefighterStrategy (intStarGraph 2) k)
    (t : ℕ) {v : Fin 2 → ℤ}
    (hv : v ∈ (playFirefighter (intStarGraph 2) k 0 σ t).burned) :
    v ∈ intLInfBall (0 : Fin 2 → ℤ) t := by
  obtain ⟨w, hw⟩ := exists_walk_le_of_mem_playFirefighter_burned (intStarGraph 2) k 0 σ hv
  have hn := intLInfNorm_le_of_intStar_walk w
  simp only [intLInfNorm_zero, zero_add] at hn
  rw [mem_intLInfBall, intLInfDist_zero_left]
  exact hn.trans hw

private noncomputable def burnedPair (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    Finset (ℤ × ℤ) := by
  classical
  exact ((intLInfBall (0 : Fin 2 → ℤ) t).filter
    fun v ↦ v ∈ (playFirefighter (intStarGraph 2) 3 0 σ t).burned).map unemb2

private lemma mem_burnedPair_iff (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ)
    {p : ℤ × ℤ} :
    p ∈ burnedPair σ t ↔
      emb2 p ∈ (playFirefighter (intStarGraph 2) 3 0 σ t).burned := by
  classical
  simp only [burnedPair, Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨_, hv⟩, rfl⟩
    rwa [emb2_unemb2]
  · intro hp
    exact ⟨emb2 p, ⟨burned_mem_intLInfBall σ t hp, hp⟩, unemb2_emb2 p⟩

private lemma burnedPair_zero (σ : FirefighterStrategy (intStarGraph 2) 3) :
    burnedPair σ 0 = {(0, 0)} := by
  ext p
  rw [mem_burnedPair_iff, Finset.mem_singleton]
  simp only [playFirefighter_zero, Set.mem_singleton_iff]
  rw [← emb2_zero, emb2.apply_eq_iff_eq]

private lemma zero_mem_burnedPair (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    (0, 0) ∈ burnedPair σ t := by
  rw [mem_burnedPair_iff, emb2_zero]
  exact playFirefighter_burned_mono (intStarGraph 2) 3 0 σ (Nat.zero_le t) (by simp)

private lemma burnedPair_nonempty (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    (burnedPair σ t).Nonempty :=
  ⟨(0, 0), zero_mem_burnedPair σ t⟩

private lemma burnedPair_mono (σ : FirefighterStrategy (intStarGraph 2) 3) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : burnedPair σ t₁ ⊆ burnedPair σ t₂ := by
  intro p hp
  rw [mem_burnedPair_iff] at hp ⊢
  exact playFirefighter_burned_mono (intStarGraph 2) 3 0 σ h hp

private lemma burnedPair_succ_subset_closedNbrs (σ : FirefighterStrategy (intStarGraph 2) 3)
    (t : ℕ) : burnedPair σ (t + 1) ⊆ closedNbrs (burnedPair σ t) := by
  intro p hp
  rw [mem_burnedPair_iff, playFirefighter_succ, stepFirefighter_burned] at hp
  rcases hp with hp | ⟨u, hu, hadj, _⟩
  · exact subset_closedNbrs _ ((mem_burnedPair_iff σ t).mpr hp)
  · refine mem_closedNbrs.mpr ⟨unemb2 u, ?_, ?_⟩
    · rw [mem_burnedPair_iff, emb2_unemb2]; exact hu
    · have hadj' : (intStarGraph 2).Adj (emb2 (unemb2 u)) (emb2 p) := by
        rwa [emb2_unemb2]
      exact (adj_emb2_iff.mp hadj').2

private noncomputable def blockedPair (σ : FirefighterStrategy (intStarGraph 2) 3) :
    ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | t + 1 => closedNbrs (burnedPair σ t) \ burnedPair σ (t + 1)

private lemma blockedPair_subset_prot (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ)
    {p : ℤ × ℤ} (hp : p ∈ blockedPair σ t) :
    emb2 p ∈ (playFirefighter (intStarGraph 2) 3 0 σ t).prot := by
  cases t with
  | zero => simp [blockedPair] at hp
  | succ t =>
    simp only [blockedPair, Finset.mem_sdiff, mem_closedNbrs] at hp
    rcases hp with ⟨⟨q, hq, hpq⟩, hp_not⟩
    have hq_not_next : p ≠ q := by
      rintro rfl
      exact hp_not (burnedPair_mono σ (Nat.le_succ t) hq)
    have hadj : (intStarGraph 2).Adj (emb2 q) (emb2 p) :=
      adj_emb2_iff.mpr ⟨hq_not_next.symm, hpq⟩
    have hqB : emb2 q ∈ (playFirefighter (intStarGraph 2) 3 0 σ t).burned :=
      (mem_burnedPair_iff σ t).mp hq
    by_contra hpP
    have hpB : emb2 p ∈ (playFirefighter (intStarGraph 2) 3 0 σ (t + 1)).burned := by
      rw [playFirefighter_succ] at hpP ⊢
      rw [stepFirefighter_prot] at hpP
      rw [stepFirefighter_burned]
      exact Or.inr ⟨emb2 q, hqB, hadj, hpP⟩
    exact hp_not ((mem_burnedPair_iff σ (t + 1)).mpr hpB)

private lemma card_blockedPair_le (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    (blockedPair σ t).card ≤ 3 * t := by
  obtain ⟨hfin, hncard⟩ :=
    playFirefighter_prot_finite_and_ncard_le (intStarGraph 2) 3 0 σ t
  have hsub : (((blockedPair σ t).map emb2 : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) ⊆
      (playFirefighter (intStarGraph 2) 3 0 σ t).prot := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨p, hp, rfl⟩
    exact blockedPair_subset_prot σ t hp
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, Finset.card_map] at hle
  exact hle.trans hncard

private lemma blockedPair_disjoint_burnedPair (σ : FirefighterStrategy (intStarGraph 2) 3)
    {t t' : ℕ} (hle : t ≤ t') :
    Disjoint (blockedPair σ t) (burnedPair σ t') := by
  refine Finset.disjoint_left.mpr fun p hpW hpB ↦ ?_
  have hpP : emb2 p ∈ (playFirefighter (intStarGraph 2) 3 0 σ t').prot :=
    playFirefighter_prot_mono (intStarGraph 2) 3 0 σ hle (blockedPair_subset_prot σ t hpW)
  have hpB' : emb2 p ∈ (playFirefighter (intStarGraph 2) 3 0 σ t').burned :=
    (mem_burnedPair_iff σ t').mp hpB
  exact Set.disjoint_left.mp (playFirefighter_disjoint (intStarGraph 2) 3 0 σ t') hpB' hpP

private lemma blockedPair_mono (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    blockedPair σ t ⊆ blockedPair σ (t + 1) := by
  cases t with
  | zero => simp [blockedPair]
  | succ t =>
    intro p hp
    have hp_not : p ∉ burnedPair σ (t + 2) :=
      Finset.disjoint_left.mp (blockedPair_disjoint_burnedPair σ (Nat.le_succ (t + 1))) hp
    simp only [blockedPair, Finset.mem_sdiff] at hp ⊢
    exact ⟨closedNbrs_mono (burnedPair_mono σ (Nat.le_succ t)) hp.1, hp_not⟩

private noncomputable def extE (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) : ℤ :=
  ((burnedPair σ t).image Prod.fst).max' ((burnedPair_nonempty σ t).image _)

private noncomputable def extW (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) : ℤ :=
  ((burnedPair σ t).image fun p ↦ -p.1).max' ((burnedPair_nonempty σ t).image _)

private noncomputable def extN (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) : ℤ :=
  ((burnedPair σ t).image Prod.snd).max' ((burnedPair_nonempty σ t).image _)

private noncomputable def extS (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) : ℤ :=
  ((burnedPair σ t).image fun p ↦ -p.2).max' ((burnedPair_nonempty σ t).image _)

private noncomputable def extSum (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) : ℤ :=
  extE σ t + extW σ t + extN σ t + extS σ t

private lemma ext_zero (σ : FirefighterStrategy (intStarGraph 2) 3) :
    extE σ 0 = 0 ∧ extW σ 0 = 0 ∧ extN σ 0 = 0 ∧ extS σ 0 = 0 := by
  simp [extE, extW, extN, extS, burnedPair_zero]

private lemma mem_burnedPair_bounds (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ)
    {p : ℤ × ℤ} (hp : p ∈ burnedPair σ t) :
    -extW σ t ≤ p.1 ∧ p.1 ≤ extE σ t ∧ -extS σ t ≤ p.2 ∧ p.2 ≤ extN σ t := by
  have h1 : p.1 ≤ extE σ t :=
    Finset.le_max' _ p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have h2 : -p.1 ≤ extW σ t :=
    Finset.le_max' _ (-p.1) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have h3 : p.2 ≤ extN σ t :=
    Finset.le_max' _ p.2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have h4 : -p.2 ≤ extS σ t :=
    Finset.le_max' _ (-p.2) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  omega

private lemma ext_nonneg (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    0 ≤ extE σ t ∧ 0 ≤ extW σ t ∧ 0 ≤ extN σ t ∧ 0 ≤ extS σ t := by
  have hb := mem_burnedPair_bounds σ t (zero_mem_burnedPair σ t)
  omega

private lemma mem_closedNbrs_burnedPair_bounds (σ : FirefighterStrategy (intStarGraph 2) 3)
    (t : ℕ) {q : ℤ × ℤ} (hq : q ∈ closedNbrs (burnedPair σ t)) :
    -extW σ t - 1 ≤ q.1 ∧ q.1 ≤ extE σ t + 1 ∧
      -extS σ t - 1 ≤ q.2 ∧ q.2 ≤ extN σ t + 1 := by
  obtain ⟨p, hp, hpq⟩ := mem_closedNbrs.mp hq
  have hb := mem_burnedPair_bounds σ t hp
  rw [mem_box3] at hpq
  omega

private lemma extE_step (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    extE σ t ≤ extE σ (t + 1) ∧ extE σ (t + 1) ≤ extE σ t + 1 ∧
      (extE σ (t + 1) = extE σ t + 1 ↔
        ∃ p ∈ burnedPair σ (t + 1), p.1 = extE σ t + 1) := by
  have hle : extE σ t ≤ extE σ (t + 1) := by
    refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact (mem_burnedPair_bounds σ (t + 1) (burnedPair_mono σ (Nat.le_succ t) hp)).2.1
  have hle1 : extE σ (t + 1) ≤ extE σ t + 1 := by
    refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact (mem_closedNbrs_burnedPair_bounds σ t
      (burnedPair_succ_subset_closedNbrs σ t hp)).2.1
  refine ⟨hle, hle1, ⟨fun heq ↦ ?_, fun ⟨p, hp, hp1⟩ ↦ ?_⟩⟩
  · have hmem := Finset.max'_mem ((burnedPair σ (t + 1)).image Prod.fst)
      ((burnedPair_nonempty σ (t + 1)).image _)
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hp1⟩
    have hp1' : p.1 = extE σ (t + 1) := hp1
    exact ⟨p, hp, by omega⟩
  · have := (mem_burnedPair_bounds σ (t + 1) hp).2.1
    omega

private lemma extW_step (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    extW σ t ≤ extW σ (t + 1) ∧ extW σ (t + 1) ≤ extW σ t + 1 ∧
      (extW σ (t + 1) = extW σ t + 1 ↔
        ∃ p ∈ burnedPair σ (t + 1), p.1 = -extW σ t - 1) := by
  have hle : extW σ t ≤ extW σ (t + 1) := by
    refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have := (mem_burnedPair_bounds σ (t + 1) (burnedPair_mono σ (Nat.le_succ t) hp)).1
    omega
  have hle1 : extW σ (t + 1) ≤ extW σ t + 1 := by
    refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have := (mem_closedNbrs_burnedPair_bounds σ t
      (burnedPair_succ_subset_closedNbrs σ t hp)).1
    omega
  refine ⟨hle, hle1, ⟨fun heq ↦ ?_, fun ⟨p, hp, hp1⟩ ↦ ?_⟩⟩
  · have hmem := Finset.max'_mem ((burnedPair σ (t + 1)).image fun q ↦ -q.1)
      ((burnedPair_nonempty σ (t + 1)).image _)
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hp1⟩
    have hp1' : -p.1 = extW σ (t + 1) := hp1
    exact ⟨p, hp, by omega⟩
  · have := (mem_burnedPair_bounds σ (t + 1) hp).1
    omega

private lemma extN_step (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    extN σ t ≤ extN σ (t + 1) ∧ extN σ (t + 1) ≤ extN σ t + 1 ∧
      (extN σ (t + 1) = extN σ t + 1 ↔
        ∃ p ∈ burnedPair σ (t + 1), p.2 = extN σ t + 1) := by
  have hle : extN σ t ≤ extN σ (t + 1) := by
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact (mem_burnedPair_bounds σ (t + 1) (burnedPair_mono σ (Nat.le_succ t) hp)).2.2.2
  have hle1 : extN σ (t + 1) ≤ extN σ t + 1 := by
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact (mem_closedNbrs_burnedPair_bounds σ t
      (burnedPair_succ_subset_closedNbrs σ t hp)).2.2.2
  refine ⟨hle, hle1, ⟨fun heq ↦ ?_, fun ⟨p, hp, hp2⟩ ↦ ?_⟩⟩
  · have hmem := Finset.max'_mem ((burnedPair σ (t + 1)).image Prod.snd)
      ((burnedPair_nonempty σ (t + 1)).image _)
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hp2⟩
    have hp2' : p.2 = extN σ (t + 1) := hp2
    exact ⟨p, hp, by omega⟩
  · have := (mem_burnedPair_bounds σ (t + 1) hp).2.2.2
    omega

private lemma extS_step (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    extS σ t ≤ extS σ (t + 1) ∧ extS σ (t + 1) ≤ extS σ t + 1 ∧
      (extS σ (t + 1) = extS σ t + 1 ↔
        ∃ p ∈ burnedPair σ (t + 1), p.2 = -extS σ t - 1) := by
  have hle : extS σ t ≤ extS σ (t + 1) := by
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have := (mem_burnedPair_bounds σ (t + 1) (burnedPair_mono σ (Nat.le_succ t) hp)).2.2.1
    omega
  have hle1 : extS σ (t + 1) ≤ extS σ t + 1 := by
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have := (mem_closedNbrs_burnedPair_bounds σ t
      (burnedPair_succ_subset_closedNbrs σ t hp)).2.2.1
    omega
  refine ⟨hle, hle1, ⟨fun heq ↦ ?_, fun ⟨p, hp, hp2⟩ ↦ ?_⟩⟩
  · have hmem := Finset.max'_mem ((burnedPair σ (t + 1)).image fun q ↦ -q.2)
      ((burnedPair_nonempty σ (t + 1)).image _)
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hp2⟩
    have hp2' : -p.2 = extS σ (t + 1) := hp2
    exact ⟨p, hp, by omega⟩
  · have := (mem_burnedPair_bounds σ (t + 1) hp).2.2.1
    omega

private noncomputable def boxSet (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    Finset (ℤ × ℤ) :=
  Finset.Icc (-extW σ t) (extE σ t) ×ˢ Finset.Icc (-extS σ t) (extN σ t)

private lemma mem_boxSet {σ : FirefighterStrategy (intStarGraph 2) 3} {t : ℕ}
    {p : ℤ × ℤ} :
    p ∈ boxSet σ t ↔
      -extW σ t ≤ p.1 ∧ p.1 ≤ extE σ t ∧ -extS σ t ≤ p.2 ∧ p.2 ≤ extN σ t := by
  rw [boxSet, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, and_assoc]

private noncomputable def omegaSet (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    Finset (ℤ × ℤ) :=
  blockedPair σ t ∪ (closedNbrs (burnedPair σ t) \ boxSet σ t)

private noncomputable def lamEW (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    Finset (ℤ × ℤ) :=
  blockedPair σ t ∪
    (closedNbrs (burnedPair σ t)).filter fun p ↦ extN σ t < p.2 ∨ p.2 < -extS σ t

private noncomputable def lamNS (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    Finset (ℤ × ℤ) :=
  blockedPair σ t ∪
    (closedNbrs (burnedPair σ t)).filter fun p ↦ extE σ t < p.1 ∨ p.1 < -extW σ t

private lemma omegaSet_subset_closedNbrs (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    omegaSet σ t ⊆ closedNbrs (burnedPair σ t) := by
  intro p hp
  simp only [omegaSet, Finset.mem_union, Finset.mem_sdiff] at hp
  rcases hp with hp | ⟨hp, _⟩
  · cases t with
    | zero => simp [blockedPair] at hp
    | succ t =>
      simp only [blockedPair, Finset.mem_sdiff] at hp
      exact closedNbrs_mono (burnedPair_mono σ (Nat.le_succ t)) hp.1
  · exact hp

private lemma lamEW_subset_closedNbrs (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    lamEW σ t ⊆ closedNbrs (burnedPair σ t) := by
  intro p hp
  simp only [lamEW, Finset.mem_union, Finset.mem_filter] at hp
  rcases hp with hp | ⟨hp, _⟩
  · exact omegaSet_subset_closedNbrs σ t (Finset.mem_union_left _ hp)
  · exact hp

private lemma lamNS_subset_closedNbrs (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    lamNS σ t ⊆ closedNbrs (burnedPair σ t) := by
  intro p hp
  simp only [lamNS, Finset.mem_union, Finset.mem_filter] at hp
  rcases hp with hp | ⟨hp, _⟩
  · exact omegaSet_subset_closedNbrs σ t (Finset.mem_union_left _ hp)
  · exact hp

private lemma omegaSet_step (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    ((omegaSet σ t).card : ℤ) + 2 * (extSum σ (t + 1) - extSum σ t) ≤
      ((omegaSet σ (t + 1)).card : ℤ) := by
  obtain ⟨he0, hw0, hn0, hs0⟩ := ext_nonneg σ t
  obtain ⟨he_le, he_le1, he_iff⟩ := extE_step σ t
  obtain ⟨hw_le, hw_le1, hw_iff⟩ := extW_step σ t
  obtain ⟨hn_le, hn_le1, hn_iff⟩ := extN_step σ t
  obtain ⟨hs_le, hs_le1, hs_iff⟩ := extS_step σ t
  set DE := (burnedPair σ (t + 1)).filter fun p ↦ p.1 = extE σ t + 1
  set DW := (burnedPair σ (t + 1)).filter fun p ↦ p.1 = -extW σ t - 1
  set DN := (burnedPair σ (t + 1)).filter fun p ↦ p.2 = extN σ t + 1
  set DS := (burnedPair σ (t + 1)).filter fun p ↦ p.2 = -extS σ t - 1
  set UE := liftVert (extE σ t + 2) DE
  set UW := liftVert (-extW σ t - 2) DW
  set UN := liftHoriz (extN σ t + 2) DN
  set US := liftHoriz (-extS σ t - 2) DS
  set D := omegaSet σ t ∩ burnedPair σ (t + 1)
  set U := UE ∪ UW ∪ UN ∪ US
  have hD_sub : D ⊆ DE ∪ DW ∪ DN ∪ DS := by
    intro p hp
    rw [Finset.mem_inter] at hp
    have hp_not_W : p ∉ blockedPair σ t := fun hW ↦
      Finset.disjoint_left.mp (blockedPair_disjoint_burnedPair σ (Nat.le_succ t)) hW hp.2
    have hp_out : p ∈ closedNbrs (burnedPair σ t) \ boxSet σ t := by
      rcases Finset.mem_union.mp hp.1 with hW | hout
      · exact absurd hW hp_not_W
      · exact hout
    rw [Finset.mem_sdiff, mem_boxSet] at hp_out
    have hb := mem_closedNbrs_burnedPair_bounds σ t hp_out.1
    simp only [DE, DW, DN, DS, Finset.mem_union, Finset.mem_filter]
    have h4 : p.1 = extE σ t + 1 ∨ p.1 = -extW σ t - 1 ∨
        p.2 = extN σ t + 1 ∨ p.2 = -extS σ t - 1 := by omega
    rcases h4 with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hp.2, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hp.2, h⟩))
    · exact Or.inl (Or.inr ⟨hp.2, h⟩)
    · exact Or.inr ⟨hp.2, h⟩
  have hD_card_le : D.card ≤ (DE ∪ DW ∪ DN ∪ DS).card := Finset.card_le_card hD_sub
  have hd_DE_DW : Disjoint DE DW := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [DE, DW, Finset.mem_filter] at h1 h2; omega
  have hd_DN_DS : Disjoint DN DS := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [DN, DS, Finset.mem_filter] at h1 h2; omega
  have hd_UE_UW : Disjoint UE UW := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    rw [mem_liftVert] at h1 h2; omega
  have hd_UN_US : Disjoint UN US := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    rw [mem_liftHoriz] at h1 h2; omega
  have hIE_D := card_four_union_inter hd_DE_DW hd_DN_DS
  have hIE_U : U.card +
      ((UE ∩ UN).card + (UE ∩ US).card + (UW ∩ UN).card + (UW ∩ US).card) =
      UE.card + UW.card + UN.card + US.card :=
    card_four_union_inter hd_UE_UW hd_UN_US
  have h_EN : (UE ∩ UN).card ≤ (DE ∩ DN).card := by
    refine card_sub_singleton_le_of_imp (extE σ t + 2, extN σ t + 2) (fun q hq ↦ ?_) (fun hq ↦ ?_)
    · rw [Finset.mem_inter, mem_liftVert, mem_liftHoriz] at hq
      rw [Finset.mem_singleton]; exact Prod.ext hq.1.1 hq.2.1
    · rw [Finset.mem_inter, mem_liftVert, mem_liftHoriz] at hq
      rcases hq.2.2 with ⟨p, hpDN, hp1_lo, _⟩
      simp only [DN, Finset.mem_filter] at hpDN
      have hb := mem_closedNbrs_burnedPair_bounds σ t
        (burnedPair_succ_subset_closedNbrs σ t hpDN.1)
      exact ⟨p, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hpDN.1, by omega⟩, Finset.mem_filter.mpr hpDN⟩⟩
  have h_ES : (UE ∩ US).card ≤ (DE ∩ DS).card := by
    refine card_sub_singleton_le_of_imp (extE σ t + 2, -extS σ t - 2) (fun q hq ↦ ?_) (fun hq ↦ ?_)
    · rw [Finset.mem_inter, mem_liftVert, mem_liftHoriz] at hq
      rw [Finset.mem_singleton]; exact Prod.ext hq.1.1 hq.2.1
    · rw [Finset.mem_inter, mem_liftVert, mem_liftHoriz] at hq
      rcases hq.2.2 with ⟨p, hpDS, hp1_lo, _⟩
      simp only [DS, Finset.mem_filter] at hpDS
      have hb := mem_closedNbrs_burnedPair_bounds σ t
        (burnedPair_succ_subset_closedNbrs σ t hpDS.1)
      exact ⟨p, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hpDS.1, by omega⟩, Finset.mem_filter.mpr hpDS⟩⟩
  have h_WN : (UW ∩ UN).card ≤ (DW ∩ DN).card := by
    refine card_sub_singleton_le_of_imp (-extW σ t - 2, extN σ t + 2) (fun q hq ↦ ?_) (fun hq ↦ ?_)
    · rw [Finset.mem_inter, mem_liftVert, mem_liftHoriz] at hq
      rw [Finset.mem_singleton]; exact Prod.ext hq.1.1 hq.2.1
    · rw [Finset.mem_inter, mem_liftVert, mem_liftHoriz] at hq
      rcases hq.2.2 with ⟨p, hpDN, _, hp1_hi⟩
      simp only [DN, Finset.mem_filter] at hpDN
      have hb := mem_closedNbrs_burnedPair_bounds σ t
        (burnedPair_succ_subset_closedNbrs σ t hpDN.1)
      exact ⟨p, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hpDN.1, by omega⟩, Finset.mem_filter.mpr hpDN⟩⟩
  have h_WS : (UW ∩ US).card ≤ (DW ∩ DS).card := by
    refine card_sub_singleton_le_of_imp (-extW σ t - 2, -extS σ t - 2)
      (fun q hq ↦ ?_) (fun hq ↦ ?_)
    · rw [Finset.mem_inter, mem_liftVert, mem_liftHoriz] at hq
      rw [Finset.mem_singleton]; exact Prod.ext hq.1.1 hq.2.1
    · rw [Finset.mem_inter, mem_liftVert, mem_liftHoriz] at hq
      rcases hq.2.2 with ⟨p, hpDS, _, hp1_hi⟩
      simp only [DS, Finset.mem_filter] at hpDS
      have hb := mem_closedNbrs_burnedPair_bounds σ t
        (burnedPair_succ_subset_closedNbrs σ t hpDS.1)
      exact ⟨p, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hpDS.1, by omega⟩, Finset.mem_filter.mpr hpDS⟩⟩
  have hUE_card : (DE.card : ℤ) + 2 * (extE σ (t + 1) - extE σ t) ≤ UE.card :=
    card_filter_liftVert_ge he_le he_le1 he_iff
  have hUW_card : (DW.card : ℤ) + 2 * (extW σ (t + 1) - extW σ t) ≤ UW.card :=
    card_filter_liftVert_ge hw_le hw_le1 hw_iff
  have hUN_card : (DN.card : ℤ) + 2 * (extN σ (t + 1) - extN σ t) ≤ UN.card :=
    card_filter_liftHoriz_ge hn_le hn_le1 hn_iff
  have hUS_card : (DS.card : ℤ) + 2 * (extS σ (t + 1) - extS σ t) ≤ US.card :=
    card_filter_liftHoriz_ge hs_le hs_le1 hs_iff
  have hOm_sdiff : omegaSet σ t \ D ⊆ omegaSet σ (t + 1) := by
    intro q hq
    rw [Finset.mem_sdiff, Finset.mem_inter] at hq
    have hq_not_B : q ∉ burnedPair σ (t + 1) := fun hB ↦ hq.2 ⟨hq.1, hB⟩
    exact Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨omegaSet_subset_closedNbrs σ t hq.1, hq_not_B⟩)
  have hU_sub : U ⊆ omegaSet σ (t + 1) := by
    intro q hq
    refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ?_)
    simp only [U, UE, UW, UN, US, Finset.mem_union, mem_liftVert, mem_liftHoriz,
      DE, DW, DN, DS, Finset.mem_filter] at hq
    rcases hq with (((⟨hq1, p, ⟨hp, hp1⟩, hlo, hhi⟩ | ⟨hq1, p, ⟨hp, hp1⟩, hlo, hhi⟩) |
        ⟨hq2, p, ⟨hp, hp2⟩, hlo, hhi⟩) | ⟨hq2, p, ⟨hp, hp2⟩, hlo, hhi⟩)
    · exact ⟨mem_closedNbrs.mpr ⟨p, hp, mem_box3.mpr ⟨by omega, by omega, hlo, hhi⟩⟩,
        fun hb ↦ by rw [mem_boxSet] at hb; omega⟩
    · exact ⟨mem_closedNbrs.mpr ⟨p, hp, mem_box3.mpr ⟨by omega, by omega, hlo, hhi⟩⟩,
        fun hb ↦ by rw [mem_boxSet] at hb; omega⟩
    · exact ⟨mem_closedNbrs.mpr ⟨p, hp, mem_box3.mpr ⟨hlo, hhi, by omega, by omega⟩⟩,
        fun hb ↦ by rw [mem_boxSet] at hb; omega⟩
    · exact ⟨mem_closedNbrs.mpr ⟨p, hp, mem_box3.mpr ⟨hlo, hhi, by omega, by omega⟩⟩,
        fun hb ↦ by rw [mem_boxSet] at hb; omega⟩
  have h_disj_Om_U : Disjoint (omegaSet σ t \ D) U := by
    refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
    have hb := mem_closedNbrs_burnedPair_bounds σ t
      (omegaSet_subset_closedNbrs σ t (Finset.mem_sdiff.mp hq1).1)
    simp only [U, UE, UW, UN, US, Finset.mem_union, mem_liftVert, mem_liftHoriz] at hq2
    rcases hq2 with (((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) | ⟨hq, _⟩) <;> omega
  have h_union_sub : (omegaSet σ t \ D) ∪ U ⊆ omegaSet σ (t + 1) :=
    Finset.union_subset hOm_sdiff hU_sub
  have h_card_step : ((omegaSet σ t \ D).card + U.card : ℕ) ≤ (omegaSet σ (t + 1)).card := by
    rw [← Finset.card_union_of_disjoint h_disj_Om_U]
    exact Finset.card_le_card h_union_sub
  have h_sdiff_eq : (omegaSet σ t \ D).card + D.card = (omegaSet σ t).card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
  dsimp only [extSum]
  omega

private lemma card_omegaSet_ge (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    8 + 2 * extSum σ t ≤ ((omegaSet σ t).card : ℤ) := by
  induction t with
  | zero =>
    obtain ⟨he, hw, hn, hs⟩ := ext_zero σ
    have hom : omegaSet σ 0 = box3 (0, 0) \ {(0, 0)} := by
      ext p
      simp only [omegaSet, blockedPair, burnedPair_zero, closedNbrs, boxSet, he, hw, hn, hs,
        neg_zero, Finset.Icc_self, Finset.singleton_product_singleton, Finset.empty_union,
        Finset.singleton_biUnion]
    have hcard : (box3 (0, 0) \ {(0, 0)}).card = 8 := by decide
    simp [extSum, he, hw, hn, hs, hom, hcard]
  | succ t ih =>
    have hstep := omegaSet_step σ t
    omega

private lemma card_lamEW_ge (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    6 + 2 * (extN σ t + extS σ t) ≤ ((lamEW σ t).card : ℤ) := by
  induction t with
  | zero =>
    obtain ⟨_, _, hn, hs⟩ := ext_zero σ
    have hlam : lamEW σ 0 = (box3 (0, 0)).filter (fun p ↦ (0 : ℤ) < p.2 ∨ p.2 < 0) := by
      ext p
      simp [lamEW, blockedPair, burnedPair_zero, closedNbrs, hn, hs]
    have hcard : ((box3 (0, 0)).filter (fun p ↦ (0 : ℤ) < p.2 ∨ p.2 < 0)).card = 6 := by decide
    rw [hn, hs, hlam, hcard]
    norm_num
  | succ t ih =>
    obtain ⟨_, _, hn0, hs0⟩ := ext_nonneg σ t
    obtain ⟨hn_le, hn_le1, hn_iff⟩ := extN_step σ t
    obtain ⟨hs_le, hs_le1, hs_iff⟩ := extS_step σ t
    set DN := (burnedPair σ (t + 1)).filter fun p ↦ p.2 = extN σ t + 1
    set DS := (burnedPair σ (t + 1)).filter fun p ↦ p.2 = -extS σ t - 1
    set UN := liftHoriz (extN σ t + 2) DN
    set US := liftHoriz (-extS σ t - 2) DS
    set D := lamEW σ t ∩ burnedPair σ (t + 1)
    have hD_sub : D ⊆ DN ∪ DS := by
      intro p hp
      rw [Finset.mem_inter] at hp
      have hp_not_W : p ∉ blockedPair σ t := fun hW ↦
        Finset.disjoint_left.mp (blockedPair_disjoint_burnedPair σ (Nat.le_succ t)) hW hp.2
      rcases Finset.mem_union.mp hp.1 with hW | hfilt
      · exact absurd hW hp_not_W
      · rw [Finset.mem_filter] at hfilt
        have hb := mem_closedNbrs_burnedPair_bounds σ t hfilt.1
        simp only [DN, DS, Finset.mem_union, Finset.mem_filter]
        rcases hfilt.2 with hgt | hlt
        · exact Or.inl ⟨hp.2, by omega⟩
        · exact Or.inr ⟨hp.2, by omega⟩
    have hd_DN_DS : Disjoint DN DS := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [DN, DS, Finset.mem_filter] at h1 h2; omega
    have hd_UN_US : Disjoint UN US := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      rw [mem_liftHoriz] at h1 h2; omega
    have hD_card : D.card ≤ DN.card + DS.card := by
      rw [← Finset.card_union_of_disjoint hd_DN_DS]; exact Finset.card_le_card hD_sub
    have hUN_card : (DN.card : ℤ) + 2 * (extN σ (t + 1) - extN σ t) ≤ UN.card :=
      card_filter_liftHoriz_ge hn_le hn_le1 hn_iff
    have hUS_card : (DS.card : ℤ) + 2 * (extS σ (t + 1) - extS σ t) ≤ US.card :=
      card_filter_liftHoriz_ge hs_le hs_le1 hs_iff
    have hsdiff_sub : lamEW σ t \ D ⊆ lamEW σ (t + 1) := by
      intro q hq
      rw [Finset.mem_sdiff, Finset.mem_inter] at hq
      exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨lamEW_subset_closedNbrs σ t hq.1, fun hB ↦ hq.2 ⟨hq.1, hB⟩⟩)
    have hU_sub : UN ∪ US ⊆ lamEW σ (t + 1) := by
      intro q hq
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ?_)
      simp only [UN, US, Finset.mem_union, mem_liftHoriz, DN, DS, Finset.mem_filter] at hq
      rcases hq with ⟨hq2, p, ⟨hp, hp2⟩, hlo, hhi⟩ | ⟨hq2, p, ⟨hp, hp2⟩, hlo, hhi⟩
      · exact ⟨mem_closedNbrs.mpr ⟨p, hp, mem_box3.mpr ⟨hlo, hhi, by omega, by omega⟩⟩,
          Or.inl (by omega)⟩
      · exact ⟨mem_closedNbrs.mpr ⟨p, hp, mem_box3.mpr ⟨hlo, hhi, by omega, by omega⟩⟩,
          Or.inr (by omega)⟩
    have hdisj : Disjoint (lamEW σ t \ D) (UN ∪ US) := by
      refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
      have hb := mem_closedNbrs_burnedPair_bounds σ t
        (lamEW_subset_closedNbrs σ t (Finset.mem_sdiff.mp hq1).1)
      simp only [UN, US, Finset.mem_union, mem_liftHoriz] at hq2
      rcases hq2 with ⟨hq, _⟩ | ⟨hq, _⟩ <;> omega
    have h_card_step : (lamEW σ t \ D).card + (UN.card + US.card) ≤ (lamEW σ (t + 1)).card := by
      rw [← Finset.card_union_of_disjoint hd_UN_US, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsdiff_sub hU_sub)
    have h_sdiff_eq : (lamEW σ t \ D).card + D.card = (lamEW σ t).card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
    omega

private lemma card_lamNS_ge (σ : FirefighterStrategy (intStarGraph 2) 3) (t : ℕ) :
    6 + 2 * (extE σ t + extW σ t) ≤ ((lamNS σ t).card : ℤ) := by
  induction t with
  | zero =>
    obtain ⟨he, hw, _, _⟩ := ext_zero σ
    have hlam : lamNS σ 0 = (box3 (0, 0)).filter (fun p ↦ (0 : ℤ) < p.1 ∨ p.1 < 0) := by
      ext p
      simp [lamNS, blockedPair, burnedPair_zero, closedNbrs, he, hw]
    have hcard : ((box3 (0, 0)).filter (fun p ↦ (0 : ℤ) < p.1 ∨ p.1 < 0)).card = 6 := by decide
    rw [he, hw, hlam, hcard]
    norm_num
  | succ t ih =>
    obtain ⟨he0, hw0, _, _⟩ := ext_nonneg σ t
    obtain ⟨he_le, he_le1, he_iff⟩ := extE_step σ t
    obtain ⟨hw_le, hw_le1, hw_iff⟩ := extW_step σ t
    set DE := (burnedPair σ (t + 1)).filter fun p ↦ p.1 = extE σ t + 1
    set DW := (burnedPair σ (t + 1)).filter fun p ↦ p.1 = -extW σ t - 1
    set UE := liftVert (extE σ t + 2) DE
    set UW := liftVert (-extW σ t - 2) DW
    set D := lamNS σ t ∩ burnedPair σ (t + 1)
    have hD_sub : D ⊆ DE ∪ DW := by
      intro p hp
      rw [Finset.mem_inter] at hp
      have hp_not_W : p ∉ blockedPair σ t := fun hW ↦
        Finset.disjoint_left.mp (blockedPair_disjoint_burnedPair σ (Nat.le_succ t)) hW hp.2
      rcases Finset.mem_union.mp hp.1 with hW | hfilt
      · exact absurd hW hp_not_W
      · rw [Finset.mem_filter] at hfilt
        have hb := mem_closedNbrs_burnedPair_bounds σ t hfilt.1
        simp only [DE, DW, Finset.mem_union, Finset.mem_filter]
        rcases hfilt.2 with hgt | hlt
        · exact Or.inl ⟨hp.2, by omega⟩
        · exact Or.inr ⟨hp.2, by omega⟩
    have hd_DE_DW : Disjoint DE DW := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [DE, DW, Finset.mem_filter] at h1 h2; omega
    have hd_UE_UW : Disjoint UE UW := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      rw [mem_liftVert] at h1 h2; omega
    have hD_card : D.card ≤ DE.card + DW.card := by
      rw [← Finset.card_union_of_disjoint hd_DE_DW]; exact Finset.card_le_card hD_sub
    have hUE_card : (DE.card : ℤ) + 2 * (extE σ (t + 1) - extE σ t) ≤ UE.card :=
      card_filter_liftVert_ge he_le he_le1 he_iff
    have hUW_card : (DW.card : ℤ) + 2 * (extW σ (t + 1) - extW σ t) ≤ UW.card :=
      card_filter_liftVert_ge hw_le hw_le1 hw_iff
    have hsdiff_sub : lamNS σ t \ D ⊆ lamNS σ (t + 1) := by
      intro q hq
      rw [Finset.mem_sdiff, Finset.mem_inter] at hq
      exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨lamNS_subset_closedNbrs σ t hq.1, fun hB ↦ hq.2 ⟨hq.1, hB⟩⟩)
    have hU_sub : UE ∪ UW ⊆ lamNS σ (t + 1) := by
      intro q hq
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ?_)
      simp only [UE, UW, Finset.mem_union, mem_liftVert, DE, DW, Finset.mem_filter] at hq
      rcases hq with ⟨hq1, p, ⟨hp, hp1⟩, hlo, hhi⟩ | ⟨hq1, p, ⟨hp, hp1⟩, hlo, hhi⟩
      · exact ⟨mem_closedNbrs.mpr ⟨p, hp, mem_box3.mpr ⟨by omega, by omega, hlo, hhi⟩⟩,
          Or.inl (by omega)⟩
      · exact ⟨mem_closedNbrs.mpr ⟨p, hp, mem_box3.mpr ⟨by omega, by omega, hlo, hhi⟩⟩,
          Or.inr (by omega)⟩
    have hdisj : Disjoint (lamNS σ t \ D) (UE ∪ UW) := by
      refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
      have hb := mem_closedNbrs_burnedPair_bounds σ t
        (lamNS_subset_closedNbrs σ t (Finset.mem_sdiff.mp hq1).1)
      simp only [UE, UW, Finset.mem_union, mem_liftVert] at hq2
      rcases hq2 with ⟨hq, _⟩ | ⟨hq, _⟩ <;> omega
    have h_card_step : (lamNS σ t \ D).card + (UE.card + UW.card) ≤ (lamNS σ (t + 1)).card := by
      rw [← Finset.card_union_of_disjoint hd_UE_UW, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsdiff_sub hU_sub)
    have h_sdiff_eq : (lamNS σ t \ D).card + D.card = (lamNS σ t).card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
    omega

/-- In the Firefighter problem on the infinite 2D strong grid `intStarGraph 2`, three firefighters
per step cannot contain a fire starting at the origin. -/
theorem not_firefighterCanContain_intStar2_three :
    ¬ FirefighterCanContain (intStarGraph 2) 3 0 := by
  classical
  rw [firefighterCanContain_iff]
  rintro ⟨σ, hσ⟩
  rw [firefighterContained_iff] at hσ
  obtain ⟨T, hT⟩ := hσ
  have hBT : burnedPair σ (T + 1) = burnedPair σ T := by
    ext p
    rw [mem_burnedPair_iff, mem_burnedPair_iff, hT (T + 1) (Nat.le_succ T)]
  have hex_slow : ∃ n : ℕ, extSum σ (n + 1) - extSum σ n ≤ 2 := by
    refine ⟨T, ?_⟩
    simp only [extSum, extE, extW, extN, extS, hBT]
    omega
  let j := Nat.find hex_slow
  have hj_slow : extSum σ (j + 1) - extSum σ j ≤ 2 := Nat.find_spec hex_slow
  have hj_fast : ∀ t < j, 3 ≤ extSum σ (t + 1) - extSum σ t := by
    intro t ht
    have := Nat.find_min hex_slow ht
    omega
  have hE_ge : ∀ t ≤ j, 3 * (t : ℤ) ≤ extSum σ t := by
    intro t ht
    induction t with
    | zero =>
      obtain ⟨he, hw, hn, hs⟩ := ext_zero σ
      simp [extSum, he, hw, hn, hs]
    | succ t ih =>
      have hfast := hj_fast t (Nat.lt_of_succ_le ht)
      have hprev := ih (Nat.le_of_succ_le ht)
      omega
  have hEj : 3 * (j : ℤ) ≤ extSum σ j := hE_ge j le_rfl
  obtain ⟨he0, hw0, hn0, hs0⟩ := ext_nonneg σ j
  obtain ⟨he_le, he_le1, _⟩ := extE_step σ j
  obtain ⟨hw_le, hw_le1, _⟩ := extW_step σ j
  obtain ⟨hn_le, hn_le1, _⟩ := extN_step σ j
  obtain ⟨hs_le, hs_le1, _⟩ := extS_step σ j
  have hW_le : ((blockedPair σ (j + 1)).card : ℤ) ≤ 3 * ((j : ℤ) + 1) := by
    exact_mod_cast card_blockedPair_le σ (j + 1)
  have hOm_ge := card_omegaSet_ge σ j
  by_cases hNS : extN σ (j + 1) = extN σ j ∧ extS σ (j + 1) = extS σ j
  · have hlam_sub : lamEW σ j ⊆ blockedPair σ (j + 1) := by
      intro p hp
      have hp_cn := lamEW_subset_closedNbrs σ j hp
      refine Finset.mem_sdiff.mpr ⟨hp_cn, fun hpB ↦ ?_⟩
      rcases Finset.mem_union.mp hp with hpW | hfilt
      · exact Finset.disjoint_left.mp
          (blockedPair_disjoint_burnedPair σ (Nat.le_succ j)) hpW hpB
      · rw [Finset.mem_filter] at hfilt
        have hb := mem_burnedPair_bounds σ (j + 1) hpB
        omega
    have h1 : 6 + 2 * (extN σ j + extS σ j) ≤ ((blockedPair σ (j + 1)).card : ℤ) :=
      (card_lamEW_ge σ j).trans (by exact_mod_cast Finset.card_le_card hlam_sub)
    let sideEW : Finset (ℤ × ℤ) :=
      ({extE σ j + 1, -extW σ j - 1} : Finset ℤ) ×ˢ Finset.Icc (-extS σ j) (extN σ j)
    have hside_card : (sideEW.card : ℤ) ≤ 2 * (extN σ j + extS σ j + 1) := by
      have hp_le : ({extE σ j + 1, -extW σ j - 1} : Finset ℤ).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      have hprod : sideEW.card ≤ 2 * (Finset.Icc (-extS σ j) (extN σ j)).card := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul_right _ hp_le
      have hicc : ((Finset.Icc (-extS σ j) (extN σ j)).card : ℤ) =
          extN σ j + extS σ j + 1 := by
        rw [Int.card_Icc]; omega
      have hprodZ : (sideEW.card : ℤ) ≤
          2 * ((Finset.Icc (-extS σ j) (extN σ j)).card : ℤ) := by exact_mod_cast hprod
      omega
    have hom_sub : omegaSet σ j \ sideEW ⊆ blockedPair σ (j + 1) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      refine Finset.mem_sdiff.mpr ⟨omegaSet_subset_closedNbrs σ j hp.1, fun hpB ↦ hp.2 ?_⟩
      have hp_not_W : p ∉ blockedPair σ j := fun hpW ↦
        Finset.disjoint_left.mp (blockedPair_disjoint_burnedPair σ (Nat.le_succ j)) hpW hpB
      have hp_not_box : p ∉ boxSet σ j := by
        rcases Finset.mem_union.mp hp.1 with hpW | hout
        · exact absurd hpW hp_not_W
        · exact (Finset.mem_sdiff.mp hout).2
      rw [mem_boxSet] at hp_not_box
      have hb := mem_burnedPair_bounds σ (j + 1) hpB
      simp only [sideEW, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc]
      exact ⟨by omega, by omega, by omega⟩
    have h2 : ((omegaSet σ j).card : ℤ) - (sideEW.card : ℤ) ≤
        ((blockedPair σ (j + 1)).card : ℤ) := by
      have hle1 := Finset.card_le_card hom_sub
      have hle2 := Finset.le_card_sdiff sideEW (omegaSet σ j)
      omega
    dsimp only [extSum] at hOm_ge hEj
    omega
  · by_cases hEW : extE σ (j + 1) = extE σ j ∧ extW σ (j + 1) = extW σ j
    · have hlam_sub : lamNS σ j ⊆ blockedPair σ (j + 1) := by
        intro p hp
        have hp_cn := lamNS_subset_closedNbrs σ j hp
        refine Finset.mem_sdiff.mpr ⟨hp_cn, fun hpB ↦ ?_⟩
        rcases Finset.mem_union.mp hp with hpW | hfilt
        · exact Finset.disjoint_left.mp
            (blockedPair_disjoint_burnedPair σ (Nat.le_succ j)) hpW hpB
        · rw [Finset.mem_filter] at hfilt
          have hb := mem_burnedPair_bounds σ (j + 1) hpB
          omega
      have h1 : 6 + 2 * (extE σ j + extW σ j) ≤ ((blockedPair σ (j + 1)).card : ℤ) :=
        (card_lamNS_ge σ j).trans (by exact_mod_cast Finset.card_le_card hlam_sub)
      let sideNS : Finset (ℤ × ℤ) :=
        Finset.Icc (-extW σ j) (extE σ j) ×ˢ ({extN σ j + 1, -extS σ j - 1} : Finset ℤ)
      have hside_card : (sideNS.card : ℤ) ≤ 2 * (extE σ j + extW σ j + 1) := by
        have hp_le : ({extN σ j + 1, -extS σ j - 1} : Finset ℤ).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        have hprod : sideNS.card ≤ (Finset.Icc (-extW σ j) (extE σ j)).card * 2 := by
          rw [Finset.card_product]
          exact Nat.mul_le_mul_left _ hp_le
        have hicc : ((Finset.Icc (-extW σ j) (extE σ j)).card : ℤ) =
            extE σ j + extW σ j + 1 := by
          rw [Int.card_Icc]; omega
        have hprodZ : (sideNS.card : ℤ) ≤
            ((Finset.Icc (-extW σ j) (extE σ j)).card : ℤ) * 2 := by exact_mod_cast hprod
        omega
      have hom_sub : omegaSet σ j \ sideNS ⊆ blockedPair σ (j + 1) := by
        intro p hp
        rw [Finset.mem_sdiff] at hp
        refine Finset.mem_sdiff.mpr ⟨omegaSet_subset_closedNbrs σ j hp.1, fun hpB ↦ hp.2 ?_⟩
        have hp_not_W : p ∉ blockedPair σ j := fun hpW ↦
          Finset.disjoint_left.mp (blockedPair_disjoint_burnedPair σ (Nat.le_succ j)) hpW hpB
        have hp_not_box : p ∉ boxSet σ j := by
          rcases Finset.mem_union.mp hp.1 with hpW | hout
          · exact absurd hpW hp_not_W
          · exact (Finset.mem_sdiff.mp hout).2
        rw [mem_boxSet] at hp_not_box
        have hb := mem_burnedPair_bounds σ (j + 1) hpB
        simp only [sideNS, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      have h2 : ((omegaSet σ j).card : ℤ) - (sideNS.card : ℤ) ≤
          ((blockedPair σ (j + 1)).card : ℤ) := by
        have hle1 := Finset.card_le_card hom_sub
        have hle2 := Finset.le_card_sdiff sideNS (omegaSet σ j)
        omega
      dsimp only [extSum] at hOm_ge hEj
      omega
    · dsimp only [extSum] at hj_slow hOm_ge hEj
      have h_one_EW : (extE σ (j + 1) - extE σ j) + (extW σ (j + 1) - extW σ j) = 1 := by omega
      have h_one_NS : (extN σ (j + 1) - extN σ j) + (extS σ (j + 1) - extS σ j) = 1 := by omega
      let x_bd : ℤ := if extE σ (j + 1) = extE σ j + 1 then extE σ j + 1 else -extW σ j - 1
      let y_bd : ℤ := if extN σ (j + 1) = extN σ j + 1 then extN σ j + 1 else -extS σ j - 1
      let sideV : Finset (ℤ × ℤ) :=
        ({x_bd} : Finset ℤ) ×ˢ Finset.Icc (-extS σ j - 1) (extN σ j + 1)
      let sideH : Finset (ℤ × ℤ) :=
        Finset.Icc (-extW σ j) (extE σ j) ×ˢ ({y_bd} : Finset ℤ)
      let sideAdj : Finset (ℤ × ℤ) := sideV ∪ sideH
      have hcard_V : (sideV.card : ℤ) = extN σ j + extS σ j + 3 := by
        simp only [sideV, Finset.card_product, Finset.card_singleton, one_mul]
        rw [Int.card_Icc]; omega
      have hcard_H : (sideH.card : ℤ) = extE σ j + extW σ j + 1 := by
        simp only [sideH, Finset.card_product, Finset.card_singleton, mul_one]
        rw [Int.card_Icc]; omega
      have hcard_Adj : (sideAdj.card : ℤ) ≤
          extE σ j + extW σ j + extN σ j + extS σ j + 4 := by
        have hu : (sideAdj.card : ℤ) ≤ (sideV.card : ℤ) + (sideH.card : ℤ) := by
          exact_mod_cast Finset.card_union_le sideV sideH
        omega
      have hom_sub : omegaSet σ j \ sideAdj ⊆ blockedPair σ (j + 1) := by
        intro p hp
        rw [Finset.mem_sdiff] at hp
        refine Finset.mem_sdiff.mpr ⟨omegaSet_subset_closedNbrs σ j hp.1, fun hpB ↦ hp.2 ?_⟩
        have hp_not_W : p ∉ blockedPair σ j := fun hpW ↦
          Finset.disjoint_left.mp (blockedPair_disjoint_burnedPair σ (Nat.le_succ j)) hpW hpB
        have hp_not_box : p ∉ boxSet σ j := by
          rcases Finset.mem_union.mp hp.1 with hpW | hout
          · exact absurd hpW hp_not_W
          · exact (Finset.mem_sdiff.mp hout).2
        rw [mem_boxSet] at hp_not_box
        have hb := mem_burnedPair_bounds σ (j + 1) hpB
        simp only [sideAdj, sideV, sideH, Finset.mem_union, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_Icc]
        by_cases hx : p.1 = x_bd
        · exact Or.inl ⟨hx, by omega, by omega⟩
        · have hx_in : -extW σ j ≤ p.1 ∧ p.1 ≤ extE σ j := by
            dsimp only [x_bd] at hx
            split_ifs at hx <;> omega
          have hy : p.2 = y_bd := by
            dsimp only [y_bd]
            split_ifs <;> omega
          exact Or.inr ⟨hx_in, hy⟩
      have h2 : ((omegaSet σ j).card : ℤ) - (sideAdj.card : ℤ) ≤
          ((blockedPair σ (j + 1)).card : ℤ) := by
        have hle1 := Finset.card_le_card hom_sub
        have hle2 := Finset.le_card_sdiff sideAdj (omegaSet σ j)
        omega
      omega

end ThreeFirefighterImpossibility

section FourFirefighterContainment

private def fourFFSchedPair : ℕ → Finset (ℤ × ℤ)
  | 0 => {(-1, 0), (-1, 1), (0, 1), (1, 1)}
  | 1 => {(-2, 0), (-2, -1), (-2, -2), (2, 1)}
  | 2 => {(-2, -3), (3, 1), (3, 0), (3, -1)}
  | 3 => {(-2, -4), (4, -1), (4, -2), (4, -3)}
  | 4 => {(-2, -5), (5, -3), (5, -4), (5, -5)}
  | 5 => {(-2, -6), (-1, -6), (4, -6), (5, -6)}
  | 6 => {(-1, -7), (0, -7), (3, -7), (4, -7)}
  | 7 => {(0, -8), (1, -8), (2, -8), (3, -8)}
  | _ => ∅

private lemma card_fourFFSchedPair_le (n : ℕ) : (fourFFSchedPair n).card ≤ 4 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => simp [fourFFSchedPair]

/-- Explicit eight-step four-firefighter strategy on `intStarGraph 2` enclosing the fire inside
the rectangle $[-1, 4] \times [-7, 0]$ (`NewFFandPyro.tex`, Figure `\label{fig:4ff}`). -/
noncomputable def fourFFStrategy : FirefighterStrategy (intStarGraph 2) 4 where
  protect s := by
    classical
    exact ((fourFFSchedPair s.step).map emb2).filter fun v ↦ v ∉ s.burned
  card_le s := by
    classical
    exact (Finset.card_filter_le _ _).trans
      (by rw [Finset.card_map]; exact card_fourFFSchedPair_le s.step)
  unburned s v hv := by
    classical
    exact (Finset.mem_filter.mp hv).2

private def inCore (p : ℤ × ℤ) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 4 ∧ -7 ≤ p.2 ∧ p.2 ≤ 0 ∧
    (p.1 = -1 → p.2 ≤ -1) ∧ 2 * p.1 + p.2 ≤ 4 ∧
    (p.2 = -7 → 1 ≤ p.1 ∧ p.1 ≤ 2) ∧ (p.2 = -6 → 0 ≤ p.1 ∧ p.1 ≤ 3)

private lemma not_inCore_of_mem_fourFFSchedPair :
    ∀ {m : ℕ} {p : ℤ × ℤ}, p ∈ fourFFSchedPair m → ¬ inCore p
  | 0, _, hp | 1, _, hp | 2, _, hp | 3, _, hp
  | 4, _, hp | 5, _, hp | 6, _, hp | 7, _, hp => by
    simp only [fourFFSchedPair, Finset.mem_insert, Finset.mem_singleton, inCore] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  | _ + 8, _, hp => by simp [fourFFSchedPair] at hp

private lemma exists_sched_of_adj_not_inCore {t : ℕ} {u v : ℤ × ℤ}
    (hu : inCore u) (hu_x : u.1 ≤ t) (hu_y : -(t : ℤ) ≤ u.2)
    (huv : v ∈ box3 u) (hv : ¬ inCore v) :
    ∃ m ≤ t, v ∈ fourFFSchedPair m := by
  rw [mem_box3] at huv
  simp only [inCore] at hu hv
  by_cases hy1 : v.2 = 1
  · by_cases hx2 : v.1 = 2
    · exact ⟨1, by omega, by simp [fourFFSchedPair, hx2, hy1, Prod.ext_iff]⟩
    · by_cases hx3 : v.1 = 3
      · exact ⟨2, by omega, by simp [fourFFSchedPair, hx3, hy1, Prod.ext_iff]⟩
      · refine ⟨0, Nat.zero_le t, ?_⟩
        have h3 : v.1 = -1 ∨ v.1 = 0 ∨ v.1 = 1 := by omega
        rcases h3 with hx | hx | hx <;> simp [fourFFSchedPair, hx, hy1, Prod.ext_iff]
  · by_cases hx_m2 : v.1 = -2
    · have hy_cases : (v.2 = 0 ∨ v.2 = -1 ∨ v.2 = -2) ∨ v.2 = -3 ∨ v.2 = -4 ∨
          v.2 = -5 ∨ v.2 = -6 := by omega
      rcases hy_cases with (hy | hy | hy) | hy | hy | hy | hy
      · exact ⟨1, by omega, by simp [fourFFSchedPair, hx_m2, hy, Prod.ext_iff]⟩
      · exact ⟨1, by omega, by simp [fourFFSchedPair, hx_m2, hy, Prod.ext_iff]⟩
      · exact ⟨1, by omega, by simp [fourFFSchedPair, hx_m2, hy, Prod.ext_iff]⟩
      · exact ⟨2, by omega, by simp [fourFFSchedPair, hx_m2, hy, Prod.ext_iff]⟩
      · exact ⟨3, by omega, by simp [fourFFSchedPair, hx_m2, hy, Prod.ext_iff]⟩
      · exact ⟨4, by omega, by simp [fourFFSchedPair, hx_m2, hy, Prod.ext_iff]⟩
      · exact ⟨5, by omega, by simp [fourFFSchedPair, hx_m2, hy, Prod.ext_iff]⟩
    · by_cases hv_m10 : v = (-1, 0)
      · exact ⟨0, Nat.zero_le t, by simp [fourFFSchedPair, hv_m10]⟩
      · by_cases hy_m8 : v.2 = -8
        · refine ⟨7, by omega, ?_⟩
          have h4 : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by omega
          rcases h4 with hx | hx | hx | hx <;> simp [fourFFSchedPair, hx, hy_m8, Prod.ext_iff]
        · by_cases hy_m7 : v.2 = -7
          · refine ⟨6, by omega, ?_⟩
            have h4 : v.1 = -1 ∨ v.1 = 0 ∨ v.1 = 3 ∨ v.1 = 4 := by omega
            rcases h4 with hx | hx | hx | hx <;> simp [fourFFSchedPair, hx, hy_m7, Prod.ext_iff]
          · by_cases hy_m6 : v.2 = -6
            · refine ⟨5, by omega, ?_⟩
              have h3 : v.1 = -1 ∨ v.1 = 4 ∨ v.1 = 5 := by omega
              rcases h3 with hx | hx | hx <;> simp [fourFFSchedPair, hx, hy_m6, Prod.ext_iff]
            · by_cases hx5 : v.1 = 5
              · refine ⟨4, by omega, ?_⟩
                have h3 : v.2 = -3 ∨ v.2 = -4 ∨ v.2 = -5 := by omega
                rcases h3 with hy | hy | hy <;> simp [fourFFSchedPair, hx5, hy, Prod.ext_iff]
              · by_cases hx4 : v.1 = 4
                · refine ⟨3, by omega, ?_⟩
                  have h3 : v.2 = -1 ∨ v.2 = -2 ∨ v.2 = -3 := by omega
                  rcases h3 with hy | hy | hy <;> simp [fourFFSchedPair, hx4, hy, Prod.ext_iff]
                · have hv_m10' : ¬ (v.1 = -1 ∧ v.2 = 0) := by
                    rintro ⟨h1, h2⟩; exact hv_m10 (Prod.ext h1 h2)
                  have hx3 : v.1 = 3 := by omega
                  have h2 : v.2 = 0 ∨ v.2 = -1 := by omega
                  refine ⟨2, by omega, ?_⟩
                  rcases h2 with hy | hy <;> simp [fourFFSchedPair, hx3, hy, Prod.ext_iff]

private lemma fourFFStrategy_invariant (t : ℕ) :
    (∀ v ∈ (playFirefighter (intStarGraph 2) 4 0 fourFFStrategy t).burned,
        inCore (unemb2 v)) ∧
      (∀ m < t, ∀ p ∈ fourFFSchedPair m,
        emb2 p ∈ (playFirefighter (intStarGraph 2) 4 0 fourFFStrategy t).prot) := by
  classical
  induction t with
  | zero =>
    refine ⟨?_, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    intro v hv
    simp only [playFirefighter_zero, Set.mem_singleton_iff] at hv
    subst hv
    have hu0 : unemb2 (0 : Fin 2 → ℤ) = (0, 0) := by rw [← emb2_zero, unemb2_emb2]
    rw [hu0]
    simp [inCore]
  | succ t ih =>
    rcases ih with ⟨ihB, ihP⟩
    have hP_succ : ∀ m < t + 1, ∀ p ∈ fourFFSchedPair m,
        emb2 p ∈ (playFirefighter (intStarGraph 2) 4 0 fourFFStrategy (t + 1)).prot := by
      intro m hm p hp
      rw [playFirefighter_succ, stepFirefighter_prot]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact Or.inl (ihP m hlt p hp)
      · refine Or.inr ?_
        simp only [fourFFStrategy, playFirefighter_step_eq, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_map]
        exact ⟨⟨p, hp, rfl⟩, fun hB ↦
          not_inCore_of_mem_fourFFSchedPair hp (by simpa using ihB (emb2 p) hB)⟩
    refine ⟨?_, hP_succ⟩
    intro v hv
    rw [playFirefighter_succ, stepFirefighter_burned] at hv
    rcases hv with hv | ⟨u, huB, hadj, hvP⟩
    · exact ihB v hv
    · by_contra hv_not
      have hu_core : inCore (unemb2 u) := ihB u huB
      have hu_ball := burned_mem_intLInfBall fourFFStrategy t huB
      rw [mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff, Fin.forall_fin_two]
        at hu_ball
      have hu_x : (unemb2 u).1 ≤ t := by
        rw [unemb2_apply]; omega
      have hu_y : -(t : ℤ) ≤ (unemb2 u).2 := by
        rw [unemb2_apply]; omega
      have hadj' : (intStarGraph 2).Adj (emb2 (unemb2 u)) (emb2 (unemb2 v)) := by
        rwa [emb2_unemb2, emb2_unemb2]
      have huv : unemb2 v ∈ box3 (unemb2 u) := (adj_emb2_iff.mp hadj').2
      obtain ⟨m, hm_le, hm_mem⟩ :=
        exists_sched_of_adj_not_inCore hu_core hu_x hu_y huv hv_not
      have hv_in_P : v ∈ (playFirefighter (intStarGraph 2) 4 0 fourFFStrategy (t + 1)).prot := by
        rw [← emb2_unemb2 v]
        exact hP_succ m (Nat.lt_succ_of_le hm_le) (unemb2 v) hm_mem
      rw [playFirefighter_succ, stepFirefighter_prot] at hv_in_P
      exact hvP hv_in_P

/-- The strategy `fourFFStrategy` contains the fire on `intStarGraph 2` starting at the origin. -/
theorem fourFFStrategy_contained :
    FirefighterContained (intStarGraph 2) 4 0 fourFFStrategy := by
  let B_fin : Finset (Fin 2 → ℤ) :=
    (Finset.Icc (-1) 4 ×ˢ Finset.Icc (-7) 0).map emb2
  refine firefighterContained_of_subset_finite (intStarGraph 2) 4 0 fourFFStrategy
    B_fin.finite_toSet fun t v hv ↦ ?_
  have hc := (fourFFStrategy_invariant t).1 v hv
  simp only [inCore] at hc
  simp only [B_fin, Finset.mem_coe, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
  exact ⟨unemb2 v, ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2.1⟩⟩, emb2_unemb2 v⟩

/-- Four firefighters per step suffice to contain a fire on the infinite 2D strong grid
`intStarGraph 2`. -/
theorem firefighterCanContain_intStar2_four :
    FirefighterCanContain (intStarGraph 2) 4 0 :=
  firefighterCanContain_iff.mpr ⟨fourFFStrategy, fourFFStrategy_contained⟩

end FourFirefighterContainment

end Papers.arxiv_2108_00101
