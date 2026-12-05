module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Gao, Changqing Xi, Jun Yue, "The
   restrained double Roman domination and graph operations", arXiv:2111.04363 (v1),
   https://arxiv.org/abs/2111.04363. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04363.ComplexityBasic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Unconditional $\mathrm{NP}$-Completeness of Restrained Double Roman Domination on Chordal Graphs

Completes the polynomial-time many-one reduction from Exact Cover by 3-Sets (`X3C`) to the
chordal and general RDRD decision problems (`chordalRDRDDecisionLanguage` and
`rdrdDecisionLanguage`) and establishes their unconditional $\mathrm{NP}$-completeness in Lean with
standard axioms.

## Main declarations

- **Reduction soundness, polynomial-time computability, and many-one reductions**:
  `exactThreeCoverToChordalRDRD_mem_iff`, `exactThreeCoverToChordalRDRD_mem_rdrd_iff`,
  `computableInPolyTime_exactThreeCoverToChordalRDRD`,
  `polyTimeManyOneReducible_exactThreeCover_chordalRDRD`,
  `polyTimeManyOneReducible_exactThreeCover_rdrd`.
- **Unconditional $\mathrm{NP}$-completeness and $\mathrm{P} = \mathrm{NP}$ criterion**:
  `chordalRDRDDecisionLanguage_isNPHard`, `chordalRDRDDecisionLanguage_isNPComplete`,
  `rdrdDecisionLanguage_isNPHard`, `rdrdDecisionLanguage_isNPComplete`,
  `inP_chordalRDRDDecisionLanguage_iff_eq`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2111.04363v1`
(`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 115–169):
- Reverse direction of the `X3C` reduction (`rdrd_le_imp_hasExactCover`), equisatisfiability, and
  Theorem 2.1 ($\mathrm{NP}$-completeness of `RDRD-Problem` on chordal graphs).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_04363

/-! ### 1. Reverse Soundness of the `X3C` Reduction -/

private lemma six_le_sum_zGadget {I : Computability.ExactThreeCoverInstance}
    {g : Fin (x3cOrder I) → ℕ} (hg : IsRestrainedDoubleRomanDominating (x3cChordalGraph I) g)
    (hz : g (zVert I) ≠ 3) :
    6 ≤ g (z1Vert I) + g (z2Vert I) + g (z3Vert I) + g (z4Vert I) + g (zVert I) := by
  have hz_le : g (zVert I) ≤ 3 := hg.le_three _
  have htri {a b : Fin (x3cOrder I)}
      (ha : ∀ w, (x3cChordalGraph I).Adj a w ↔ w = b ∨ w = zVert I)
      (hb : ∀ w, (x3cChordalGraph I).Adj b w ↔ w = a ∨ w = zVert I) :
      (g (zVert I) ≤ 1 → 3 ≤ g a + g b) ∧ (g (zVert I) = 2 → 2 ≤ g a + g b) := by
    have hbz : b ≠ zVert I := fun heq ↦ (x3cChordalGraph I).loopless.irrefl (zVert I)
      (heq ▸ (hb (zVert I)).mpr (Or.inr rfl))
    constructor
    · intro hz1
      by_cases ha0 : g a = 0
      · rcases hg.zero_dom ha0 with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, hau, hu3⟩
        · rcases (ha u₁).mp ha₁ with rfl | rfl <;> rcases (ha u₂).mp ha₂ with rfl | rfl <;> omega
        · rcases (ha u).mp hau with rfl | rfl <;> omega
      · by_cases hb0 : g b = 0
        · rcases hg.zero_dom hb0 with ⟨u₁, u₂, hne, hb₁, hb₂, hu₁, hu₂⟩ | ⟨u, hbu, hu3⟩
          · rcases (hb u₁).mp hb₁ with rfl | rfl <;> rcases (hb u₂).mp hb₂ with rfl | rfl <;> omega
          · rcases (hb u).mp hbu with rfl | rfl <;> omega
        · by_cases ha1 : g a = 1
          · obtain ⟨u, hau, hu2⟩ := hg.one_dom ha1
            rcases (ha u).mp hau with rfl | rfl <;> omega
          · omega
    · intro hz2
      have ha_pos : 1 ≤ g a := by
        by_contra hlt
        have ha0 : g a = 0 := by omega
        obtain ⟨u, hau, hu0⟩ := hg.zero_adj_zero ha0
        have hub : u = b := by rcases (ha u).mp hau with rfl | rfl <;> omega
        subst hub
        rcases hg.zero_dom ha0 with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨v, hav, hv3⟩
        · rcases (ha u₁).mp ha₁ with rfl | rfl <;>
            rcases (ha u₂).mp ha₂ with rfl | rfl <;>
            first | exact absurd rfl hne | omega
        · rcases (ha v).mp hav with rfl | rfl <;> omega
      have hb_pos : 1 ≤ g b := by
        by_contra hlt
        have hb0 : g b = 0 := by omega
        obtain ⟨u, hbu, hu0⟩ := hg.zero_adj_zero hb0
        have hua : u = a := by rcases (hb u).mp hbu with rfl | rfl <;> omega
        subst hua; omega
      omega
  have h12 := htri adj_z1Vert_iff adj_z2Vert_iff
  have h34 := htri adj_z3Vert_iff adj_z4Vert_iff
  rcases (by omega : g (zVert I) ≤ 1 ∨ g (zVert I) = 2) with hz1 | hz2
  · have := h12.1 hz1; have := h34.1 hz1; omega
  · have := h12.2 hz2; have := h34.2 hz2; omega

private lemma one_le_yVert_and_pair {I : Computability.ExactThreeCoverInstance}
    {g : Fin (x3cOrder I) → ℕ} (hg : IsRestrainedDoubleRomanDominating (x3cChordalGraph I) g)
    (i : Fin I.numElts) :
    1 ≤ g (yVert I i) ∧ 2 ≤ g (xVert I i) + g (yVert I i) ∧
      (g (xVert I i) + g (yVert I i) = 2 → g (xVert I i) = 0 ∧ g (yVert I i) = 2) := by
  have hy1 : 1 ≤ g (yVert I i) := by
    by_contra hlt
    have hy0 : g (yVert I i) = 0 := by omega
    obtain ⟨u, hau, hu0⟩ := hg.zero_adj_zero hy0
    rw [adj_yVert_iff] at hau; subst hau
    rcases hg.zero_dom hy0 with ⟨u₁, _, _, ha₁, _, hu₁, _⟩ | ⟨v, hav, hv3⟩
    · rw [adj_yVert_iff] at ha₁; subst ha₁; omega
    · rw [adj_yVert_iff] at hav; subst hav; omega
  have hnot11 : ¬ (g (yVert I i) = 1 ∧ g (xVert I i) ≤ 1) := by
    rintro ⟨hy_eq1, hx_le1⟩
    obtain ⟨u, hau, hu2⟩ := hg.one_dom hy_eq1
    rw [adj_yVert_iff] at hau; subst hau; omega
  exact ⟨hy1, by omega, by omega⟩

private lemma minRDRD_zVert_eq_three {I : Computability.ExactThreeCoverInstance}
    (hI : I.IsWellFormed) {g : Fin (x3cOrder I) → ℕ}
    (hg : IsMinRDRDFunction (x3cChordalGraph I) g) :
    g (zVert I) = 3 := by
  classical
  rcases hg with ⟨hg_rdrd, hg_min⟩
  by_contra hz_ne3
  have hz_le3 := hg_rdrd.le_three (zVert I)
  have h6 := six_le_sum_zGadget hg_rdrd hz_ne3
  by_cases hB0 : ∀ u : Fin (x3cOrder I), 2 * I.numElts + 5 ≤ u.1 → g u = 0 →
      ∃ w : Fin (x3cOrder I), (x3cChordalGraph I).Adj u w ∧ w ≠ zVert I ∧ g w = 0
  · let g' : Fin (x3cOrder I) → ℕ := fun v ↦
      if v = zVert I then 3
      else if 2 * I.numElts ≤ v.1 ∧ v.1 < 2 * I.numElts + 4 then 0
      else g v
    have hg'_y : ∀ i, g' (yVert I i) = g (yVert I i) := fun i ↦ by
      have := i.2
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_yVert] at h; omega)]
    have hg'_x : ∀ i, g' (xVert I i) = g (xVert I i) := fun i ↦ by
      have := i.2
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_xVert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_xVert] at h; omega)]
    have hg'_z1 : g' (z1Vert I) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_z1Vert, val_zVert] at this; omega),
        ite_eq_left (by simp only [val_z1Vert]; exact ⟨le_rfl, by omega⟩)]
    have hg'_z2 : g' (z2Vert I) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_z2Vert, val_zVert] at this; omega),
        ite_eq_left (by simp only [val_z2Vert]; exact ⟨by omega, by omega⟩)]
    have hg'_z3 : g' (z3Vert I) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_z3Vert, val_zVert] at this; omega),
        ite_eq_left (by simp only [val_z3Vert]; exact ⟨by omega, by omega⟩)]
    have hg'_z4 : g' (z4Vert I) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_z4Vert, val_zVert] at this; omega),
        ite_eq_left (by simp only [val_z4Vert]; exact ⟨by omega, by omega⟩)]
    have hg'_z : g' (zVert I) = 3 := by simp [g']
    have hg'_B : ∀ u : Fin (x3cOrder I), 2 * I.numElts + 5 ≤ u.1 → g' u = g u := fun u hu ↦ by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by omega)]
    have hg'_notZ4 : ∀ w : Fin (x3cOrder I),
        w ≠ z1Vert I → w ≠ z2Vert I → w ≠ z3Vert I → w ≠ z4Vert I → w ≠ zVert I →
          g' w = g w := fun w h1 h2 h3 h4 hz ↦ by
      dsimp [g']
      rw [ite_eq_right hz, ite_eq_right]
      rintro ⟨hl, hr⟩
      rcases (by omega : w.1 = 2 * I.numElts ∨ w.1 = 2 * I.numElts + 1 ∨
        w.1 = 2 * I.numElts + 2 ∨ w.1 = 2 * I.numElts + 3) with hw | hw | hw | hw
      · exact h1 (Fin.ext hw)
      · exact h2 (Fin.ext hw)
      · exact h3 (Fin.ext hw)
      · exact h4 (Fin.ext hw)
    have hno_z4_adj_YXB : ∀ u w : Fin (x3cOrder I),
        (u.1 < 2 * I.numElts ∨ 2 * I.numElts + 5 ≤ u.1) →
        (x3cChordalGraph I).Adj u w → w ≠ zVert I →
        w ≠ z1Vert I ∧ w ≠ z2Vert I ∧ w ≠ z3Vert I ∧ w ≠ z4Vert I := by
      intro u w hu hadj hwz
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · subst h; rw [(x3cChordalGraph I).adj_comm, adj_z1Vert_iff] at hadj
        rcases hadj with rfl | rfl <;>
          [simp only [val_z2Vert] at hu; simp only [val_zVert] at hu] <;> omega
      · subst h; rw [(x3cChordalGraph I).adj_comm, adj_z2Vert_iff] at hadj
        rcases hadj with rfl | rfl <;>
          [simp only [val_z1Vert] at hu; simp only [val_zVert] at hu] <;> omega
      · subst h; rw [(x3cChordalGraph I).adj_comm, adj_z3Vert_iff] at hadj
        rcases hadj with rfl | rfl <;>
          [simp only [val_z4Vert] at hu; simp only [val_zVert] at hu] <;> omega
      · subst h; rw [(x3cChordalGraph I).adj_comm, adj_z4Vert_iff] at hadj
        rcases hadj with rfl | rfl <;>
          [simp only [val_z3Vert] at hu; simp only [val_zVert] at hu] <;> omega
    have hg'_rdrd : IsRestrainedDoubleRomanDominating (x3cChordalGraph I) g' := by
      refine ⟨⟨fun v ↦ ?_, fun v hv0 ↦ ?_, fun v hv1 ↦ ?_⟩, fun v hv0 ↦ ?_⟩
      · dsimp [g']; split_ifs <;> [decide; decide; exact hg_rdrd.le_three v]
      · rcases x3cVert_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
          ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [hg'_y] at hv0; have := (one_le_yVert_and_pair hg_rdrd i).1; omega
        · rw [hg'_x] at hv0
          rcases hg_rdrd.zero_dom hv0 with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, hau, hu3⟩
          · have hz₁ : u₁ ≠ zVert I := fun h ↦ by
              subst h; rw [adj_xVert_iff] at ha₁
              rcases ha₁ with h | ⟨j, h | h, _⟩ <;>
                have := congrArg Fin.val h <;>
                simp only [val_zVert, val_yVert, val_cVert, val_c'Vert] at this <;> omega
            have hz₂ : u₂ ≠ zVert I := fun h ↦ by
              subst h; rw [adj_xVert_iff] at ha₂
              rcases ha₂ with h | ⟨j, h | h, _⟩ <;>
                have := congrArg Fin.val h <;>
                simp only [val_zVert, val_yVert, val_cVert, val_c'Vert] at this <;> omega
            have hn₁ := hno_z4_adj_YXB _ _ (Or.inl (by simp only [val_xVert]; have := i.2; omega))
              ha₁ hz₁
            have hn₂ := hno_z4_adj_YXB _ _ (Or.inl (by simp only [val_xVert]; have := i.2; omega))
              ha₂ hz₂
            exact Or.inl ⟨u₁, u₂, hne, ha₁, ha₂,
              (hg'_notZ4 u₁ hn₁.1 hn₁.2.1 hn₁.2.2.1 hn₁.2.2.2 hz₁).trans hu₁,
              (hg'_notZ4 u₂ hn₂.1 hn₂.2.1 hn₂.2.2.1 hn₂.2.2.2 hz₂).trans hu₂⟩
          · have hzu : u ≠ zVert I := fun h ↦ by
              subst h; rw [adj_xVert_iff] at hau
              rcases hau with h | ⟨j, h | h, _⟩ <;>
                have := congrArg Fin.val h <;>
                simp only [val_zVert, val_yVert, val_cVert, val_c'Vert] at this <;> omega
            have hnu := hno_z4_adj_YXB _ _ (Or.inl (by simp only [val_xVert]; have := i.2; omega))
              hau hzu
            exact Or.inr ⟨u, hau, (hg'_notZ4 u hnu.1 hnu.2.1 hnu.2.2.1 hnu.2.2.2 hzu).trans hu3⟩
        · exact Or.inr ⟨zVert I, (adj_z1Vert_iff _).mpr (Or.inr rfl), hg'_z⟩
        · exact Or.inr ⟨zVert I, (adj_z2Vert_iff _).mpr (Or.inr rfl), hg'_z⟩
        · exact Or.inr ⟨zVert I, (adj_z3Vert_iff _).mpr (Or.inr rfl), hg'_z⟩
        · exact Or.inr ⟨zVert I, (adj_z4Vert_iff _).mpr (Or.inr rfl), hg'_z⟩
        · rw [hg'_z] at hv0; omega
        · exact Or.inr ⟨zVert I,
            adj_clique_ge (by simp only [val_cVert]; omega) (by simp only [val_zVert]; omega)
              (Fin.ne_of_val_ne (by simp only [val_cVert, val_zVert]; omega)), hg'_z⟩
        · exact Or.inr ⟨zVert I,
            adj_clique_ge (by simp only [val_c'Vert]; omega) (by simp only [val_zVert]; omega)
              (Fin.ne_of_val_ne (by simp only [val_c'Vert, val_zVert]; omega)), hg'_z⟩
      · rcases x3cVert_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
          ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [hg'_y] at hv1
          obtain ⟨u, hau, hu2⟩ := hg_rdrd.one_dom hv1
          rw [adj_yVert_iff] at hau; subst hau
          exact ⟨xVert I i, (adj_yVert_iff i _).mpr rfl, (hg'_x i).symm ▸ hu2⟩
        · rw [hg'_x] at hv1
          obtain ⟨u, hau, hu2⟩ := hg_rdrd.one_dom hv1
          have hzu : u ≠ zVert I := fun h ↦ by
            subst h; rw [adj_xVert_iff] at hau
            rcases hau with h | ⟨j, h | h, _⟩ <;>
              have := congrArg Fin.val h <;>
              simp only [val_zVert, val_yVert, val_cVert, val_c'Vert] at this <;> omega
          have hnu := hno_z4_adj_YXB _ _ (Or.inl (by simp only [val_xVert]; have := i.2; omega))
            hau hzu
          exact ⟨u, hau, (hg'_notZ4 u hnu.1 hnu.2.1 hnu.2.2.1 hnu.2.2.2 hzu).symm ▸ hu2⟩
        · rw [hg'_z1] at hv1; omega
        · rw [hg'_z2] at hv1; omega
        · rw [hg'_z3] at hv1; omega
        · rw [hg'_z4] at hv1; omega
        · rw [hg'_z] at hv1; omega
        · exact ⟨zVert I,
            adj_clique_ge (by simp only [val_cVert]; omega) (by simp only [val_zVert]; omega)
              (Fin.ne_of_val_ne (by simp only [val_cVert, val_zVert]; omega)),
            by rw [hg'_z]; omega⟩
        · exact ⟨zVert I,
            adj_clique_ge (by simp only [val_c'Vert]; omega) (by simp only [val_zVert]; omega)
              (Fin.ne_of_val_ne (by simp only [val_c'Vert, val_zVert]; omega)),
            by rw [hg'_z]; omega⟩
      · rcases x3cVert_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
          ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [hg'_y] at hv0; have := (one_le_yVert_and_pair hg_rdrd i).1; omega
        · rw [hg'_x] at hv0
          obtain ⟨u, hau, hu0⟩ := hg_rdrd.zero_adj_zero hv0
          have hzu : u ≠ zVert I := fun h ↦ by
            subst h; rw [adj_xVert_iff] at hau
            rcases hau with h | ⟨j, h | h, _⟩ <;>
              have := congrArg Fin.val h <;>
              simp only [val_zVert, val_yVert, val_cVert, val_c'Vert] at this <;> omega
          have hnu := hno_z4_adj_YXB _ _ (Or.inl (by simp only [val_xVert]; have := i.2; omega))
            hau hzu
          exact ⟨u, hau, (hg'_notZ4 u hnu.1 hnu.2.1 hnu.2.2.1 hnu.2.2.2 hzu).trans hu0⟩
        · exact ⟨z2Vert I, (adj_z1Vert_iff _).mpr (Or.inl rfl), hg'_z2⟩
        · exact ⟨z1Vert I, (adj_z2Vert_iff _).mpr (Or.inl rfl), hg'_z1⟩
        · exact ⟨z4Vert I, (adj_z3Vert_iff _).mpr (Or.inl rfl), hg'_z4⟩
        · exact ⟨z3Vert I, (adj_z4Vert_iff _).mpr (Or.inl rfl), hg'_z3⟩
        · rw [hg'_z] at hv0; omega
        · have hb : 2 * I.numElts + 5 ≤ (cVert I j).1 := by simp only [val_cVert]; omega
          rw [hg'_B _ hb] at hv0
          obtain ⟨w, haw, hwz, hw0⟩ := hB0 _ hb hv0
          have hnw := hno_z4_adj_YXB _ _ (Or.inr hb) haw hwz
          exact ⟨w, haw, (hg'_notZ4 w hnw.1 hnw.2.1 hnw.2.2.1 hnw.2.2.2 hwz).trans hw0⟩
        · have hb : 2 * I.numElts + 5 ≤ (c'Vert I j).1 := by simp only [val_c'Vert]; omega
          rw [hg'_B _ hb] at hv0
          obtain ⟨w, haw, hwz, hw0⟩ := hB0 _ hb hv0
          have hnw := hno_z4_adj_YXB _ _ (Or.inr hb) haw hwz
          exact ⟨w, haw, (hg'_notZ4 w hnw.1 hnw.2.1 hnw.2.2.1 hnw.2.2.2 hwz).trans hw0⟩
    have hlt_wt : drdWeight g' < drdWeight g := by
      rw [drdWeight_x3c I g', drdWeight_x3c I g]
      have hy_eq : ∑ i, g' (yVert I i) = ∑ i, g (yVert I i) :=
        Finset.sum_congr rfl fun i _ ↦ hg'_y i
      have hx_eq : ∑ i, g' (xVert I i) = ∑ i, g (xVert I i) :=
        Finset.sum_congr rfl fun i _ ↦ hg'_x i
      have hc_eq : ∑ j, g' (cVert I j) = ∑ j, g (cVert I j) :=
        Finset.sum_congr rfl fun j _ ↦ hg'_B _ (by simp only [val_cVert]; omega)
      have hc'_eq : ∑ j, g' (c'Vert I j) = ∑ j, g (c'Vert I j) :=
        Finset.sum_congr rfl fun j _ ↦ hg'_B _ (by simp only [val_c'Vert]; omega)
      rw [hy_eq, hx_eq, hc_eq, hc'_eq, hg'_z1, hg'_z2, hg'_z3, hg'_z4, hg'_z]
      omega
    have hmin_le := restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      hg'_rdrd
    omega
  · push Not at hB0
    obtain ⟨u₀, hu₀_ge, hu₀_0, hu₀_no0⟩ := hB0
    have hu₀_B : (∃ j : Fin I.triples.length, u₀ = cVert I j ∨ u₀ = c'Vert I j) := by
      rcases x3cVert_cases u₀ with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp only [val_yVert] at hu₀_ge; have := i.2; omega
      · simp only [val_xVert] at hu₀_ge; have := i.2; omega
      · simp only [val_z1Vert] at hu₀_ge; omega
      · simp only [val_z2Vert] at hu₀_ge; omega
      · simp only [val_z3Vert] at hu₀_ge; omega
      · simp only [val_z4Vert] at hu₀_ge; omega
      · simp only [val_zVert] at hu₀_ge; omega
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
    obtain ⟨j₀, hj₀_u₀⟩ := hu₀_B
    have hB_pos : ∀ b : Fin (x3cOrder I), 2 * I.numElts + 5 ≤ b.1 → b ≠ u₀ → 1 ≤ g b := by
      intro b hb hne
      have hadj : (x3cChordalGraph I).Adj u₀ b :=
        adj_clique_ge (by omega) (by omega) hne.symm
      have hbz : b ≠ zVert I := Fin.ne_of_val_ne (by simp only [val_zVert]; omega)
      have := hu₀_no0 b hadj hbz; omega
    have hpair_j₀ : 1 ≤ g (cVert I j₀) + g (c'Vert I j₀) := by
      have hne_cc' : cVert I j₀ ≠ c'Vert I j₀ := Fin.ne_of_val_ne (by
        simp only [val_cVert, val_c'Vert]; have := j₀.2; omega)
      rcases hj₀_u₀ with rfl | rfl
      · have := hB_pos (c'Vert I j₀) (by simp only [val_c'Vert]; omega) hne_cc'.symm; omega
      · have := hB_pos (cVert I j₀) (by simp only [val_cVert]; omega) hne_cc'; omega
    let tr := I.triples[j₀.1]'j₀.2
    have htr_wf : tr.WellFormed I.numElts := hI.2 tr (List.getElem_mem j₀.2)
    have hX_pos : ∀ i : Fin I.numElts, i ∈ tr.toFinset I.numElts → 1 ≤ g (xVert I i) := by
      intro i hi_mem
      have hadj : (x3cChordalGraph I).Adj u₀ (xVert I i) := by
        rcases hj₀_u₀ with rfl | rfl
        · exact ((x3cChordalGraph I).adj_comm _ _).mp ((adj_xVert_cVert_iff i j₀).mpr hi_mem)
        · exact ((x3cChordalGraph I).adj_comm _ _).mp ((adj_xVert_c'Vert_iff i j₀).mpr hi_mem)
      have hxz : xVert I i ≠ zVert I := Fin.ne_of_val_ne (by
        simp only [val_xVert, val_zVert]; have := i.2; omega)
      have := hu₀_no0 (xVert I i) hadj hxz; omega
    let i₀ : Fin I.numElts := ⟨tr.a₁, htr_wf.a₁_lt⟩
    have hi₀_mem : i₀ ∈ tr.toFinset I.numElts :=
      Computability.ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inl rfl)
    have hxi₀_pos : 1 ≤ g (xVert I i₀) := hX_pos i₀ hi₀_mem
    have hyi₀_pair := one_le_yVert_and_pair hg_rdrd i₀
    have hxy_ge3 : 3 ≤ g (xVert I i₀) + g (yVert I i₀) := by
      by_contra hlt3
      have heq2 : g (xVert I i₀) + g (yVert I i₀) = 2 := by omega
      have := (hyi₀_pair.2.2 heq2).1; omega
    let g' : Fin (x3cOrder I) → ℕ := fun v ↦
      if v = zVert I then 3
      else if 2 * I.numElts ≤ v.1 ∧ v.1 < 2 * I.numElts + 4 then 0
      else if v = cVert I j₀ then 2
      else if v = c'Vert I j₀ then 0
      else if v = xVert I i₀ then 0
      else if v = yVert I i₀ then 2
      else g v
    have hg'_z : g' (zVert I) = 3 := by simp [g']
    have hg'_z1 : g' (z1Vert I) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_z1Vert, val_zVert] at this; omega),
        ite_eq_left (by simp only [val_z1Vert]; exact ⟨le_rfl, by omega⟩)]
    have hg'_z2 : g' (z2Vert I) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_z2Vert, val_zVert] at this; omega),
        ite_eq_left (by simp only [val_z2Vert]; exact ⟨by omega, by omega⟩)]
    have hg'_z3 : g' (z3Vert I) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_z3Vert, val_zVert] at this; omega),
        ite_eq_left (by simp only [val_z3Vert]; exact ⟨by omega, by omega⟩)]
    have hg'_z4 : g' (z4Vert I) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_z4Vert, val_zVert] at this; omega),
        ite_eq_left (by simp only [val_z4Vert]; exact ⟨by omega, by omega⟩)]
    have hg'_cj₀ : g' (cVert I j₀) = 2 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_cVert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_cVert] at h; omega),
        ite_eq_left rfl]
    have hg'_c'j₀ : g' (c'Vert I j₀) = 0 := by
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_c'Vert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_c'Vert] at h; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_c'Vert, val_cVert] at this
          have := j₀.2; omega),
        ite_eq_left rfl]
    have hg'_xi₀ : g' (xVert I i₀) = 0 := by
      have := i₀.2
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_xVert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_xVert] at h; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_xVert, val_cVert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_xVert, val_c'Vert] at this; omega),
        ite_eq_left rfl]
    have hg'_yi₀ : g' (yVert I i₀) = 2 := by
      have := i₀.2
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_yVert] at h; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_cVert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_c'Vert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_xVert] at this; omega),
        ite_eq_left rfl]
    have hg'_y_ne : ∀ i : Fin I.numElts, i ≠ i₀ → g' (yVert I i) = g (yVert I i) := by
      intro i hne; have := i.2
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_yVert] at h; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_cVert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_c'Vert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_yVert, val_xVert] at this; omega),
        ite_eq_right (fun h ↦ hne (Fin.ext (by
          have := congrArg Fin.val h; simp only [val_yVert] at this; exact this)))]
    have hg'_x_ne : ∀ i : Fin I.numElts, i ≠ i₀ → g' (xVert I i) = g (xVert I i) := by
      intro i hne; have := i.2; have := i₀.2
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_xVert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_xVert] at h; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_xVert, val_cVert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_xVert, val_c'Vert] at this; omega),
        ite_eq_right (fun h ↦ hne (Fin.ext (by
          have := congrArg Fin.val h; simp only [val_xVert] at this; omega))),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_xVert, val_yVert] at this; omega)]
    have hg'_c_ne : ∀ j : Fin I.triples.length, j ≠ j₀ → g' (cVert I j) = g (cVert I j) := by
      intro j hne; have := j.2; have := i₀.2
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_cVert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_cVert] at h; omega),
        ite_eq_right (fun h ↦ hne (Fin.ext (by
          have := congrArg Fin.val h; simp only [val_cVert] at this; omega))),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_cVert, val_c'Vert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_cVert, val_xVert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_cVert, val_yVert] at this; omega)]
    have hg'_c'_ne : ∀ j : Fin I.triples.length, j ≠ j₀ → g' (c'Vert I j) = g (c'Vert I j) := by
      intro j hne; have := j.2; have := j₀.2; have := i₀.2
      dsimp only [g']
      rw [ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_c'Vert, val_zVert] at this; omega),
        ite_eq_right (fun h ↦ by simp only [val_c'Vert] at h; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_c'Vert, val_cVert] at this; omega),
        ite_eq_right (fun h ↦ hne (Fin.ext (by
          have := congrArg Fin.val h; simp only [val_c'Vert] at this; omega))),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_c'Vert, val_xVert] at this; omega),
        ite_eq_right (fun h ↦ by
          have := congrArg Fin.val h; simp only [val_c'Vert, val_yVert] at this; omega)]
    have hg'_unchanged_of_adj_x : ∀ (i : Fin I.numElts) (w : Fin (x3cOrder I)),
        i ≠ i₀ → i ∉ tr.toFinset I.numElts → (x3cChordalGraph I).Adj (xVert I i) w →
          g' w = g w := by
      intro i w hne hnotMem hadj
      rw [adj_xVert_iff] at hadj
      rcases hadj with rfl | ⟨j, rfl | rfl, hi_j⟩
      · exact hg'_y_ne i hne
      · exact hg'_c_ne j fun hjj₀ ↦ hnotMem (by
          have hj_eq : j = j₀ := hjj₀
          dsimp [tr]
          exact hj_eq ▸ hi_j)
      · exact hg'_c'_ne j fun hjj₀ ↦ hnotMem (by
          have hj_eq : j = j₀ := hjj₀
          dsimp [tr]
          exact hj_eq ▸ hi_j)
    have hg'_rdrd : IsRestrainedDoubleRomanDominating (x3cChordalGraph I) g' := by
      refine ⟨⟨fun v ↦ ?_, fun v hv0 ↦ ?_, fun v hv1 ↦ ?_⟩, fun v hv0 ↦ ?_⟩
      · dsimp [g']; split_ifs <;> first | decide | exact hg_rdrd.le_three v
      · rcases x3cVert_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
          ⟨j, rfl⟩ | ⟨j, rfl⟩
        · by_cases hii₀ : i = i₀
          · subst hii₀; rw [hg'_yi₀] at hv0; omega
          · rw [hg'_y_ne i hii₀] at hv0; have := (one_le_yVert_and_pair hg_rdrd i).1; omega
        · by_cases hii₀ : i = i₀
          · subst hii₀
            left
            refine ⟨yVert I i₀, cVert I j₀,
              Fin.ne_of_val_ne (by simp only [val_yVert, val_cVert]; have := i₀.2; omega),
              ((x3cChordalGraph I).adj_comm _ _).mp ((adj_yVert_iff i₀ _).mpr rfl),
              (adj_xVert_cVert_iff i₀ j₀).mpr hi₀_mem, hg'_yi₀, hg'_cj₀⟩
          · rw [hg'_x_ne i hii₀] at hv0
            have hnotMem : i ∉ tr.toFinset I.numElts := fun hm ↦ by have := hX_pos i hm; omega
            rcases hg_rdrd.zero_dom hv0 with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, hau, hu3⟩
            · exact Or.inl ⟨u₁, u₂, hne, ha₁, ha₂,
                (hg'_unchanged_of_adj_x i u₁ hii₀ hnotMem ha₁).trans hu₁,
                (hg'_unchanged_of_adj_x i u₂ hii₀ hnotMem ha₂).trans hu₂⟩
            · exact Or.inr ⟨u, hau, (hg'_unchanged_of_adj_x i u hii₀ hnotMem hau).trans hu3⟩
        · exact Or.inr ⟨zVert I, (adj_z1Vert_iff _).mpr (Or.inr rfl), hg'_z⟩
        · exact Or.inr ⟨zVert I, (adj_z2Vert_iff _).mpr (Or.inr rfl), hg'_z⟩
        · exact Or.inr ⟨zVert I, (adj_z3Vert_iff _).mpr (Or.inr rfl), hg'_z⟩
        · exact Or.inr ⟨zVert I, (adj_z4Vert_iff _).mpr (Or.inr rfl), hg'_z⟩
        · rw [hg'_z] at hv0; omega
        · exact Or.inr ⟨zVert I,
            adj_clique_ge (by simp only [val_cVert]; omega) (by simp only [val_zVert]; omega)
              (Fin.ne_of_val_ne (by simp only [val_cVert, val_zVert]; omega)), hg'_z⟩
        · exact Or.inr ⟨zVert I,
            adj_clique_ge (by simp only [val_c'Vert]; omega) (by simp only [val_zVert]; omega)
              (Fin.ne_of_val_ne (by simp only [val_c'Vert, val_zVert]; omega)), hg'_z⟩
      · rcases x3cVert_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
          ⟨j, rfl⟩ | ⟨j, rfl⟩
        · by_cases hii₀ : i = i₀
          · subst hii₀; rw [hg'_yi₀] at hv1; omega
          · rw [hg'_y_ne i hii₀] at hv1
            obtain ⟨u, hau, hu2⟩ := hg_rdrd.one_dom hv1
            rw [adj_yVert_iff] at hau; subst hau
            exact ⟨xVert I i, (adj_yVert_iff i _).mpr rfl, (hg'_x_ne i hii₀).symm ▸ hu2⟩
        · by_cases hii₀ : i = i₀
          · subst hii₀; rw [hg'_xi₀] at hv1; omega
          · rw [hg'_x_ne i hii₀] at hv1
            by_cases hmem : i ∈ tr.toFinset I.numElts
            · exact ⟨cVert I j₀, (adj_xVert_cVert_iff i j₀).mpr hmem, by rw [hg'_cj₀]⟩
            · obtain ⟨u, hau, hu2⟩ := hg_rdrd.one_dom hv1
              exact ⟨u, hau, (hg'_unchanged_of_adj_x i u hii₀ hmem hau).symm ▸ hu2⟩
        · rw [hg'_z1] at hv1; omega
        · rw [hg'_z2] at hv1; omega
        · rw [hg'_z3] at hv1; omega
        · rw [hg'_z4] at hv1; omega
        · rw [hg'_z] at hv1; omega
        · exact ⟨zVert I,
            adj_clique_ge (by simp only [val_cVert]; omega) (by simp only [val_zVert]; omega)
              (Fin.ne_of_val_ne (by simp only [val_cVert, val_zVert]; omega)),
            by rw [hg'_z]; omega⟩
        · exact ⟨zVert I,
            adj_clique_ge (by simp only [val_c'Vert]; omega) (by simp only [val_zVert]; omega)
              (Fin.ne_of_val_ne (by simp only [val_c'Vert, val_zVert]; omega)),
            by rw [hg'_z]; omega⟩
      · rcases x3cVert_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
          ⟨j, rfl⟩ | ⟨j, rfl⟩
        · by_cases hii₀ : i = i₀
          · subst hii₀; rw [hg'_yi₀] at hv0; omega
          · rw [hg'_y_ne i hii₀] at hv0; have := (one_le_yVert_and_pair hg_rdrd i).1; omega
        · by_cases hii₀ : i = i₀
          · subst hii₀
            exact ⟨c'Vert I j₀, (adj_xVert_c'Vert_iff i₀ j₀).mpr hi₀_mem, hg'_c'j₀⟩
          · rw [hg'_x_ne i hii₀] at hv0
            have hnotMem : i ∉ tr.toFinset I.numElts := fun hm ↦ by have := hX_pos i hm; omega
            obtain ⟨u, hau, hu0⟩ := hg_rdrd.zero_adj_zero hv0
            exact ⟨u, hau, (hg'_unchanged_of_adj_x i u hii₀ hnotMem hau).trans hu0⟩
        · exact ⟨z2Vert I, (adj_z1Vert_iff _).mpr (Or.inl rfl), hg'_z2⟩
        · exact ⟨z1Vert I, (adj_z2Vert_iff _).mpr (Or.inl rfl), hg'_z1⟩
        · exact ⟨z4Vert I, (adj_z3Vert_iff _).mpr (Or.inl rfl), hg'_z4⟩
        · exact ⟨z3Vert I, (adj_z4Vert_iff _).mpr (Or.inl rfl), hg'_z3⟩
        · rw [hg'_z] at hv0; omega
        · by_cases hjj₀ : j = j₀
          · subst hjj₀; rw [hg'_cj₀] at hv0; omega
          · rw [hg'_c_ne j hjj₀] at hv0
            have hc_ne_u₀ : cVert I j ≠ u₀ := by
              rcases hj₀_u₀ with rfl | rfl
              · exact fun h ↦ hjj₀ (Fin.ext (by
                  have := congrArg Fin.val h; simp only [val_cVert] at this; omega))
              · exact Fin.ne_of_val_ne (by simp only [val_cVert, val_c'Vert]; have := j.2; omega)
            have := hB_pos (cVert I j) (by simp only [val_cVert]; omega) hc_ne_u₀; omega
        · by_cases hjj₀ : j = j₀
          · subst hjj₀
            exact ⟨xVert I i₀, ((x3cChordalGraph I).adj_comm _ _).mp
              ((adj_xVert_c'Vert_iff i₀ j).mpr hi₀_mem), hg'_xi₀⟩
          · rw [hg'_c'_ne j hjj₀] at hv0
            have hc'_ne_u₀ : c'Vert I j ≠ u₀ := by
              rcases hj₀_u₀ with rfl | rfl
              · exact Fin.ne_of_val_ne (by simp only [val_cVert, val_c'Vert]; have := j₀.2; omega)
              · exact fun h ↦ hjj₀ (Fin.ext (by
                  have := congrArg Fin.val h; simp only [val_c'Vert] at this; omega))
            have := hB_pos (c'Vert I j) (by simp only [val_c'Vert]; omega) hc'_ne_u₀; omega
    have hlt_wt : drdWeight g' < drdWeight g := by
      rw [drdWeight_x3c I g', drdWeight_x3c I g]
      have hy_er := Finset.add_sum_erase Finset.univ (fun i ↦ g' (yVert I i)) (Finset.mem_univ i₀)
      have hy_er0 := Finset.add_sum_erase Finset.univ (fun i ↦ g (yVert I i)) (Finset.mem_univ i₀)
      have hy_rest : ∑ i ∈ Finset.univ.erase i₀, g' (yVert I i) =
          ∑ i ∈ Finset.univ.erase i₀, g (yVert I i) :=
        Finset.sum_congr rfl fun i hi ↦ hg'_y_ne i (Finset.mem_erase.mp hi).1
      have hx_er := Finset.add_sum_erase Finset.univ (fun i ↦ g' (xVert I i)) (Finset.mem_univ i₀)
      have hx_er0 := Finset.add_sum_erase Finset.univ (fun i ↦ g (xVert I i)) (Finset.mem_univ i₀)
      have hx_rest : ∑ i ∈ Finset.univ.erase i₀, g' (xVert I i) =
          ∑ i ∈ Finset.univ.erase i₀, g (xVert I i) :=
        Finset.sum_congr rfl fun i hi ↦ hg'_x_ne i (Finset.mem_erase.mp hi).1
      have hc_er := Finset.add_sum_erase Finset.univ (fun j ↦ g' (cVert I j)) (Finset.mem_univ j₀)
      have hc_er0 := Finset.add_sum_erase Finset.univ (fun j ↦ g (cVert I j)) (Finset.mem_univ j₀)
      have hc_rest : ∑ j ∈ Finset.univ.erase j₀, g' (cVert I j) =
          ∑ j ∈ Finset.univ.erase j₀, g (cVert I j) :=
        Finset.sum_congr rfl fun j hj ↦ hg'_c_ne j (Finset.mem_erase.mp hj).1
      have hc'_er := Finset.add_sum_erase Finset.univ (fun j ↦ g' (c'Vert I j)) (Finset.mem_univ j₀)
      have hc'_er0 := Finset.add_sum_erase Finset.univ (fun j ↦ g (c'Vert I j)) (Finset.mem_univ j₀)
      have hc'_rest : ∑ j ∈ Finset.univ.erase j₀, g' (c'Vert I j) =
          ∑ j ∈ Finset.univ.erase j₀, g (c'Vert I j) :=
        Finset.sum_congr rfl fun j hj ↦ hg'_c'_ne j (Finset.mem_erase.mp hj).1
      rw [← hy_er, ← hy_er0, hy_rest, ← hx_er, ← hx_er0, hx_rest,
        ← hc_er, ← hc_er0, hc_rest, ← hc'_er, ← hc'_er0, hc'_rest,
        hg'_yi₀, hg'_xi₀, hg'_z1, hg'_z2, hg'_z3, hg'_z4, hg'_z, hg'_cj₀, hg'_c'j₀]
      omega
    have hmin_le := restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
      hg'_rdrd
    omega

private lemma rdrd_le_imp_hasExactCover {I : Computability.ExactThreeCoverInstance}
    (hI : I.IsWellFormed)
    (hle : restrainedDoubleRomanDominationNumber (x3cChordalGraph I) ≤ 8 * (I.numElts / 3) + 3) :
    I.HasExactCover := by
  classical
  have hdiv : 3 ∣ I.numElts := hI.1
  let q := I.numElts / 3
  have hnq : I.numElts = 3 * q := by omega
  obtain ⟨g, hg_min⟩ := exists_isMinRDRDFunction (x3cChordalGraph I)
  have hgz : g (zVert I) = 3 := minRDRD_zVert_eq_three hI hg_min
  rcases hg_min with ⟨hg, hg_eq⟩
  have hwt_le : drdWeight g ≤ 8 * q + 3 := hg_eq.trans_le hle
  let A : Finset (Fin I.numElts) :=
    Finset.univ.filter fun i ↦ g (xVert I i) = 0 ∧ g (yVert I i) = 2
  have hxy_sum : 3 * I.numElts ≤
      A.card + (∑ i : Fin I.numElts, g (yVert I i)) + (∑ i : Fin I.numElts, g (xVert I i)) := by
    have hpt : ∀ i : Fin I.numElts,
        3 ≤ (if i ∈ A then 1 else 0) + g (yVert I i) + g (xVert I i) := fun i ↦ by
      have hp := one_le_yVert_and_pair hg i
      by_cases hiA : i ∈ A
      · rw [ite_eq_left hiA]; omega
      · rw [ite_eq_right hiA]
        have hne2 : g (xVert I i) + g (yVert I i) ≠ 2 := fun h2 ↦
          hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2 h2⟩)
        omega
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin I.numElts))) ↦ hpt i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at hsum
    omega
  let J : Finset (Fin I.triples.length) :=
    Finset.univ.filter fun j ↦ 2 ≤ g (cVert I j) ∨ 2 ≤ g (c'Vert I j)
  have hc_sum : 2 * J.card ≤
      (∑ j : Fin I.triples.length, g (cVert I j)) +
      (∑ j : Fin I.triples.length, g (c'Vert I j)) := by
    have hpt : ∀ j : Fin I.triples.length,
        (if j ∈ J then 2 else 0) ≤ g (cVert I j) + g (c'Vert I j) := fun j ↦ by
      by_cases hjJ : j ∈ J
      · rw [ite_eq_left hjJ]
        rcases (Finset.mem_filter.mp hjJ).2 with h | h <;> omega
      · rw [ite_eq_right hjJ]; omega
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin I.triples.length))) ↦
      hpt j
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hwt_decomp := drdWeight_x3c I g
  have hqa_le : q + 2 * J.card ≤ A.card := by
    rw [hgz] at hwt_decomp
    omega
  let S_of : Fin I.triples.length → Finset (Fin I.numElts) :=
    fun j ↦ (I.triples[j.1]'j.2).toFinset I.numElts
  have hS_card : ∀ j : Fin I.triples.length, (S_of j).card = 3 := fun j ↦
    Computability.ExactThreeCoverTriple.card_toFinset_of_wellFormed
      (hI.2 _ (List.getElem_mem j.2))
  have hA_sub : A ⊆ J.biUnion S_of := by
    intro i hiA
    rcases (Finset.mem_filter.mp hiA).2 with ⟨hxi0, hyi2⟩
    rcases hg.zero_dom hxi0 with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨u, hau, hu3⟩
    · have hex : ∃ w, (x3cChordalGraph I).Adj (xVert I i) w ∧ w ≠ yVert I i ∧ g w = 2 := by
        by_cases h1 : u₁ = yVert I i
        · exact ⟨u₂, ha₂, fun h2 ↦ hne (h1.trans h2.symm), hu₂⟩
        · exact ⟨u₁, ha₁, h1, hu₁⟩
      obtain ⟨w, haw, hwy, hw2⟩ := hex
      rw [adj_xVert_iff] at haw
      rcases haw.resolve_left hwy with ⟨j, rfl | rfl, hi_mem⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (by omega)⟩, hi_mem⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (by omega)⟩, hi_mem⟩
    · have huy : u ≠ yVert I i := fun h ↦ by subst h; omega
      rw [adj_xVert_iff] at hau
      rcases hau.resolve_left huy with ⟨j, rfl | rfl, hi_mem⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (by omega)⟩, hi_mem⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (by omega)⟩, hi_mem⟩
  let C : Finset (Finset (Fin I.numElts)) := J.image S_of
  have hC_sub : C ⊆ I.collection := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
    exact Computability.ExactThreeCoverInstance.mem_collection_iff.mpr
      ⟨I.triples[j.1]'j.2, List.getElem_mem j.2, rfl⟩
  have hbiU_eq : C.biUnion id = J.biUnion S_of := by
    ext x; simp [C]
  have hA_le_C : A.card ≤ (C.biUnion id).card := by
    rw [hbiU_eq]; exact Finset.card_le_card hA_sub
  have hbiU_le_sum : (C.biUnion id).card ≤ ∑ S ∈ C, S.card := Finset.card_biUnion_le
  have hsum_C : ∑ S ∈ C, S.card = 3 * C.card := by
    have : ∑ S ∈ C, S.card = ∑ _ ∈ C, 3 :=
      Finset.sum_congr rfl fun S hS ↦ hI.card_eq_three (hC_sub hS)
    rw [this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hC_le_J : C.card ≤ J.card := Finset.card_image_le
  have hA_le_3q : A.card ≤ 3 * q := by
    have hle := Finset.card_le_univ A
    rw [Fintype.card_fin] at hle; omega
  have hA_eq_3q : A.card = 3 * q := by omega
  have hC_eq_q : C.card = q := by omega
  have hbiU_card : (C.biUnion id).card = 3 * q := by
    have hle1 : (C.biUnion id).card ≤ 3 * q := by
      have hle := Finset.card_le_univ (C.biUnion id)
      rw [Fintype.card_fin] at hle; omega
    omega
  have hbiU_univ : C.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hbiU_card, Fintype.card_fin, hnq])
  refine ⟨C, (Computability.ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion
      I C).mpr ⟨hC_sub, ?_, hbiU_univ⟩⟩
  intro S₁ hS₁ S₂ hS₂ hne
  dsimp only [Function.onFun, id_eq]
  by_contra hnot_disj
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨x₀, hx₁, hx₂⟩ := hnot_disj
  let R := (C.erase S₁).erase S₂
  have hC_decomp : C = insert S₁ (insert S₂ R) := by
    ext T; simp only [R, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hT
      by_cases h1 : T = S₁
      · exact Or.inl h1
      · by_cases h2 : T = S₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, hT⟩)
    · rintro (rfl | rfl | ⟨_, _, hT⟩)
      · exact hS₁
      · exact hS₂
      · exact hT
  have hR_card : R.card + 2 = C.card := by
    have h2_mem : S₂ ∈ C.erase S₁ := Finset.mem_erase.mpr ⟨hne.symm, hS₂⟩
    have hc1 := Finset.card_erase_add_one h2_mem
    have hc2 := Finset.card_erase_add_one hS₁
    dsimp only [R]; omega
  have hunion_lt : (S₁ ∪ S₂).card ≤ 5 := by
    have hadd := Finset.card_union_add_card_inter S₁ S₂
    have hinter_pos : 1 ≤ (S₁ ∩ S₂).card :=
      Finset.card_pos.mpr ⟨x₀, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
    have hc₁ : S₁.card = 3 := hI.card_eq_three (hC_sub hS₁)
    have hc₂ : S₂.card = 3 := hI.card_eq_three (hC_sub hS₂)
    omega
  have hbiU_split : C.biUnion id = (S₁ ∪ S₂) ∪ R.biUnion id := by
    conv_lhs => rw [hC_decomp]
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
    rfl
  have hcard_split : (C.biUnion id).card ≤ (S₁ ∪ S₂).card + ∑ T ∈ R, T.card := by
    rw [hbiU_split]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hsum_R : ∑ T ∈ R, T.card = 3 * R.card := by
    have : ∑ T ∈ R, T.card = ∑ _ ∈ R, 3 := Finset.sum_congr rfl fun T hT ↦
      hI.card_eq_three (hC_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT)))
    rw [this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hbiU_card, hsum_R] at hcard_split
  omega

/-- Exact equisatisfiability of `exactThreeCoverToChordalRDRD` for `chordalRDRDDecisionLanguage`. -/
theorem exactThreeCoverToChordalRDRD_mem_iff (I : Computability.ExactThreeCoverInstance) :
    exactThreeCoverToChordalRDRD I ∈ chordalRDRDDecisionLanguage ↔
      I ∈ Computability.exactThreeCoverLanguage := by
  rw [mem_chordalRDRDDecisionLanguage_iff, Computability.mem_exactThreeCoverLanguage_iff]
  by_cases hI : I.IsWellFormed
  · have hEq : exactThreeCoverToChordalRDRD I =
        (⟨2 * I.numElts + 2 * I.triples.length + 5, x3cChordalGraph I⟩,
          8 * (I.numElts / 3) + 3) := ite_eq_left hI
    rw [hEq]
    simp only [isChordal_x3cChordalGraph, true_and]
    exact ⟨fun h ↦ ⟨hI, rdrd_le_imp_hasExactCover hI h⟩,
      fun ⟨_, hcov⟩ ↦ hasExactCover_imp_rdrd_le hI hcov⟩
  · have hEq : exactThreeCoverToChordalRDRD I = (⟨1, ⊥⟩, 0) := ite_eq_right hI
    rw [hEq]
    refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun ⟨hwf, _⟩ ↦ absurd hwf hI⟩
    change restrainedDoubleRomanDominationNumber (⊥ : SimpleGraph (Fin 1)) ≤ 0 at hle
    rw [restrainedDoubleRomanDominationNumber_bot, Fintype.card_fin] at hle
    omega

/-- Exact equisatisfiability of `exactThreeCoverToChordalRDRD` for `rdrdDecisionLanguage`. -/
theorem exactThreeCoverToChordalRDRD_mem_rdrd_iff (I : Computability.ExactThreeCoverInstance) :
    exactThreeCoverToChordalRDRD I ∈ rdrdDecisionLanguage ↔
      I ∈ Computability.exactThreeCoverLanguage := by
  rw [← exactThreeCoverToChordalRDRD_mem_iff, mem_chordalRDRDDecisionLanguage_iff,
    mem_rdrdDecisionLanguage_iff]
  exact ⟨fun h ↦ ⟨isChordal_exactThreeCoverToChordalRDRD I, h⟩, fun h ↦ h.2⟩

/-! ### 2. Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

section PolyReduction

open Computability

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst' [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pnat' [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

private lemma padd' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ple' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma flatMap_finRange_eq_range_bool (n : ℕ) (f : Fin n → List Bool) (g : ℕ → List Bool)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range_bool (n : ℕ) (f : Fin n → Bool) (g : ℕ → Bool)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private def x3cEdgeBool (I : Computability.ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  x3cEdgeLtBool I u v || x3cEdgeLtBool I v u

/-- The reduction `exactThreeCoverToChordalRDRD` is computable in deterministic polynomial time
under `(Computability.encodeExactThreeCover, encodeRDRDDecision)`. -/
theorem computableInPolyTime_exactThreeCoverToChordalRDRD :
    ComputableInPolyTime encodeExactThreeCover encodeRDRDDecision exactThreeCoverToChordalRDRD := by
  let enc1 := encodeProdList encodeExactThreeCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn0 := computableInPolyTime_numElts_exactThreeCover
  have ht0 := computableInPolyTime_numTriples_exactThreeCover
  have hN0 : ComputableInPolyTime encodeExactThreeCover unaryUnit x3cOrder :=
    padd' (padd' (pmul' (pnat' 2) hn0) (pmul' (pnat' 2) ht0)) (pnat' 5)
  have hk0 : ComputableInPolyTime encodeExactThreeCover unaryUnit
      (fun I ↦ 8 * (I.numElts / 3) + 3) :=
    padd' (pmul' (pnat' 8) (pdiv' hn0 (pnat' 3))) (pnat' 3)
  have hN1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ x3cOrder p.1) := pfst'.comp hN0
  have hI2 : ComputableInPolyTime enc2 encodeExactThreeCover (fun q ↦ q.1.1) := pfst'.comp pfst'
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.numElts) := hI2.comp hn0
  have ht2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.triples.length) := hI2.comp ht0
  have h2n := pmul' (pnat' 2) hn2
  have h2n4 := padd' h2n (pnat' 4)
  have h2n5 := padd' h2n (pnat' 5)
  have h2n5t := padd' h2n5 ht2
  have h2n2t5 := padd' (padd' h2n (pmul' (pnat' 2) ht2)) (pnat' 5)
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst'.comp psnd'
  have hv2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd'
  have polyLt :
      ∀ {fa fb : (ExactThreeCoverInstance × ℕ) × ℕ → ℕ},
        ComputableInPolyTime enc2 unaryUnit fa →
        ComputableInPolyTime enc2 unaryUnit fb →
        ComputableInPolyTime enc2 encodeBool
          (fun q ↦ x3cEdgeLtBool q.1.1 (fa q) (fb q)) := fun {fa fb} ha hb ↦ by
    let hi := psub' ha hn2
    let hj := ComputableInPolyTime.ite (plt' hb h2n5t) (psub' hb h2n5) (psub' hb h2n5t)
    let hIj := hI2.prodMk hj
    let ha1 := hIj.comp computableInPolyTime_tripleA1
    let ha2 := hIj.comp computableInPolyTime_tripleA2
    let ha3 := hIj.comp computableInPolyTime_tripleA3
    let b1 := (plt' ha hn2).and (peq' hb (padd' hn2 ha))
    let b2 := ((((ple' hn2 ha).and (plt' ha h2n)).and (ple' h2n5 hb)).and (plt' hb h2n2t5)).and
      (((peq' hi ha1).or (peq' hi ha2)).or (peq' hi ha3))
    let b3 := (peq' ha h2n).and ((peq' hb (padd' h2n (pnat' 1))).or (peq' hb h2n4))
    let b4 := (peq' ha (padd' h2n (pnat' 1))).and (peq' hb h2n4)
    let b5 := (peq' ha (padd' h2n (pnat' 2))).and
      ((peq' hb (padd' h2n (pnat' 3))).or (peq' hb h2n4))
    let b6 := (peq' ha (padd' h2n (pnat' 3))).and (peq' hb h2n4)
    let b7 := ((ple' h2n4 ha).and (plt' ha hb)).and (plt' hb h2n2t5)
    exact ((((((b1.or b2).or b3).or b4).or b5).or b6).or b7).of_eq fun _ ↦ by
      apply Bool.eq_iff_iff.mpr
      rw [x3cEdgeLtBool_def]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rfl
  have hedge : ComputableInPolyTime enc2 encodeBool (fun q ↦ x3cEdgeBool q.1.1 q.1.2 q.2) :=
    ((polyLt hu2 hv2).or (polyLt hv2 hu2)).of_eq fun _ ↦ rfl
  have hbits := hN0.build_flatMap_bool (hN1.build_bool_list hedge)
  have hwfBranch : ComputableInPolyTime encodeExactThreeCover
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun I ↦
        ((List.range (x3cOrder I)).flatMap fun u ↦
          (List.range (x3cOrder I)).map fun v ↦ x3cEdgeBool I u v).map Sum.inl ++
        (unaryUnit (8 * (I.numElts / 3) + 3)).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp (hbits.prodMk hk0) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun I ↦ by
           simpa [encodeProdList_apply] using M.outputsFun I }⟩
  have helse : ComputableInPolyTime encodeExactThreeCover
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun _ ↦ encodeRDRDDecision ((⟨1, ⊥⟩, 0) : RDRDDecisionInstance)) :=
    pconst' (encodeRDRDDecision ((⟨1, ⊥⟩, 0) : RDRDDecisionInstance))
  refine (ComputableInPolyTime.ite computableInPolyTime_isWellFormed_exactThreeCover
    hwfBranch helse).of_encode_eq fun I ↦ ?_
  by_cases hI : I.IsWellFormed
  · have hEq : exactThreeCoverToChordalRDRD I =
        (⟨2 * I.numElts + 2 * I.triples.length + 5, x3cChordalGraph I⟩,
          8 * (I.numElts / 3) + 3) := ite_eq_left hI
    rw [hEq, encodeRDRDDecision_apply, SimpleGraph.encodeFinGraph_def,
      ite_eq_left (decide_eq_true hI)]
    congr 2
    refine flatMap_finRange_eq_range_bool (x3cOrder I) _ _ fun u ↦ ?_
    refine map_finRange_eq_range_bool (x3cOrder I) _ _ fun v ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, x3cChordalGraph_adj]
    exact Bool.or_eq_true_iff.symm
  · have hEq : exactThreeCoverToChordalRDRD I = (⟨1, ⊥⟩, 0) := ite_eq_right hI
    rw [hEq, ite_eq_right (by rw [decide_eq_false hI]; decide)]

/-- Polynomial-time many-one reduction from `exactThreeCoverLanguage` to
`chordalRDRDDecisionLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_chordalRDRD :
    PolyTimeManyOneReducible encodeExactThreeCover encodeRDRDDecision
      exactThreeCoverLanguage chordalRDRDDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨exactThreeCoverToChordalRDRD, computableInPolyTime_exactThreeCoverToChordalRDRD,
      fun I ↦ (exactThreeCoverToChordalRDRD_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `exactThreeCoverLanguage` to
`rdrdDecisionLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_rdrd :
    PolyTimeManyOneReducible encodeExactThreeCover encodeRDRDDecision
      exactThreeCoverLanguage rdrdDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨exactThreeCoverToChordalRDRD, computableInPolyTime_exactThreeCoverToChordalRDRD,
      fun I ↦ (exactThreeCoverToChordalRDRD_mem_rdrd_iff I).symm⟩

/-- `chordalRDRDDecisionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeRDRDDecision`. -/
theorem chordalRDRDDecisionLanguage_isNPHard :
    IsNPHard encodeRDRDDecision chordalRDRDDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_chordalRDRD)

/-- Restrained Double Roman Domination on chordal graphs (`chordalRDRDDecisionLanguage`) is
unconditionally $\mathrm{NP}$-complete under `encodeRDRDDecision`. -/
theorem chordalRDRDDecisionLanguage_isNPComplete :
    IsNPComplete encodeRDRDDecision chordalRDRDDecisionLanguage :=
  IsNPComplete.of_threeSAT_reducible chordalRDRDDecisionLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_chordalRDRD)

/-- `rdrdDecisionLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeRDRDDecision`. -/
theorem rdrdDecisionLanguage_isNPHard :
    IsNPHard encodeRDRDDecision rdrdDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_rdrd)

/-- Restrained Double Roman Domination on general finite simple graphs (`rdrdDecisionLanguage`) is
unconditionally $\mathrm{NP}$-complete under `encodeRDRDDecision`. -/
theorem rdrdDecisionLanguage_isNPComplete :
    IsNPComplete encodeRDRDDecision rdrdDecisionLanguage :=
  IsNPComplete.of_threeSAT_reducible rdrdDecisionLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_rdrd)

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for Restrained Double Roman Domination on chordal
graphs: `chordalRDRDDecisionLanguage` belongs to `InP encodeRDRDDecision` if and only if
`InP encodeRDRDDecision` and `InNP encodeRDRDDecision` coincide on all decision languages over
`RDRDDecisionInstance`. -/
theorem inP_chordalRDRDDecisionLanguage_iff_eq :
    InP encodeRDRDDecision chordalRDRDDecisionLanguage ↔
      {S : Set RDRDDecisionInstance | InP encodeRDRDDecision S} =
        {S : Set RDRDDecisionInstance | InNP encodeRDRDDecision S} :=
  chordalRDRDDecisionLanguage_isNPComplete.inP_iff_eq

end PolyReduction

end Papers.arxiv_2111_04363
