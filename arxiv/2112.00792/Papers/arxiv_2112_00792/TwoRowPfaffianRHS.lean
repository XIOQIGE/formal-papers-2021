module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.TwoRowPfaffianLHS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Row Pfaffian Straightening: Right-Hand Triple Counts and Universal Identity

Proves the exact matching-count formula `rhs_triple_count` for the RHS `(P₁, Q₁, E)` triple
family, combines it with `lhs_shuffle_count` via 3D Newton binomial interpolation
(`exists_binom_expansion_3d`), and packages the resulting universal identity over every
commutative ring into `twoRow_pfaffian_universal_identity`.
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix MvPolynomial

/-- Exact count of RHS triples `(P₁, Q₁, E) ∈ validTriples p q k c d e` respected by a canonical
matching `σ`: equals `C(|edgePP σ|, c) * C(|edgeQQ σ|, d) * C(|edgePQ σ|, e)`. -/
theorem rhs_triple_count {p q k : ℕ} (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (c d e : ℕ) (hce : 2 * c + e ≤ k) (hde : 2 * d + e ≤ 2 * q - k - 1)
    (σ : Equiv.Perm (Fin (2 * (p + q)))) (hcan : IsCanonicalMatching σ) :
    ((validTriples p q k c d e).attach.filter fun t =>
      RespectsBlocks (rhsHalfSizes p q c d e)
        (mkRhsPerm p q k hq_le_p hk c d e hce hde t.1 t.2) σ).card =
      (edgePP p q k σ).card.choose c * (edgeQQ p q k σ).card.choose d *
        (edgePQ p q k σ).card.choose e := by
  let N := p + q
  let Pset := shufflePset p q k
  let Uset := shuffleUset p q k
  let Qset := shuffleQset p q k
  have hP_card : Pset.card = k := shufflePset_card hq_le_p hk
  have hU_card : Uset.card = 2 * p + 1 := shuffleUset_card hq_le_p hk
  have hQ_card : Qset.card = 2 * q - k - 1 := shuffleQset_card hq_le_p hk
  have hrhs_sum : ∀ c' d' e', 2 * c' + e' ≤ k → 2 * d' + e' ≤ 2 * q - k - 1 →
      (rhsHalfSizes p q c' d' e').sum = p + q :=
    fun c' d' e' h1 h2 => rhsHalfSizes_sum hq_le_p hk h1 h2
  -- Characterize `RespectsBlocks (rhsHalfSizes p q c d e) (mkRhsPerm ... t) σ`:
  -- Block 0 is `B₀`, Block 1 is `P₁`, Block 2 is `Q₁`, Block `3 + r` is the `r`-th pair of `E`.
  -- So `σ` respects `(mkRhsPerm t, rhsHalfSizes)` iff:
  --   every pair of `σ` has BOTH endpoints in `B₀`, OR both in `P₁`, OR both in `Q₁`,
  --   OR equals some `(a, b) ∈ E`!
  -- Since `P₁ ⊆ Pset`, `Q₁ ⊆ Qset`, `E ⊆ Pset × Qset`, this holds iff:
  --   `P₁` is the union of `c` edges of `edgePP p q k σ`,
  --   `Q₁` is the union of `d` edges of `edgeQQ p q k σ`,
  --   `E` is the image of `e` edges of `edgePQ p q k σ`!
  have hresp_iff : ∀ (t : Finset (Fin (2 * N)) × Finset (Fin (2 * N)) ×
        Finset (Fin (2 * N) × Fin (2 * N))) (ht : t ∈ validTriples p q k c d e),
      RespectsBlocks (rhsHalfSizes p q c d e) (mkRhsPerm p q k hq_le_p hk c d e hce hde t ht) σ ↔
        (∃ C ∈ (edgePP p q k σ).powersetCard c,
          t.1 = (C.image fun i => σ ⟨2 * i.1, by omega⟩) ∪
            (C.image fun i => σ ⟨2 * i.1 + 1, by omega⟩)) ∧
        (∃ D ∈ (edgeQQ p q k σ).powersetCard d,
          t.2.1 = (D.image fun i => σ ⟨2 * i.1, by omega⟩) ∪
            (D.image fun i => σ ⟨2 * i.1 + 1, by omega⟩)) ∧
        (∃ F ∈ (edgePQ p q k σ).powersetCard e,
          t.2.2 = F.image fun i => (σ ⟨2 * i.1, by omega⟩, σ ⟨2 * i.1 + 1, by omega⟩)) := by
    intro t ht
    let π := mkRhsPerm p q k hq_le_p hk c d e hce hde t ht
    have ht' := Finset.mem_filter.1 ht
    have hP₁ := Finset.mem_powersetCard.1 (Finset.mem_product.1 ht'.1).1
    have hQ₁ := Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_product.1 ht'.1).2).1
    have hE := Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_product.1 ht'.1).2).2
    have hdisj := ht'.2.1
    have hP₂card : (t.2.2.image Prod.fst).card = e := ht'.2.2.1
    have hQ₂card : (t.2.2.image Prod.snd).card = e := ht'.2.2.2
    have hP₂sub : t.2.2.image Prod.fst ⊆ Pset := fun x hx => by
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hx; exact (Finset.mem_product.1 (hE.1 hab)).1
    have hQ₂sub : t.2.2.image Prod.snd ⊆ Qset := fun x hx => by
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hx; exact (Finset.mem_product.1 (hE.1 hab)).2
    let b0 := 2 * (p + q - c - d - e)
    -- Helper: compute `blockIndex (rhsHalfSizes p q c d e) idx` directly!
    have hbi : ∀ (x : ℕ), x < 2 * N → blockIndex (rhsHalfSizes p q c d e) x =
        if x < b0 then 0
        else if x < b0 + 2 * c then 1
        else if x < b0 + 2 * c + 2 * d then 2
        else 3 + (x - (b0 + 2 * c + 2 * d)) / 2 := by
      intro x hx
      have hrep : ∀ (r y : ℕ), y < 2 * r → blockIndex (List.replicate r 1) y = y / 2 := by
        intro r
        induction r with
        | zero => intro y hy; omega
        | succ r ih =>
          intro y hy
          simp only [List.replicate_succ, blockIndex_cons]
          split_ifs with hlt
          · omega
          · rw [ih (y - 2) (by omega)]; omega
      simp only [rhsHalfSizes_def, blockIndex_cons]
      by_cases h1 : x < b0
      · simp [b0] at h1; simp [h1, b0]
      · by_cases h2 : x < b0 + 2 * c
        · simp only [show ¬(x < 2 * (p + q - c - d - e)) by omega,
            show x - 2 * (p + q - c - d - e) < 2 * c by omega, h1, h2, ↓reduceIte]
        · by_cases h3 : x < b0 + 2 * c + 2 * d
          · simp only [show ¬(x < 2 * (p + q - c - d - e)) by omega,
              show ¬(x - 2 * (p + q - c - d - e) < 2 * c) by omega,
              show x - 2 * (p + q - c - d - e) - 2 * c < 2 * d by omega, h1, h2, h3, ↓reduceIte]
          · simp only [show ¬(x < 2 * (p + q - c - d - e)) by omega,
              show ¬(x - 2 * (p + q - c - d - e) < 2 * c) by omega,
              show ¬(x - 2 * (p + q - c - d - e) - 2 * c < 2 * d) by omega,
              h1, h2, h3, ↓reduceIte]
            have hr := hrep e (x - 2 * (p + q - c - d - e) - 2 * c - 2 * d) (by omega)
            rw [hr]; omega
    -- Compute which block each element `x` lies in!
    let P₂ := t.2.2.image Prod.fst
    let Q₂ := t.2.2.image Prod.snd
    let B₀ := (Pset \ (t.1 ∪ P₂)) ∪ Uset ∪ (Qset \ (t.2.1 ∪ Q₂))
    let Elist : List (Fin (2 * N)) :=
      t.2.2.toList.flatMap fun ab => [ab.1, ab.2]
    let L : List (Fin (2 * N)) :=
      B₀.sort (· ≤ ·) ++ t.1.sort (· ≤ ·) ++ t.2.1.sort (· ≤ ·) ++ Elist
    have hdP12 : Disjoint t.1 P₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hx2; exact (hdisj ab hab).1 hx1
    have hdQ12 : Disjoint t.2.1 Q₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
      obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hx2; exact (hdisj ab hab).2 hx1
    have hPU_disj : Disjoint Pset Uset := Finset.disjoint_left.2 fun x h1 h2 => by
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    have hPQ_disj : Disjoint Pset Qset := Finset.disjoint_left.2 fun x h1 h2 => by
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    have hUQ_disj : Disjoint Uset Qset := Finset.disjoint_left.2 fun x h1 h2 => by
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    have hB₀card : B₀.card = b0 := by
      have hd1 : Disjoint (Pset \ (t.1 ∪ P₂)) Uset :=
        Disjoint.mono_left Finset.sdiff_subset hPU_disj
      have hd2 : Disjoint ((Pset \ (t.1 ∪ P₂)) ∪ Uset) (Qset \ (t.2.1 ∪ Q₂)) :=
        Disjoint.mono_right Finset.sdiff_subset
          (Finset.disjoint_union_left.2 ⟨Disjoint.mono_left Finset.sdiff_subset hPQ_disj, hUQ_disj⟩)
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_sdiff_of_subset (Finset.union_subset hP₁.1 hP₂sub),
        Finset.card_sdiff_of_subset (Finset.union_subset hQ₁.1 hQ₂sub),
        Finset.card_union_of_disjoint hdP12, Finset.card_union_of_disjoint hdQ12,
        hP_card, hU_card, hQ_card, hP₁.2, hQ₁.2, hP₂card, hQ₂card]
      omega
    have hElist_len : Elist.length = 2 * e := by
      simp only [Elist, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul, Finset.length_toList, hE.2]; omega
    have hLlen : L.length = 2 * N := by
      simp only [L, List.length_append, Finset.length_sort, hB₀card, hP₁.2, hQ₁.2, hElist_len]
      omega
    have hπ_get : ∀ i : Fin (2 * N), π i = L[i.1]'(by omega) := fun _ => rfl
    have hL_disj_sets : ∀ x,
        (x ∈ B₀ → x ∉ t.1 ∧ x ∉ t.2.1 ∧ x ∉ P₂ ∧ x ∉ Q₂) ∧
        (x ∈ t.1 → x ∉ t.2.1 ∧ x ∉ P₂ ∧ x ∉ Q₂) ∧
        (x ∈ t.2.1 → x ∉ P₂ ∧ x ∉ Q₂) ∧
        (x ∈ P₂ → x ∉ Q₂) := by
      intro x
      refine ⟨fun hxB => ?_, fun hx1 => ?_, fun hx2 => ?_, fun hxP2 hxQ2 => ?_⟩
      · simp only [B₀, Finset.mem_union, Finset.mem_sdiff] at hxB
        rcases hxB with (⟨hxP, hnot⟩ | hxU) | ⟨hxQ, hnot⟩
        · refine ⟨fun h => hnot (Or.inl h),
            fun h => Finset.disjoint_left.1 hPQ_disj hxP (hQ₁.1 h),
            fun h => hnot (Or.inr h),
            fun h => Finset.disjoint_left.1 hPQ_disj hxP (hQ₂sub h)⟩
        · refine ⟨fun h => Finset.disjoint_left.1 hPU_disj (hP₁.1 h) hxU,
            fun h => Finset.disjoint_left.1 hUQ_disj hxU (hQ₁.1 h),
            fun h => Finset.disjoint_left.1 hPU_disj (hP₂sub h) hxU,
            fun h => Finset.disjoint_left.1 hUQ_disj hxU (hQ₂sub h)⟩
        · refine ⟨fun h => Finset.disjoint_left.1 hPQ_disj (hP₁.1 h) hxQ,
            fun h => hnot (Or.inl h),
            fun h => Finset.disjoint_left.1 hPQ_disj (hP₂sub h) hxQ,
            fun h => hnot (Or.inr h)⟩
      · exact ⟨fun h => Finset.disjoint_left.1 hPQ_disj (hP₁.1 hx1) (hQ₁.1 h),
          Finset.disjoint_left.1 hdP12 hx1,
          fun h => Finset.disjoint_left.1 hPQ_disj (hP₁.1 hx1) (hQ₂sub h)⟩
      · exact ⟨fun h => Finset.disjoint_left.1 hPQ_disj (hP₂sub h) (hQ₁.1 hx2),
          Finset.disjoint_left.1 hdQ12 hx2⟩
      · exact Finset.disjoint_left.1 hPQ_disj (hP₂sub hxP2) (hQ₂sub hxQ2)
    -- Characterize `L[i]` in each slice:
    have hElist_get : ∀ (r : ℕ) (hr : r < e),
        Elist[2 * r]'(by omega) = (t.2.2.toList[r]'(by simp [hE.2]; omega)).1 ∧
        Elist[2 * r + 1]'(by omega) = (t.2.2.toList[r]'(by simp [hE.2]; omega)).2 := by
      -- Prove for any list of pairs `ps : List (α × α)`!
      have hfm : ∀ (ps : List (Fin (2 * N) × Fin (2 * N))) (r : ℕ) (hr : r < ps.length),
          (ps.flatMap fun ab => [ab.1, ab.2])[2 * r]'(by
            simp [List.length_flatMap, List.map_const']; omega) = (ps[r]'hr).1 ∧
          (ps.flatMap fun ab => [ab.1, ab.2])[2 * r + 1]'(by
            simp [List.length_flatMap, List.map_const']; omega) = (ps[r]'hr).2 := by
        intro ps
        induction ps with
        | nil => intro r hr; simp at hr
        | cons ab rest ih =>
          intro r hr
          cases r with
          | zero => simp
          | succ r =>
            have h1 := ih r (by simpa using hr)
            simpa [List.flatMap_cons, show 2 * (r + 1) = (2 * r) + 2 by omega,
              show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega] using h1
      intro r hr
      exact hfm t.2.2.toList r (by simp only [Finset.length_toList, hE.2]; exact hr)
    -- Now characterize when two elements `a < b` lie in the same block of `(π, rhsHalfSizes)`.
    have hsame_block : ∀ (a b : Fin (2 * N)), a < b →
        ((blockIndex (rhsHalfSizes p q c d e) (π.symm a).1 =
          blockIndex (rhsHalfSizes p q c d e) (π.symm b).1) ↔
        (a ∈ B₀ ∧ b ∈ B₀) ∨ (a ∈ t.1 ∧ b ∈ t.1) ∨ (a ∈ t.2.1 ∧ b ∈ t.2.1) ∨
          ((a, b) ∈ t.2.2)) := by
      intro a b hab
      have hloc : ∀ x : Fin (2 * N),
          (blockIndex (rhsHalfSizes p q c d e) (π.symm x).1 = 0 ↔ x ∈ B₀) ∧
          (blockIndex (rhsHalfSizes p q c d e) (π.symm x).1 = 1 ↔ x ∈ t.1) ∧
          (blockIndex (rhsHalfSizes p q c d e) (π.symm x).1 = 2 ↔ x ∈ t.2.1) ∧
          (∀ r : ℕ, ∀ _hr : r < e,
            (blockIndex (rhsHalfSizes p q c d e) (π.symm x).1 = 3 + r ↔
              x = (t.2.2.toList[r]'(by simp [hE.2]; omega)).1 ∨
              x = (t.2.2.toList[r]'(by simp [hE.2]; omega)).2)) := by
        intro x
        let j := π.symm x
        have hjx : L[j.1]'(by omega) = x := by rw [← hπ_get j]; exact Equiv.apply_symm_apply _ _
        have hbj := hbi j.1 j.2
        have hmem_slice :
            (j.1 < b0 → x ∈ B₀) ∧
            (b0 ≤ j.1 ∧ j.1 < b0 + 2 * c → x ∈ t.1) ∧
            (b0 + 2 * c ≤ j.1 ∧ j.1 < b0 + 2 * c + 2 * d → x ∈ t.2.1) ∧
            (∀ _hge : b0 + 2 * c + 2 * d ≤ j.1,
              let r := (j.1 - (b0 + 2 * c + 2 * d)) / 2
              x = (t.2.2.toList[r]'(by simp [hE.2]; omega)).1 ∨
              x = (t.2.2.toList[r]'(by simp [hE.2]; omega)).2) := by
          have h0len : (B₀.sort (· ≤ ·)).length = b0 := by simp [hB₀card]
          have h1len : (t.1.sort (· ≤ ·)).length = 2 * c := by simp [hP₁.2]
          have h2len : (t.2.1.sort (· ≤ ·)).length = 2 * d := by simp [hQ₁.2]
          refine ⟨fun hlt => ?_, fun ⟨hge, hlt⟩ => ?_, fun ⟨hge, hlt⟩ => ?_, fun hge => ?_⟩
          · rw [← hjx]
            have : L[j.1]'(by omega) = (B₀.sort (· ≤ ·))[j.1]'(by omega) := by
              simp only [L]
              rw [List.getElem_append_left (by simp [h0len, h1len, h2len]; omega),
                List.getElem_append_left (by simp [h0len, h1len]; omega),
                List.getElem_append_left (by simp [h0len]; omega)]
            rw [this]; exact (Finset.mem_sort _).1 (List.getElem_mem _)
          · rw [← hjx]
            have : L[j.1]'(by omega) = (t.1.sort (· ≤ ·))[j.1 - b0]'(by omega) := by
              simp only [L]
              rw [List.getElem_append_left (by simp [h0len, h1len, h2len]; omega),
                List.getElem_append_left (by simp [h0len, h1len]; omega),
                List.getElem_append_right (by simp [h0len]; omega)]
              congr 1; simp [h0len]
            rw [this]; exact (Finset.mem_sort _).1 (List.getElem_mem _)
          · rw [← hjx]
            have : L[j.1]'(by omega) = (t.2.1.sort (· ≤ ·))[j.1 - (b0 + 2 * c)]'(by omega) := by
              simp only [L]
              rw [List.getElem_append_left (by simp [h0len, h1len, h2len]; omega),
                List.getElem_append_right (by simp [h0len, h1len]; omega)]
              congr 1; simp [h0len, h1len]
            rw [this]; exact (Finset.mem_sort _).1 (List.getElem_mem _)
          · let d' := j.1 - (b0 + 2 * c + 2 * d)
            have hEl : L[j.1]'(by omega) = Elist[d']'(by omega) := by
              simp only [L]
              rw [List.getElem_append_right (by simp [h0len, h1len, h2len]; omega)]
              congr 1; simp [h0len, h1len, h2len, d']; omega
            have hxEl : x = Elist[d']'(by omega) := hjx.symm.trans hEl
            have hpair := hElist_get (d' / 2) (by omega)
            by_cases hm : d' % 2 = 0
            · left
              have hd' : d' = 2 * (d' / 2) := by omega
              exact hxEl.trans ((by congr 1 : Elist[d']'(by omega) = _).trans hpair.1)
            · right
              have hd' : d' = 2 * (d' / 2) + 1 := by omega
              exact hxEl.trans ((by congr 1 : Elist[d']'(by omega) = _).trans hpair.2)
        have hx_in_P2Q2 : b0 + 2 * c + 2 * d ≤ j.1 → x ∈ P₂ ∨ x ∈ Q₂ := fun hge => by
          rcases hmem_slice.2.2.2 hge with hx1 | hx2
          · left; rw [hx1]
            exact Finset.mem_image.2 ⟨_, Finset.mem_toList.1 (List.getElem_mem _), rfl⟩
          · right; rw [hx2]
            exact Finset.mem_image.2 ⟨_, Finset.mem_toList.1 (List.getElem_mem _), rfl⟩
        refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
        · constructor
          · intro h0; rw [hbj] at h0
            by_cases h1 : j.1 < b0
            · exact hmem_slice.1 h1
            · simp only [h1, ↓reduceIte] at h0; split_ifs at h0; omega
          · intro hxB
            rw [hbj]; split_ifs with h1 h2 h3
            · rfl
            · exact absurd (hmem_slice.2.1 ⟨by omega, h2⟩) ((hL_disj_sets x).1 hxB).1
            · exact absurd (hmem_slice.2.2.1 ⟨by omega, h3⟩) ((hL_disj_sets x).1 hxB).2.1
            · rcases hx_in_P2Q2 (by omega) with hP2 | hQ2
              · exact absurd hP2 ((hL_disj_sets x).1 hxB).2.2.1
              · exact absurd hQ2 ((hL_disj_sets x).1 hxB).2.2.2
        · constructor
          · intro h1; rw [hbj] at h1
            by_cases c1 : j.1 < b0
            · simp [c1] at h1
            · by_cases c2 : j.1 < b0 + 2 * c
              · exact hmem_slice.2.1 ⟨by omega, c2⟩
              · simp only [c1, c2, ↓reduceIte] at h1; split_ifs at h1 <;> omega
          · intro hx1
            rw [hbj]; split_ifs with c1 c2 c3
            · exact absurd hx1 ((hL_disj_sets x).1 (hmem_slice.1 c1)).1
            · rfl
            · exact absurd (hmem_slice.2.2.1 ⟨by omega, c3⟩) ((hL_disj_sets x).2.1 hx1).1
            · rcases hx_in_P2Q2 (by omega) with hP2 | hQ2
              · exact absurd hP2 ((hL_disj_sets x).2.1 hx1).2.1
              · exact absurd hQ2 ((hL_disj_sets x).2.1 hx1).2.2
        · constructor
          · intro h2; rw [hbj] at h2
            by_cases c1 : j.1 < b0
            · simp [c1] at h2
            · by_cases c2 : j.1 < b0 + 2 * c
              · simp [c1, c2] at h2
              · by_cases c3 : j.1 < b0 + 2 * c + 2 * d
                · exact hmem_slice.2.2.1 ⟨by omega, c3⟩
                · simp only [c1, c2, c3, ↓reduceIte] at h2; omega
          · intro hx2
            rw [hbj]; split_ifs with c1 c2 c3
            · exact absurd hx2 ((hL_disj_sets x).1 (hmem_slice.1 c1)).2.1
            · exact absurd hx2 ((hL_disj_sets x).2.1 (hmem_slice.2.1 ⟨by omega, c2⟩)).1
            · rfl
            · rcases hx_in_P2Q2 (by omega) with hP2 | hQ2
              · exact absurd hP2 ((hL_disj_sets x).2.2.1 hx2).1
              · exact absurd hQ2 ((hL_disj_sets x).2.2.1 hx2).2
        · constructor
          · intro h3r; rw [hbj] at h3r
            by_cases c1 : j.1 < b0
            · simp [c1] at h3r; omega
            · by_cases c2 : j.1 < b0 + 2 * c
              · simp [c1, c2] at h3r; omega
              · by_cases c3 : j.1 < b0 + 2 * c + 2 * d
                · simp [c1, c2, c3] at h3r; omega
                · simp only [c1, c2, c3, ↓reduceIte] at h3r
                  have hr' : (j.1 - (b0 + 2 * c + 2 * d)) / 2 = r := by omega
                  simpa [hr'] using hmem_slice.2.2.2 (by omega)
          · intro hxr
            -- `x` appears in `Elist` at `2*r` or `2*r + 1`, so `j.1 = b0 + 2*c + 2*d + 2*r + bit`!
            have hj_eq : j.1 = b0 + 2 * c + 2 * d + 2 * r ∨
                j.1 = b0 + 2 * c + 2 * d + (2 * r + 1) := by
              have h0len : (B₀.sort (· ≤ ·)).length = b0 := by simp [hB₀card]
              have h1len : (t.1.sort (· ≤ ·)).length = 2 * c := by simp [hP₁.2]
              have h2len : (t.2.1.sort (· ≤ ·)).length = 2 * d := by simp [hQ₁.2]
              have hpair := hElist_get r hr
              rcases hxr with rfl | rfl
              · left
                have hget : L[b0 + 2 * c + 2 * d + 2 * r]'(by omega) =
                    (t.2.2.toList[r]'(by simp [hE.2]; omega)).1 := by
                  simp only [L]
                  rw [List.getElem_append_right (by simp [h0len, h1len, h2len]; omega)]
                  convert hpair.1 using 1; congr 1; simp [h0len, h1len, h2len]; omega
                have : π ⟨b0 + 2 * c + 2 * d + 2 * r, by omega⟩ =
                    (t.2.2.toList[r]'(by simp [hE.2]; omega)).1 := by
                  rw [hπ_get]; exact hget
                have := π.injective (this.trans (Equiv.apply_symm_apply π _).symm)
                exact (congrArg Fin.val this).symm
              · right
                have hget : L[b0 + 2 * c + 2 * d + (2 * r + 1)]'(by omega) =
                    (t.2.2.toList[r]'(by simp [hE.2]; omega)).2 := by
                  simp only [L]
                  rw [List.getElem_append_right (by simp [h0len, h1len, h2len]; omega)]
                  convert hpair.2 using 1; congr 1; simp [h0len, h1len, h2len]; omega
                have : π ⟨b0 + 2 * c + 2 * d + (2 * r + 1), by omega⟩ =
                    (t.2.2.toList[r]'(by simp [hE.2]; omega)).2 := by
                  rw [hπ_get]; exact hget
                have := π.injective (this.trans (Equiv.apply_symm_apply π _).symm)
                exact (congrArg Fin.val this).symm
            rw [hbj]
            rcases hj_eq with h | h <;> (rw [h]; split_ifs <;> omega)
      have hba := hloc a; have hbb := hloc b
      have hlt_E : ∀ ab ∈ t.2.2, ab.1 < ab.2 := fun ab hab => by
        have h1 := (Finset.mem_filter.1 (Finset.mem_product.1 (hE.1 hab)).1).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_product.1 (hE.1 hab)).2).2
        exact Fin.lt_def.2 (by omega)
      constructor
      · intro heq
        have hba_lt : blockIndex (rhsHalfSizes p q c d e) (π.symm a).1 < 3 + e := by
          rw [hbi _ (π.symm a).2]; split_ifs <;> omega
        by_cases h0 : blockIndex (rhsHalfSizes p q c d e) (π.symm a).1 = 0
        · exact Or.inl ⟨hba.1.1 h0, hbb.1.1 (heq.symm.trans h0)⟩
        · by_cases h1 : blockIndex (rhsHalfSizes p q c d e) (π.symm a).1 = 1
          · exact Or.inr (Or.inl ⟨hba.2.1.1 h1, hbb.2.1.1 (heq.symm.trans h1)⟩)
          · by_cases h2 : blockIndex (rhsHalfSizes p q c d e) (π.symm a).1 = 2
            · exact Or.inr (Or.inr (Or.inl ⟨hba.2.2.1.1 h2, hbb.2.2.1.1 (heq.symm.trans h2)⟩))
            · right; right; right
              let r := blockIndex (rhsHalfSizes p q c d e) (π.symm a).1 - 3
              have hr : r < e := by omega
              have h3r : blockIndex (rhsHalfSizes p q c d e) (π.symm a).1 = 3 + r := by omega
              have ha_mem := (hba.2.2.2 r hr).1 h3r
              have hb_mem := (hbb.2.2.2 r hr).1 (heq.symm.trans h3r)
              let ab := t.2.2.toList[r]'(by simp [hE.2]; omega)
              have hab_in : ab ∈ t.2.2 := Finset.mem_toList.1 (List.getElem_mem _)
              have hab_lt := hlt_E ab hab_in
              rcases ha_mem with ha_eq | ha_eq <;> rcases hb_mem with hb_eq | hb_eq
              · exact absurd (ha_eq ▸ hb_eq ▸ hab) (lt_irrefl _)
              · exact ha_eq ▸ hb_eq ▸ hab_in
              · exact absurd (lt_trans (ha_eq ▸ hb_eq ▸ hab) hab_lt) (lt_irrefl _)
              · exact absurd (ha_eq ▸ hb_eq ▸ hab) (lt_irrefl _)
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hEab)
        · rw [hba.1.2 h1, hbb.1.2 h2]
        · rw [hba.2.1.2 h1, hbb.2.1.2 h2]
        · rw [hba.2.2.1.2 h1, hbb.2.2.1.2 h2]
        · obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hEab)
          have hr' : r < e := by simp only [Finset.length_toList, hE.2] at hr; exact hr
          have ha' : a = (t.2.2.toList[r]'hr).1 := by rw [hget]
          have hb' : b = (t.2.2.toList[r]'hr).2 := by rw [hget]
          rw [(hba.2.2.2 r hr').2 (Or.inl ha'), (hbb.2.2.2 r hr').2 (Or.inr hb')]
    -- Now deduce `hresp_iff` from `hsame_block`!
    constructor
    · intro hresp
      let C : Finset (Fin N) := (edgePP p q k σ).filter fun i => σ ⟨2 * i.1, by omega⟩ ∈ t.1
      let D : Finset (Fin N) := (edgeQQ p q k σ).filter fun i => σ ⟨2 * i.1, by omega⟩ ∈ t.2.1
      let F : Finset (Fin N) := (edgePQ p q k σ).filter fun i =>
        (σ ⟨2 * i.1, by omega⟩, σ ⟨2 * i.1 + 1, by omega⟩) ∈ t.2.2
      have hC_eq : t.1 = (C.image fun i => σ ⟨2 * i.1, by omega⟩) ∪
          (C.image fun i => σ ⟨2 * i.1 + 1, by omega⟩) := by
        ext x
        constructor
        · intro hx1
          let y := σ.symm x
          let i : Fin N := ⟨y.1 / 2, by omega⟩
          have hbi_eq := (hsame_block _ _ (hcan.1 i)).1 (hresp i)
          by_cases hm : y.1 % 2 = 0
          · have hy : y = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            have hxe : σ ⟨2 * i.1, by omega⟩ = x := by rw [← hy]; exact Equiv.apply_symm_apply _ _
            have hb1 : σ ⟨2 * i.1 + 1, by omega⟩ ∈ t.1 := by
              rcases hbi_eq with ⟨hB, _⟩ | ⟨_, h2⟩ | ⟨hQ, _⟩ | hE'
              · exact absurd (hxe ▸ hx1) ((hL_disj_sets _).1 hB).1
              · exact h2
              · exact absurd hQ ((hL_disj_sets _).2.1 (hxe ▸ hx1)).1
              · exact absurd (Finset.mem_image.2 ⟨_, hE',
                rfl⟩) ((hL_disj_sets _).2.1 (hxe ▸ hx1)).2.1
            have hiPP : i ∈ edgePP p q k σ := Finset.mem_filter.2
              ⟨Finset.mem_univ _, hP₁.1 (hxe ▸ hx1), hP₁.1 hb1⟩
            exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨i, Finset.mem_filter.2 ⟨hiPP, hxe ▸ hx1⟩, hxe⟩)
          · have hy : y = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            have hxo : σ ⟨2 * i.1 + 1, by omega⟩ = x := by
              rw [← hy]; exact Equiv.apply_symm_apply _ _
            have ha1 : σ ⟨2 * i.1, by omega⟩ ∈ t.1 := by
              rcases hbi_eq with ⟨_, hB⟩ | ⟨h1, _⟩ | ⟨_, hQ⟩ | hE'
              · exact absurd (hxo ▸ hx1) ((hL_disj_sets _).1 hB).1
              · exact h1
              · exact absurd hQ ((hL_disj_sets _).2.1 (hxo ▸ hx1)).1
              · exact absurd (Finset.mem_image.2 ⟨_, hE',
                rfl⟩) ((hL_disj_sets _).2.1 (hxo ▸ hx1)).2.2
            have hiPP : i ∈ edgePP p q k σ := Finset.mem_filter.2
              ⟨Finset.mem_univ _, hP₁.1 ha1, hP₁.1 (hxo ▸ hx1)⟩
            exact Finset.mem_union_right _ (Finset.mem_image.2
              ⟨i, Finset.mem_filter.2 ⟨hiPP, ha1⟩, hxo⟩)
        · intro hx
          rcases Finset.mem_union.1 hx with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h; exact (Finset.mem_filter.1 hi).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
            have ha1 := (Finset.mem_filter.1 hi).2
            rcases (hsame_block _ _ (hcan.1 i)).1 (hresp i) with ⟨hB, _⟩ | ⟨_, h2⟩ | ⟨hQ, _⟩ | hE'
            · exact absurd ha1 ((hL_disj_sets _).1 hB).1
            · exact h2
            · exact absurd hQ ((hL_disj_sets _).2.1 ha1).1
            · exact absurd (Finset.mem_image.2 ⟨_, hE', rfl⟩) ((hL_disj_sets _).2.1 ha1).2.1
      have hD_eq : t.2.1 = (D.image fun i => σ ⟨2 * i.1, by omega⟩) ∪
          (D.image fun i => σ ⟨2 * i.1 + 1, by omega⟩) := by
        ext x
        constructor
        · intro hx1
          let y := σ.symm x
          let i : Fin N := ⟨y.1 / 2, by omega⟩
          have hbi_eq := (hsame_block _ _ (hcan.1 i)).1 (hresp i)
          by_cases hm : y.1 % 2 = 0
          · have hy : y = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            have hxe : σ ⟨2 * i.1, by omega⟩ = x := by rw [← hy]; exact Equiv.apply_symm_apply _ _
            have hb1 : σ ⟨2 * i.1 + 1, by omega⟩ ∈ t.2.1 := by
              rcases hbi_eq with ⟨hB, _⟩ | ⟨hP, _⟩ | ⟨_, h2⟩ | hE'
              · exact absurd (hxe ▸ hx1) ((hL_disj_sets _).1 hB).2.1
              · exact absurd (hxe ▸ hx1) ((hL_disj_sets _).2.1 hP).1
              · exact h2
              · exact absurd (Finset.mem_image.2 ⟨_, hE',
                rfl⟩) ((hL_disj_sets _).2.2.1 (hxe ▸ hx1)).1
            have hiQQ : i ∈ edgeQQ p q k σ := Finset.mem_filter.2
              ⟨Finset.mem_univ _, hQ₁.1 (hxe ▸ hx1), hQ₁.1 hb1⟩
            exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨i, Finset.mem_filter.2 ⟨hiQQ, hxe ▸ hx1⟩, hxe⟩)
          · have hy : y = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            have hxo : σ ⟨2 * i.1 + 1, by omega⟩ = x := by
              rw [← hy]; exact Equiv.apply_symm_apply _ _
            have ha1 : σ ⟨2 * i.1, by omega⟩ ∈ t.2.1 := by
              rcases hbi_eq with ⟨_, hB⟩ | ⟨_, hP⟩ | ⟨h1, _⟩ | hE'
              · exact absurd (hxo ▸ hx1) ((hL_disj_sets _).1 hB).2.1
              · exact absurd (hxo ▸ hx1) ((hL_disj_sets _).2.1 hP).1
              · exact h1
              · exact absurd (Finset.mem_image.2 ⟨_, hE',
                rfl⟩) ((hL_disj_sets _).2.2.1 (hxo ▸ hx1)).2
            have hiQQ : i ∈ edgeQQ p q k σ := Finset.mem_filter.2
              ⟨Finset.mem_univ _, hQ₁.1 ha1, hQ₁.1 (hxo ▸ hx1)⟩
            exact Finset.mem_union_right _ (Finset.mem_image.2
              ⟨i, Finset.mem_filter.2 ⟨hiQQ, ha1⟩, hxo⟩)
        · intro hx
          rcases Finset.mem_union.1 hx with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h; exact (Finset.mem_filter.1 hi).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
            have ha1 := (Finset.mem_filter.1 hi).2
            rcases (hsame_block _ _ (hcan.1 i)).1 (hresp i) with ⟨hB, _⟩ | ⟨hP, _⟩ | ⟨_, h2⟩ | hE'
            · exact absurd ha1 ((hL_disj_sets _).1 hB).2.1
            · exact absurd ha1 ((hL_disj_sets _).2.1 hP).1
            · exact h2
            · exact absurd (Finset.mem_image.2 ⟨_, hE', rfl⟩) ((hL_disj_sets _).2.2.1 ha1).1
      have hF_eq : t.2.2 = F.image fun i =>
          (σ ⟨2 * i.1, by omega⟩, σ ⟨2 * i.1 + 1, by omega⟩) := by
        ext ⟨a, b⟩
        constructor
        · intro hab
          have haP2 : a ∈ P₂ := Finset.mem_image.2 ⟨(a, b), hab, rfl⟩
          let y := σ.symm a
          let i : Fin N := ⟨y.1 / 2, by omega⟩
          have hbi_eq := (hsame_block _ _ (hcan.1 i)).1 (hresp i)
          have hE_pair : (σ ⟨2 * i.1, by omega⟩, σ ⟨2 * i.1 + 1, by omega⟩) ∈ t.2.2 := by
            by_cases hm : y.1 % 2 = 0
            · have hy : y = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
              have hxe : σ ⟨2 * i.1, by omega⟩ = a := by rw [← hy]; exact Equiv.apply_symm_apply _ _
              rcases hbi_eq with ⟨hB, _⟩ | ⟨hP, _⟩ | ⟨hQ, _⟩ | hE'
              · exact absurd (hxe ▸ haP2) ((hL_disj_sets _).1 hB).2.2.1
              · exact absurd (hxe ▸ haP2) ((hL_disj_sets _).2.1 hP).2.1
              · exact absurd (hxe ▸ haP2) ((hL_disj_sets _).2.2.1 hQ).1
              · exact hE'
            · have hy : y = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
              have hxo : σ ⟨2 * i.1 + 1, by omega⟩ = a := by
                rw [← hy]; exact Equiv.apply_symm_apply _ _
              rcases hbi_eq with ⟨_, hB⟩ | ⟨_, hP⟩ | ⟨_, hQ⟩ | hE'
              · exact absurd (hxo ▸ haP2) ((hL_disj_sets _).1 hB).2.2.1
              · exact absurd (hxo ▸ haP2) ((hL_disj_sets _).2.1 hP).2.1
              · exact absurd (hxo ▸ haP2) ((hL_disj_sets _).2.2.1 hQ).1
              · exfalso
                have haQ2 : a ∈ Q₂ := hxo ▸ Finset.mem_image.2 ⟨_, hE', rfl⟩
                exact (hL_disj_sets a).2.2.2 haP2 haQ2
          -- Since `E.image Prod.fst` has card `|E|`, `Prod.fst` is injective on `E`!
          have hfst_inj : Set.InjOn Prod.fst (t.2.2 : Set (Fin (2 * N) × Fin (2 * N))) :=
            Finset.injOn_of_card_image_eq (hP₂card.trans hE.2.symm)
          have ha_eq : σ ⟨2 * i.1, by omega⟩ = a := by
            by_cases hm : y.1 % 2 = 0
            · have hy : y = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
              rw [← hy]; exact Equiv.apply_symm_apply _ _
            · exfalso
              have hy : y = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
              have hxo : σ ⟨2 * i.1 + 1, by omega⟩ = a := by
                rw [← hy]; exact Equiv.apply_symm_apply _ _
              have haQ2 : a ∈ Q₂ := hxo ▸ Finset.mem_image.2 ⟨_, hE_pair, rfl⟩
              exact (hL_disj_sets a).2.2.2 haP2 haQ2
          have hpair_eq : (σ ⟨2 * i.1, by omega⟩, σ ⟨2 * i.1 + 1, by omega⟩) = (a, b) :=
            hfst_inj hE_pair hab ha_eq
          have hiPQ : i ∈ edgePQ p q k σ := Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_product.1 (hE.1 hE_pair)).1,
              (Finset.mem_product.1 (hE.1 hE_pair)).2⟩
          exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hiPQ, hE_pair⟩, hpair_eq⟩
        · intro hmem
          obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 hmem
          exact heq ▸ (Finset.mem_filter.1 hi).2
      have hC_card : C.card = c := by
        have hd : Disjoint (C.image fun i => σ ⟨2 * i.1, by omega⟩)
            (C.image fun i => σ ⟨2 * i.1 + 1, by omega⟩) := Finset.disjoint_left.2 fun _ h1 h2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
          have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        have hc1 : (C.image fun i => σ ⟨2 * i.1, by omega⟩).card = C.card :=
          Finset.card_image_of_injOn fun _ _ _ _ h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
        have hc2 : (C.image fun i => σ ⟨2 * i.1 + 1, by omega⟩).card = C.card :=
          Finset.card_image_of_injOn fun _ _ _ _ h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
        have h := hP₁.2; rw [hC_eq, Finset.card_union_of_disjoint hd, hc1, hc2] at h; omega
      have hD_card : D.card = d := by
        have hd : Disjoint (D.image fun i => σ ⟨2 * i.1, by omega⟩)
            (D.image fun i => σ ⟨2 * i.1 + 1, by omega⟩) := Finset.disjoint_left.2 fun _ h1 h2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
          have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        have hc1 : (D.image fun i => σ ⟨2 * i.1, by omega⟩).card = D.card :=
          Finset.card_image_of_injOn fun _ _ _ _ h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
        have hc2 : (D.image fun i => σ ⟨2 * i.1 + 1, by omega⟩).card = D.card :=
          Finset.card_image_of_injOn fun _ _ _ _ h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
        have h := hQ₁.2; rw [hD_eq, Finset.card_union_of_disjoint hd, hc1, hc2] at h; omega
      have hF_card : F.card = e := by
        have hc : (F.image fun i => (σ ⟨2 * i.1, by omega⟩, σ ⟨2 * i.1 + 1, by omega⟩)).card =
            F.card := Finset.card_image_of_injOn fun _ _ _ _ h => by
          have := congrArg Fin.val (σ.injective (Prod.mk.inj h).1); dsimp at this
          exact Fin.ext (by omega)
        rw [← hc, ← hF_eq, hE.2]
      exact ⟨⟨C, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hC_card⟩, hC_eq⟩,
        ⟨D, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hD_card⟩, hD_eq⟩,
        ⟨F, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hF_card⟩, hF_eq⟩⟩
    · rintro ⟨⟨C, hC, hCeq⟩, ⟨D, hD, hDeq⟩, ⟨F, hF, hFeq⟩⟩ i
      rw [hsame_block _ _ (hcan.1 i)]
      by_cases hiC : i ∈ C
      · right; left; rw [hCeq]
        exact ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, hiC, rfl⟩),
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hiC, rfl⟩)⟩
      · by_cases hiD : i ∈ D
        · right; right; left; rw [hDeq]
          exact ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, hiD, rfl⟩),
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hiD, rfl⟩)⟩
        · by_cases hiF : i ∈ F
          · right; right; right; rw [hFeq]
            exact Finset.mem_image.2 ⟨i, hiF, rfl⟩
          · left
            -- Neither endpoint lies in `t.1, t.2.1, P₂, Q₂`, so both lie in `B₀`!
            have hnot_in : ∀ (bit : Fin 2),
                let x := σ ⟨2 * i.1 + bit.1, by omega⟩
                x ∉ t.1 ∧ x ∉ t.2.1 ∧ x ∉ P₂ ∧ x ∉ Q₂ := by
              intro bit
              have hinj_σ : ∀ (j : Fin N) (b₁ b₂ : Fin 2),
                  σ ⟨2 * j.1 + b₁.1, by omega⟩ = σ ⟨2 * i.1 + b₂.1, by omega⟩ → j = i := by
                intro j b₁ b₂ h
                have hv := congrArg Fin.val (σ.injective h); dsimp at hv
                exact Fin.ext (by omega)
              refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
              · rw [hCeq] at h
                rcases Finset.mem_union.1 h with h' | h'
                · obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 h'
                  exact hiC (hinj_σ j ⟨0, by omega⟩ bit heq ▸ hj)
                · obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 h'
                  exact hiC (hinj_σ j ⟨1, by omega⟩ bit heq ▸ hj)
              · rw [hDeq] at h
                rcases Finset.mem_union.1 h with h' | h'
                · obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 h'
                  exact hiD (hinj_σ j ⟨0, by omega⟩ bit heq ▸ hj)
                · obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 h'
                  exact hiD (hinj_σ j ⟨1, by omega⟩ bit heq ▸ hj)
              · obtain ⟨ab, hab, heq⟩ := Finset.mem_image.1 h
                rw [hFeq] at hab
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hab
                exact hiF (hinj_σ j ⟨0, by omega⟩ bit heq ▸ hj)
              · obtain ⟨ab, hab, heq⟩ := Finset.mem_image.1 h
                rw [hFeq] at hab
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hab
                exact hiF (hinj_σ j ⟨1, by omega⟩ bit heq ▸ hj)
            have hmemB : ∀ x : Fin (2 * N), x ∉ t.1 → x ∉ t.2.1 → x ∉ P₂ → x ∉ Q₂ → x ∈ B₀ := by
              intro x h1 h2 h3 h4
              simp only [B₀, Finset.mem_union, Finset.mem_sdiff]
              by_cases hxP : x ∈ Pset
              · exact Or.inl (Or.inl ⟨hxP, by simp [h1, h3]⟩)
              · by_cases hxU : x ∈ Uset
                · exact Or.inl (Or.inr hxU)
                · have hxQ : x ∈ Qset := by
                    simp only [Pset, Uset, Qset, shufflePset_def, shuffleUset_def, shuffleQset_def,
                      Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxU ⊢
                    omega
                  exact Or.inr ⟨hxQ, by simp [h2, h4]⟩
            exact ⟨hmemB _ (hnot_in 0).1 (hnot_in 0).2.1 (hnot_in 0).2.2.1 (hnot_in 0).2.2.2,
              hmemB _ (hnot_in 1).1 (hnot_in 1).2.1 (hnot_in 1).2.2.1 (hnot_in 1).2.2.2⟩
  -- Now prove `hRHS_count` by `Finset.card_bij`!
  rw [mul_assoc, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_powersetCard,
    ← Finset.card_product, ← Finset.card_product]
  let mkT : Finset (Fin N) × Finset (Fin N) × Finset (Fin N) →
      Finset (Fin (2 * N)) × Finset (Fin (2 * N)) × Finset (Fin (2 * N) × Fin (2 * N)) :=
    fun CDF =>
      ((CDF.1.image fun i => σ ⟨2 * i.1, by omega⟩) ∪ (CDF.1.image fun i => σ ⟨2 * i.1 +
        1, by omega⟩),
       (CDF.2.1.image fun i => σ ⟨2 * i.1, by omega⟩) ∪ (CDF.2.1.image fun i => σ ⟨2 * i.1 +
         1, by omega⟩),
       CDF.2.2.image fun i => (σ ⟨2 * i.1, by omega⟩, σ ⟨2 * i.1 + 1, by omega⟩))
  have hmkT_mem : ∀ CDF ∈ ((edgePP p q k σ).powersetCard c) ×ˢ
      ((edgeQQ p q k σ).powersetCard d) ×ˢ ((edgePQ p q k σ).powersetCard e),
      mkT CDF ∈ validTriples p q k c d e := by
    rintro ⟨C, D, F⟩ hCDF
    have hC := Finset.mem_powersetCard.1 (Finset.mem_product.1 hCDF).1
    have hD := Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_product.1 hCDF).2).1
    have hF := Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_product.1 hCDF).2).2
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
      Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
        Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩⟩, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h <;>
        (obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h;
         first | exact (Finset.mem_filter.1 (hC.1 hi)).2.1
               | exact (Finset.mem_filter.1 (hC.1 hi)).2.2)
    · have hd : Disjoint (C.image fun i => σ ⟨2 * i.1, by omega⟩)
          (C.image fun i => σ ⟨2 * i.1 + 1, by omega⟩) := Finset.disjoint_left.2 fun _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
        have := congrArg Fin.val (σ.injective h); dsimp at this; omega
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injOn (fun _ _ _ _ h => by
          have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)),
        Finset.card_image_of_injOn (fun _ _ _ _ h => by
          have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)),
        hC.2]; omega
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h <;>
        (obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h;
         first | exact (Finset.mem_filter.1 (hD.1 hi)).2.1
               | exact (Finset.mem_filter.1 (hD.1 hi)).2.2)
    · have hd : Disjoint (D.image fun i => σ ⟨2 * i.1, by omega⟩)
          (D.image fun i => σ ⟨2 * i.1 + 1, by omega⟩) := Finset.disjoint_left.2 fun _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
        have := congrArg Fin.val (σ.injective h); dsimp at this; omega
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injOn (fun _ _ _ _ h => by
          have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)),
        Finset.card_image_of_injOn (fun _ _ _ _ h => by
          have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)),
        hD.2]; omega
    · intro ab hab
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hab
      exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 (hF.1 hi)).2.1,
        (Finset.mem_filter.1 (hF.1 hi)).2.2⟩
    · rw [Finset.card_image_of_injOn (fun _ _ _ _ h => by
        have := congrArg Fin.val (σ.injective (Prod.mk.inj h).1); dsimp at this
        exact Fin.ext (by omega)),
        hF.2]
    · intro ab hab
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hab
      have hiPQ := (Finset.mem_filter.1 (hF.1 hi)).2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases Finset.mem_union.1 h with h' | h'
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 h'
          have hji : j = i := Fin.ext (by
            have := congrArg Fin.val (σ.injective heq); dsimp at this; omega)
          subst hji
          have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 (hC.1 hj)).2.2).2
          have h2 := (Finset.mem_filter.1 hiPQ.2).2; omega
        · obtain ⟨j, _, heq⟩ := Finset.mem_image.1 h'
          have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
      · rcases Finset.mem_union.1 h with h' | h'
        · obtain ⟨j, _, heq⟩ := Finset.mem_image.1 h'
          have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 h'
          have hji : j = i := Fin.ext (by
            have := congrArg Fin.val (σ.injective heq); dsimp at this; omega)
          subst hji
          have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 (hD.1 hj)).2.1).2
          have h2 := (Finset.mem_filter.1 hiPQ.1).2; omega
    · rw [Finset.image_image]
      simpa [Function.comp_def, hF.2] using
        Finset.card_image_of_injOn (s := F) (f := fun i : Fin N => σ ⟨2 * i.1, by omega⟩)
          (fun _ _ _ _ h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega))
    · rw [Finset.image_image]
      simpa [Function.comp_def, hF.2] using
        Finset.card_image_of_injOn (s := F) (f := fun i : Fin N => σ ⟨2 * i.1 + 1, by omega⟩)
          (fun _ _ _ _ h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega))
  symm
  refine Finset.card_bij (fun CDF hCDF => ⟨mkT CDF, hmkT_mem CDF hCDF⟩) ?_ ?_ ?_
  · rintro ⟨C, D, F⟩ hCDF
    have hC := (Finset.mem_product.1 hCDF).1
    have hD := (Finset.mem_product.1 (Finset.mem_product.1 hCDF).2).1
    have hF := (Finset.mem_product.1 (Finset.mem_product.1 hCDF).2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _,
      (hresp_iff _ _).2 ⟨⟨C, hC, rfl⟩, ⟨D, hD, rfl⟩, ⟨F, hF, rfl⟩⟩⟩
  · rintro ⟨C₁, D₁, F₁⟩ _ ⟨C₂, D₂, F₂⟩ _ heq
    have hmk : mkT (C₁, D₁, F₁) = mkT (C₂, D₂, F₂) := congrArg Subtype.val heq
    have h1 : C₁ = C₂ := by
      ext i
      have hmem : ∀ C : Finset (Fin N),
          σ ⟨2 * i.1, by omega⟩ ∈ (C.image fun j => σ ⟨2 * j.1, by omega⟩) ∪
            (C.image fun j => σ ⟨2 * j.1 + 1, by omega⟩) ↔ i ∈ C := by
        intro C; simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨j, hj, h⟩ | ⟨j, _, h⟩)
          · have : j = i := Fin.ext (by
              have := congrArg Fin.val (σ.injective h); dsimp at this; omega)
            exact this ▸ hj
          · have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        · intro h; exact Or.inl ⟨i, h, rfl⟩
      have hEq1 := congrArg Prod.fst hmk
      dsimp only [mkT] at hEq1
      rw [← hmem C₁, ← hmem C₂, hEq1]
    have h2 : D₁ = D₂ := by
      ext i
      have hmem : ∀ D : Finset (Fin N),
          σ ⟨2 * i.1, by omega⟩ ∈ (D.image fun j => σ ⟨2 * j.1, by omega⟩) ∪
            (D.image fun j => σ ⟨2 * j.1 + 1, by omega⟩) ↔ i ∈ D := by
        intro D; simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨j, hj, h⟩ | ⟨j, _, h⟩)
          · have : j = i := Fin.ext (by
              have := congrArg Fin.val (σ.injective h); dsimp at this; omega)
            exact this ▸ hj
          · have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        · intro h; exact Or.inl ⟨i, h, rfl⟩
      have hEq2 := congrArg (fun p => p.2.1) hmk
      dsimp only [mkT] at hEq2
      rw [← hmem D₁, ← hmem D₂, hEq2]
    have h3 : F₁ = F₂ := by
      ext i
      have hmem : ∀ F : Finset (Fin N),
          (σ ⟨2 * i.1, by omega⟩, σ ⟨2 * i.1 + 1, by omega⟩) ∈
            F.image (fun j => (σ ⟨2 * j.1, by omega⟩, σ ⟨2 * j.1 + 1, by omega⟩)) ↔ i ∈ F := by
        intro F; simp only [Finset.mem_image]
        constructor
        · rintro ⟨j, hj, h⟩
          have : j = i := Fin.ext (by
            have := congrArg Fin.val (σ.injective (Prod.mk.inj h).1); dsimp at this; omega)
          exact this ▸ hj
        · intro h; exact ⟨i, h, rfl⟩
      have hEq3 := congrArg (fun p => p.2.2) hmk
      dsimp only [mkT] at hEq3
      rw [← hmem F₁, ← hmem F₂, hEq3]
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro ⟨t, ht⟩ htm
    obtain ⟨⟨C, hC, hCeq⟩, ⟨D, hD, hDeq⟩, ⟨F, hF, hFeq⟩⟩ :=
      (hresp_iff t ht).1 (Finset.mem_filter.1 htm).2
    exact ⟨(C, D, F), Finset.mem_product.2 ⟨hC, Finset.mem_product.2 ⟨hD, hF⟩⟩,
      Subtype.ext (Prod.ext hCeq.symm (Prod.ext hDeq.symm hFeq.symm))⟩
-- Apply 3D Newton binomial interpolation to equate the LHS and RHS sums over ALL canonical
-- matchings!

/-- Helper: applying a ring homomorphism commutes with `pfaffBlockProd`. -/
theorem pfaffBlockProd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ (hs : List ℕ) {M : ℕ} (hs_sum : hs.sum = M)
      (π : Equiv.Perm (Fin (2 * M))) (B : Matrix (Fin (2 * M)) (Fin (2 * M)) R),
      pfaffBlockProd hs hs_sum π (B.map f) = f (pfaffBlockProd hs hs_sum π B)
  | [], M, hs_sum, _, _ => by
    simp only [List.sum_nil] at hs_sum; subst hs_sum; simp [pfaffBlockProd]
  | h :: rest, M, hs_sum, π, B => by
    simp only [List.sum_cons] at hs_sum; subst hs_sum
    simp only [pfaffBlockProd, map_mul]
    congr 1
    · rw [← pfaffian_map f]; rfl
    · rw [← pfaffBlockProd_map f rest rfl 1 _]; rfl

/-- Valid RHS parameter triples `(c, d, e)` within the degree bounds. -/
private def validCDE (_p q k : ℕ) :
    Finset (Fin (k / 2 + 1) × Fin ((2 * q - k - 1) / 2 + 1) × Fin (min k (2 * q - k - 1) + 1)) :=
  Finset.univ.filter fun cde =>
    2 * cde.1.1 + cde.2.2.1 ≤ k ∧ 2 * cde.2.1.1 + cde.2.2.1 ≤ 2 * q - k - 1

/-- Universal sum identity relating the signed LHS shuffle sum to a `ℤ`-linear combination of
RHS block-partition Pfaffian products over every commutative ring `R`. -/
private theorem twoRow_pfaffian_universal_sum {p q k : ℕ} (hq_le_p : q ≤ p) (hk : k < 2 * q) :
    ∃ coeff3d : Fin (k / 2 + 1) → Fin ((2 * q - k - 1) / 2 + 1) →
        Fin (min k (2 * q - k - 1) + 1) → ℤ,
      ∀ {R : Type*} [CommRing R] (M : Matrix (Fin (2 * (p + q))) (Fin (2 * (p + q))) R),
        IsAlternating M →
        (∑ S ∈ (shuffleSplits p q k).attach,
          ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
            pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2) M) =
        ∑ cde ∈ (validCDE p q k).attach,
          (coeff3d cde.1.1 cde.1.2.1 cde.1.2.2 : R) *
          ∑ t ∈ (validTriples p q k cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1).attach,
            ((Equiv.Perm.sign (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
              (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) : ℤ) : R) *
            pfaffBlockProd (rhsHalfSizes p q cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1)
              (rhsHalfSizes_sum hq_le_p hk
                (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2)
              (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
                (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) M := by
  let N := p + q
  let rhsBoundC : ℕ := k / 2
  let rhsBoundD : ℕ := (2 * q - k - 1) / 2
  let rhsBoundE : ℕ := min k (2 * q - k - 1)
  let targetFn : ℕ → ℕ → ℕ → ℤ := fun x y z =>
    if z = 0 ∧ k ≤ p + x then ((p - q + 1 + x + y).choose (p + x - k) : ℤ) else 0
  obtain ⟨coeff3d, hcoeff3d⟩ := exists_binom_expansion_3d targetFn rhsBoundC rhsBoundD rhsBoundE
  refine ⟨coeff3d, fun {R} _ M hM => ?_⟩
  have hL : (∑ S ∈ (shuffleSplits p q k).attach,
      ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
        pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2) M) =
      ∑ σ ∈ Finset.univ.filter IsCanonicalMatching,
        (targetFn (edgePP p q k σ).card (edgeQQ p q k σ).card (edgePQ p q k σ).card : R) *
          (((Equiv.Perm.sign σ : ℤ) : R) * matchingProd M σ) := by
    simp_rw [pfaffian_block_partition_prod [p, q] (by simp [N] : [p, q].sum = N) _ hM,
      Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hcan : IsCanonicalMatching σ
    · simp only [hcan, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [lhs_shuffle_count hq_le_p hk σ hcan]
      dsimp only [targetFn]
      split_ifs <;> simp
    · simp [hcan]
  have hR : (∑ cde ∈ (validCDE p q k).attach,
      (coeff3d cde.1.1 cde.1.2.1 cde.1.2.2 : R) *
      ∑ t ∈ (validTriples p q k cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1).attach,
        ((Equiv.Perm.sign (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
          (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) : ℤ) : R) *
        pfaffBlockProd (rhsHalfSizes p q cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1)
          (rhsHalfSizes_sum hq_le_p hk
            (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2)
          (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
            (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) M) =
      ∑ σ ∈ Finset.univ.filter IsCanonicalMatching,
        (targetFn (edgePP p q k σ).card (edgeQQ p q k σ).card (edgePQ p q k σ).card : R) *
          (((Equiv.Perm.sign σ : ℤ) : R) * matchingProd M σ) := by
    have hinner : ∀ cde : { x // x ∈ validCDE p q k },
        (∑ t ∈ (validTriples p q k cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1).attach,
          ((Equiv.Perm.sign (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
            (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) : ℤ) : R) *
          pfaffBlockProd (rhsHalfSizes p q cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1)
            (rhsHalfSizes_sum hq_le_p hk
              (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2)
            (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
              (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) M) =
        ∑ σ ∈ Finset.univ.filter IsCanonicalMatching,
          (((edgePP p q k σ).card.choose cde.1.1.1 * (edgeQQ p q k σ).card.choose cde.1.2.1.1 *
            (edgePQ p q k σ).card.choose cde.1.2.2.1 : ℕ) : R) *
            (((Equiv.Perm.sign σ : ℤ) : R) * matchingProd M σ) := by
      intro cde
      simp_rw [pfaffian_block_partition_prod _ _ _ hM, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hcan : IsCanonicalMatching σ
      · simp only [hcan, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul]
        rw [rhs_triple_count hq_le_p hk _ _ _ _ _ σ hcan]
      · simp [hcan]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hcan := (Finset.mem_filter.1 hσ).2
    have hd := matching_edge_deg hq_le_p hk σ hcan
    have hcoef := hcoeff3d (edgePP p q k σ).card (by dsimp [rhsBoundC]; omega)
      (edgeQQ p q k σ).card (by dsimp [rhsBoundD]; omega)
      (edgePQ p q k σ).card (by dsimp [rhsBoundE]; omega)
    have hcast := congrArg (Int.cast (R := R)) hcoef
    rw [hcast]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul, ← mul_assoc]
    have hsum_triple : (∑ i : Fin (rhsBoundC + 1), ∑ j : Fin (rhsBoundD + 1),
        ∑ l : Fin (rhsBoundE + 1),
          (coeff3d i j l : R) * ((edgePP p q k σ).card.choose i.1 : R) *
            ((edgeQQ p q k σ).card.choose j.1 : R) *
            ((edgePQ p q k σ).card.choose l.1 : R) *
            ((Equiv.Perm.sign σ : ℤ) : R) * matchingProd M σ) =
        ∑ cde : Fin (rhsBoundC + 1) × Fin (rhsBoundD + 1) × Fin (rhsBoundE + 1),
          (coeff3d cde.1 cde.2.1 cde.2.2 : R) *
            ((edgePP p q k σ).card.choose cde.1.1 : R) *
            ((edgeQQ p q k σ).card.choose cde.2.1.1 : R) *
            ((edgePQ p q k σ).card.choose cde.2.2.1 : R) *
            ((Equiv.Perm.sign σ : ℤ) : R) * matchingProd M σ := by
      simp_rw [Fintype.sum_prod_type]
    rw [hsum_triple]
    have hprod_eq : (∑ cde : Fin (rhsBoundC + 1) × Fin (rhsBoundD + 1) × Fin (rhsBoundE + 1),
        (coeff3d cde.1 cde.2.1 cde.2.2 : R) *
          ((edgePP p q k σ).card.choose cde.1.1 : R) *
          ((edgeQQ p q k σ).card.choose cde.2.1.1 : R) *
          ((edgePQ p q k σ).card.choose cde.2.2.1 : R) *
          ((Equiv.Perm.sign σ : ℤ) : R) * matchingProd M σ) =
        ∑ cde ∈ validCDE p q k,
          (coeff3d cde.1 cde.2.1 cde.2.2 : R) *
            ((edgePP p q k σ).card.choose cde.1.1 : R) *
            ((edgeQQ p q k σ).card.choose cde.2.1.1 : R) *
            ((edgePQ p q k σ).card.choose cde.2.2.1 : R) *
            ((Equiv.Perm.sign σ : ℤ) : R) * matchingProd M σ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ (validCDE p q k)) fun cde _ hnot => ?_
      simp only [validCDE, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
        not_le] at hnot
      rcases hnot with h1 | h2
      · by_cases hc : (edgePP p q k σ).card < cde.1.1
        · simp [Nat.choose_eq_zero_of_lt hc]
        · have he : (edgePQ p q k σ).card < cde.2.2.1 := by omega
          simp [Nat.choose_eq_zero_of_lt he]
      · by_cases hd' : (edgeQQ p q k σ).card < cde.2.1.1
        · simp [Nat.choose_eq_zero_of_lt hd']
        · have he : (edgePQ p q k σ).card < cde.2.2.1 := by omega
          simp [Nat.choose_eq_zero_of_lt he]
    rw [← Finset.sum_attach (validCDE p q k)] at hprod_eq
    rw [hprod_eq]
    refine Finset.sum_congr rfl fun cde _ => ?_
    push_cast; ring
  rw [hL, hR]

/-- Extracted row decomposition for a single block-partition Pfaffian product `pfaffBlockProd`
on `genericSkewMatrix ℤ (2 * M)`, avoiding repeated `whnf` unfolding of `mkRhsPerm`. -/
private noncomputable def blockRows {M : ℕ} (hs : List ℕ) (hsum : hs.sum = M)
    (π : Equiv.Perm (Fin (2 * M))) : List (List (Fin (2 * M))) :=
  Classical.choose (pfaffBlockProd_eq_prod_pfaffList hs hsum π (genericSkewMatrix ℤ (2 * M)))

private theorem blockRows_len {M : ℕ} (hs : List ℕ) (hsum : hs.sum = M)
    (π : Equiv.Perm (Fin (2 * M))) :
    (blockRows hs hsum π).map List.length = hs.map (2 * ·) :=
  (Classical.choose_spec
    (pfaffBlockProd_eq_prod_pfaffList hs hsum π (genericSkewMatrix ℤ (2 * M)))).1

private theorem blockRows_eval {M : ℕ} (hs : List ℕ) (hsum : hs.sum = M)
    (π : Equiv.Perm (Fin (2 * M))) {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * M)) (Fin (2 * M)) R) (hA : IsAlternating A) :
    pfaffBlockProd hs hsum π A = ((blockRows hs hsum π).map (pfaffList A)).prod := by
  have hspec := (Classical.choose_spec
    (pfaffBlockProd_eq_prod_pfaffList hs hsum π (genericSkewMatrix ℤ (2 * M)))).2
  let ev : MvPolynomial (StrictUpper (2 * M)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun q : StrictUpper (2 * M) => A q.1.1 q.1.2)
  have hev_mat : (genericSkewMatrix ℤ (2 * M)).map ev = A := by
    simpa [ev, RingHom.mapMatrix_apply] using mapMatrix_eval_genericSkewMatrix hA
  have hval := congrArg ev hspec
  rw [← pfaffBlockProd_map ev hs hsum π, hev_mat, map_list_prod, List.map_map] at hval
  rw [hval]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  change ev (pfaffList (genericSkewMatrix ℤ (2 * M)) r) = pfaffList A r
  rw [← pfaffList_map ev, hev_mat]

private theorem twoRow_pfaffian_universal_identity_aux.{u} {p q k : ℕ}
    (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (coeff3d : Fin (k / 2 + 1) → Fin ((2 * q - k - 1) / 2 + 1) →
      Fin (min k (2 * q - k - 1) + 1) → ℤ)
    (huniv : ∀ {R : Type u} [CommRing R]
      (M : Matrix (Fin (2 * (p + q))) (Fin (2 * (p + q))) R), IsAlternating M →
      (∑ S ∈ (shuffleSplits p q k).attach,
        ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
          pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2) M) =
      ∑ cde ∈ (validCDE p q k).attach,
        (coeff3d cde.1.1 cde.1.2.1 cde.1.2.2 : R) *
          ∑ t ∈ (validTriples p q k cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1).attach,
            ((Equiv.Perm.sign (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
              (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) : ℤ) : R) *
            pfaffBlockProd (rhsHalfSizes p q cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1)
              (rhsHalfSizes_sum hq_le_p hk
                (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2)
              (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
                (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) M) :
    ∃ Lrhs : List (ℤ × List (List (Fin (2 * (p + q))))),
      (∀ item ∈ Lrhs,
        (∀ r ∈ item.2, r.length % 2 = 0) ∧
        (item.2.map List.length).headD 0 ≥ 2 * p + 2 ∧
        (item.2.map List.length).sum = 2 * (p + q)) ∧
      (∀ {R : Type u} [CommRing R] (M : Matrix (Fin (2 * (p + q))) (Fin (2 * (p + q))) R),
        IsAlternating M →
        (∑ S ∈ (shuffleSplits p q k).attach,
          ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
            pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2) M) =
        (Lrhs.map fun t => (t.1 : R) * (t.2.map (pfaffList M)).prod).sum) := by
  let Lrhs : List (ℤ × List (List (Fin (2 * (p + q))))) :=
    (validCDE p q k).attach.toList.flatMap fun cde =>
      (validTriples p q k cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1).attach.toList.map fun t =>
        (coeff3d cde.1.1 cde.1.2.1 cde.1.2.2 *
          ((Equiv.Perm.sign (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
            (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2) : ℤ)),
          blockRows (rhsHalfSizes p q cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1)
            (rhsHalfSizes_sum hq_le_p hk
              (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2)
            (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
              (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2))
  refine ⟨Lrhs, ?_, ?_⟩
  · intro item hitem
    simp only [Lrhs, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hitem
    obtain ⟨cde, _, t, _, rfl⟩ := hitem
    have hlen := blockRows_len (rhsHalfSizes p q cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1)
      (rhsHalfSizes_sum hq_le_p hk
        (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2)
      (mkRhsPerm p q k hq_le_p hk cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1
        (Finset.mem_filter.1 cde.2).2.1 (Finset.mem_filter.1 cde.2).2.2 t.1 t.2)
    have hce := (Finset.mem_filter.1 cde.2).2.1
    have hde := (Finset.mem_filter.1 cde.2).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have : r.length ∈ (rhsHalfSizes p q cde.1.1.1 cde.1.2.1.1 cde.1.2.2.1).map (2 * ·) := by
        rw [← hlen]; exact List.mem_map_of_mem hr
      obtain ⟨h, _, hh⟩ := List.mem_map.1 this
      omega
    · dsimp only
      rw [hlen]
      simp only [rhsHalfSizes_def, List.map_cons, List.headD_cons]
      omega
    · dsimp only
      rw [hlen, List.sum_map_mul_left, List.map_id', rhsHalfSizes_sum hq_le_p hk hce hde]
  · intro R _ M hM
    have hsum_toList : ∀ {α : Type} (s : Finset α) (f : α → R),
        ∑ x ∈ s, f x = (s.toList.map f).sum := fun s f => by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    have hsum_flatMap : ∀ {α : Type} (l : List α) (f : α → List R),
        (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
      intro α l f
      induction l with
      | nil => simp
      | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
    rw [huniv M hM]
    refine (hsum_toList _ _).trans ?_
    simp only [Lrhs, List.map_flatMap, hsum_flatMap, List.map_map]
    congr 1
    refine List.map_congr_left fun cde _ => ?_
    rw [Finset.mul_sum]
    refine (hsum_toList _ _).trans ?_
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    rw [← blockRows_eval _ _ _ M hM, Int.cast_mul, mul_assoc]

/-- Universal two-row Pfaffian shuffle identity over every commutative ring `R`:
the signed shuffle sum over `S ∈ shuffleSplits p q k` equals an integer linear combination
of products of Pfaffians whose row lengths are all even, sum to `2(p + q)`, and whose first
row has length at least `2p + 2`. -/
theorem twoRow_pfaffian_universal_identity.{u} {p q k : ℕ} (hq_le_p : q ≤ p) (hk : k < 2 * q) :
    ∃ Lrhs : List (ℤ × List (List (Fin (2 * (p + q))))),
      (∀ item ∈ Lrhs,
        (∀ r ∈ item.2, r.length % 2 = 0) ∧
        (item.2.map List.length).headD 0 ≥ 2 * p + 2 ∧
        (item.2.map List.length).sum = 2 * (p + q)) ∧
      (∀ {R : Type u} [CommRing R] (M : Matrix (Fin (2 * (p + q))) (Fin (2 * (p + q))) R),
        IsAlternating M →
        (∑ S ∈ (shuffleSplits p q k).attach,
          ((Equiv.Perm.sign (mkSplitPerm p q k hq_le_p hk S.1 S.2) : ℤ) : R) *
            pfaffBlockProd [p, q] (by simp) (mkSplitPerm p q k hq_le_p hk S.1 S.2) M) =
        (Lrhs.map fun t => (t.1 : R) * (t.2.map (pfaffList M)).prod).sum) := by
  obtain ⟨coeff3d, huniv⟩ := twoRow_pfaffian_universal_sum.{u} hq_le_p hk
  exact twoRow_pfaffian_universal_identity_aux.{u} hq_le_p hk coeff3d huniv

end Papers.arxiv_2112_00792
