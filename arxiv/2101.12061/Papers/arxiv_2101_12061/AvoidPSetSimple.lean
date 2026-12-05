module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12061.AvoidLambdaDefs

/-!
# Section 2.2 (Part 1): Simple Permutations Avoiding $\mathcal{P}$

Formalization of Lemma 2.5 (`\label{Av1(P):simple}`) and its `perm1` erratum from Yap, Wehlau,
and Zaguia, *Permutations Avoiding Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`),
via 5×5 lattice-matrix block elimination on $L_{3142}(\pi)$ under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Lemma 2.5: Simple Permutations Avoiding $\mathcal{P}$ -/

/-- Erratum for Lemma 2.5 (`\label{Av1(P):simple}`): `perm1` is simple (`isSimplePerm_perm1`)
and avoids `basisP`, though the literal list `{12, 21, 3142, 41352}` omits it. -/
theorem erratum_lem2_5_perm1 :
    perm1.IsSimplePerm ∧ perm1.AvoidsFinset basisP ∧
      perm1 ≠ perm12 ∧ perm1 ≠ perm21 ∧ perm1 ≠ perm3142 ∧ perm1 ≠ perm41352 :=
  ⟨isSimplePerm_perm1, avoidsFinset_of_size_lt (fun σ hσ ↦ by
    rw [mem_basisP_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
    by decide, by decide, by decide, by decide⟩

private lemma fin4_eq_cases {n : ℕ} (hn : n = 4) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ ∨ s = ⟨3, by omega⟩ := by
  have hs := Nat.lt_of_lt_of_eq s.isLt hn
  rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private lemma fin5_eq_cases {n : ℕ} (hn : n = 5) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ ∨
      s = ⟨3, by omega⟩ ∨ s = ⟨4, by omega⟩ := by
  have hs := Nat.lt_of_lt_of_eq s.isLt hn
  rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 ∨ s.val = 4) with
    h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))

private lemma isInterval_of_perm_iff {π : PatternPerm} {a b c d : Fin π.size}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hiff : ∀ x : Fin π.size, (a ≤ x ∧ x ≤ b) ↔ (c ≤ π.perm x ∧ π.perm x ≤ d)) :
    π.IsInterval a b := by
  rw [isInterval_iff]
  refine ⟨hab, c, d, hcd, ?_⟩
  ext v; simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (hiff x).mp hx
  · intro hv
    exact ⟨π.perm.symm v, (hiff _).mpr (by simpa using hv), Equiv.apply_symm_apply _ _⟩

private lemma emb3142_vals {π : PatternPerm} (e : PatternEmbedding perm3142 π) :
    e ⟨0, by decide⟩ < e ⟨1, by decide⟩ ∧ e ⟨1, by decide⟩ < e ⟨2, by decide⟩ ∧
      e ⟨2, by decide⟩ < e ⟨3, by decide⟩ ∧
      π.perm (e ⟨1, by decide⟩) < π.perm (e ⟨3, by decide⟩) ∧
      π.perm (e ⟨3, by decide⟩) < π.perm (e ⟨0, by decide⟩) ∧
      π.perm (e ⟨0, by decide⟩) < π.perm (e ⟨2, by decide⟩) :=
  ⟨e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide),
    (e.perm_apply_lt_iff ⟨1, by decide⟩ ⟨3, by decide⟩).mpr (by decide),
    (e.perm_apply_lt_iff ⟨3, by decide⟩ ⟨0, by decide⟩).mpr (by decide),
    (e.perm_apply_lt_iff ⟨0, by decide⟩ ⟨2, by decide⟩).mpr (by decide)⟩

private lemma blockCols3142_iff {π : PatternPerm} (e : PatternEmbedding perm3142 π)
    (c : Fin π.size) :
    (c ∈ blockCols e ⟨0, by decide⟩ ↔ c < e ⟨0, by decide⟩) ∧
    (c ∈ blockCols e ⟨1, by decide⟩ ↔ e ⟨0, by decide⟩ < c ∧ c < e ⟨1, by decide⟩) ∧
    (c ∈ blockCols e ⟨2, by decide⟩ ↔ e ⟨1, by decide⟩ < c ∧ c < e ⟨2, by decide⟩) ∧
    (c ∈ blockCols e ⟨3, by decide⟩ ↔ e ⟨2, by decide⟩ < c ∧ c < e ⟨3, by decide⟩) ∧
    (c ∈ blockCols e ⟨4, by decide⟩ ↔ e ⟨3, by decide⟩ < c) := by
  refine ⟨mem_blockCols_zero_iff e c, ?_, ?_, ?_, ?_⟩
  · exact mem_blockCols_mid_iff e (t := 1) (by decide) (by decide) c
  · exact mem_blockCols_mid_iff e (t := 2) (by decide) (by decide) c
  · exact mem_blockCols_mid_iff e (t := 3) (by decide) (by decide) c
  · simpa [show (⟨4, by decide⟩ : Fin (perm3142.size + 1)) = Fin.last perm3142.size from
      Fin.ext rfl] using mem_blockCols_last_iff e c

private lemma blockVals3142_iff {π : PatternPerm} (e : PatternEmbedding perm3142 π)
    (v : Fin π.size) :
    (v ∈ blockVals e ⟨0, by decide⟩ ↔ π.perm (e ⟨2, by decide⟩) < v) ∧
    (v ∈ blockVals e ⟨1, by decide⟩ ↔
      π.perm (e ⟨0, by decide⟩) < v ∧ v < π.perm (e ⟨2, by decide⟩)) ∧
    (v ∈ blockVals e ⟨2, by decide⟩ ↔
      π.perm (e ⟨3, by decide⟩) < v ∧ v < π.perm (e ⟨0, by decide⟩)) ∧
    (v ∈ blockVals e ⟨3, by decide⟩ ↔
      π.perm (e ⟨1, by decide⟩) < v ∧ v < π.perm (e ⟨3, by decide⟩)) ∧
    (v ∈ blockVals e ⟨4, by decide⟩ ↔ v < π.perm (e ⟨1, by decide⟩)) := by
  have vp0 : valPoint e ⟨0, by decide⟩ = π.perm (e ⟨1, by decide⟩) := by
    rw [valPoint_def, show perm3142.perm.symm ⟨0, by decide⟩ = ⟨1, by decide⟩ from by decide]
  have vp1 : valPoint e ⟨1, by decide⟩ = π.perm (e ⟨3, by decide⟩) := by
    rw [valPoint_def, show perm3142.perm.symm ⟨1, by decide⟩ = ⟨3, by decide⟩ from by decide]
  have vp2 : valPoint e ⟨2, by decide⟩ = π.perm (e ⟨0, by decide⟩) := by
    rw [valPoint_def, show perm3142.perm.symm ⟨2, by decide⟩ = ⟨0, by decide⟩ from by decide]
  have vp3 : valPoint e ⟨3, by decide⟩ = π.perm (e ⟨2, by decide⟩) := by
    rw [valPoint_def, show perm3142.perm.symm ⟨3, by decide⟩ = ⟨2, by decide⟩ from by decide]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 := mem_blockVals_zero_iff e v
    rwa [show (⟨perm3142.size - 1, Nat.sub_lt perm3142.size_pos Nat.one_pos⟩ :
        Fin perm3142.size) = ⟨3, by decide⟩ from Fin.ext rfl, vp3] at h0
  · have h1 := mem_blockVals_mid_iff e (s := 1) (by decide) (by decide) v
    rwa [show (⟨perm3142.size - 1 - 1, by decide⟩ : Fin perm3142.size) = ⟨2, by decide⟩ from
        Fin.ext rfl,
      show (⟨perm3142.size - 1, by decide⟩ : Fin perm3142.size) = ⟨3, by decide⟩ from Fin.ext rfl,
      vp2, vp3] at h1
  · have h2 := mem_blockVals_mid_iff e (s := 2) (by decide) (by decide) v
    rwa [show (⟨perm3142.size - 2 - 1, by decide⟩ : Fin perm3142.size) = ⟨1, by decide⟩ from
        Fin.ext rfl,
      show (⟨perm3142.size - 2, by decide⟩ : Fin perm3142.size) = ⟨2, by decide⟩ from Fin.ext rfl,
      vp1, vp2] at h2
  · have h3 := mem_blockVals_mid_iff e (s := 3) (by decide) (by decide) v
    rwa [show (⟨perm3142.size - 3 - 1, by decide⟩ : Fin perm3142.size) = ⟨0, by decide⟩ from
        Fin.ext rfl,
      show (⟨perm3142.size - 3, by decide⟩ : Fin perm3142.size) = ⟨1, by decide⟩ from Fin.ext rfl,
      vp0, vp1] at h3
  · have h4 := mem_blockVals_last_iff e v
    rwa [show (Fin.last perm3142.size : Fin (perm3142.size + 1)) = ⟨4, by decide⟩ from Fin.ext rfl,
      vp0] at h4

private lemma classify3142_col {π : PatternPerm} (e : PatternEmbedding perm3142 π)
    (c : Fin π.size) :
    c = e ⟨0, by decide⟩ ∨ c = e ⟨1, by decide⟩ ∨ c = e ⟨2, by decide⟩ ∨
      c = e ⟨3, by decide⟩ ∨ ∃ s t : Fin (perm3142.size + 1), BlockPointMem e s t c := by
  rcases exists_mem_img_or_blockCols e c with hc | ⟨t, ht, _⟩
  · rcases PatternEmbedding.mem_img.mp hc with ⟨k, rfl⟩
    rcases fin4_eq_cases size_perm3142 k with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rcases exists_valPoint_or_blockVals e (π.perm c) with ⟨k, hk⟩ | ⟨s, hs, _⟩
    · rw [valPoint_def] at hk
      have heq : e (perm3142.perm.symm k) = c := π.perm.injective hk
      rcases fin4_eq_cases size_perm3142 k with rfl | rfl | rfl | rfl
      · rw [show perm3142.perm.symm ⟨0, by decide⟩ = ⟨1, by decide⟩ from by decide] at heq
        exact Or.inr (Or.inl heq.symm)
      · rw [show perm3142.perm.symm ⟨1, by decide⟩ = ⟨3, by decide⟩ from by decide] at heq
        exact Or.inr (Or.inr (Or.inr (Or.inl heq.symm)))
      · rw [show perm3142.perm.symm ⟨2, by decide⟩ = ⟨0, by decide⟩ from by decide] at heq
        exact Or.inl heq.symm
      · rw [show perm3142.perm.symm ⟨3, by decide⟩ = ⟨2, by decide⟩ from by decide] at heq
        exact Or.inr (Or.inr (Or.inl heq.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, t, (blockPointMem_iff e s t c).mpr ⟨ht, hs⟩⟩)))

private lemma blockCol3142_zero_of_lt {π : PatternPerm} (e : PatternEmbedding perm3142 π)
    {s t : Fin (perm3142.size + 1)} {x : Fin π.size}
    (hx : x < e ⟨0, by decide⟩) (hst : BlockPointMem e s t x) : t = ⟨0, by decide⟩ := by
  have hcol := blockCols3142_iff e x
  have hc := ((blockPointMem_iff e s t x).mp hst).1
  rcases emb3142_vals e with ⟨he01, he12, he23, _⟩
  rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (lt_trans (hcol.2.1.mp hc).1 hx) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he01 (hcol.2.2.1.mp hc).1) hx) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he01 (lt_trans he12 (hcol.2.2.2.1.mp hc).1)) hx)
      (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he01 (lt_trans he12 (lt_trans he23 (hcol.2.2.2.2.mp hc)))) hx)
      (lt_irrefl _)

private lemma blockCol3142_one_of_between {π : PatternPerm} (e : PatternEmbedding perm3142 π)
    {s t : Fin (perm3142.size + 1)} {x : Fin π.size}
    (hx0 : e ⟨0, by decide⟩ < x) (hx1 : x < e ⟨1, by decide⟩) (hst : BlockPointMem e s t x) :
    t = ⟨1, by decide⟩ := by
  have hcol := blockCols3142_iff e x
  have hc := ((blockPointMem_iff e s t x).mp hst).1
  rcases emb3142_vals e with ⟨_, he12, he23, _⟩
  rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
  · exact absurd (lt_trans hx0 (hcol.1.mp hc)) (lt_irrefl _)
  · rfl
  · exact absurd (lt_trans (hcol.2.2.1.mp hc).1 hx1) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he12 (hcol.2.2.2.1.mp hc).1) hx1) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he12 (lt_trans he23 (hcol.2.2.2.2.mp hc))) hx1) (lt_irrefl _)

private lemma blockCol3142_two_of_between {π : PatternPerm} (e : PatternEmbedding perm3142 π)
    {s t : Fin (perm3142.size + 1)} {x : Fin π.size}
    (hx1 : e ⟨1, by decide⟩ < x) (hx2 : x < e ⟨2, by decide⟩) (hst : BlockPointMem e s t x) :
    t = ⟨2, by decide⟩ := by
  have hcol := blockCols3142_iff e x
  have hc := ((blockPointMem_iff e s t x).mp hst).1
  rcases emb3142_vals e with ⟨he01, he12, he23, _⟩
  rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
  · exact absurd (lt_trans he01 (lt_trans hx1 (hcol.1.mp hc))) (lt_irrefl _)
  · exact absurd (lt_trans hx1 (hcol.2.1.mp hc).2) (lt_irrefl _)
  · rfl
  · exact absurd (lt_trans (hcol.2.2.2.1.mp hc).1 hx2) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he23 (hcol.2.2.2.2.mp hc)) hx2) (lt_irrefl _)

private lemma blockCol3142_three_of_between {π : PatternPerm} (e : PatternEmbedding perm3142 π)
    {s t : Fin (perm3142.size + 1)} {x : Fin π.size}
    (hx2 : e ⟨2, by decide⟩ < x) (hx3 : x < e ⟨3, by decide⟩) (hst : BlockPointMem e s t x) :
    t = ⟨3, by decide⟩ := by
  have hcol := blockCols3142_iff e x
  have hc := ((blockPointMem_iff e s t x).mp hst).1
  rcases emb3142_vals e with ⟨he01, he12, _, _⟩
  rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
  · exact absurd (lt_trans (lt_trans he01 he12) (lt_trans hx2 (hcol.1.mp hc))) (lt_irrefl _)
  · exact absurd (lt_trans he12 (lt_trans hx2 (hcol.2.1.mp hc).2)) (lt_irrefl _)
  · exact absurd (lt_trans hx2 (hcol.2.2.1.mp hc).2) (lt_irrefl _)
  · rfl
  · exact absurd (lt_trans (hcol.2.2.2.2.mp hc) hx3) (lt_irrefl _)

private lemma blockCol3142_four_of_gt {π : PatternPerm} (e : PatternEmbedding perm3142 π)
    {s t : Fin (perm3142.size + 1)} {x : Fin π.size}
    (hx : e ⟨3, by decide⟩ < x) (hst : BlockPointMem e s t x) : t = ⟨4, by decide⟩ := by
  have hcol := blockCols3142_iff e x
  have hc := ((blockPointMem_iff e s t x).mp hst).1
  rcases emb3142_vals e with ⟨he01, he12, he23, _⟩
  rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
  · exact absurd (lt_trans (lt_trans he01 (lt_trans he12 he23))
      (lt_trans hx (hcol.1.mp hc))) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he12 he23) (lt_trans hx (hcol.2.1.mp hc).2)) (lt_irrefl _)
  · exact absurd (lt_trans he23 (lt_trans hx (hcol.2.2.1.mp hc).2)) (lt_irrefl _)
  · exact absurd (lt_trans hx (hcol.2.2.2.1.mp hc).2) (lt_irrefl _)
  · rfl

private lemma max_lt_max_of_left {α : Type*} [LinearOrder α] {a b c d : α}
    (hac : a < c) (hbc : b < c) : max a b < max c d :=
  lt_of_lt_of_le (max_lt hac hbc) (le_max_left c d)

private lemma max_lt_max_of_right {α : Type*} [LinearOrder α] {a b c d : α}
    (had : a < d) (hbd : b < d) : max a b < max c d :=
  lt_of_lt_of_le (max_lt had hbd) (le_max_right c d)

private lemma min_lt_min_of_left {α : Type*} [LinearOrder α] {a b c d : α}
    (hac : a < c) (had : a < d) : min a b < min c d :=
  lt_of_le_of_lt (min_le_left a b) (lt_min hac had)

private lemma min_lt_min_of_right {α : Type*} [LinearOrder α] {a b c d : α}
    (hbc : b < c) (hbd : b < d) : min a b < min c d :=
  lt_of_le_of_lt (min_le_right a b) (lt_min hbc hbd)

private lemma elim_omitted_3142 {π : PatternPerm} (hπ : π.AvoidsFinset basisP)
    (e : PatternEmbedding perm3142 π) (s t : Fin (perm3142.size + 1))
    (hnot : ¬ ((s.val = 4 ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (s.val = 0 ∧ (t.val = 3 ∨ t.val = 4)) ∨
        (t.val = 2 ∧ (s.val = 1 ∨ s.val = 2 ∨ s.val = 3)))) :
    ∀ c : Fin π.size, ¬ BlockPointMem e s t c := by
  intro c hpt
  rw [blockPointMem_iff] at hpt
  rcases emb3142_vals e with ⟨he01, he12, he23, hv13, hv30, hv02⟩
  have hcol := blockCols3142_iff e c
  have hval := blockVals3142_iff e (π.perm c)
  rw [avoidsFinset_basisP_iff] at hπ
  let e0 := e ⟨0, by decide⟩; let e1 := e ⟨1, by decide⟩
  let e2 := e ⟨2, by decide⟩; let e3 := e ⟨3, by decide⟩
  rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
  · have hc0 := hcol.1.mp hpt.1
    rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
    · have hv := hval.1.mp hpt.2
      exact hπ c e0 e1 e2 hc0 he01 he12
        ⟨max_lt_max_of_left (lt_trans (lt_trans hv13 hv30) (lt_trans hv02 hv)) hv,
          min_lt_min_of_left (lt_trans (lt_trans hv13 hv30) (lt_trans hv02 hv))
            (lt_trans hv13 hv30)⟩
    · have hv := hval.2.1.mp hpt.2
      exact hπ c e0 e1 e3 hc0 he01 (lt_trans he12 he23)
        ⟨max_lt_max_of_left (lt_trans (lt_trans hv13 hv30) hv.1) (lt_trans hv30 hv.1),
          min_lt_min_of_left (lt_trans (lt_trans hv13 hv30) hv.1) (lt_trans hv13 hv30)⟩
    · have hv := hval.2.2.1.mp hpt.2
      exact hπ c e0 e1 e3 hc0 he01 (lt_trans he12 he23)
        ⟨max_lt_max_of_right (lt_trans hv13 hv30) hv30,
          min_lt_min_of_left (lt_trans hv13 hv.1) (lt_trans hv13 hv30)⟩
    · have hv := hval.2.2.2.1.mp hpt.2
      exact hπ c e0 e1 e3 hc0 he01 (lt_trans he12 he23)
        ⟨max_lt_max_of_right (lt_trans hv13 hv30) hv30,
          min_lt_min_of_left hv.1 (lt_trans hv13 hv30)⟩
    · exact absurd (Or.inl ⟨rfl, Or.inl rfl⟩) hnot
  · have hc1 := hcol.2.1.mp hpt.1
    rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
    · have hv := hval.1.mp hpt.2
      exact hπ e0 c e1 e2 hc1.1 hc1.2 he12
        ⟨max_lt_max_of_right (lt_trans (lt_trans hv13 hv30) (lt_trans hv02 hv)) hv,
          min_lt_min_of_left (lt_trans hv13 hv30)
            (lt_trans (lt_trans hv13 hv30) (lt_trans hv02 hv))⟩
    · have hv := hval.2.1.mp hpt.2
      exact hπ e0 c e1 e3 hc1.1 hc1.2 (lt_trans he12 he23)
        ⟨max_lt_max_of_right (lt_trans (lt_trans hv13 hv30) hv.1) (lt_trans hv30 hv.1),
          min_lt_min_of_left (lt_trans hv13 hv30) (lt_trans (lt_trans hv13 hv30) hv.1)⟩
    · have hv := hval.2.2.1.mp hpt.2
      exact hπ e0 c e1 e3 hc1.1 hc1.2 (lt_trans he12 he23)
        ⟨max_lt_max_of_left (lt_trans hv13 hv30) hv30,
          min_lt_min_of_left (lt_trans hv13 hv30) (lt_trans hv13 hv.1)⟩
    · have hv := hval.2.2.2.1.mp hpt.2
      exact hπ e0 c e1 e3 hc1.1 hc1.2 (lt_trans he12 he23)
        ⟨max_lt_max_of_left (lt_trans hv13 hv30) hv30,
          min_lt_min_of_left (lt_trans hv13 hv30) hv.1⟩
    · exact absurd (Or.inl ⟨rfl, Or.inr rfl⟩) hnot
  · have hc2 := hcol.2.2.1.mp hpt.1
    rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
    · have hv := hval.1.mp hpt.2
      exact hπ e0 c e2 e3 (lt_trans he01 hc2.1) hc2.2 he23
        ⟨max_lt_max_of_right hv (lt_trans (lt_trans hv30 hv02) hv),
          min_lt_min_of_right hv30 (lt_trans hv30 (lt_trans hv02 hv))⟩
    · exact absurd (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)) hnot
    · exact absurd (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)) hnot
    · exact absurd (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)) hnot
    · have hv := hval.2.2.2.2.mp hpt.2
      exact hπ e0 e1 c e3 he01 hc2.1 (lt_trans hc2.2 he23)
        ⟨max_lt_max_of_left (lt_trans (lt_trans hv hv13) hv30) hv30,
          min_lt_min_of_left (lt_trans (lt_trans hv hv13) hv30) hv⟩
  · have hc3 := hcol.2.2.2.1.mp hpt.1
    rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
    · exact absurd (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) hnot
    · have hv := hval.2.1.mp hpt.2
      exact hπ e0 e2 c e3 (lt_trans he01 he12) hc3.1 hc3.2
        ⟨max_lt_max_of_right hv.2 (lt_trans hv30 hv02),
          min_lt_min_of_right hv30 (lt_trans hv30 hv02)⟩
    · have hv := hval.2.2.1.mp hpt.2
      exact hπ e0 e2 c e3 (lt_trans he01 he12) hc3.1 hc3.2
        ⟨max_lt_max_of_right (lt_trans hv.2 hv02) (lt_trans hv30 hv02),
          min_lt_min_of_right hv30 (lt_trans hv30 hv02)⟩
    · have hv := hval.2.2.2.1.mp hpt.2
      exact hπ e0 e2 c e3 (lt_trans he01 he12) hc3.1 hc3.2
        ⟨max_lt_max_of_right (lt_trans (lt_trans hv.2 hv30) hv02) (lt_trans hv30 hv02),
          min_lt_min_of_left (lt_trans hv.2 hv30) (lt_trans hv.2 (lt_trans hv30 hv02))⟩
    · have hv := hval.2.2.2.2.mp hpt.2
      exact hπ e0 e2 c e3 (lt_trans he01 he12) hc3.1 hc3.2
        ⟨max_lt_max_of_right (lt_trans (lt_trans (lt_trans hv hv13) hv30) hv02)
            (lt_trans hv30 hv02),
          min_lt_min_of_left (lt_trans (lt_trans hv hv13) hv30)
            (lt_trans (lt_trans (lt_trans hv hv13) hv30) hv02)⟩
  · have hc4 := hcol.2.2.2.2.mp hpt.1
    rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
    · exact absurd (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)) hnot
    · have hv := hval.2.1.mp hpt.2
      exact hπ e0 e2 e3 c (lt_trans he01 he12) he23 hc4
        ⟨max_lt_max_of_right (lt_trans hv30 hv02) hv.2,
          min_lt_min_of_left hv30 (lt_trans hv30 hv02)⟩
    · have hv := hval.2.2.1.mp hpt.2
      exact hπ e0 e2 e3 c (lt_trans he01 he12) he23 hc4
        ⟨max_lt_max_of_right (lt_trans hv30 hv02) (lt_trans hv.2 hv02),
          min_lt_min_of_left hv30 (lt_trans hv30 hv02)⟩
    · have hv := hval.2.2.2.1.mp hpt.2
      exact hπ e0 e2 e3 c (lt_trans he01 he12) he23 hc4
        ⟨max_lt_max_of_right (lt_trans hv30 hv02) (lt_trans (lt_trans hv.2 hv30) hv02),
          min_lt_min_of_right (lt_trans hv.2 hv30) (lt_trans hv.2 (lt_trans hv30 hv02))⟩
    · have hv := hval.2.2.2.2.mp hpt.2
      exact hπ e0 e2 e3 c (lt_trans he01 he12) he23 hc4
        ⟨max_lt_max_of_right (lt_trans hv30 hv02)
            (lt_trans (lt_trans (lt_trans hv hv13) hv30) hv02),
          min_lt_min_of_right (lt_trans (lt_trans hv hv13) hv30)
            (lt_trans (lt_trans (lt_trans hv hv13) hv30) hv02)⟩

private lemma simple_3142_avoiding_basisP_eq {π : PatternPerm} (hsimp : π.IsSimplePerm)
    (hπ : π.AvoidsFinset basisP) (e : PatternEmbedding perm3142 π) :
    π = perm3142 ∨ π = perm41352 := by
  have helim := elim_omitted_3142 hπ e
  rcases emb3142_vals e with ⟨he01, he12, he23, hv13, hv30, hv02⟩
  have hcol := blockCols3142_iff e
  have hval := blockVals3142_iff e
  have h4 : 4 ≤ π.size := by
    have := e.card_img; have hle := Finset.card_le_univ e.img
    simp only [Fintype.card_fin, size_perm3142] at hle this; omega
  have hsum := hsimp.isSumIrreducible (by omega)
  rw [isSumIrreducible_iff] at hsum
  have hbas := (avoidsFinset_basisP_iff π).mp hπ
  have hsimp_int := (isSimplePerm_iff π).mp hsimp
  let e0 := e ⟨0, by decide⟩; let e1 := e ⟨1, by decide⟩
  let e2 := e ⟨2, by decide⟩; let e3 := e ⟨3, by decide⟩
  -- (a) α_{52} = (4, 1) is trivial
  have h41 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨4, by decide⟩ ⟨1, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    have hinf : ∀ c₁ c₂ : Fin π.size, BlockPointMem e ⟨4, by decide⟩ ⟨0, by decide⟩ c₁ →
        BlockPointMem e ⟨4, by decide⟩ ⟨1, by decide⟩ c₂ → π.perm c₁ < π.perm c₂ := by
      intro c₁ c₂ h₁ h₂
      have h1m := (blockPointMem_iff _ _ _ _).mp h₁
      have h2m := (blockPointMem_iff _ _ _ _).mp h₂
      have h1c := (hcol c₁).1.mp h1m.1
      have h2c := (hcol c₂).2.1.mp h2m.1
      have h1v := (hval (π.perm c₁)).2.2.2.2.mp h1m.2
      have h2v := (hval (π.perm c₂)).2.2.2.2.mp h2m.2
      rcases lt_trichotomy (π.perm c₁) (π.perm c₂) with hlt | heq | hgt
      · exact hlt
      · have hcc := π.perm.injective heq; subst hcc
        exact absurd (lt_trans h1c h2c.1) (lt_irrefl _)
      · exact absurd ⟨max_lt_max_of_right (lt_trans h2v (lt_trans hv13 hv30)) (lt_trans hv13 hv30),
            min_lt_min_of_left hgt (lt_trans h2v (lt_trans hv13 hv30))⟩
          (hbas c₁ e0 c₂ e1 h1c h2c.1 h2c.2)
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨4, by decide⟩ ⟨1, by decide⟩ c)
    let Sv := S.image π.perm
    have hSv : Sv.Nonempty := ⟨π.perm c0, Finset.mem_image.mpr
      ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, rfl⟩⟩
    let clo := Sv.min' hSv
    rcases Finset.mem_image.mp (Sv.min'_mem hSv) with ⟨cmin, hcmin_S, hclo_eq⟩
    have hcmin : BlockPointMem e ⟨4, by decide⟩ ⟨1, by decide⟩ cmin :=
      (Finset.mem_filter.mp hcmin_S).2
    have hcmin_v : π.perm cmin < π.perm e1 :=
      (hval (π.perm cmin)).2.2.2.2.mp ((blockPointMem_iff _ _ _ _).mp hcmin).2
    have hc0_col := (hcol c0).2.1.mp ((blockPointMem_iff _ _ _ _).mp hc0).1
    let a : Fin π.size := ⟨e0.val + 1, by
      have := Fin.lt_def.mp hc0_col.1; have := Fin.lt_def.mp hc0_col.2; omega⟩
    have ha_le : a ≤ e1 := Fin.le_def.mpr (Fin.lt_def.mp he01)
    have hint : π.IsInterval a e1 := by
      refine isInterval_of_perm_iff ha_le (hclo_eq ▸ le_of_lt hcmin_v) (fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨hx1, hx2⟩
        rcases lt_or_eq_of_le hx2 with hxe | rfl
        · have hx_gt : e0 < x := Fin.lt_def.mpr
            (by have := Fin.le_def.mp hx1; dsimp [a] at *; omega)
          rcases classify3142_col e x with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
          · exact absurd hx_gt (lt_irrefl _)
          · exact absurd hxe (lt_irrefl _)
          · exact absurd (lt_trans hxe he12) (lt_irrefl _)
          · exact absurd (lt_trans hxe (lt_trans he12 he23)) (lt_irrefl _)
          · obtain rfl := blockCol3142_one_of_between e hx_gt hxe hst
            rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
            · exact absurd hst (helim ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x)
            · exact absurd hst (helim ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) x)
            · exact absurd hst (helim ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) x)
            · exact absurd hst (helim ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) x)
            · have hxv := (hval (π.perm x)).2.2.2.2.mp ((blockPointMem_iff _ _ _ _).mp hst).2
              exact ⟨Sv.min'_le (π.perm x) (Finset.mem_image.mpr
                ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, rfl⟩), le_of_lt hxv⟩
        · exact ⟨hclo_eq ▸ le_of_lt hcmin_v, le_rfl⟩
      · rintro ⟨hv1, hv2⟩
        rcases lt_or_eq_of_le hv2 with hve1 | hve1
        · have hv_mem : π.perm x ∈ blockVals e ⟨4, by decide⟩ :=
            (hval (π.perm x)).2.2.2.2.mpr hve1
          have hx_col : x ∈ blockCols e ⟨1, by decide⟩ := by
            rcases exists_mem_img_or_blockCols e x with himg | ⟨t, ht, _⟩
            · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
              rcases fin4_eq_cases size_perm3142 k with rfl | rfl | rfl | rfl
              · exact absurd (lt_trans (lt_trans hv13 hv30) hve1) (lt_irrefl _)
              · exact absurd hve1 (lt_irrefl _)
              · exact absurd (lt_trans (lt_trans hv13 (lt_trans hv30 hv02)) hve1) (lt_irrefl _)
              · exact absurd (lt_trans hv13 hve1) (lt_irrefl _)
            · rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
              · have hmem40 : BlockPointMem e ⟨4, by decide⟩ ⟨0, by decide⟩ x :=
                  (blockPointMem_iff _ _ _ _).mpr ⟨ht, hv_mem⟩
                exact absurd (lt_of_lt_of_le (hinf x cmin hmem40 hcmin) (hclo_eq ▸ hv1))
                  (lt_irrefl _)
              · exact ht
              · exact absurd ((blockPointMem_iff e ⟨4, by decide⟩ ⟨2, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨4, by decide⟩ ⟨3, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨4, by decide⟩ ⟨4, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨4, by decide⟩ ⟨4, by decide⟩ (by decide) x)
          have hxc := (hcol x).2.1.mp hx_col
          exact ⟨Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hxc.1)), le_of_lt hxc.2⟩
        · exact (π.perm.injective hve1).symm ▸ ⟨ha_le, le_rfl⟩
    rcases hsimp_int a e1 hint with heq | ⟨ha0, _⟩
    · have : a.val < e1.val := by
        have := Fin.lt_def.mp hc0_col.1; have := Fin.lt_def.mp hc0_col.2; dsimp [a]; omega
      exact this.ne (congrArg Fin.val heq)
    · dsimp [a] at ha0; omega
  -- (b) α_{51} = (4, 0) is trivial
  have h40 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨4, by decide⟩ ⟨0, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨4, by decide⟩ ⟨0, by decide⟩ c)
    let cmax := S.max' ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    have hcmax : BlockPointMem e ⟨4, by decide⟩ ⟨0, by decide⟩ cmax :=
      (Finset.mem_filter.mp (S.max'_mem _)).2
    have hcm := (hcol cmax).1.mp ((blockPointMem_iff _ _ _ _).mp hcmax).1
    refine hsum ((isSumReducible_iff π).mpr ⟨cmax.val + 1, Nat.succ_pos _,
      by have := Fin.lt_def.mp hcm; have := e0.isLt; omega, fun i j hi hj ↦ ?_⟩)
    have hi_le : i ≤ cmax := Fin.le_def.mpr (by omega)
    have hcmax_lt : cmax < j := Fin.lt_def.mpr (by omega)
    have hi_lt : i < e0 := lt_of_le_of_lt hi_le hcm
    have hi_40 : BlockPointMem e ⟨4, by decide⟩ ⟨0, by decide⟩ i := by
      rcases classify3142_col e i with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
      · exact absurd hi_lt (lt_irrefl _)
      · exact absurd (lt_trans hi_lt he01) (lt_irrefl _)
      · exact absurd (lt_trans hi_lt (lt_trans he01 he12)) (lt_irrefl _)
      · exact absurd (lt_trans hi_lt (lt_trans he01 (lt_trans he12 he23))) (lt_irrefl _)
      · obtain rfl := blockCol3142_zero_of_lt e hi_lt hst
        rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
        · exact absurd hst (helim ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) i)
        · exact absurd hst (helim ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) i)
        · exact absurd hst (helim ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) i)
        · exact absurd hst (helim ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) i)
        · exact hst
    have hi_v : π.perm i < π.perm e1 :=
      (hval (π.perm i)).2.2.2.2.mp ((blockPointMem_iff _ _ _ _).mp hi_40).2
    refine lt_of_lt_of_le hi_v ?_
    rcases classify3142_col e j with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
    · exact le_of_lt (lt_trans hv13 hv30)
    · exact le_rfl
    · exact le_of_lt (lt_trans hv13 (lt_trans hv30 hv02))
    · exact le_of_lt hv13
    · have hst' := (blockPointMem_iff e s t j).mp hst
      rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
      · exact le_of_lt (lt_trans (lt_trans hv13 (lt_trans hv30 hv02))
          ((hval (π.perm j)).1.mp hst'.2))
      · exact le_of_lt (lt_trans (lt_trans hv13 hv30) ((hval (π.perm j)).2.1.mp hst'.2).1)
      · exact le_of_lt (lt_trans hv13 ((hval (π.perm j)).2.2.1.mp hst'.2).1)
      · exact le_of_lt ((hval (π.perm j)).2.2.2.1.mp hst'.2).1
      · rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
        · exact absurd hcmax_lt (not_lt_of_ge (S.le_max' j (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hst⟩)))
        · exact absurd hst (h41 j)
        · exact absurd hst (helim ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨4, by decide⟩ ⟨4, by decide⟩ (by decide) j)
  -- (c) α_{14} = (0, 3) is trivial
  have h03 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    have hinf : ∀ c₃ c₄ : Fin π.size, BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ c₃ →
        BlockPointMem e ⟨0, by decide⟩ ⟨4, by decide⟩ c₄ → π.perm c₃ < π.perm c₄ := by
      intro c₃ c₄ h₃ h₄
      have h3m := (blockPointMem_iff _ _ _ _).mp h₃
      have h4m := (blockPointMem_iff _ _ _ _).mp h₄
      have h3c := (hcol c₃).2.2.2.1.mp h3m.1
      have h4c := (hcol c₄).2.2.2.2.mp h4m.1
      have h3v := (hval (π.perm c₃)).1.mp h3m.2
      have h4v := (hval (π.perm c₄)).1.mp h4m.2
      rcases lt_trichotomy (π.perm c₃) (π.perm c₄) with hlt | heq | hgt
      · exact hlt
      · have hcc := π.perm.injective heq; subst hcc
        exact absurd (lt_trans h3c.2 h4c) (lt_irrefl _)
      · exact absurd ⟨max_lt_max_of_right (lt_trans (lt_trans hv30 hv02) h3v) hgt,
            min_lt_min_of_left (lt_trans hv30 hv02) (lt_trans (lt_trans hv30 hv02) h3v)⟩
          (hbas e2 c₃ e3 c₄ h3c.1 h3c.2 h4c)
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ c)
    let Sv := S.image π.perm
    have hSv : Sv.Nonempty := ⟨π.perm c0, Finset.mem_image.mpr
      ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, rfl⟩⟩
    let chi := Sv.max' hSv
    rcases Finset.mem_image.mp (Sv.max'_mem hSv) with ⟨cmax, hcmax_S, hchi_eq⟩
    have hcmax : BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ cmax :=
      (Finset.mem_filter.mp hcmax_S).2
    have hcmax_v : π.perm e2 < π.perm cmax :=
      (hval (π.perm cmax)).1.mp ((blockPointMem_iff _ _ _ _).mp hcmax).2
    have hc0_col := (hcol c0).2.2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hc0).1
    let b : Fin π.size := ⟨e3.val - 1, by omega⟩
    have hb_ge : e2 ≤ b := Fin.le_def.mpr (by have := Fin.lt_def.mp he23; dsimp [b]; omega)
    have hint : π.IsInterval e2 b := by
      refine isInterval_of_perm_iff hb_ge (hchi_eq ▸ le_of_lt hcmax_v) (fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨hx1, hx2⟩
        rcases eq_or_lt_of_le hx1 with rfl | hx_gt
        · exact ⟨le_rfl, hchi_eq ▸ le_of_lt hcmax_v⟩
        · have hx_lt : x < e3 := Fin.lt_def.mpr
            (by have := Fin.le_def.mp hx2; dsimp [b] at *; omega)
          rcases classify3142_col e x with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
          · exact absurd (lt_trans (lt_trans he01 he12) hx_gt) (lt_irrefl _)
          · exact absurd (lt_trans he12 hx_gt) (lt_irrefl _)
          · exact absurd hx_gt (lt_irrefl _)
          · exact absurd hx_lt (lt_irrefl _)
          · obtain rfl := blockCol3142_three_of_between e hx_gt hx_lt hst
            rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
            · have hxv := (hval (π.perm x)).1.mp ((blockPointMem_iff _ _ _ _).mp hst).2
              exact ⟨le_of_lt hxv, Sv.le_max' (π.perm x) (Finset.mem_image.mpr
                ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, rfl⟩)⟩
            · exact absurd hst (helim ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) x)
            · exact absurd hst (helim ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) x)
            · exact absurd hst (helim ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide) x)
            · exact absurd hst (helim ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide) x)
      · rintro ⟨hv1, hv2⟩
        rcases eq_or_lt_of_le hv1 with hve2 | hve2
        · have hx : x = e2 := π.perm.injective hve2.symm
          rw [hx]; exact ⟨le_rfl, hb_ge⟩
        · have hv_mem : π.perm x ∈ blockVals e ⟨0, by decide⟩ := (hval (π.perm x)).1.mpr hve2
          have hx_col : x ∈ blockCols e ⟨3, by decide⟩ := by
            rcases exists_mem_img_or_blockCols e x with himg | ⟨t, ht, _⟩
            · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
              rcases fin4_eq_cases size_perm3142 k with rfl | rfl | rfl | rfl
              · exact absurd (lt_trans hv02 hve2) (lt_irrefl _)
              · exact absurd (lt_trans (lt_trans hv13 (lt_trans hv30 hv02)) hve2) (lt_irrefl _)
              · exact absurd hve2 (lt_irrefl _)
              · exact absurd (lt_trans (lt_trans hv30 hv02) hve2) (lt_irrefl _)
            · rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
              · exact absurd ((blockPointMem_iff e ⟨0, by decide⟩ ⟨0, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨0, by decide⟩ ⟨1, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨0, by decide⟩ ⟨2, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) x)
              · exact ht
              · have hmem04 : BlockPointMem e ⟨0, by decide⟩ ⟨4, by decide⟩ x :=
                  (blockPointMem_iff _ _ _ _).mpr ⟨ht, hv_mem⟩
                exact absurd (lt_of_le_of_lt (hchi_eq ▸ hv2) (hinf cmax x hcmax hmem04))
                  (lt_irrefl _)
          have hxc := (hcol x).2.2.2.1.mp hx_col
          exact ⟨le_of_lt hxc.1, Fin.le_def.mpr
            (by have := Fin.lt_def.mp hxc.2; dsimp [b]; omega)⟩
    rcases hsimp_int e2 b hint with heq | ⟨_, hlast⟩
    · have : e2.val < b.val := by
        have := Fin.lt_def.mp hc0_col.1; have := Fin.lt_def.mp hc0_col.2; dsimp [b]; omega
      exact this.ne (congrArg Fin.val heq)
    · have := Fin.lt_def.mp he23; have := e3.isLt; dsimp [b] at hlast; omega
  -- α_{15} = (0, 4) is also trivial by sum-decomposability
  have h04 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨0, by decide⟩ ⟨4, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨0, by decide⟩ ⟨4, by decide⟩ c)
    let cmin := S.min' ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    have hcmin : BlockPointMem e ⟨0, by decide⟩ ⟨4, by decide⟩ cmin :=
      (Finset.mem_filter.mp (S.min'_mem _)).2
    have hcm := (hcol cmin).2.2.2.2.mp ((blockPointMem_iff _ _ _ _).mp hcmin).1
    refine hsum ((isSumReducible_iff π).mpr ⟨cmin.val,
      by have := Fin.lt_def.mp he01; have := Fin.lt_def.mp he12
         have := Fin.lt_def.mp he23; have := Fin.lt_def.mp hcm; omega,
      cmin.isLt, fun i j hi hj ↦ ?_⟩)
    have hi_lt : i < cmin := Fin.lt_def.mpr hi
    have hj_ge : e3 < j := lt_of_lt_of_le hcm (Fin.le_def.mpr hj)
    have hj_04 : BlockPointMem e ⟨0, by decide⟩ ⟨4, by decide⟩ j := by
      rcases classify3142_col e j with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
      · exact absurd (lt_trans (lt_trans he01 (lt_trans he12 he23)) hj_ge) (lt_irrefl _)
      · exact absurd (lt_trans (lt_trans he12 he23) hj_ge) (lt_irrefl _)
      · exact absurd (lt_trans he23 hj_ge) (lt_irrefl _)
      · exact absurd hj_ge (lt_irrefl _)
      · obtain rfl := blockCol3142_four_of_gt e hj_ge hst
        rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
        · exact hst
        · exact absurd hst (helim ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨4, by decide⟩ ⟨4, by decide⟩ (by decide) j)
    have hj_v : π.perm e2 < π.perm j :=
      (hval (π.perm j)).1.mp ((blockPointMem_iff _ _ _ _).mp hj_04).2
    refine lt_of_le_of_lt ?_ hj_v
    rcases classify3142_col e i with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
    · exact le_of_lt hv02
    · exact le_of_lt (lt_trans hv13 (lt_trans hv30 hv02))
    · exact le_rfl
    · exact le_of_lt (lt_trans hv30 hv02)
    · have hst' := (blockPointMem_iff e s t i).mp hst
      rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
      · rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
        · exact absurd hst (helim ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) i)
        · exact absurd hst (helim ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) i)
        · exact absurd hst (helim ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) i)
        · exact absurd hst (h03 i)
        · exact absurd hi_lt (not_lt_of_ge (S.min'_le i (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hst⟩)))
      · exact le_of_lt ((hval (π.perm i)).2.1.mp hst'.2).2
      · exact le_of_lt (lt_trans ((hval (π.perm i)).2.2.1.mp hst'.2).2 hv02)
      · exact le_of_lt (lt_trans (lt_trans ((hval (π.perm i)).2.2.2.1.mp hst'.2).2 hv30) hv02)
      · exact le_of_lt (lt_trans (lt_trans (lt_trans ((hval (π.perm i)).2.2.2.2.mp hst'.2)
          hv13) hv30) hv02)
  -- (d) α_{23} = (1, 2) is trivial
  have h12 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨1, by decide⟩ ⟨2, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    have hright : ∀ c₁ c₂ : Fin π.size, BlockPointMem e ⟨1, by decide⟩ ⟨2, by decide⟩ c₁ →
        (BlockPointMem e ⟨2, by decide⟩ ⟨2, by decide⟩ c₂ ∨
          BlockPointMem e ⟨3, by decide⟩ ⟨2, by decide⟩ c₂) → c₂ < c₁ := by
      intro c₁ c₂ h₁ h₂
      have h1m := (blockPointMem_iff _ _ _ _).mp h₁
      have h1v := (hval (π.perm c₁)).2.1.mp h1m.2
      have h1c := (hcol c₁).2.2.1.mp h1m.1
      rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
      · rcases h₂ with h₂ | h₂
        · have h2m := (blockPointMem_iff _ _ _ _).mp h₂
          have h2c := (hcol c₂).2.2.1.mp h2m.1
          have h2v := (hval (π.perm c₂)).2.2.1.mp h2m.2
          exact absurd ⟨max_lt_max_of_right (lt_trans h2v.2 h1v.1) (lt_trans hv30 h1v.1),
              min_lt_min_of_left h2v.2 (lt_trans h2v.2 h1v.1)⟩
            (hbas e0 c₁ c₂ e3 (lt_trans he01 h1c.1) hlt (lt_trans h2c.2 he23))
        · have h2m := (blockPointMem_iff _ _ _ _).mp h₂
          have h2c := (hcol c₂).2.2.1.mp h2m.1
          have h2v := (hval (π.perm c₂)).2.2.2.1.mp h2m.2
          exact absurd ⟨max_lt_max_of_right (lt_trans (lt_trans h2v.2 hv30) h1v.1)
                (lt_trans hv30 h1v.1),
              min_lt_min_of_left (lt_trans h2v.2 hv30) (lt_trans (lt_trans h2v.2 hv30) h1v.1)⟩
            (hbas e0 c₁ c₂ e3 (lt_trans he01 h1c.1) hlt (lt_trans h2c.2 he23))
      · rcases h₂ with h₂ | h₂
        · have h2v := (hval (π.perm c₁)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp h₂).2
          exact absurd (lt_trans h2v.2 h1v.1) (lt_irrefl _)
        · have h2v := (hval (π.perm c₁)).2.2.2.1.mp ((blockPointMem_iff _ _ _ _).mp h₂).2
          exact absurd (lt_trans (lt_trans h2v.2 hv30) h1v.1) (lt_irrefl _)
      · exact hgt
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨1, by decide⟩ ⟨2, by decide⟩ c)
    let cmin := S.min' ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    have hcmin : BlockPointMem e ⟨1, by decide⟩ ⟨2, by decide⟩ cmin :=
      (Finset.mem_filter.mp (S.min'_mem _)).2
    have hcm_col := (hcol cmin).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hcmin).1
    let Sv := S.image π.perm
    have hSv : Sv.Nonempty := ⟨π.perm cmin, Finset.mem_image.mpr
      ⟨cmin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcmin⟩, rfl⟩⟩
    let clo := Sv.min' hSv
    rcases Finset.mem_image.mp (Sv.min'_mem hSv) with ⟨c_v, hc_v_S, hclo_eq⟩
    have hc_v : BlockPointMem e ⟨1, by decide⟩ ⟨2, by decide⟩ c_v :=
      (Finset.mem_filter.mp hc_v_S).2
    have hc_v_val : π.perm c_v < π.perm e2 :=
      ((hval (π.perm c_v)).2.1.mp ((blockPointMem_iff _ _ _ _).mp hc_v).2).2
    have hint : π.IsInterval cmin e2 := by
      refine isInterval_of_perm_iff (le_of_lt hcm_col.2) (hclo_eq ▸ le_of_lt hc_v_val)
        (fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨hx1, hx2⟩
        rcases lt_or_eq_of_le hx2 with hxe | rfl
        · have hx_gt : e1 < x := lt_of_lt_of_le hcm_col.1 hx1
          rcases classify3142_col e x with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
          · exact absurd (lt_trans he01 hx_gt) (lt_irrefl _)
          · exact absurd hx_gt (lt_irrefl _)
          · exact absurd hxe (lt_irrefl _)
          · exact absurd (lt_trans hxe he23) (lt_irrefl _)
          · obtain rfl := blockCol3142_two_of_between e hx_gt hxe hst
            rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
            · exact absurd hst (helim ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) x)
            · have hxv := (hval (π.perm x)).2.1.mp ((blockPointMem_iff _ _ _ _).mp hst).2
              exact ⟨Sv.min'_le (π.perm x) (Finset.mem_image.mpr
                ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, rfl⟩), le_of_lt hxv.2⟩
            · exact absurd (hright cmin x hcmin (Or.inl hst)) (not_lt_of_ge hx1)
            · exact absurd (hright cmin x hcmin (Or.inr hst)) (not_lt_of_ge hx1)
            · exact absurd hst (helim ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide) x)
        · exact ⟨hclo_eq ▸ le_of_lt hc_v_val, le_rfl⟩
      · rintro ⟨hv1, hv2⟩
        rcases lt_or_eq_of_le hv2 with hve2 | hve2
        · have hc_v_gt : π.perm e0 < π.perm c_v :=
            ((hval (π.perm c_v)).2.1.mp ((blockPointMem_iff _ _ _ _).mp hc_v).2).1
          have hx_gt : π.perm e0 < π.perm x := lt_of_lt_of_le hc_v_gt (hclo_eq ▸ hv1)
          have hv_mem : π.perm x ∈ blockVals e ⟨1, by decide⟩ := (hval (π.perm x)).2.1.mpr
            ⟨hx_gt, hve2⟩
          have hx_col : x ∈ blockCols e ⟨2, by decide⟩ := by
            rcases exists_mem_img_or_blockCols e x with himg | ⟨t, ht, _⟩
            · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
              rcases fin4_eq_cases size_perm3142 k with rfl | rfl | rfl | rfl
              · exact absurd hx_gt (lt_irrefl _)
              · exact absurd (lt_trans (lt_trans hv13 hv30) hx_gt) (lt_irrefl _)
              · exact absurd hve2 (lt_irrefl _)
              · exact absurd (lt_trans hv30 hx_gt) (lt_irrefl _)
            · rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
              · exact absurd ((blockPointMem_iff e ⟨1, by decide⟩ ⟨0, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨1, by decide⟩ ⟨1, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) x)
              · exact ht
              · exact absurd ((blockPointMem_iff e ⟨1, by decide⟩ ⟨3, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨1, by decide⟩ ⟨4, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) x)
          exact ⟨S.min'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (blockPointMem_iff _ _ _ _).mpr ⟨hx_col, hv_mem⟩⟩),
            le_of_lt ((hcol x).2.2.1.mp hx_col).2⟩
        · exact (π.perm.injective hve2).symm ▸ ⟨le_of_lt hcm_col.2, le_rfl⟩
    rcases hsimp_int cmin e2 hint with heq | ⟨hcmin0, _⟩
    · exact hcm_col.2.ne heq
    · have := Fin.lt_def.mp he01; have := Fin.lt_def.mp hcm_col.1; omega
  -- (e) α_{43} = (3, 2) is trivial
  have h32 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨3, by decide⟩ ⟨2, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    have hleft : ∀ c₂ c₃ : Fin π.size, BlockPointMem e ⟨2, by decide⟩ ⟨2, by decide⟩ c₂ →
        BlockPointMem e ⟨3, by decide⟩ ⟨2, by decide⟩ c₃ → c₃ < c₂ := by
      intro c₂ c₃ h₂ h₃
      have h2m := (blockPointMem_iff _ _ _ _).mp h₂
      have h3m := (blockPointMem_iff _ _ _ _).mp h₃
      have h2v := (hval (π.perm c₂)).2.2.1.mp h2m.2
      have h3v := (hval (π.perm c₃)).2.2.2.1.mp h3m.2
      have h2c := (hcol c₂).2.2.1.mp h2m.1
      have h3c := (hcol c₃).2.2.1.mp h3m.1
      rcases lt_trichotomy c₂ c₃ with hlt | rfl | hgt
      · exact absurd ⟨max_lt_max_of_left (lt_trans h3v.2 hv30) hv30,
            min_lt_min_of_left (lt_trans h3v.2 hv30) (lt_trans h3v.2 h2v.1)⟩
          (hbas e0 c₂ c₃ e3 (lt_trans he01 h2c.1) hlt (lt_trans h3c.2 he23))
      · exact absurd (lt_trans h3v.2 h2v.1) (lt_irrefl _)
      · exact hgt
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨3, by decide⟩ ⟨2, by decide⟩ c)
    let cmax := S.max' ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    have hcmax : BlockPointMem e ⟨3, by decide⟩ ⟨2, by decide⟩ cmax :=
      (Finset.mem_filter.mp (S.max'_mem _)).2
    have hcm_col := (hcol cmax).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hcmax).1
    let Sv := S.image π.perm
    have hSv : Sv.Nonempty := ⟨π.perm cmax, Finset.mem_image.mpr
      ⟨cmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcmax⟩, rfl⟩⟩
    let chi := Sv.max' hSv
    rcases Finset.mem_image.mp (Sv.max'_mem hSv) with ⟨c_v, hc_v_S, hchi_eq⟩
    have hc_v : BlockPointMem e ⟨3, by decide⟩ ⟨2, by decide⟩ c_v :=
      (Finset.mem_filter.mp hc_v_S).2
    have hc_v_val : π.perm e1 < π.perm c_v :=
      ((hval (π.perm c_v)).2.2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hc_v).2).1
    have hint : π.IsInterval e1 cmax := by
      refine isInterval_of_perm_iff (le_of_lt hcm_col.1) (hchi_eq ▸ le_of_lt hc_v_val)
        (fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨hx1, hx2⟩
        rcases eq_or_lt_of_le hx1 with rfl | hx_gt
        · exact ⟨le_rfl, hchi_eq ▸ le_of_lt hc_v_val⟩
        · have hx_lt : x < e2 := lt_of_le_of_lt hx2 hcm_col.2
          rcases classify3142_col e x with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
          · exact absurd (lt_trans he01 hx_gt) (lt_irrefl _)
          · exact absurd hx_gt (lt_irrefl _)
          · exact absurd hx_lt (lt_irrefl _)
          · exact absurd (lt_trans hx_lt he23) (lt_irrefl _)
          · obtain rfl := blockCol3142_two_of_between e hx_gt hx_lt hst
            rcases fin5_eq_cases (by decide) s with rfl | rfl | rfl | rfl | rfl
            · exact absurd hst (helim ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) x)
            · exact absurd hst (h12 x)
            · exact absurd (hleft x cmax hst hcmax) (not_lt_of_ge hx2)
            · have hxv := (hval (π.perm x)).2.2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hst).2
              exact ⟨le_of_lt hxv.1, Sv.le_max' (π.perm x) (Finset.mem_image.mpr
                ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, rfl⟩)⟩
            · exact absurd hst (helim ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide) x)
      · rintro ⟨hv1, hv2⟩
        rcases eq_or_lt_of_le hv1 with hve1 | hve1
        · have hx : x = e1 := π.perm.injective hve1.symm
          rw [hx]; exact ⟨le_rfl, le_of_lt hcm_col.1⟩
        · have hc_v_lt : π.perm c_v < π.perm e3 :=
            ((hval (π.perm c_v)).2.2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hc_v).2).2
          have hx_lt : π.perm x < π.perm e3 := lt_of_le_of_lt (hchi_eq ▸ hv2) hc_v_lt
          have hv_mem : π.perm x ∈ blockVals e ⟨3, by decide⟩ :=
            (hval (π.perm x)).2.2.2.1.mpr ⟨hve1, hx_lt⟩
          have hx_col : x ∈ blockCols e ⟨2, by decide⟩ := by
            rcases exists_mem_img_or_blockCols e x with himg | ⟨t, ht, _⟩
            · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
              rcases fin4_eq_cases size_perm3142 k with rfl | rfl | rfl | rfl
              · exact absurd (lt_trans hv30 hx_lt) (lt_irrefl _)
              · exact absurd hve1 (lt_irrefl _)
              · exact absurd (lt_trans (lt_trans hv30 hv02) hx_lt) (lt_irrefl _)
              · exact absurd hx_lt (lt_irrefl _)
            · rcases fin5_eq_cases (by decide) t with rfl | rfl | rfl | rfl | rfl
              · exact absurd ((blockPointMem_iff e ⟨3, by decide⟩ ⟨0, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨3, by decide⟩ ⟨1, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) x)
              · exact ht
              · exact absurd ((blockPointMem_iff e ⟨3, by decide⟩ ⟨3, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨3, by decide⟩ ⟨4, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) x)
          exact ⟨le_of_lt ((hcol x).2.2.1.mp hx_col).1,
            S.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (blockPointMem_iff _ _ _ _).mpr ⟨hx_col, hv_mem⟩⟩)⟩
    rcases hsimp_int e1 cmax hint with heq | ⟨_, hlast⟩
    · exact hcm_col.1.ne heq
    · have := Fin.lt_def.mp hcm_col.2; have := Fin.lt_def.mp he23; have := e3.isLt; omega
  -- All 24 blocks other than (2, 2) have weight 0!
  have hall_zero : ∀ s t : Fin (perm3142.size + 1),
      (s, t) ≠ (⟨2, by decide⟩, ⟨2, by decide⟩) → latticeBlockWeight e s t = 0 := by
    intro s t hne; rw [latticeBlockWeight_eq_zero_iff]; intro c hc
    by_cases hst : (s.val = 4 ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (s.val = 0 ∧ (t.val = 3 ∨ t.val = 4)) ∨
        (t.val = 2 ∧ (s.val = 1 ∨ s.val = 2 ∨ s.val = 3))
    · rcases hst with ⟨hs4, ht0 | ht1⟩ | ⟨hs0, ht3 | ht4⟩ | ⟨ht2, hs1 | hs2 | hs3⟩
      · exact h40 c (by rwa [show s = ⟨4, by decide⟩ from Fin.ext hs4,
          show t = ⟨0, by decide⟩ from Fin.ext ht0] at hc)
      · exact h41 c (by rwa [show s = ⟨4, by decide⟩ from Fin.ext hs4,
          show t = ⟨1, by decide⟩ from Fin.ext ht1] at hc)
      · exact h03 c (by rwa [show s = ⟨0, by decide⟩ from Fin.ext hs0,
          show t = ⟨3, by decide⟩ from Fin.ext ht3] at hc)
      · exact h04 c (by rwa [show s = ⟨0, by decide⟩ from Fin.ext hs0,
          show t = ⟨4, by decide⟩ from Fin.ext ht4] at hc)
      · exact h12 c (by rwa [show s = ⟨1, by decide⟩ from Fin.ext hs1,
          show t = ⟨2, by decide⟩ from Fin.ext ht2] at hc)
      · exact hne (Prod.ext (Fin.ext hs2) (Fin.ext ht2))
      · exact h32 c (by rwa [show s = ⟨3, by decide⟩ from Fin.ext hs3,
          show t = ⟨2, by decide⟩ from Fin.ext ht2] at hc)
    · exact helim s t hst c hc
  have hwt_eq : latticeBlockWeight e ⟨2, by decide⟩ ⟨2, by decide⟩ = π.size - 4 := by
    have hsum_w : ∑ s : Fin (perm3142.size + 1), ∑ t : Fin (perm3142.size + 1),
        latticeBlockWeight e s t = π.size - 4 := by
      simpa [size_perm3142] using sum_latticeBlockWeight_eq e
    rw [← hsum_w, Finset.sum_eq_single ⟨2, by decide⟩]
    · rw [Finset.sum_eq_single ⟨2, by decide⟩]
      · intro t _ ht; exact hall_zero ⟨2, by decide⟩ t (fun h ↦ ht (congrArg Prod.snd h))
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; rw [Finset.sum_eq_zero]; intro t _
      exact hall_zero s t (fun h ↦ hs (congrArg Prod.fst h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle1 : latticeBlockWeight e ⟨2, by decide⟩ ⟨2, by decide⟩ ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ latticeBlockWeight e ⟨2, by decide⟩ ⟨2, by decide⟩ := by omega
    rcases exists_lt_of_two_le_latticeBlockWeight e h2 with ⟨c₁, c₂, h12c, hm1, hm2⟩
    have hc1_gt : e1 < c₁ := ((hcol c₁).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hm1).1).1
    have hc2_lt : c₂ < e2 := ((hcol c₂).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hm2).1).2
    let a : Fin π.size := ⟨e1.val + 1, by
      have := Fin.lt_def.mp hc1_gt; have := Fin.lt_def.mp h12c; exact lt_trans (by omega) c₂.isLt⟩
    let b : Fin π.size := ⟨e2.val - 1, by omega⟩
    have ha_lt_b : a < b := Fin.lt_def.mpr (by
      have := Fin.lt_def.mp hc1_gt; have := Fin.lt_def.mp h12c; have := Fin.lt_def.mp hc2_lt
      dsimp [a, b]; omega)
    let clo : Fin π.size := ⟨(π.perm e3).val + 1, by
      have := (hval (π.perm c₁)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hm1).2
      exact lt_of_le_of_lt this.1 (π.perm c₁).isLt⟩
    let chi : Fin π.size := ⟨(π.perm e0).val - 1, by
      have := Fin.lt_def.mp ((hval (π.perm c₁)).2.2.1.mp
        ((blockPointMem_iff _ _ _ _).mp hm1).2).2; omega⟩
    have hclo_le : clo ≤ chi := by
      have hmid := (hval (π.perm c₁)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hm1).2
      have := Fin.lt_def.mp hmid.1; have := Fin.lt_def.mp hmid.2
      rw [Fin.le_def]; dsimp [clo, chi, e3, e0] at *; omega
    have hint : π.IsInterval a b := by
      refine isInterval_of_perm_iff (le_of_lt ha_lt_b) hclo_le (fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨hx1, hx2⟩
        have hx_gt : e1 < x := Fin.lt_def.mpr
          (by have := Fin.le_def.mp hx1; dsimp [a] at *; omega)
        have hx_lt : x < e2 := Fin.lt_def.mpr
          (by have := Fin.le_def.mp hx2; dsimp [b] at *; omega)
        rcases classify3142_col e x with rfl | rfl | rfl | rfl | ⟨s, t, hst⟩
        · exact absurd (lt_trans he01 hx_gt) (lt_irrefl _)
        · exact absurd hx_gt (lt_irrefl _)
        · exact absurd hx_lt (lt_irrefl _)
        · exact absurd (lt_trans hx_lt he23) (lt_irrefl _)
        · obtain rfl := blockCol3142_two_of_between e hx_gt hx_lt hst
          have hs2 : s = ⟨2, by decide⟩ := by
            by_contra hsne
            have h0 := hall_zero s ⟨2, by decide⟩ (fun heq ↦ hsne (congrArg Prod.fst heq))
            rw [latticeBlockWeight_eq_zero_iff] at h0; exact h0 x hst
          subst hs2
          have hxv := (hval (π.perm x)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hst).2
          have h1 := Fin.lt_def.mp hxv.1; have h2 := Fin.lt_def.mp hxv.2
          rw [Fin.le_def, Fin.le_def]; dsimp [clo, chi, e3, e0] at *; omega
      · rintro ⟨hv1, hv2⟩
        have hxv : π.perm e3 < π.perm x ∧ π.perm x < π.perm e0 := by
          rw [Fin.le_def] at hv1 hv2
          change (π.perm e3).val + 1 ≤ (π.perm x).val at hv1
          change (π.perm x).val ≤ (π.perm e0).val - 1 at hv2
          have := Fin.lt_def.mp hv30
          change (π.perm e3).val < (π.perm e0).val at this
          rw [Fin.lt_def, Fin.lt_def]
          change (π.perm e3).val < (π.perm x).val ∧ (π.perm x).val < (π.perm e0).val
          omega
        have hv_mem : π.perm x ∈ blockVals e ⟨2, by decide⟩ := (hval (π.perm x)).2.2.1.mpr hxv
        have hx_col : x ∈ blockCols e ⟨2, by decide⟩ := by
          rcases exists_mem_img_or_blockCols e x with himg | ⟨t, ht, _⟩
          · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
            rcases fin4_eq_cases size_perm3142 k with rfl | rfl | rfl | rfl
            · exact absurd hxv.2 (lt_irrefl _)
            · exact absurd (lt_trans hv13 hxv.1) (lt_irrefl _)
            · exact absurd (lt_trans hxv.2 hv02) (lt_irrefl _)
            · exact absurd hxv.1 (lt_irrefl _)
          · by_cases ht2 : t = ⟨2, by decide⟩
            · rwa [ht2] at ht
            · have h0 := hall_zero ⟨2, by decide⟩ t (fun heq ↦ ht2 (congrArg Prod.snd heq))
              rw [latticeBlockWeight_eq_zero_iff] at h0
              exact absurd ((blockPointMem_iff _ _ _ _).mpr ⟨ht, hv_mem⟩) (h0 x)
        have hxc := (hcol x).2.2.1.mp hx_col
        exact ⟨Fin.le_def.mpr (by have := Fin.lt_def.mp hxc.1; dsimp [a]; omega),
          Fin.le_def.mpr (by have := Fin.lt_def.mp hxc.2; dsimp [b]; omega)⟩
    rcases hsimp_int a b hint with heq | ⟨ha0, _⟩
    · exact ha_lt_b.ne heq
    · have := Fin.lt_def.mp he01; dsimp [a] at ha0; omega
  rcases (by omega : π.size = 4 ∨ π.size = 5) with hsz4 | hsz5
  · exact Or.inl (eq_of_le_of_size_le ⟨e⟩ (by rw [hsz4, size_perm3142])).symm
  · right
    have hwt1 : latticeBlockWeight e ⟨2, by decide⟩ ⟨2, by decide⟩ = 1 := by omega
    obtain ⟨c0, hc0⟩ := (latticeBlockWeight_pos_iff e ⟨2, by decide⟩ ⟨2, by decide⟩).mp (by omega)
    have hc0_m := (blockPointMem_iff _ _ _ _).mp hc0
    have hc0_col := (hcol c0).2.2.1.mp hc0_m.1
    have hc0_val := (hval (π.perm c0)).2.2.1.mp hc0_m.2
    have h0' : e0.val = 0 := by
      have := Fin.lt_def.mp he01; have := Fin.lt_def.mp hc0_col.1
      have := Fin.lt_def.mp hc0_col.2; have := Fin.lt_def.mp he23; have := e3.isLt; omega
    have h1' : e1.val = 1 := by
      have := Fin.lt_def.mp he01; have := Fin.lt_def.mp hc0_col.1
      have := Fin.lt_def.mp hc0_col.2; have := Fin.lt_def.mp he23; have := e3.isLt; omega
    have hc' : c0.val = 2 := by
      have := Fin.lt_def.mp he01; have := Fin.lt_def.mp hc0_col.1
      have := Fin.lt_def.mp hc0_col.2; have := Fin.lt_def.mp he23; have := e3.isLt; omega
    have h2' : e2.val = 3 := by
      have := Fin.lt_def.mp he01; have := Fin.lt_def.mp hc0_col.1
      have := Fin.lt_def.mp hc0_col.2; have := Fin.lt_def.mp he23; have := e3.isLt; omega
    have h3' : e3.val = 4 := by
      have := Fin.lt_def.mp he01; have := Fin.lt_def.mp hc0_col.1
      have := Fin.lt_def.mp hc0_col.2; have := Fin.lt_def.mp he23; have := e3.isLt; omega
    have hvl1 : (π.perm e1).val < (π.perm e3).val := Fin.lt_def.mp hv13
    have hvl2 : (π.perm e3).val < (π.perm c0).val := Fin.lt_def.mp hc0_val.1
    have hvl3 : (π.perm c0).val < (π.perm e0).val := Fin.lt_def.mp hc0_val.2
    have hvl4 : (π.perm e0).val < (π.perm e2).val := Fin.lt_def.mp hv02
    have hv3_lt : (π.perm e2).val < 5 := by rw [← hsz5]; exact (π.perm e2).isLt
    have hv1_0 : (π.perm e1).val = 0 := by omega
    have hv3_1 : (π.perm e3).val = 1 := by omega
    have hvc_2 : (π.perm c0).val = 2 := by omega
    have hv0_3 : (π.perm e0).val = 3 := by omega
    have hv2_4 : (π.perm e2).val = 4 := by omega
    refine eq_of_size_eq (by rw [hsz5, size_perm41352]) fun i ↦ ?_
    have hi5 : i.val < 5 := by rw [← hsz5]; exact i.isLt
    have hval_i : (perm41352.perm (i.cast (hsz5.trans size_perm41352.symm))).val =
        ([3, 0, 2, 4, 1] : List ℕ)[i.val] :=
      val_perm_perm41352 (i.cast (hsz5.trans size_perm41352.symm))
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4) with
      h | h | h | h | h
    · have : i = e0 := Fin.ext (h.trans h0'.symm); subst this
      simp only [hval_i, h0']; exact hv0_3
    · have : i = e1 := Fin.ext (h.trans h1'.symm); subst this
      simp only [hval_i, h1']; exact hv1_0
    · have : i = c0 := Fin.ext (h.trans hc'.symm); subst this
      simp only [hval_i, hc']; exact hvc_2
    · have : i = e2 := Fin.ext (h.trans h2'.symm); subst this
      simp only [hval_i, h2']; exact hv2_4
    · have : i = e3 := Fin.ext (h.trans h3'.symm); subst this
      simp only [hval_i, h3']; exact hv3_1

/-- **Lemma 2.5 (`\label{Av1(P):simple}`)**: A simple permutation avoids $\mathcal{P}$ if and only
if it belongs to `{perm1, perm12, perm21, perm3142, perm41352}`. -/
theorem isSimplePerm_avoids_basisP_iff {π : PatternPerm} (hsimp : π.IsSimplePerm) :
    π.AvoidsFinset basisP ↔
      π = perm1 ∨ π = perm12 ∨ π = perm21 ∨ π = perm3142 ∨ π = perm41352 := by
  constructor
  · intro hπ
    by_cases h4 : 4 ≤ π.size
    · have hnot2413 : ¬ perm2413 ≤ π := by
        rw [← avoids_iff]
        exact (avoidsFinset_iff π basisP).mp hπ perm2413 (by rw [mem_basisP_iff]; exact Or.inl rfl)
      have h3142 : perm3142 ≤ π :=
        (hsimp.perm2413_le_or_perm3142_le h4).resolve_left hnot2413
      obtain ⟨e⟩ := le_iff_nonempty_embedding.mp h3142
      rcases simple_3142_avoiding_basisP_eq hsimp hπ e with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have hpos := π.size_pos
      rcases (by omega : π.size = 1 ∨ π.size = 2 ∨ π.size = 3) with h1 | h2 | h3
      · exact Or.inl (eq_perm1_of_size_eq_one h1)
      · rcases eq_of_size_eq_two h2 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hsimp (not_isSimplePerm_of_size_eq_three h3)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact erratum_lem2_5_perm1.2.1
    · exact avoidsFinset_of_size_lt (fun σ hσ ↦ by
        rw [mem_basisP_iff] at hσ
        rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    · exact avoidsFinset_of_size_lt (fun σ hσ ↦ by
        rw [mem_basisP_iff] at hσ
        rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    · rw [avoidsFinset_basisP_iff]; decide
    · rw [avoidsFinset_basisP_iff]; decide

end Papers.arxiv_2101_12061
