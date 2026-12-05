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

public import Papers.arxiv_2101_12061.AvoidPSetSkew

/-!
# Section 2.2 (Part 2): Structure, Enumeration, and Wilf Equivalence for $Av(\mathcal{P})$

Formalization of Lemmas 2.7–2.8 (`\label{Av1(P):3142}`, `\label{Av1(P):41352}`), Theorem 2.9
(`\label{theorem:Av1(P)}`), its erratum disproof and sharp repair, and the Wilf equivalence
`wilfEquiv_popLambda_basisP` from Yap, Wehlau, and Zaguia, *Permutations Avoiding Certain
Partially-ordered Patterns* (`arXiv:2101.12061v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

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

private lemma increasingPerm_congr {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (hab : a = b) :
    increasingPerm a ha = increasingPerm b hb := by
  subst hab; rfl

private lemma perm_val_congr {p q : PatternPerm} (h : p = q) (a : Fin p.size) :
    (p.perm a).val = (q.perm (a.cast (congrArg PatternPerm.size h))).val := by
  subst h; rfl

private lemma size_perm3142_inflate (a b c d : PatternPerm) :
    (perm3142.inflate (![a, b, c, d] : Fin perm3142.size → PatternPerm)).size =
      a.size + b.size + c.size + d.size := by
  let f : Fin perm3142.size → PatternPerm := ![a, b, c, d]
  change (perm3142.inflate f).size = _
  rw [size_inflate, Fintype.sum_equiv (finCongr size_perm3142)
    (fun r : Fin perm3142.size ↦ (f r).size)
    (fun r : Fin 4 ↦ (f (r.cast size_perm3142.symm)).size)
    (fun _ ↦ congrArg (fun u ↦ (f u).size) (Fin.ext rfl)), Fin.sum_univ_four]
  have h0 : f ((0 : Fin 4).cast size_perm3142.symm) = a := rfl
  have h1 : f ((1 : Fin 4).cast size_perm3142.symm) = b := rfl
  have h2 : f ((2 : Fin 4).cast size_perm3142.symm) = c := rfl
  have h3 : f ((3 : Fin 4).cast size_perm3142.symm) = d := rfl
  rw [h0, h1, h2, h3]

private lemma size_perm41352_inflate (a b c d e : PatternPerm) :
    (perm41352.inflate (![a, b, c, d, e] : Fin perm41352.size → PatternPerm)).size =
      a.size + b.size + c.size + d.size + e.size := by
  let f : Fin perm41352.size → PatternPerm := ![a, b, c, d, e]
  change (perm41352.inflate f).size = _
  rw [size_inflate, Fintype.sum_equiv (finCongr size_perm41352)
    (fun r : Fin perm41352.size ↦ (f r).size)
    (fun r : Fin 5 ↦ (f (r.cast size_perm41352.symm)).size)
    (fun _ ↦ congrArg (fun u ↦ (f u).size) (Fin.ext rfl)), Fin.sum_univ_five]
  have h0 : f ((0 : Fin 5).cast size_perm41352.symm) = a := rfl
  have h1 : f ((1 : Fin 5).cast size_perm41352.symm) = b := rfl
  have h2 : f ((2 : Fin 5).cast size_perm41352.symm) = c := rfl
  have h3 : f ((3 : Fin 5).cast size_perm41352.symm) = d := rfl
  have h4 : f ((4 : Fin 5).cast size_perm41352.symm) = e := rfl
  rw [h0, h1, h2, h3, h4]

/-! ### Lemma 2.7: Inflations of $3142$ Avoiding $\mathcal{P}$ -/

/-- The finset of size-`n` inflations of `3142` avoiding $\mathcal{P}$ (`4 ≤ n`), namely
`3142[1, I_ℓ, I_{n-ℓ-2}, 1]` for `1 ≤ ℓ ≤ n - 3`. -/
def inflate3142BasisPFinset (n : ℕ) : Finset PatternPerm :=
  if 4 ≤ n then
    (Finset.Icc 1 (n - 3)).image fun ℓ ↦
      perm3142.inflate (![perm1, increasingPerm (max 1 ℓ) (by omega),
        increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1] :
        Fin perm3142.size → PatternPerm)
  else ∅

theorem inflate3142BasisPFinset_def (n : ℕ) :
    inflate3142BasisPFinset n =
      if 4 ≤ n then
        (Finset.Icc 1 (n - 3)).image fun ℓ ↦
          perm3142.inflate (![perm1, increasingPerm (max 1 ℓ) (by omega),
            increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1] :
            Fin perm3142.size → PatternPerm)
      else ∅ := by rfl

theorem mem_inflate3142BasisPFinset_iff {n : ℕ} (hn : 4 ≤ n) (π : PatternPerm) :
    π ∈ inflate3142BasisPFinset n ↔
      ∃ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3),
        π = perm3142.inflate (![perm1, increasingPerm ℓ h1,
          increasingPerm (n - ℓ - 2) (by omega), perm1] :
          Fin perm3142.size → PatternPerm) := by
  rw [inflate3142BasisPFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  simp only [Finset.mem_image, Finset.mem_Icc]
  have hcongr : ∀ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 3),
      (perm3142.inflate (![perm1, increasingPerm (max 1 ℓ) (by omega),
        increasingPerm (max 1 (n - ℓ - 2)) (by omega), perm1] :
        Fin perm3142.size → PatternPerm)) =
      perm3142.inflate (![perm1, increasingPerm ℓ h1,
        increasingPerm (n - ℓ - 2) (by omega), perm1] :
        Fin perm3142.size → PatternPerm) := by
    intro ℓ h1 h2; refine congrArg perm3142.inflate ?_; funext r
    rcases fin4_eq_cases size_perm3142 r with rfl | rfl | rfl | rfl
    · rfl
    · exact increasingPerm_congr (by omega)
    · exact increasingPerm_congr (by omega)
    · rfl
  constructor
  · rintro ⟨ℓ, ⟨h1, h2⟩, rfl⟩; exact ⟨ℓ, h1, h2, hcongr ℓ h1 h2⟩
  · rintro ⟨ℓ, h1, h2, rfl⟩; exact ⟨ℓ, ⟨h1, h2⟩, hcongr ℓ h1 h2⟩

/-- Cardinality of `inflate3142BasisPFinset n` is `n - 3` for `4 ≤ n`. -/
theorem card_inflate3142BasisPFinset {n : ℕ} (hn : 4 ≤ n) :
    (inflate3142BasisPFinset n).card = n - 3 := by
  rw [inflate3142BasisPFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
    Finset.card_image_of_injOn]
  · simp only [Nat.card_Icc]; omega
  · intro a ha b hb hab
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb
    let fa : Fin perm3142.size → PatternPerm :=
      ![perm1, increasingPerm (max 1 a) (by omega),
        increasingPerm (max 1 (n - a - 2)) (by omega), perm1]
    let fb : Fin perm3142.size → PatternPerm :=
      ![perm1, increasingPerm (max 1 b) (by omega),
        increasingPerm (max 1 (n - b - 2)) (by omega), perm1]
    change perm3142.inflate fa = perm3142.inflate fb at hab
    have hfun := inflate_blocks_unique_of_four_le isSimplePerm_perm3142 (by decide) hab
    have h1 := congrArg PatternPerm.size (congrFun hfun ⟨1, by decide⟩)
    have hfa1 : fa ⟨1, by decide⟩ = increasingPerm (max 1 a) (by omega) := rfl
    have hfb1 : fb ⟨1, by decide⟩ = increasingPerm (max 1 b) (by omega) := rfl
    rw [hfa1, hfb1, size_increasingPerm, size_increasingPerm] at h1
    omega

/-- **Lemma 2.7 (`\label{Av1(P):3142}`)**: A size-`n` inflation of `3142` (`n ≥ 4`) avoids
$\mathcal{P}$ if and only if it belongs to `inflate3142BasisPFinset n` (of size `n - 3`). -/
theorem inflate3142_avoids_basisP_iff {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hsz : π.size = n) :
    ((∃ α : Fin perm3142.size → PatternPerm, π = perm3142.inflate α) ∧ π.AvoidsFinset basisP) ↔
      π ∈ inflate3142BasisPFinset n := by
  constructor
  · rintro ⟨⟨α, rfl⟩, hπ⟩
    have hsz_sum : (α ⟨0, by decide⟩).size + (α ⟨1, by decide⟩).size +
        (α ⟨2, by decide⟩).size + (α ⟨3, by decide⟩).size = n := by
      rw [← hsz, size_inflate, Fintype.sum_equiv (finCongr size_perm3142)
        (fun r : Fin perm3142.size ↦ (α r).size)
        (fun r : Fin 4 ↦ (α (r.cast size_perm3142.symm)).size)
        (fun _ ↦ congrArg (fun u ↦ (α u).size) (Fin.ext rfl)), Fin.sum_univ_four]
      rfl
    have hbas := (avoidsFinset_basisP_iff _).mp hπ
    have hlt_b : ∀ {r s : Fin perm3142.size} (hr : perm3142.perm r < perm3142.perm s)
        (i : Fin (α r).size) (j : Fin (α s).size),
        (perm3142.inflate α).perm (inflateBlockEmb perm3142 α r i) <
          (perm3142.inflate α).perm (inflateBlockEmb perm3142 α s j) :=
      fun hr i j ↦
        (perm_inflate_block_lt_iff (fun heq ↦ by subst heq; exact lt_irrefl _ hr) i j).mpr hr
    have h0 : (α ⟨0, by decide⟩).size = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (α ⟨0, by decide⟩).size := by have := (α ⟨0, by decide⟩).size_pos; omega
      let i0 := inflateBlockEmb perm3142 α ⟨0, by decide⟩ ⟨0, by omega⟩
      let j0 := inflateBlockEmb perm3142 α ⟨0, by decide⟩ ⟨1, by omega⟩
      let k0 := inflateBlockEmb perm3142 α ⟨1, by decide⟩ ⟨0, (α _).size_pos⟩
      let l0 := inflateBlockEmb perm3142 α ⟨3, by decide⟩ ⟨0, (α _).size_pos⟩
      refine hbas i0 j0 k0 l0
        (inflateBlockEmb_strictMono perm3142 α ⟨0, by decide⟩ (Fin.mk_lt_mk.mpr (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide))) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
          (le_max_left _ _)
      · exact lt_of_le_of_lt (min_le_left _ _)
          (lt_min (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
    have h3 : (α ⟨3, by decide⟩).size = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (α ⟨3, by decide⟩).size := by have := (α ⟨3, by decide⟩).size_pos; omega
      let i0 := inflateBlockEmb perm3142 α ⟨0, by decide⟩ ⟨0, (α _).size_pos⟩
      let j0 := inflateBlockEmb perm3142 α ⟨2, by decide⟩ ⟨0, (α _).size_pos⟩
      let k0 := inflateBlockEmb perm3142 α ⟨3, by decide⟩ ⟨0, by omega⟩
      let l0 := inflateBlockEmb perm3142 α ⟨3, by decide⟩ ⟨1, by omega⟩
      refine hbas i0 j0 k0 l0
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm3142 α ⟨3, by decide⟩ (Fin.mk_lt_mk.mpr (by decide)))
        ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
          (le_max_left _ _)
      · exact lt_of_le_of_lt (min_le_left _ _)
          (lt_min (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
    have h1_inc : α ⟨1, by decide⟩ = increasingPerm (α ⟨1, by decide⟩).size (α _).size_pos := by
      rw [eq_increasingPerm_iff]; refine ⟨rfl, fun u v huv ↦ ?_⟩
      by_contra hnot_lt
      have hvu : (α ⟨1, by decide⟩).perm v < (α ⟨1, by decide⟩).perm u :=
        lt_of_le_of_ne (not_lt.mp hnot_lt) (fun h ↦ huv.ne ((α _).perm.injective h.symm))
      have hvu' : (perm3142.inflate α).perm (inflateBlockEmb perm3142 α ⟨1, by decide⟩ v) <
          (perm3142.inflate α).perm (inflateBlockEmb perm3142 α ⟨1, by decide⟩ u) := by
        rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block]
        have := Fin.lt_def.mp hvu; omega
      let a := inflateBlockEmb perm3142 α ⟨0, by decide⟩ ⟨0, (α _).size_pos⟩
      let d := inflateBlockEmb perm3142 α ⟨3, by decide⟩ ⟨0, (α _).size_pos⟩
      refine hbas a (inflateBlockEmb perm3142 α ⟨1, by decide⟩ u)
        (inflateBlockEmb perm3142 α ⟨1, by decide⟩ v) d
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm3142 α ⟨1, by decide⟩ huv)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide))) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
          (le_max_left _ _)
      · exact lt_of_le_of_lt (min_le_left _ _)
          (lt_min (hlt_b (by decide) _ _) hvu')
    have h2_inc : α ⟨2, by decide⟩ = increasingPerm (α ⟨2, by decide⟩).size (α _).size_pos := by
      rw [eq_increasingPerm_iff]; refine ⟨rfl, fun u v huv ↦ ?_⟩
      by_contra hnot_lt
      have hvu : (α ⟨2, by decide⟩).perm v < (α ⟨2, by decide⟩).perm u :=
        lt_of_le_of_ne (not_lt.mp hnot_lt) (fun h ↦ huv.ne ((α _).perm.injective h.symm))
      have hvu' : (perm3142.inflate α).perm (inflateBlockEmb perm3142 α ⟨2, by decide⟩ v) <
          (perm3142.inflate α).perm (inflateBlockEmb perm3142 α ⟨2, by decide⟩ u) := by
        rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block]
        have := Fin.lt_def.mp hvu; omega
      let a := inflateBlockEmb perm3142 α ⟨0, by decide⟩ ⟨0, (α _).size_pos⟩
      let d := inflateBlockEmb perm3142 α ⟨3, by decide⟩ ⟨0, (α _).size_pos⟩
      refine hbas a (inflateBlockEmb perm3142 α ⟨2, by decide⟩ u)
        (inflateBlockEmb perm3142 α ⟨2, by decide⟩ v) d
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm3142 α ⟨2, by decide⟩ huv)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide))) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt hvu' (hlt_b (by decide) _ _)) (le_max_right _ _)
      · exact lt_of_le_of_lt (min_le_right _ _)
          (lt_min (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
    let ℓ := (α ⟨1, by decide⟩).size
    have hℓ1 : 1 ≤ ℓ := (α _).size_pos
    have hℓ2 : ℓ ≤ n - 3 := by have := (α ⟨2, by decide⟩).size_pos; omega
    rw [mem_inflate3142BasisPFinset_iff hn]
    refine ⟨ℓ, hℓ1, hℓ2, congrArg perm3142.inflate ?_⟩
    funext r; rcases fin4_eq_cases size_perm3142 r with rfl | rfl | rfl | rfl
    · exact eq_perm1_of_size_eq_one h0
    · exact h1_inc
    · exact h2_inc.trans (increasingPerm_congr (by omega))
    · exact eq_perm1_of_size_eq_one h3
  · intro hmem
    rw [mem_inflate3142BasisPFinset_iff hn] at hmem
    rcases hmem with ⟨ℓ, h1, h2, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [avoidsFinset_basisP_iff]
    let f : Fin perm3142.size → PatternPerm :=
      ![perm1, increasingPerm ℓ h1, increasingPerm (n - ℓ - 2) (by omega), perm1]
    change ∀ i j k l : Fin (perm3142.inflate f).size, i < j → j < k → k < l →
      ¬ (max ((perm3142.inflate f).perm k) ((perm3142.inflate f).perm l) <
          max ((perm3142.inflate f).perm i) ((perm3142.inflate f).perm j) ∧
         min ((perm3142.inflate f).perm k) ((perm3142.inflate f).perm l) <
          min ((perm3142.inflate f).perm i) ((perm3142.inflate f).perm j))
    rintro i j k l hij hjk hkl ⟨hmax, hmin⟩
    obtain ⟨ri, ai, rfl⟩ := exists_inflateBlockEmb perm3142 f i
    obtain ⟨rj, aj, rfl⟩ := exists_inflateBlockEmb perm3142 f j
    obtain ⟨rk, ak, rfl⟩ := exists_inflateBlockEmb perm3142 f k
    obtain ⟨rl, al, rfl⟩ := exists_inflateBlockEmb perm3142 f l
    have hblk_le : ∀ {x y : Fin perm3142.size} {ax : Fin (f x).size} {ay : Fin (f y).size},
        inflateBlockEmb perm3142 f x ax < inflateBlockEmb perm3142 f y ay →
        x < y ∨ (∃ _ : x = y, ax.val < ay.val) := by
      intro x y ax ay h
      rcases inflateBlockEmb_lt_iff.mp h with hlt | ⟨rfl, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, Fin.lt_def.mp hlt⟩
    have hinner : ∀ (r : Fin perm3142.size), r.val = 1 ∨ r.val = 2 →
        ∀ a b : Fin (f r).size, a < b →
          (perm3142.inflate f).perm (inflateBlockEmb perm3142 f r a) <
            (perm3142.inflate f).perm (inflateBlockEmb perm3142 f r b) := by
      intro r hr a b hab
      rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block]
      have hinc : ((f r).perm a).val < ((f r).perm b).val := by
        rcases hr with hr1 | hr2
        · have hr' : r = ⟨1, by decide⟩ := Fin.ext hr1
          have heq : f r = increasingPerm ℓ h1 := congrArg f hr'
          rw [perm_val_congr heq, perm_val_congr heq, val_perm_increasingPerm,
            val_perm_increasingPerm]; exact Fin.lt_def.mp hab
        · have hr' : r = ⟨2, by decide⟩ := Fin.ext hr2
          have heq : f r = increasingPerm (n - ℓ - 2) (by omega) := congrArg f hr'
          rw [perm_val_congr heq, perm_val_congr heq, val_perm_increasingPerm,
            val_perm_increasingPerm]; exact Fin.lt_def.mp hab
      omega
    have hlt_blk : ∀ {x y : Fin perm3142.size} {ax : Fin (f x).size} {ay : Fin (f y).size},
        x ≠ y → perm3142.perm x < perm3142.perm y →
        (perm3142.inflate f).perm (inflateBlockEmb perm3142 f x ax) <
          (perm3142.inflate f).perm (inflateBlockEmb perm3142 f y ay) :=
      fun hne hxy ↦ (perm_inflate_block_lt_iff hne _ _).mpr hxy
    have hsz1 : ∀ (r : Fin perm3142.size), (f r).size = 1 →
        ∀ a b : Fin (f r).size, ¬ a.val < b.val := fun r hr a b hab ↦ by
      have ha := a.isLt; have hb := b.isLt; omega
    have hrij : ri ≤ rj := (hblk_le hij).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
    have hrjk : rj ≤ rk := (hblk_le hjk).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
    have hrkl : rk ≤ rl := (hblk_le hkl).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
    have hrk_val : rk.val < 4 := by simpa [size_perm3142] using rk.isLt
    have hrl_val : rl.val < 4 := by simpa [size_perm3142] using rl.isLt
    have hrk0 : rk.val ≠ 0 := by
      intro h0
      have hi0 : ri = ⟨0, by decide⟩ :=
        Fin.ext (by have := Fin.le_def.mp (hrij.trans hrjk); dsimp; omega)
      have hj0 : rj = ⟨0, by decide⟩ := Fin.ext (by have := Fin.le_def.mp hrjk; dsimp; omega)
      subst hi0 hj0
      rcases hblk_le hij with hlt | ⟨_, ha⟩
      · exact lt_irrefl _ hlt
      · exact hsz1 ⟨0, by decide⟩ rfl ai aj ha
    have hnot_rl2 : rl.val ≠ 2 := by
      intro hl2
      have hl_eq : rl = ⟨2, by decide⟩ := Fin.ext hl2
      subst hl_eq
      have hj_lt : (perm3142.inflate f).perm (inflateBlockEmb perm3142 f rj aj) <
          (perm3142.inflate f).perm (inflateBlockEmb perm3142 f ⟨2, by decide⟩ al) := by
        rcases lt_or_eq_of_le (hrjk.trans hrkl) with hlt | heq
        · exact hlt_blk hlt.ne (by
            have : rj.val < 2 := Fin.lt_def.mp hlt
            rcases (by omega : rj.val = 0 ∨ rj.val = 1) with hr0 | hr1
            · rw [show rj = ⟨0, by decide⟩ from Fin.ext hr0]; decide
            · rw [show rj = ⟨1, by decide⟩ from Fin.ext hr1]; decide)
        · have hj2 : rj = ⟨2, by decide⟩ := heq
          have hk2 : rk = ⟨2, by decide⟩ := le_antisymm hrkl (heq ▸ hrjk)
          subst hj2 hk2
          have hajk : aj < ak :=
            Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          have hakl : ak < al :=
            Fin.lt_def.mpr ((hblk_le hkl).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          exact hinner ⟨2, by decide⟩ (Or.inr rfl) aj al (lt_trans hajk hakl)
      have hi_lt : (perm3142.inflate f).perm (inflateBlockEmb perm3142 f ri ai) <
          (perm3142.inflate f).perm (inflateBlockEmb perm3142 f ⟨2, by decide⟩ al) := by
        rcases lt_or_eq_of_le (hrij.trans (hrjk.trans hrkl)) with hlt | heq
        · exact hlt_blk hlt.ne (by
            have : ri.val < 2 := Fin.lt_def.mp hlt
            rcases (by omega : ri.val = 0 ∨ ri.val = 1) with hr0 | hr1
            · rw [show ri = ⟨0, by decide⟩ from Fin.ext hr0]; decide
            · rw [show ri = ⟨1, by decide⟩ from Fin.ext hr1]; decide)
        · have hi2 : ri = ⟨2, by decide⟩ := heq
          have hj2 : rj = ⟨2, by decide⟩ := le_antisymm (hrjk.trans hrkl) (heq ▸ hrij)
          have hk2 : rk = ⟨2, by decide⟩ := le_antisymm hrkl (hj2 ▸ hrjk)
          subst hi2 hj2 hk2
          have haij : ai < aj :=
            Fin.lt_def.mpr ((hblk_le hij).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          have hajk : aj < ak :=
            Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          have hakl : ak < al :=
            Fin.lt_def.mpr ((hblk_le hkl).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          exact hinner ⟨2, by decide⟩ (Or.inr rfl) ai al (lt_trans haij (lt_trans hajk hakl))
      exact not_lt_of_ge (le_trans (le_of_lt (max_lt hi_lt hj_lt)) (le_max_right _ _)) hmax
    have hnot_rk2 : rk.val ≠ 2 := by
      intro hk2
      have hk_eq : rk = ⟨2, by decide⟩ := Fin.ext hk2
      subst hk_eq
      have hj_lt : (perm3142.inflate f).perm (inflateBlockEmb perm3142 f rj aj) <
          (perm3142.inflate f).perm (inflateBlockEmb perm3142 f ⟨2, by decide⟩ ak) := by
        rcases lt_or_eq_of_le hrjk with hlt | heq
        · exact hlt_blk hlt.ne (by
            have : rj.val < 2 := Fin.lt_def.mp hlt
            rcases (by omega : rj.val = 0 ∨ rj.val = 1) with hr0 | hr1
            · rw [show rj = ⟨0, by decide⟩ from Fin.ext hr0]; decide
            · rw [show rj = ⟨1, by decide⟩ from Fin.ext hr1]; decide)
        · subst heq
          have hajk : aj < ak :=
            Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          exact hinner ⟨2, by decide⟩ (Or.inr rfl) aj ak hajk
      have hi_lt : (perm3142.inflate f).perm (inflateBlockEmb perm3142 f ri ai) <
          (perm3142.inflate f).perm (inflateBlockEmb perm3142 f ⟨2, by decide⟩ ak) := by
        rcases lt_or_eq_of_le (hrij.trans hrjk) with hlt | heq
        · exact hlt_blk hlt.ne (by
            have : ri.val < 2 := Fin.lt_def.mp hlt
            rcases (by omega : ri.val = 0 ∨ ri.val = 1) with hr0 | hr1
            · rw [show ri = ⟨0, by decide⟩ from Fin.ext hr0]; decide
            · rw [show ri = ⟨1, by decide⟩ from Fin.ext hr1]; decide)
        · have hi2 : ri = ⟨2, by decide⟩ := heq
          have hj2 : rj = ⟨2, by decide⟩ := le_antisymm hrjk (heq ▸ hrij)
          subst hi2 hj2
          have haij : ai < aj :=
            Fin.lt_def.mpr ((hblk_le hij).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          have hajk : aj < ak :=
            Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          exact hinner ⟨2, by decide⟩ (Or.inr rfl) ai ak (lt_trans haij hajk)
      exact not_lt_of_ge (le_trans (le_of_lt (max_lt hi_lt hj_lt)) (le_max_left _ _)) hmax
    have hnot_rk3 : rk.val ≠ 3 := by
      intro hk3
      have hk_eq : rk = ⟨3, by decide⟩ := Fin.ext hk3
      have hl_eq : rl = ⟨3, by decide⟩ := Fin.ext (by have := Fin.le_def.mp hrkl; dsimp; omega)
      subst hk_eq hl_eq
      rcases hblk_le hkl with hlt | ⟨_, ha⟩
      · exact lt_irrefl _ hlt
      · exact hsz1 ⟨3, by decide⟩ rfl ak al ha
    have hrk1 : rk = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
    subst hrk1
    have hrj1 : rj = ⟨1, by decide⟩ := by
      rcases lt_or_eq_of_le hrjk with hlt | rfl
      · have hj0 : rj = ⟨0, by decide⟩ := Fin.ext (by have := Fin.lt_def.mp hlt; dsimp; omega)
        have hi0 : ri = ⟨0, by decide⟩ :=
          Fin.ext (by have := Fin.le_def.mp hrij; rw [hj0] at *; dsimp at *; omega)
        subst hi0 hj0
        rcases hblk_le hij with hlt' | ⟨_, ha⟩
        · exact absurd hlt' (lt_irrefl _)
        · exact absurd ha (hsz1 ⟨0, by decide⟩ rfl ai aj)
      · rfl
    subst hrj1
    have hajk : aj < ak :=
      Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
    have hjk_val := hinner ⟨1, by decide⟩ (Or.inl rfl) aj ak hajk
    have hjl_val : (perm3142.inflate f).perm (inflateBlockEmb perm3142 f ⟨1, by decide⟩ aj) <
        (perm3142.inflate f).perm (inflateBlockEmb perm3142 f rl al) := by
      rcases lt_or_eq_of_le hrkl with hlt | rfl
      · have hne : (⟨1, by decide⟩ : Fin perm3142.size) ≠ rl := hlt.ne
        refine hlt_blk hne ?_
        have := Fin.lt_def.mp hlt
        rcases (by omega : rl.val = 2 ∨ rl.val = 3) with h2 | h3
        · exact absurd h2 hnot_rl2
        · rw [show rl = ⟨3, by decide⟩ from Fin.ext h3]; decide
      · exact hinner ⟨1, by decide⟩ (Or.inl rfl) aj al (lt_trans hajk
          (Fin.lt_def.mpr ((hblk_le hkl).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))))
    exact not_lt_of_ge (le_trans (min_le_right _ _) (le_of_lt (lt_min hjk_val hjl_val))) hmin

/-! ### Lemma 2.8: Inflations of $41352$ Avoiding $\mathcal{P}$ -/

/-- The finset of size-`n` inflations of `41352` avoiding $\mathcal{P}$ (`4 ≤ n`), namely
`41352[1, I_ℓ, 1, I_{n-ℓ-3}, 1]` for `1 ≤ ℓ ≤ n - 4` (`∅` when `n = 4`). -/
def inflate41352BasisPFinset (n : ℕ) : Finset PatternPerm :=
  if 4 ≤ n then
    (Finset.Icc 1 (n - 4)).image fun ℓ ↦
      perm41352.inflate (![perm1, increasingPerm (max 1 ℓ) (by omega), perm1,
        increasingPerm (max 1 (n - ℓ - 3)) (by omega), perm1] :
        Fin perm41352.size → PatternPerm)
  else ∅

theorem inflate41352BasisPFinset_def (n : ℕ) :
    inflate41352BasisPFinset n =
      if 4 ≤ n then
        (Finset.Icc 1 (n - 4)).image fun ℓ ↦
          perm41352.inflate (![perm1, increasingPerm (max 1 ℓ) (by omega), perm1,
            increasingPerm (max 1 (n - ℓ - 3)) (by omega), perm1] :
            Fin perm41352.size → PatternPerm)
      else ∅ := by rfl

theorem mem_inflate41352BasisPFinset_iff {n : ℕ} (hn : 4 ≤ n) (π : PatternPerm) :
    π ∈ inflate41352BasisPFinset n ↔
      ∃ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 4),
        π = perm41352.inflate (![perm1, increasingPerm ℓ h1, perm1,
          increasingPerm (n - ℓ - 3) (by omega), perm1] :
          Fin perm41352.size → PatternPerm) := by
  rw [inflate41352BasisPFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  simp only [Finset.mem_image, Finset.mem_Icc]
  have hcongr : ∀ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n - 4),
      (perm41352.inflate (![perm1, increasingPerm (max 1 ℓ) (by omega), perm1,
        increasingPerm (max 1 (n - ℓ - 3)) (by omega), perm1] :
        Fin perm41352.size → PatternPerm)) =
      perm41352.inflate (![perm1, increasingPerm ℓ h1, perm1,
        increasingPerm (n - ℓ - 3) (by omega), perm1] :
        Fin perm41352.size → PatternPerm) := by
    intro ℓ h1 h2; refine congrArg perm41352.inflate ?_; funext r
    rcases fin5_eq_cases size_perm41352 r with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact increasingPerm_congr (by omega)
    · rfl
    · exact increasingPerm_congr (by omega)
    · rfl
  constructor
  · rintro ⟨ℓ, ⟨h1, h2⟩, rfl⟩; exact ⟨ℓ, h1, h2, hcongr ℓ h1 h2⟩
  · rintro ⟨ℓ, h1, h2, rfl⟩; exact ⟨ℓ, ⟨h1, h2⟩, hcongr ℓ h1 h2⟩

/-- Cardinality of `inflate41352BasisPFinset n` is `n - 4` for `4 ≤ n`. -/
theorem card_inflate41352BasisPFinset {n : ℕ} (hn : 4 ≤ n) :
    (inflate41352BasisPFinset n).card = n - 4 := by
  rw [inflate41352BasisPFinset_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
    Finset.card_image_of_injOn]
  · simp only [Nat.card_Icc]; omega
  · intro a ha b hb hab
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha; obtain ⟨hb1, _⟩ := Finset.mem_Icc.mp hb
    let fa : Fin perm41352.size → PatternPerm :=
      ![perm1, increasingPerm (max 1 a) (by omega), perm1,
        increasingPerm (max 1 (n - a - 3)) (by omega), perm1]
    let fb : Fin perm41352.size → PatternPerm :=
      ![perm1, increasingPerm (max 1 b) (by omega), perm1,
        increasingPerm (max 1 (n - b - 3)) (by omega), perm1]
    change perm41352.inflate fa = perm41352.inflate fb at hab
    have hfun := inflate_blocks_unique_of_four_le isSimplePerm_perm41352 (by decide) hab
    have h1 := congrArg PatternPerm.size (congrFun hfun ⟨1, by decide⟩)
    have hfa1 : fa ⟨1, by decide⟩ = increasingPerm (max 1 a) (by omega) := rfl
    have hfb1 : fb ⟨1, by decide⟩ = increasingPerm (max 1 b) (by omega) := rfl
    rw [hfa1, hfb1, size_increasingPerm, size_increasingPerm] at h1
    omega

/-- **Lemma 2.8 (`\label{Av1(P):41352}`)**: A size-`n` inflation of `41352` (`n ≥ 4`) avoids
$\mathcal{P}$ if and only if it belongs to `inflate41352BasisPFinset n` (of size `n - 4`). -/
theorem inflate41352_avoids_basisP_iff {n : ℕ} (hn : 4 ≤ n) {π : PatternPerm}
    (hsz : π.size = n) :
    ((∃ α : Fin perm41352.size → PatternPerm, π = perm41352.inflate α) ∧ π.AvoidsFinset basisP) ↔
      π ∈ inflate41352BasisPFinset n := by
  constructor
  · rintro ⟨⟨α, rfl⟩, hπ⟩
    have hsz_sum : (α ⟨0, by decide⟩).size + (α ⟨1, by decide⟩).size +
        (α ⟨2, by decide⟩).size + (α ⟨3, by decide⟩).size + (α ⟨4, by decide⟩).size = n := by
      rw [← hsz, size_inflate, Fintype.sum_equiv (finCongr size_perm41352)
        (fun r : Fin perm41352.size ↦ (α r).size)
        (fun r : Fin 5 ↦ (α (r.cast size_perm41352.symm)).size)
        (fun _ ↦ congrArg (fun u ↦ (α u).size) (Fin.ext rfl)), Fin.sum_univ_five]
      have ha0 : α ((0 : Fin 5).cast size_perm41352.symm) = α ⟨0, by decide⟩ := rfl
      have ha1 : α ((1 : Fin 5).cast size_perm41352.symm) = α ⟨1, by decide⟩ := rfl
      have ha2 : α ((2 : Fin 5).cast size_perm41352.symm) = α ⟨2, by decide⟩ := rfl
      have ha3 : α ((3 : Fin 5).cast size_perm41352.symm) = α ⟨3, by decide⟩ := rfl
      have ha4 : α ((4 : Fin 5).cast size_perm41352.symm) = α ⟨4, by decide⟩ := rfl
      rw [ha0, ha1, ha2, ha3, ha4]
    have hbas := (avoidsFinset_basisP_iff _).mp hπ
    have hlt_b : ∀ {r s : Fin perm41352.size} (hr : perm41352.perm r < perm41352.perm s)
        (i : Fin (α r).size) (j : Fin (α s).size),
        (perm41352.inflate α).perm (inflateBlockEmb perm41352 α r i) <
          (perm41352.inflate α).perm (inflateBlockEmb perm41352 α s j) :=
      fun hr i j ↦
        (perm_inflate_block_lt_iff (fun heq ↦ by subst heq; exact lt_irrefl _ hr) i j).mpr hr
    have h0 : (α ⟨0, by decide⟩).size = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (α ⟨0, by decide⟩).size := by have := (α ⟨0, by decide⟩).size_pos; omega
      refine hbas (inflateBlockEmb perm41352 α ⟨0, by decide⟩ ⟨0, by omega⟩)
        (inflateBlockEmb perm41352 α ⟨0, by decide⟩ ⟨1, by omega⟩)
        (inflateBlockEmb perm41352 α ⟨1, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm41352 α ⟨2, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb_strictMono perm41352 α ⟨0, by decide⟩ (Fin.mk_lt_mk.mpr (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide))) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
          (le_max_left _ _)
      · exact lt_of_le_of_lt (min_le_left _ _)
          (lt_min (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
    have h2 : (α ⟨2, by decide⟩).size = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (α ⟨2, by decide⟩).size := by have := (α ⟨2, by decide⟩).size_pos; omega
      refine hbas (inflateBlockEmb perm41352 α ⟨0, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm41352 α ⟨2, by decide⟩ ⟨0, by omega⟩)
        (inflateBlockEmb perm41352 α ⟨2, by decide⟩ ⟨1, by omega⟩)
        (inflateBlockEmb perm41352 α ⟨4, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm41352 α ⟨2, by decide⟩ (Fin.mk_lt_mk.mpr (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide))) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
          (le_max_left _ _)
      · exact lt_of_le_of_lt (min_le_right _ _)
          (lt_min (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
    have h4 : (α ⟨4, by decide⟩).size = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (α ⟨4, by decide⟩).size := by have := (α ⟨4, by decide⟩).size_pos; omega
      refine hbas (inflateBlockEmb perm41352 α ⟨0, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm41352 α ⟨2, by decide⟩ ⟨0, (α _).size_pos⟩)
        (inflateBlockEmb perm41352 α ⟨4, by decide⟩ ⟨0, by omega⟩)
        (inflateBlockEmb perm41352 α ⟨4, by decide⟩ ⟨1, by omega⟩)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm41352 α ⟨4, by decide⟩ (Fin.mk_lt_mk.mpr (by decide)))
        ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
          (le_max_left _ _)
      · exact lt_of_le_of_lt (min_le_right _ _)
          (lt_min (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
    have h1_inc : α ⟨1, by decide⟩ = increasingPerm (α ⟨1, by decide⟩).size (α _).size_pos := by
      rw [eq_increasingPerm_iff]; refine ⟨rfl, fun u v huv ↦ ?_⟩
      by_contra hnot_lt
      have hvu : (α ⟨1, by decide⟩).perm v < (α ⟨1, by decide⟩).perm u :=
        lt_of_le_of_ne (not_lt.mp hnot_lt) (fun h ↦ huv.ne ((α _).perm.injective h.symm))
      have hvu' : (perm41352.inflate α).perm (inflateBlockEmb perm41352 α ⟨1, by decide⟩ v) <
          (perm41352.inflate α).perm (inflateBlockEmb perm41352 α ⟨1, by decide⟩ u) := by
        rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block]
        have := Fin.lt_def.mp hvu; omega
      let a := inflateBlockEmb perm41352 α ⟨0, by decide⟩ ⟨0, (α _).size_pos⟩
      let e := inflateBlockEmb perm41352 α ⟨4, by decide⟩ ⟨0, (α _).size_pos⟩
      refine hbas a (inflateBlockEmb perm41352 α ⟨1, by decide⟩ u)
        (inflateBlockEmb perm41352 α ⟨1, by decide⟩ v) e
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm41352 α ⟨1, by decide⟩ huv)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide))) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
          (le_max_left _ _)
      · exact lt_of_le_of_lt (min_le_left _ _) (lt_min (hlt_b (by decide) _ _) hvu')
    have h3_inc : α ⟨3, by decide⟩ = increasingPerm (α ⟨3, by decide⟩).size (α _).size_pos := by
      rw [eq_increasingPerm_iff]; refine ⟨rfl, fun u v huv ↦ ?_⟩
      by_contra hnot_lt
      have hvu : (α ⟨3, by decide⟩).perm v < (α ⟨3, by decide⟩).perm u :=
        lt_of_le_of_ne (not_lt.mp hnot_lt) (fun h ↦ huv.ne ((α _).perm.injective h.symm))
      have hvu' : (perm41352.inflate α).perm (inflateBlockEmb perm41352 α ⟨3, by decide⟩ v) <
          (perm41352.inflate α).perm (inflateBlockEmb perm41352 α ⟨3, by decide⟩ u) := by
        rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block]
        have := Fin.lt_def.mp hvu; omega
      let a := inflateBlockEmb perm41352 α ⟨0, by decide⟩ ⟨0, (α _).size_pos⟩
      let e := inflateBlockEmb perm41352 α ⟨4, by decide⟩ ⟨0, (α _).size_pos⟩
      refine hbas a (inflateBlockEmb perm41352 α ⟨3, by decide⟩ u)
        (inflateBlockEmb perm41352 α ⟨3, by decide⟩ v) e
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide)))
        (inflateBlockEmb_strictMono perm41352 α ⟨3, by decide⟩ huv)
        (inflateBlockEmb_lt_iff.mpr (Or.inl (by decide))) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le (max_lt hvu' (hlt_b (by decide) _ _)) (le_max_right _ _)
      · exact lt_of_le_of_lt (min_le_right _ _)
          (lt_min (hlt_b (by decide) _ _) (hlt_b (by decide) _ _))
    let ℓ := (α ⟨1, by decide⟩).size
    have hℓ1 : 1 ≤ ℓ := (α _).size_pos
    have hℓ2 : ℓ ≤ n - 4 := by have := (α ⟨3, by decide⟩).size_pos; omega
    rw [mem_inflate41352BasisPFinset_iff hn]
    refine ⟨ℓ, hℓ1, hℓ2, congrArg perm41352.inflate ?_⟩
    funext r; rcases fin5_eq_cases size_perm41352 r with rfl | rfl | rfl | rfl | rfl
    · exact eq_perm1_of_size_eq_one h0
    · exact h1_inc
    · exact eq_perm1_of_size_eq_one h2
    · exact h3_inc.trans (increasingPerm_congr (by omega))
    · exact eq_perm1_of_size_eq_one h4
  · intro hmem
    rw [mem_inflate41352BasisPFinset_iff hn] at hmem
    rcases hmem with ⟨ℓ, h1, h2, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [avoidsFinset_basisP_iff]
    let f : Fin perm41352.size → PatternPerm :=
      ![perm1, increasingPerm ℓ h1, perm1, increasingPerm (n - ℓ - 3) (by omega), perm1]
    change ∀ i j k l : Fin (perm41352.inflate f).size, i < j → j < k → k < l →
      ¬ (max ((perm41352.inflate f).perm k) ((perm41352.inflate f).perm l) <
          max ((perm41352.inflate f).perm i) ((perm41352.inflate f).perm j) ∧
         min ((perm41352.inflate f).perm k) ((perm41352.inflate f).perm l) <
          min ((perm41352.inflate f).perm i) ((perm41352.inflate f).perm j))
    rintro i j k l hij hjk hkl ⟨hmax, hmin⟩
    obtain ⟨ri, ai, rfl⟩ := exists_inflateBlockEmb perm41352 f i
    obtain ⟨rj, aj, rfl⟩ := exists_inflateBlockEmb perm41352 f j
    obtain ⟨rk, ak, rfl⟩ := exists_inflateBlockEmb perm41352 f k
    obtain ⟨rl, al, rfl⟩ := exists_inflateBlockEmb perm41352 f l
    have hblk_le : ∀ {x y : Fin perm41352.size} {ax : Fin (f x).size} {ay : Fin (f y).size},
        inflateBlockEmb perm41352 f x ax < inflateBlockEmb perm41352 f y ay →
        x < y ∨ (∃ _ : x = y, ax.val < ay.val) := by
      intro x y ax ay h
      rcases inflateBlockEmb_lt_iff.mp h with hlt | ⟨rfl, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, Fin.lt_def.mp hlt⟩
    have hinner : ∀ (r : Fin perm41352.size), r.val = 1 ∨ r.val = 3 →
        ∀ a b : Fin (f r).size, a < b →
          (perm41352.inflate f).perm (inflateBlockEmb perm41352 f r a) <
            (perm41352.inflate f).perm (inflateBlockEmb perm41352 f r b) := by
      intro r hr a b hab
      rw [Fin.lt_def, val_perm_inflate_block, val_perm_inflate_block]
      have hinc : ((f r).perm a).val < ((f r).perm b).val := by
        rcases hr with hr1 | hr3
        · have hr' : r = ⟨1, by decide⟩ := Fin.ext hr1
          have heq : f r = increasingPerm ℓ h1 := congrArg f hr'
          rw [perm_val_congr heq, perm_val_congr heq, val_perm_increasingPerm,
            val_perm_increasingPerm]; exact Fin.lt_def.mp hab
        · have hr' : r = ⟨3, by decide⟩ := Fin.ext hr3
          have heq : f r = increasingPerm (n - ℓ - 3) (by omega) := congrArg f hr'
          rw [perm_val_congr heq, perm_val_congr heq, val_perm_increasingPerm,
            val_perm_increasingPerm]; exact Fin.lt_def.mp hab
      omega
    have hlt_blk : ∀ {x y : Fin perm41352.size} {ax : Fin (f x).size} {ay : Fin (f y).size},
        x ≠ y → perm41352.perm x < perm41352.perm y →
        (perm41352.inflate f).perm (inflateBlockEmb perm41352 f x ax) <
          (perm41352.inflate f).perm (inflateBlockEmb perm41352 f y ay) :=
      fun hne hxy ↦ (perm_inflate_block_lt_iff hne _ _).mpr hxy
    have hsz1 : ∀ (r : Fin perm41352.size), (f r).size = 1 →
        ∀ a b : Fin (f r).size, ¬ a.val < b.val := fun r hr a b hab ↦ by
      have ha := a.isLt; have hb := b.isLt; omega
    have hrij : ri ≤ rj := (hblk_le hij).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
    have hrjk : rj ≤ rk := (hblk_le hjk).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
    have hrkl : rk ≤ rl := (hblk_le hkl).elim le_of_lt (fun h ↦ h.1 ▸ le_rfl)
    have hrk_val : rk.val < 5 := by simpa [size_perm41352] using rk.isLt
    have hrl_val : rl.val < 5 := by simpa [size_perm41352] using rl.isLt
    have hrk0 : rk.val ≠ 0 := by
      intro h0
      have hi0 : ri = ⟨0, by decide⟩ :=
        Fin.ext (by have := Fin.le_def.mp (hrij.trans hrjk); dsimp; omega)
      have hj0 : rj = ⟨0, by decide⟩ := Fin.ext (by have := Fin.le_def.mp hrjk; dsimp; omega)
      subst hi0 hj0
      rcases hblk_le hij with hlt | ⟨_, ha⟩
      · exact lt_irrefl _ hlt
      · exact hsz1 ⟨0, by decide⟩ rfl ai aj ha
    have hnot_rl3 : rl.val ≠ 3 := by
      intro hl3
      have hl_eq : rl = ⟨3, by decide⟩ := Fin.ext hl3
      subst hl_eq
      have hj_lt : (perm41352.inflate f).perm (inflateBlockEmb perm41352 f rj aj) <
          (perm41352.inflate f).perm (inflateBlockEmb perm41352 f ⟨3, by decide⟩ al) := by
        rcases lt_or_eq_of_le (hrjk.trans hrkl) with hlt | heq
        · exact hlt_blk hlt.ne (by
            have : rj.val < 3 := Fin.lt_def.mp hlt
            rcases (by omega : rj.val = 0 ∨ rj.val = 1 ∨ rj.val = 2) with hr0 | hr1 | hr2
            · rw [show rj = ⟨0, by decide⟩ from Fin.ext hr0]; decide
            · rw [show rj = ⟨1, by decide⟩ from Fin.ext hr1]; decide
            · rw [show rj = ⟨2, by decide⟩ from Fin.ext hr2]; decide)
        · have hj3 : rj = ⟨3, by decide⟩ := heq
          have hk3 : rk = ⟨3, by decide⟩ := le_antisymm hrkl (heq ▸ hrjk)
          subst hj3 hk3
          have hajk : aj < ak :=
            Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          have hakl : ak < al :=
            Fin.lt_def.mpr ((hblk_le hkl).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          exact hinner ⟨3, by decide⟩ (Or.inr rfl) aj al (lt_trans hajk hakl)
      have hi_lt : (perm41352.inflate f).perm (inflateBlockEmb perm41352 f ri ai) <
          (perm41352.inflate f).perm (inflateBlockEmb perm41352 f ⟨3, by decide⟩ al) := by
        rcases lt_or_eq_of_le (hrij.trans (hrjk.trans hrkl)) with hlt | heq
        · exact hlt_blk hlt.ne (by
            have : ri.val < 3 := Fin.lt_def.mp hlt
            rcases (by omega : ri.val = 0 ∨ ri.val = 1 ∨ ri.val = 2) with hr0 | hr1 | hr2
            · rw [show ri = ⟨0, by decide⟩ from Fin.ext hr0]; decide
            · rw [show ri = ⟨1, by decide⟩ from Fin.ext hr1]; decide
            · rw [show ri = ⟨2, by decide⟩ from Fin.ext hr2]; decide)
        · have hi3 : ri = ⟨3, by decide⟩ := heq
          have hj3 : rj = ⟨3, by decide⟩ := le_antisymm (hrjk.trans hrkl) (heq ▸ hrij)
          have hk3 : rk = ⟨3, by decide⟩ := le_antisymm hrkl (hj3 ▸ hrjk)
          subst hi3 hj3 hk3
          have haij : ai < aj :=
            Fin.lt_def.mpr ((hblk_le hij).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          have hajk : aj < ak :=
            Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          have hakl : ak < al :=
            Fin.lt_def.mpr ((hblk_le hkl).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))
          exact hinner ⟨3, by decide⟩ (Or.inr rfl) ai al (lt_trans haij (lt_trans hajk hakl))
      exact not_lt_of_ge (le_trans (le_of_lt (max_lt hi_lt hj_lt)) (le_max_right _ _)) hmax
    have hnot_rk3 : rk.val ≠ 3 := by
      intro hk3
      have hk_eq : rk = ⟨3, by decide⟩ := Fin.ext hk3
      subst hk_eq
      have hj_lt : (perm41352.inflate f).perm (inflateBlockEmb perm41352 f rj aj) <
          (perm41352.inflate f).perm (inflateBlockEmb perm41352 f ⟨3, by decide⟩ ak) := by
        rcases lt_or_eq_of_le hrjk with hlt | heq
        · exact hlt_blk hlt.ne (by
            have : rj.val < 3 := Fin.lt_def.mp hlt
            rcases (by omega : rj.val = 0 ∨ rj.val = 1 ∨ rj.val = 2) with hr0 | hr1 | hr2
            · rw [show rj = ⟨0, by decide⟩ from Fin.ext hr0]; decide
            · rw [show rj = ⟨1, by decide⟩ from Fin.ext hr1]; decide
            · rw [show rj = ⟨2, by decide⟩ from Fin.ext hr2]; decide)
        · subst heq
          exact hinner ⟨3, by decide⟩ (Or.inr rfl) aj ak
            (Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2)))
      have hi_lt : (perm41352.inflate f).perm (inflateBlockEmb perm41352 f ri ai) <
          (perm41352.inflate f).perm (inflateBlockEmb perm41352 f ⟨3, by decide⟩ ak) := by
        rcases lt_or_eq_of_le (hrij.trans hrjk) with hlt | heq
        · exact hlt_blk hlt.ne (by
            have : ri.val < 3 := Fin.lt_def.mp hlt
            rcases (by omega : ri.val = 0 ∨ ri.val = 1 ∨ ri.val = 2) with hr0 | hr1 | hr2
            · rw [show ri = ⟨0, by decide⟩ from Fin.ext hr0]; decide
            · rw [show ri = ⟨1, by decide⟩ from Fin.ext hr1]; decide
            · rw [show ri = ⟨2, by decide⟩ from Fin.ext hr2]; decide)
        · have hi3 : ri = ⟨3, by decide⟩ := heq
          have hj3 : rj = ⟨3, by decide⟩ := le_antisymm hrjk (heq ▸ hrij)
          subst hi3 hj3
          exact hinner ⟨3, by decide⟩ (Or.inr rfl) ai ak (lt_trans
            (Fin.lt_def.mpr ((hblk_le hij).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2)))
            (Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))))
      exact not_lt_of_ge (le_trans (le_of_lt (max_lt hi_lt hj_lt)) (le_max_left _ _)) hmax
    have hnot_rk4 : rk.val ≠ 4 := by
      intro hk4
      have hk_eq : rk = ⟨4, by decide⟩ := Fin.ext hk4
      have hl_eq : rl = ⟨4, by decide⟩ := Fin.ext (by have := Fin.le_def.mp hrkl; dsimp; omega)
      subst hk_eq hl_eq
      rcases hblk_le hkl with hlt | ⟨_, ha⟩
      · exact lt_irrefl _ hlt
      · exact hsz1 ⟨4, by decide⟩ rfl ak al ha
    have hrk12 : rk.val = 1 ∨ rk.val = 2 := by omega
    have hrj1 : rj = ⟨1, by decide⟩ := by
      have hrj_le : rj.val ≤ 2 := by have := Fin.le_def.mp hrjk; omega
      rcases (by omega : rj.val = 0 ∨ rj.val = 1 ∨ rj.val = 2) with h0 | h1 | h2
      · have hj0 : rj = ⟨0, by decide⟩ := Fin.ext h0
        have hi0 : ri = ⟨0, by decide⟩ :=
          Fin.ext (by have := Fin.le_def.mp hrij; rw [hj0] at *; dsimp at *; omega)
        subst hi0 hj0
        rcases hblk_le hij with hlt | ⟨_, ha⟩
        · exact absurd hlt (lt_irrefl _)
        · exact absurd ha (hsz1 ⟨0, by decide⟩ rfl ai aj)
      · exact Fin.ext h1
      · have hj2 : rj = ⟨2, by decide⟩ := Fin.ext h2
        have hk2 : rk = ⟨2, by decide⟩ := Fin.ext (by have := Fin.le_def.mp hrjk; dsimp; omega)
        subst hj2 hk2
        rcases hblk_le hjk with hlt | ⟨_, ha⟩
        · exact absurd hlt (lt_irrefl _)
        · exact absurd ha (hsz1 ⟨2, by decide⟩ rfl aj ak)
    subst hrj1
    have hjk_val : (perm41352.inflate f).perm (inflateBlockEmb perm41352 f ⟨1, by decide⟩ aj) <
        (perm41352.inflate f).perm (inflateBlockEmb perm41352 f rk ak) := by
      rcases hrk12 with hk1 | hk2
      · have hk_eq : rk = ⟨1, by decide⟩ := Fin.ext hk1; subst hk_eq
        exact hinner ⟨1, by decide⟩ (Or.inl rfl) aj ak
          (Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2)))
      · have hk_eq : rk = ⟨2, by decide⟩ := Fin.ext hk2; subst hk_eq
        exact hlt_blk (by decide) (by decide)
    have hjl_val : (perm41352.inflate f).perm (inflateBlockEmb perm41352 f ⟨1, by decide⟩ aj) <
        (perm41352.inflate f).perm (inflateBlockEmb perm41352 f rl al) := by
      rcases lt_or_eq_of_le (hrjk.trans hrkl) with hlt | heq
      · have hl_ne : (⟨1, by decide⟩ : Fin perm41352.size) ≠ rl := hlt.ne
        have : 2 ≤ rl.val := Fin.lt_def.mp hlt
        refine hlt_blk hl_ne ?_
        rcases (by omega : rl.val = 2 ∨ rl.val = 3 ∨ rl.val = 4) with hl2 | hl3 | hl4
        · rw [show rl = ⟨2, by decide⟩ from Fin.ext hl2]; decide
        · exact absurd hl3 hnot_rl3
        · rw [show rl = ⟨4, by decide⟩ from Fin.ext hl4]; decide
      · have hl1 : rl = ⟨1, by decide⟩ := heq.symm
        have hk1 : rk = ⟨1, by decide⟩ := le_antisymm (heq.symm ▸ hrkl) hrjk
        subst hk1 hl1
        exact hinner ⟨1, by decide⟩ (Or.inl rfl) aj al (lt_trans
          (Fin.lt_def.mpr ((hblk_le hjk).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2)))
          (Fin.lt_def.mpr ((hblk_le hkl).elim (fun h ↦ absurd h (lt_irrefl _)) (·.2))))
    exact not_lt_of_ge (le_trans (min_le_right _ _) (le_of_lt (lt_min hjk_val hjl_val))) hmin

/-! ### Theorem 2.9: Enumeration Recurrence for $Av_n(\mathcal{P})$ and Wilf Equivalence -/

/-- The finset of sum-indecomposable permutations of size `n` avoiding $\mathcal{P}$. -/
def sumIndecompBasisPFinset (n : ℕ) : Finset PatternPerm :=
  (avoidsFinsetOfSize n basisP).filter PatternPerm.IsSumIrreducible

theorem sumIndecompBasisPFinset_def (n : ℕ) :
    sumIndecompBasisPFinset n =
      (avoidsFinsetOfSize n basisP).filter PatternPerm.IsSumIrreducible := by rfl

@[simp, grind =] theorem mem_sumIndecompBasisPFinset_iff {n : ℕ} {π : PatternPerm} :
    π ∈ sumIndecompBasisPFinset n ↔
      π.size = n ∧ π.AvoidsFinset basisP ∧ π.IsSumIrreducible := by
  simp [sumIndecompBasisPFinset_def, and_assoc]

/-- For `n ≥ 4`, `skewDecompBasisPFinset n` and `inflate3142BasisPFinset n` are disjoint. -/
theorem disjoint_skewDecompBasisPFinset_inflate3142 {n : ℕ} (hn : 4 ≤ n) :
    Disjoint (skewDecompBasisPFinset n) (inflate3142BasisPFinset n) := by
  rw [Finset.disjoint_left]
  intro π h1 h2
  rw [mem_inflate3142BasisPFinset_iff hn] at h2
  rcases h2 with ⟨ℓ, h1', h2', rfl⟩
  have hsz : (perm3142.inflate (![perm1, increasingPerm ℓ h1',
      increasingPerm (n - ℓ - 2) (by omega), perm1] :
      Fin perm3142.size → PatternPerm)).size = n := by
    rw [size_perm3142_inflate, size_perm1, size_increasingPerm, size_increasingPerm]; omega
  have hskew := ((skewDecomposable_avoids_basisP_iff hn hsz).mpr h1).1
  exact (isSkewIrreducible_iff _).mp
    (isSkewIrreducible_inflate_of_isSimplePerm_of_four_le
      isSimplePerm_perm3142 (by decide) _) hskew

/-- For `n ≥ 4`, `skewDecompBasisPFinset n` and `inflate41352BasisPFinset n` are disjoint. -/
theorem disjoint_skewDecompBasisPFinset_inflate41352 {n : ℕ} (hn : 4 ≤ n) :
    Disjoint (skewDecompBasisPFinset n) (inflate41352BasisPFinset n) := by
  rw [Finset.disjoint_left]
  intro π h1 h2
  rw [mem_inflate41352BasisPFinset_iff hn] at h2
  rcases h2 with ⟨ℓ, h1', h2', rfl⟩
  have hsz : (perm41352.inflate (![perm1, increasingPerm ℓ h1', perm1,
      increasingPerm (n - ℓ - 3) (by omega), perm1] :
      Fin perm41352.size → PatternPerm)).size = n := by
    rw [size_perm41352_inflate, size_perm1, size_increasingPerm, size_increasingPerm]; omega
  have hskew := ((skewDecomposable_avoids_basisP_iff hn hsz).mpr h1).1
  exact (isSkewIrreducible_iff _).mp
    (isSkewIrreducible_inflate_of_isSimplePerm_of_four_le
      isSimplePerm_perm41352 (by decide) _) hskew

/-- For `n ≥ 4`, `inflate3142BasisPFinset n` and `inflate41352BasisPFinset n` are disjoint. -/
theorem disjoint_inflate3142_inflate41352 {n : ℕ} (hn : 4 ≤ n) :
    Disjoint (inflate3142BasisPFinset n) (inflate41352BasisPFinset n) := by
  rw [Finset.disjoint_left]
  intro π h1 h2
  rw [mem_inflate3142BasisPFinset_iff hn] at h1
  rw [mem_inflate41352BasisPFinset_iff hn] at h2
  rcases h1 with ⟨ℓ₁, _, _, rfl⟩
  rcases h2 with ⟨ℓ₂, _, _, heq⟩
  have hq := inflate_simple_quotient_unique isSimplePerm_perm3142 isSimplePerm_perm41352
    (by decide) (by decide) heq
  exact (by decide : perm3142 ≠ perm41352) hq

/-- For `n ≥ 4`, the sum-indecomposable permutations in `Av_n(\mathcal{P})` form the disjoint
union of `skewDecompBasisPFinset n`, `inflate3142BasisPFinset n`, and
`inflate41352BasisPFinset n`. -/
theorem sumIndecompBasisPFinset_eq_union {n : ℕ} (hn : 4 ≤ n) :
    sumIndecompBasisPFinset n =
      skewDecompBasisPFinset n ∪ inflate3142BasisPFinset n ∪ inflate41352BasisPFinset n := by
  ext π
  simp only [mem_sumIndecompBasisPFinset_iff, Finset.mem_union]
  constructor
  · rintro ⟨hsz, hπ, hind⟩
    obtain ⟨σ, hσ, hσ2, α, hπ_eq⟩ := exists_inflate_isSimplePerm_of_two_le (by omega : 2 ≤ π.size)
    have hσ_av : σ.AvoidsFinset basisP := hπ.anti_left (hπ_eq ▸ le_inflate_base σ α)
    rcases (isSimplePerm_avoids_basisP_iff hσ).mp hσ_av with rfl | rfl | rfl | rfl | rfl
    · simp [size_perm1] at hσ2
    · exfalso
      refine (isSumIrreducible_iff _).mp hind
        ((isSumReducible_iff_exists_directSum _).mpr ⟨α 0, α 1, ?_⟩)
      rw [hπ_eq, perm12_inflate]
    · exact Or.inl (Or.inl ((skewDecomposable_avoids_basisP_iff hn hsz).mp
        ⟨by rw [hπ_eq, perm21_inflate]; exact isSkewReducible_skewSum (α 0) (α 1), hπ⟩))
    · exact Or.inl (Or.inr ((inflate3142_avoids_basisP_iff hn hsz).mp ⟨⟨α, hπ_eq⟩, hπ⟩))
    · exact Or.inr ((inflate41352_avoids_basisP_iff hn hsz).mp ⟨⟨α, hπ_eq⟩, hπ⟩)
  · rintro ((h1 | h2) | h3)
    · have hsz : π.size = n := by
        rw [mem_skewDecompBasisPFinset_iff hn] at h1
        rcases h1 with rfl | rfl | rfl | rfl
        · rw [← skewSumPerm_eq_perm21_inflate, size_skewSum, size_perm1, size_increasingPerm]
          omega
        · rw [inflate_perm312_eq_skewSum_directSum, size_skewSum, size_directSum, size_perm1,
            size_increasingPerm, size_perm21]; omega
        · rw [← skewSumPerm_eq_perm21_inflate, size_skewSum, size_increasingPerm, size_perm1]
          omega
        · rw [inflate_perm231_eq_directSum_skewSum, size_skewSum, size_directSum, size_perm21,
            size_increasingPerm, size_perm1]; omega
      obtain ⟨hskew, hπ⟩ := (skewDecomposable_avoids_basisP_iff hn hsz).mpr h1
      exact ⟨hsz, hπ, (isSumIrreducible_iff _).mpr
        (fun hsum ↦ not_isSumReducible_and_isSkewReducible π ⟨hsum, hskew⟩)⟩
    · have hsz : π.size = n := by
        rw [mem_inflate3142BasisPFinset_iff hn] at h2
        rcases h2 with ⟨ℓ, _, _, rfl⟩
        rw [size_perm3142_inflate, size_perm1, size_increasingPerm, size_increasingPerm]; omega
      obtain ⟨⟨α, hα⟩, hπ⟩ := (inflate3142_avoids_basisP_iff hn hsz).mpr h2
      refine ⟨hsz, hπ, ?_⟩
      rw [hα]
      exact isSumIrreducible_inflate_of_isSimplePerm_of_four_le
        isSimplePerm_perm3142 (by decide) α
    · have hsz : π.size = n := by
        rw [mem_inflate41352BasisPFinset_iff hn] at h3
        rcases h3 with ⟨ℓ, _, _, rfl⟩
        rw [size_perm41352_inflate, size_perm1, size_increasingPerm, size_increasingPerm]; omega
      obtain ⟨⟨α, hα⟩, hπ⟩ := (inflate41352_avoids_basisP_iff hn hsz).mpr h3
      refine ⟨hsz, hπ, ?_⟩
      rw [hα]
      exact isSumIrreducible_inflate_of_isSimplePerm_of_four_le
        isSimplePerm_perm41352 (by decide) α

/-- Number of sum-indecomposable permutations in `Av_1(\mathcal{P})` is `1`. -/
theorem card_sumIndecompBasisPFinset_one : (sumIndecompBasisPFinset 1).card = 1 := by
  have heq : sumIndecompBasisPFinset 1 = {perm1} := by
    ext π; simp only [mem_sumIndecompBasisPFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨h1, _⟩ ↦ eq_perm1_of_size_eq_one h1, ?_⟩
    rintro rfl
    exact ⟨size_perm1, erratum_lem2_5_perm1.2.1, isSumIrreducible_perm1⟩
  rw [heq, Finset.card_singleton]

/-- For every `n ≥ 2`, there are `2n - 3` sum-indecomposable permutations in
`Av_n(\mathcal{P})`. -/
theorem card_sumIndecompBasisPFinset {n : ℕ} (hn : 2 ≤ n) :
    (sumIndecompBasisPFinset n).card = 2 * n - 3 := by
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | h4
  · have heq : sumIndecompBasisPFinset 2 = {perm21} := by
      ext π; simp only [mem_sumIndecompBasisPFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨h2, _, hind⟩
        rcases eq_of_size_eq_two h2 with rfl | rfl
        · exact absurd isSumReducible_perm12 ((isSumIrreducible_iff _).mp hind)
        · rfl
      · rintro rfl
        refine ⟨size_perm21, avoidsFinset_of_size_lt (fun σ hσ ↦ ?_), isSumIrreducible_perm21⟩
        rw [mem_basisP_iff] at hσ
        rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [heq, Finset.card_singleton]
  · have heq : sumIndecompBasisPFinset 3 = {perm231, perm312, perm321} := by
      ext π; simp only [mem_sumIndecompBasisPFinset_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h3, _, hind⟩
        rcases eq_of_size_eq_three h3 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by decide : perm123.IsSumReducible) ((isSumIrreducible_iff _).mp hind)
        · exact absurd (by decide : perm132.IsSumReducible) ((isSumIrreducible_iff _).mp hind)
        · exact absurd (by decide : perm213.IsSumReducible) ((isSumIrreducible_iff _).mp hind)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · refine ⟨size_perm231, avoidsFinset_of_size_lt (fun σ hσ ↦ ?_), by decide⟩
          rw [mem_basisP_iff] at hσ
          rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · refine ⟨size_perm312, avoidsFinset_of_size_lt (fun σ hσ ↦ ?_), by decide⟩
          rw [mem_basisP_iff] at hσ
          rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · refine ⟨size_perm321, avoidsFinset_of_size_lt (fun σ hσ ↦ ?_), by decide⟩
          rw [mem_basisP_iff] at hσ
          rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [heq, Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_singleton]
  · have hdisj3 : Disjoint (skewDecompBasisPFinset n ∪ inflate3142BasisPFinset n)
        (inflate41352BasisPFinset n) :=
      Finset.disjoint_union_left.mpr
        ⟨disjoint_skewDecompBasisPFinset_inflate41352 h4, disjoint_inflate3142_inflate41352 h4⟩
    rw [sumIndecompBasisPFinset_eq_union h4, Finset.card_union_of_disjoint hdisj3,
      Finset.card_union_of_disjoint (disjoint_skewDecompBasisPFinset_inflate3142 h4),
      card_skewDecompBasisPFinset h4, card_inflate3142BasisPFinset h4,
      card_inflate41352BasisPFinset h4]
    omega

/-- **Theorem 2.9 (`\label{theorem:Av1(P)}`, sharp recurrence)**: For all `n ≥ 4`,
`|Av_n(\mathcal{P})| = 2n - 3 + |Av_{n-1}(\mathcal{P})| + ∑_{i=2}^{n-1} (2i - 3)
|Av_{n-i}(\mathcal{P})|`. -/
theorem card_avoidsFinsetOfSize_basisP_rec {n : ℕ} (hn : 4 ≤ n) :
    (avoidsFinsetOfSize n basisP).card =
      2 * n - 3 + (avoidsFinsetOfSize (n - 1) basisP).card +
        ∑ i ∈ Finset.Ico 2 n, (2 * i - 3) * (avoidsFinsetOfSize (n - i) basisP).card := by
  have hrec := card_avoids_directSum_rec (fun π ↦ π.AvoidsFinset basisP)
    avoidsFinset_basisP_directSum_iff (by omega : 1 ≤ n)
  have hAv : ∀ k, (permsOfSize k).filter (fun π ↦ π.AvoidsFinset basisP) =
      avoidsFinsetOfSize k basisP := fun k ↦ (avoidsFinsetOfSize_def k basisP).symm
  have hInd : ∀ k, ((permsOfSize k).filter fun π ↦ π.AvoidsFinset basisP ∧
      π.IsSumIrreducible) = sumIndecompBasisPFinset k := fun k ↦ by
    ext π; simp [mem_sumIndecompBasisPFinset_iff]
  rw [hAv n, hInd n] at hrec
  simp_rw [hInd, hAv] at hrec
  have hIco : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp), card_sumIndecompBasisPFinset_one, one_mul,
    card_sumIndecompBasisPFinset (by omega)] at hrec
  rw [hrec]
  have hsum : ∑ i ∈ Finset.Ico 2 n,
      (sumIndecompBasisPFinset i).card * (avoidsFinsetOfSize (n - i) basisP).card =
      ∑ i ∈ Finset.Ico 2 n, (2 * i - 3) * (avoidsFinsetOfSize (n - i) basisP).card := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [card_sumIndecompBasisPFinset (Finset.mem_Ico.mp hi).1]
  rw [hsum]; omega

/-- Erratum for Theorem 2.9 (`\label{theorem:Av1(P)}`): the literal sum starting at `i = 1` with
`(2i - 3)` assigns weight `2·1 - 3 = -1` (instead of `1`) to `|Av_{n-1}(\mathcal{P})|`, yielding
`4` rather than `16` at `n = 4`. -/
theorem erratum_thm2_9_i1 :
    (2 * (4 : ℤ) - 3 + ∑ i ∈ Finset.Ico 1 4,
      ((2 : ℤ) * i - 3) * (avoidsFinsetOfSize (4 - i) basisP).card) = 4 ∧
      ((avoidsFinsetOfSize 4 basisP).card : ℤ) = 16 ∧
      (2 * (4 : ℤ) - 3 + ∑ i ∈ Finset.Ico 1 4,
        ((2 : ℤ) * i - 3) * (avoidsFinsetOfSize (4 - i) basisP).card) ≠
        (avoidsFinsetOfSize 4 basisP).card := by
  have hlt4 : ∀ k < 4, ∀ σ ∈ basisP, k < σ.size := fun k hk σ hσ ↦ by
    rw [mem_basisP_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hk
  have hc1 : (avoidsFinsetOfSize 1 basisP).card = 1 :=
    card_avoidsFinsetOfSize_of_lt (by omega) (hlt4 1 (by decide))
  have hc2 : (avoidsFinsetOfSize 2 basisP).card = 2 :=
    card_avoidsFinsetOfSize_of_lt (by omega) (hlt4 2 (by decide))
  have hc3 : (avoidsFinsetOfSize 3 basisP).card = 6 :=
    card_avoidsFinsetOfSize_of_lt (by omega) (hlt4 3 (by decide))
  have hc4 : (avoidsFinsetOfSize 4 basisP).card = 16 := by
    rw [card_avoidsFinsetOfSize_basisP_rec (by omega),
      show Finset.Ico 2 4 = {2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hc1, hc2, hc3]
  have hsum14 : Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) := by decide
  have hwrong : (2 * (4 : ℤ) - 3 + ∑ i ∈ Finset.Ico 1 4,
      ((2 : ℤ) * i - 3) * (avoidsFinsetOfSize (4 - i) basisP).card) = 4 := by
    rw [hsum14, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [hc1, hc2, hc3]
  refine ⟨hwrong, by exact_mod_cast hc4, ?_⟩
  rw [hwrong, hc4]; norm_num

/-- **Wilf equivalence of $\lambda$ and $\mathcal{P}$**: for every `n ≥ 1`,
`|Av_n(\lambda)| = |Av_n(\mathcal{P})|`, proved via the identical enumerative recurrences of
Theorems 2.4 and 2.9. -/
theorem wilfEquiv_popLambda_basisP : IsWilfEquivalentPOPFinset popLambda basisP := by
  rw [isWilfEquivalentPOPFinset_def]
  intro n
  refine Nat.strongRecOn n fun m ih hm ↦ ?_
  by_cases h4 : 4 ≤ m
  · rw [card_avoidsPOPOfSize_popLambda_rec h4, card_avoidsFinsetOfSize_basisP_rec h4,
      ih (m - 1) (by omega) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi2, him⟩ := Finset.mem_Ico.mp hi
    rw [ih (m - i) (by omega) (by omega)]
  · rw [card_avoidsPOPOfSize_of_lt hm (by rw [size_popLambda]; omega),
      card_avoidsFinsetOfSize_of_lt hm fun σ hσ ↦ ?_]
    rw [mem_basisP_iff] at hσ
    have h4 : σ.size = 4 := by
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    omega

end Papers.arxiv_2101_12061
