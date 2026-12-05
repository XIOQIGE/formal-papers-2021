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

public import Papers.arxiv_2101_12061.LatticeMatrix

/-!
# Section 2.1: Structure and Enumeration of Permutations Avoiding $\lambda$

Formalization of the Section 2 setup (`popLambda`, `basisP`, index characterizations) and
Subsection 2.1 (`\label{chap:av1}`, Lemmas 2.1–2.3 and Theorem 2.4 with errata disproofs and
sharp repairs) of Yap, Wehlau, and Zaguia, *Permutations Avoiding Certain Partially-ordered
Patterns* (`arXiv:2101.12061v1`), developed under standard Lean axioms on canonical
`PaperLib.Combinatorics.PermutationPattern` and `LatticeMatrix` carriers.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Section 2 Setup: The POP $\lambda$ and the Classical Pattern Basis $\mathcal{P}$ -/

/-- The size-4 partially ordered pattern $\lambda$ with `1 > 2` and `1 > 4` in 1-based notation
(equivalently `0 > 1` and `0 > 3` on `Fin 4`). -/
def popLambda : PartiallyOrderedPattern :=
  { size := 4, size_pos := by decide,
    lt := fun i j ↦ j.val = 0 ∧ (i.val = 1 ∨ i.val = 3),
    irrefl := ⟨fun _ ⟨_h0, _h13⟩ ↦ by omega⟩,
    trans := ⟨fun _ _ _ ⟨_h0, _h13⟩ ⟨_h0', _⟩ ↦ by omega⟩ }

/-- Definitional equation for `popLambda`. -/
theorem popLambda_def :
    popLambda =
      { size := 4, size_pos := by decide,
        lt := fun i j ↦ j.val = 0 ∧ (i.val = 1 ∨ i.val = 3),
        irrefl := ⟨fun _ ⟨_h0, _h13⟩ ↦ by omega⟩,
        trans := ⟨fun _ _ _ ⟨_h0, _h13⟩ ⟨_h0', _⟩ ↦ by omega⟩ } := by
  rfl

@[simp, grind =] theorem size_popLambda : popLambda.size = 4 := by rfl

@[simp, grind =] theorem lt_popLambda_iff (i j : Fin popLambda.size) :
    popLambda.lt i j ↔ j.val = 0 ∧ (i.val = 1 ∨ i.val = 3) := by
  rfl

private lemma strictMono_fin4_of {α : Type*} [Preorder α] {a b c d : α}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMono ![a, b, c, d] := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i <;> simpa

/-- Containment of `popLambda` in `π` in terms of four indices `i < j < k < l`. -/
theorem containsPOP_popLambda_iff (π : PatternPerm) :
    π.ContainsPOP popLambda ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm j < π.perm i ∧ π.perm l < π.perm i := by
  rw [containsPOP_iff]
  constructor
  · rintro ⟨f, hf⟩
    let p0 : Fin popLambda.size := ⟨0, by simp⟩
    let p1 : Fin popLambda.size := ⟨1, by simp⟩
    let p2 : Fin popLambda.size := ⟨2, by simp⟩
    let p3 : Fin popLambda.size := ⟨3, by simp⟩
    refine ⟨f p0, f p1, f p2, f p3, f.strictMono (by decide : p0 < p1),
      f.strictMono (by decide : p1 < p2), f.strictMono (by decide : p2 < p3), ?_, ?_⟩
    · exact hf p1 p0 (by simp [p0, p1])
    · exact hf p3 p0 (by simp [p0, p3])
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hji, hli⟩
    refine ⟨OrderEmbedding.ofStrictMono ![i, j, k, l] (strictMono_fin4_of hij hjk hkl), ?_⟩
    intro u v huv
    rw [lt_popLambda_iff] at huv
    have hv : v.val = 0 := huv.1
    rcases huv.2 with hu1 | hu3
    · rw [show u = ⟨1, by simp⟩ from Fin.ext hu1,
        show v = ⟨0, by simp⟩ from Fin.ext hv]; exact hji
    · rw [show u = ⟨3, by simp⟩ from Fin.ext hu3,
        show v = ⟨0, by simp⟩ from Fin.ext hv]; exact hli

/-- Avoidance of `popLambda` in `π`: no four positions `i < j < k < l` satisfy both
`π(j) < π(i)` and `π(l) < π(i)`. -/
theorem avoidsPOP_popLambda_iff (π : PatternPerm) :
    π.AvoidsPOP popLambda ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm j < π.perm i ∧ π.perm l < π.perm i) := by
  rw [avoidsPOP_iff, containsPOP_popLambda_iff]
  push Not
  rfl

/-- Direct sums preserve and reflect `popLambda`-avoidance (`3 < 0` in `popLambda`). -/
theorem avoidsPOP_popLambda_directSum_iff (α β : PatternPerm) :
    (α.directSum β).AvoidsPOP popLambda ↔ α.AvoidsPOP popLambda ∧ β.AvoidsPOP popLambda :=
  avoidsPOP_directSum_iff_of_last_lt_first (by simp) α β

/-- The 8-pattern basis $\mathcal{P} = \{2413, 2431, 4213, 3412, 3421, 4231, 4321, 4312\}$. -/
def basisP : Finset PatternPerm :=
  {perm2413, perm2431, perm4213, perm3412, perm3421, perm4231, perm4321, perm4312}

/-- Definitional equation for `basisP`. -/
theorem basisP_def :
    basisP = {perm2413, perm2431, perm4213, perm3412, perm3421, perm4231, perm4321, perm4312} := by
  rfl

@[simp, grind =] theorem mem_basisP_iff (σ : PatternPerm) :
    σ ∈ basisP ↔
      σ = perm2413 ∨ σ = perm2431 ∨ σ = perm4213 ∨ σ = perm3412 ∨
      σ = perm3421 ∨ σ = perm4231 ∨ σ = perm4321 ∨ σ = perm4312 := by
  simp [basisP_def]

@[simp, grind =] theorem card_basisP : basisP.card = 8 := by decide

private lemma basisP_iff_max_min_mem4 {σ : PatternPerm} (hmem : σ ∈ permsOfSize 4) :
    σ ∈ basisP ↔
      max (σ.perm ⟨2 % σ.size, Nat.mod_lt _ σ.size_pos⟩)
          (σ.perm ⟨3 % σ.size, Nat.mod_lt _ σ.size_pos⟩) <
        max (σ.perm ⟨0 % σ.size, Nat.mod_lt _ σ.size_pos⟩)
            (σ.perm ⟨1 % σ.size, Nat.mod_lt _ σ.size_pos⟩) ∧
      min (σ.perm ⟨2 % σ.size, Nat.mod_lt _ σ.size_pos⟩)
          (σ.perm ⟨3 % σ.size, Nat.mod_lt _ σ.size_pos⟩) <
        min (σ.perm ⟨0 % σ.size, Nat.mod_lt _ σ.size_pos⟩)
            (σ.perm ⟨1 % σ.size, Nat.mod_lt _ σ.size_pos⟩) := by
  rw [permsOfSize_four_eq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_basisP_iff]; decide)

private lemma basisP_iff_max_min_fin4 {σ : PatternPerm} (h4 : σ.size = 4) :
    σ ∈ basisP ↔
      max (σ.perm ⟨2, by omega⟩) (σ.perm ⟨3, by omega⟩) <
        max (σ.perm ⟨0, by omega⟩) (σ.perm ⟨1, by omega⟩) ∧
      min (σ.perm ⟨2, by omega⟩) (σ.perm ⟨3, by omega⟩) <
        min (σ.perm ⟨0, by omega⟩) (σ.perm ⟨1, by omega⟩) := by
  have h := basisP_iff_max_min_mem4 (mem_permsOfSize.mpr h4)
  rwa [show (⟨2 % σ.size, Nat.mod_lt _ σ.size_pos⟩ : Fin σ.size) = ⟨2, by omega⟩ from
      Fin.ext (by dsimp only; rw [h4]),
    show (⟨3 % σ.size, Nat.mod_lt _ σ.size_pos⟩ : Fin σ.size) = ⟨3, by omega⟩ from
      Fin.ext (by dsimp only; rw [h4]),
    show (⟨0 % σ.size, Nat.mod_lt _ σ.size_pos⟩ : Fin σ.size) = ⟨0, by omega⟩ from
      Fin.ext (by dsimp only; rw [h4]),
    show (⟨1 % σ.size, Nat.mod_lt _ σ.size_pos⟩ : Fin σ.size) = ⟨1, by omega⟩ from
      Fin.ext (by dsimp only; rw [h4])] at h

/-- Containment of some pattern in `basisP` holds iff there exist `i < j < k < l` with
`max (π k) (π l) < max (π i) (π j)` and `min (π k) (π l) < min (π i) (π j)`. -/
theorem contains_basisP_iff (π : PatternPerm) :
    (∃ σ ∈ basisP, σ ≤ π) ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        max (π.perm k) (π.perm l) < max (π.perm i) (π.perm j) ∧
        min (π.perm k) (π.perm l) < min (π.perm i) (π.perm j) := by
  constructor
  · rintro ⟨σ, hσ, hle⟩
    have h4 : σ.size = 4 := by
      rw [mem_basisP_iff] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hcond := (basisP_iff_max_min_fin4 h4).mp hσ
    rcases le_iff_nonempty_embedding.mp hle with ⟨f⟩
    refine ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩,
      f.strictMono (Fin.mk_lt_mk.mpr (by omega)), f.strictMono (Fin.mk_lt_mk.mpr (by omega)),
      f.strictMono (Fin.mk_lt_mk.mpr (by omega)), ?_, ?_⟩
    · simp only [max_lt_iff, lt_max_iff, f.perm_apply_lt_iff] at hcond ⊢
      exact hcond.1
    · simp only [min_lt_iff, lt_min_iff, f.perm_apply_lt_iff] at hcond ⊢
      exact hcond.2
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hmax, hmin⟩
    let emb : Fin 4 ↪o Fin π.size :=
      OrderEmbedding.ofStrictMono ![i, j, k, l] (strictMono_fin4_of hij hjk hkl)
    let S : Finset (Fin π.size) := Finset.univ.map emb.toEmbedding
    have hS : S.Nonempty := ⟨i, Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    let σ := π.subperm S hS
    have hcard : S.card = 4 := by simp [S]
    have h4 : σ.size = 4 := (size_subperm π S hS).trans hcard
    let f := π.subpermEmbedding S hS
    have hf_eq : (fun u : Fin 4 ↦ f (u.cast h4.symm)) = emb := by
      have heq1 : (fun u : Fin 4 ↦ f (u.cast h4.symm)) = S.orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun u ↦ (congrArg (f (u.cast h4.symm) ∈ ·)
            (img_subpermEmbedding π S hS)).mp (PatternEmbedding.mem_img.mpr ⟨u.cast h4.symm, rfl⟩))
          (fun _ _ huv ↦ f.strictMono huv)
      have heq2 : (emb : Fin 4 → Fin π.size) = S.orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun u ↦ Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩) emb.strictMono
      exact heq1.trans heq2.symm
    have hfu : ∀ u : Fin 4, f (u.cast h4.symm) = emb u := fun u ↦ congrFun hf_eq u
    have hiso : ∀ u v : Fin 4,
        σ.perm (u.cast h4.symm) < σ.perm (v.cast h4.symm) ↔ π.perm (emb u) < π.perm (emb v) :=
      fun u v ↦ by rw [← hfu u, ← hfu v, f.perm_apply_lt_iff]
    have he0 : emb 0 = i := rfl
    have he1 : emb 1 = j := rfl
    have he2 : emb 2 = k := rfl
    have he3 : emb 3 = l := rfl
    refine ⟨σ, (basisP_iff_max_min_fin4 h4).mpr ⟨?_, ?_⟩, subperm_le π S hS⟩
    · rw [show (⟨2, by omega⟩ : Fin σ.size) = (2 : Fin 4).cast h4.symm from rfl,
        show (⟨3, by omega⟩ : Fin σ.size) = (3 : Fin 4).cast h4.symm from rfl,
        show (⟨0, by omega⟩ : Fin σ.size) = (0 : Fin 4).cast h4.symm from rfl,
        show (⟨1, by omega⟩ : Fin σ.size) = (1 : Fin 4).cast h4.symm from rfl]
      simp only [max_lt_iff, lt_max_iff, hiso, he0, he1, he2, he3]
      simp only [max_lt_iff, lt_max_iff] at hmax
      exact hmax
    · rw [show (⟨2, by omega⟩ : Fin σ.size) = (2 : Fin 4).cast h4.symm from rfl,
        show (⟨3, by omega⟩ : Fin σ.size) = (3 : Fin 4).cast h4.symm from rfl,
        show (⟨0, by omega⟩ : Fin σ.size) = (0 : Fin 4).cast h4.symm from rfl,
        show (⟨1, by omega⟩ : Fin σ.size) = (1 : Fin 4).cast h4.symm from rfl]
      simp only [min_lt_iff, lt_min_iff, hiso, he0, he1, he2, he3]
      simp only [min_lt_iff, lt_min_iff] at hmin
      exact hmin

/-- Avoidance of `basisP` in `π`: no four positions `i < j < k < l` satisfy
`max (π k) (π l) < max (π i) (π j)` and `min (π k) (π l) < min (π i) (π j)`. -/
theorem avoidsFinset_basisP_iff (π : PatternPerm) :
    π.AvoidsFinset basisP ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (max (π.perm k) (π.perm l) < max (π.perm i) (π.perm j) ∧
           min (π.perm k) (π.perm l) < min (π.perm i) (π.perm j)) := by
  rw [avoidsFinset_iff]
  simp only [avoids_iff]
  have hnot : (∀ σ ∈ basisP, ¬ σ ≤ π) ↔ ¬ ∃ σ ∈ basisP, σ ≤ π := by
    push Not; rfl
  rw [hnot, contains_basisP_iff]
  push Not
  rfl

/-- Direct sums preserve and reflect `basisP`-avoidance. -/
theorem avoidsFinset_basisP_directSum_iff (α β : PatternPerm) :
    (α.directSum β).AvoidsFinset basisP ↔ α.AvoidsFinset basisP ∧ β.AvoidsFinset basisP := by
  refine avoidsFinset_directSum_iff (fun σ hσ r hr0 hr ↦ ?_) α β
  rw [mem_basisP_iff] at hσ
  have h4 : σ.size = 4 := by
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr_cases with rfl | rfl | rfl <;> decide

/-! ### Shared `increasingPerm` and Inflation Helpers for Section 2 -/

/-- A permutation avoids `21` if and only if it is the identity permutation `increasingPerm`. -/
theorem avoids_perm21_iff (π : PatternPerm) :
    π.Avoids perm21 ↔ π = increasingPerm π.size π.size_pos := by
  rw [avoids_iff, ← des_pos_iff_perm21_le, Nat.not_lt, Nat.le_zero,
    des_eq_zero_iff_eq_increasingPerm]

/-- Value of `increasingPerm n hn` at index `i`. -/
theorem val_perm_increasingPerm (n : ℕ) (hn : 0 < n)
    (i : Fin (increasingPerm n hn).size) :
    ((increasingPerm n hn).perm i).val = i.val := by
  rw [perm_increasingPerm]; rfl

/-- Characterization of `π = increasingPerm n hn` by size and strict monotonicity of `π.perm`. -/
theorem eq_increasingPerm_iff {π : PatternPerm} {n : ℕ} (hn : 0 < n) :
    π = increasingPerm n hn ↔ π.size = n ∧ ∀ i j : Fin π.size, i < j → π.perm i < π.perm j := by
  constructor
  · rintro rfl
    refine ⟨size_increasingPerm n hn, fun i j hij ↦ ?_⟩
    rw [Fin.lt_def, val_perm_increasingPerm, val_perm_increasingPerm]; exact hij
  · rintro ⟨rfl, hmono⟩
    exact (avoids_perm21_iff π).mp (avoids_iff.mpr fun hle ↦ by
      have hd : 0 < π.des := (des_pos_iff_perm21_le π).mpr hle
      rw [des_eq_card_filter, Finset.card_pos] at hd
      rcases hd with ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact absurd (hmono ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp [Fin.lt_def]))
        (not_lt_of_gt hi))

/-- Direct sum of two identity permutations is the combined identity permutation. -/
theorem directSum_increasingPerm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (increasingPerm a ha).directSum (increasingPerm b hb) =
      increasingPerm (a + b) (Nat.add_pos_left ha b) := by
  rw [eq_increasingPerm_iff]
  refine ⟨by simp [size_directSum], fun i j hij ↦ ?_⟩
  rw [Fin.lt_def, val_perm_directSum, val_perm_directSum]
  have hi := i.isLt; have hj := j.isLt
  simp only [size_directSum, size_increasingPerm] at hi hj
  rw [Fin.lt_def] at hij
  split_ifs with h1 h2 h2 <;> simp only [val_perm_increasingPerm] <;> omega

/-- Every block of a `popLambda`-avoiding inflation avoids `popLambda`. -/
theorem avoidsPOP_popLambda_of_inflate {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    (h : (σ.inflate α).AvoidsPOP popLambda) (r : Fin σ.size) : (α r).AvoidsPOP popLambda :=
  h.anti_left (le_inflate_block σ α r)

/-- Every block of a `basisP`-avoiding inflation avoids `basisP`. -/
theorem avoidsFinset_basisP_of_inflate {σ : PatternPerm} {α : Fin σ.size → PatternPerm}
    (h : (σ.inflate α).AvoidsFinset basisP) (r : Fin σ.size) : (α r).AvoidsFinset basisP :=
  h.anti_left (le_inflate_block σ α r)

/-- Every identity permutation `I_n` is skew-sum indecomposable. -/
theorem isSkewIndecomposable_increasingPerm (n : ℕ) (hn : 0 < n) :
    (increasingPerm n hn).IsSkewIrreducible := by
  rw [isSkewIrreducible_iff, isSkewReducible_iff]
  rintro ⟨k, hk0, hk, hcut⟩
  have hsz : (increasingPerm n hn).size = n := size_increasingPerm n hn
  have hk_lt : k < (increasingPerm n hn).size := hk
  have h1 := hcut ⟨0, by omega⟩ ⟨k, hk_lt⟩ hk0 (le_refl k)
  rw [Fin.lt_def, val_perm_increasingPerm, val_perm_increasingPerm] at h1
  dsimp only at h1; omega

/-- `perm21.inflate ![a, b]` is skew-decomposable. -/
theorem isSkewDecomposable_perm21_inflate (a b : PatternPerm) :
    (perm21.inflate (![a, b] : Fin perm21.size → PatternPerm)).IsSkewReducible := by
  rw [← skewSumPerm_eq_perm21_inflate]; exact (isSkewReducible_iff_exists_skewSum _).mpr ⟨a, b, rfl⟩

private lemma fin3_eq_cases {n : ℕ} (hn : n = 3) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ := by
  have hs := Nat.lt_of_lt_of_eq s.isLt hn
  rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2) with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma fin4_eq_cases {n : ℕ} (hn : n = 4) (s : Fin n) :
    s = ⟨0, by omega⟩ ∨ s = ⟨1, by omega⟩ ∨ s = ⟨2, by omega⟩ ∨ s = ⟨3, by omega⟩ := by
  have hs := Nat.lt_of_lt_of_eq s.isLt hn
  rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private lemma inflate_congr_base {σ₁ σ₂ : PatternPerm} (h : σ₁ = σ₂)
    (α : Fin σ₁.size → PatternPerm) :
    σ₁.inflate α = σ₂.inflate (fun r ↦ α (r.cast (congrArg PatternPerm.size h).symm)) := by
  subst h; rfl

/-- Every block inflation of `2431` of the form `2431[α, β, 1, 1]` equals `132[α, β, 1] ⊖ 1` and
is therefore skew-sum decomposable. -/
theorem inflate_perm2431_eq_skewSum (α β : PatternPerm) :
    (perm2431.inflate (![α, β, perm1, perm1] : Fin perm2431.size → PatternPerm)) =
      (perm132.inflate (![α, β, perm1] : Fin perm132.size → PatternPerm)).skewSum perm1 := by
  let γ : Fin perm21.size → PatternPerm := ![perm132, perm1]
  have h2431 : perm2431 = perm21.inflate γ := by
    rw [← skewSumPerm_eq_perm21_inflate]; decide
  let f : Fin perm2431.size → PatternPerm := ![α, β, perm1, perm1]
  change perm2431.inflate f = _
  rw [inflate_congr_base h2431 f, inflate_assoc, perm21_inflate]
  have hγ0 : γ 0 = perm132 := rfl
  have hγ1 : γ 1 = perm1 := rfl
  congr 1
  · rw [inflate_congr_base hγ0]
    congr 1
    funext j
    have hj_eq : (((inflateBlockEmb perm21 γ 0
        (j.cast (congrArg PatternPerm.size hγ0).symm)).cast
        (congrArg PatternPerm.size h2431).symm) : Fin perm2431.size) =
        ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ := by
      ext; rw [Fin.val_cast, val_inflateBlockEmb, inflatePosOffset_zero, Fin.val_cast, zero_add]
    rw [hj_eq]
    rcases fin3_eq_cases size_perm132 j with rfl | rfl | rfl <;> rfl
  · rw [inflate_congr_base hγ1, perm1_inflate]
    have h0 : (((inflateBlockEmb perm21 γ 1
        ((0 : Fin perm1.size).cast (congrArg PatternPerm.size hγ1).symm)).cast
        (congrArg PatternPerm.size h2431).symm) : Fin perm2431.size) =
        ⟨3, by decide⟩ := by
      ext
      simp only [Fin.val_cast, val_inflateBlockEmb, Fin.val_zero, add_zero]
      rw [show (1 : Fin perm21.size) = ⟨(0 : Fin perm21.size).val + 1, by decide⟩ from rfl,
        inflatePosOffset_succ, inflatePosOffset_zero]
      decide
    rw [h0]; rfl

/-! ### Lemma 2.1: Simple Permutations Avoiding $\lambda$ -/

/-- Erratum for Lemma 2.1 (`\label{Av1(lambda):simple}`): `perm1` is simple (`isSimplePerm_perm1`)
and avoids `popLambda`, though the literal list `{12, 21, 2413}` omits it. -/
theorem erratum_lem2_1_perm1 :
    perm1.IsSimplePerm ∧ perm1.AvoidsPOP popLambda ∧
      perm1 ≠ perm12 ∧ perm1 ≠ perm21 ∧ perm1 ≠ perm2413 :=
  ⟨isSimplePerm_perm1, avoidsPOP_of_size_lt (by decide), by decide, by decide, by decide⟩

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

private lemma emb312_vals {π : PatternPerm} (e : PatternEmbedding perm312 π) :
    e ⟨0, by decide⟩ < e ⟨1, by decide⟩ ∧ e ⟨1, by decide⟩ < e ⟨2, by decide⟩ ∧
      π.perm (e ⟨1, by decide⟩) < π.perm (e ⟨2, by decide⟩) ∧
      π.perm (e ⟨2, by decide⟩) < π.perm (e ⟨0, by decide⟩) :=
  ⟨e.strictMono (by decide), e.strictMono (by decide),
    (e.perm_apply_lt_iff ⟨1, by decide⟩ ⟨2, by decide⟩).mpr (by decide),
    (e.perm_apply_lt_iff ⟨2, by decide⟩ ⟨0, by decide⟩).mpr (by decide)⟩

private lemma blockCols312_iff {π : PatternPerm} (e : PatternEmbedding perm312 π) (c : Fin π.size) :
    (c ∈ blockCols e ⟨0, by decide⟩ ↔ c < e ⟨0, by decide⟩) ∧
    (c ∈ blockCols e ⟨1, by decide⟩ ↔ e ⟨0, by decide⟩ < c ∧ c < e ⟨1, by decide⟩) ∧
    (c ∈ blockCols e ⟨2, by decide⟩ ↔ e ⟨1, by decide⟩ < c ∧ c < e ⟨2, by decide⟩) ∧
    (c ∈ blockCols e ⟨3, by decide⟩ ↔ e ⟨2, by decide⟩ < c) := by
  refine ⟨mem_blockCols_zero_iff e c, ?_, ?_, ?_⟩
  · exact mem_blockCols_mid_iff e (t := 1) (by decide) (by decide) c
  · exact mem_blockCols_mid_iff e (t := 2) (by decide) (by decide) c
  · simpa [show (⟨3, by decide⟩ : Fin (perm312.size + 1)) = Fin.last perm312.size from
      Fin.ext rfl] using mem_blockCols_last_iff e c

private lemma blockVals312_iff {π : PatternPerm} (e : PatternEmbedding perm312 π) (v : Fin π.size) :
    (v ∈ blockVals e ⟨0, by decide⟩ ↔ π.perm (e ⟨0, by decide⟩) < v) ∧
    (v ∈ blockVals e ⟨1, by decide⟩ ↔
      π.perm (e ⟨2, by decide⟩) < v ∧ v < π.perm (e ⟨0, by decide⟩)) ∧
    (v ∈ blockVals e ⟨2, by decide⟩ ↔
      π.perm (e ⟨1, by decide⟩) < v ∧ v < π.perm (e ⟨2, by decide⟩)) ∧
    (v ∈ blockVals e ⟨3, by decide⟩ ↔ v < π.perm (e ⟨1, by decide⟩)) := by
  have vp0 : valPoint e ⟨0, by decide⟩ = π.perm (e ⟨1, by decide⟩) := by
    rw [valPoint_def, show perm312.perm.symm ⟨0, by decide⟩ = ⟨1, by decide⟩ from by decide]
  have vp1 : valPoint e ⟨1, by decide⟩ = π.perm (e ⟨2, by decide⟩) := by
    rw [valPoint_def, show perm312.perm.symm ⟨1, by decide⟩ = ⟨2, by decide⟩ from by decide]
  have vp2 : valPoint e ⟨2, by decide⟩ = π.perm (e ⟨0, by decide⟩) := by
    rw [valPoint_def, show perm312.perm.symm ⟨2, by decide⟩ = ⟨0, by decide⟩ from by decide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := mem_blockVals_zero_iff e v
    rwa [show (⟨perm312.size - 1, Nat.sub_lt perm312.size_pos Nat.one_pos⟩ : Fin perm312.size) =
      ⟨2, by decide⟩ from Fin.ext rfl, vp2] at h0
  · have h1 := mem_blockVals_mid_iff e (s := 1) (by decide) (by decide) v
    rwa [show (⟨perm312.size - 1 - 1, by decide⟩ : Fin perm312.size) = ⟨1, by decide⟩ from
        Fin.ext rfl,
      show (⟨perm312.size - 1, by decide⟩ : Fin perm312.size) = ⟨2, by decide⟩ from Fin.ext rfl,
      vp1, vp2] at h1
  · have h2 := mem_blockVals_mid_iff e (s := 2) (by decide) (by decide) v
    rwa [show (⟨perm312.size - 2 - 1, by decide⟩ : Fin perm312.size) = ⟨0, by decide⟩ from
        Fin.ext rfl,
      show (⟨perm312.size - 2, by decide⟩ : Fin perm312.size) = ⟨1, by decide⟩ from Fin.ext rfl,
      vp0, vp1] at h2
  · have h3 := mem_blockVals_last_iff e v
    rwa [show (Fin.last perm312.size : Fin (perm312.size + 1)) = ⟨3, by decide⟩ from Fin.ext rfl,
      vp0] at h3

private lemma classify312_col {π : PatternPerm} (e : PatternEmbedding perm312 π) (c : Fin π.size) :
    c = e ⟨0, by decide⟩ ∨ c = e ⟨1, by decide⟩ ∨ c = e ⟨2, by decide⟩ ∨
      ∃ s t : Fin (perm312.size + 1), BlockPointMem e s t c := by
  rcases exists_mem_img_or_blockCols e c with hc | ⟨t, ht, _⟩
  · rcases PatternEmbedding.mem_img.mp hc with ⟨k, rfl⟩
    rcases fin3_eq_cases size_perm312 k with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases exists_valPoint_or_blockVals e (π.perm c) with ⟨k, hk⟩ | ⟨s, hs, _⟩
    · rw [valPoint_def] at hk
      have heq : e (perm312.perm.symm k) = c := π.perm.injective hk
      rcases fin3_eq_cases size_perm312 k with rfl | rfl | rfl
      · rw [show perm312.perm.symm ⟨0, by decide⟩ = ⟨1, by decide⟩ from by decide] at heq
        exact Or.inr (Or.inl heq.symm)
      · rw [show perm312.perm.symm ⟨1, by decide⟩ = ⟨2, by decide⟩ from by decide] at heq
        exact Or.inr (Or.inr (Or.inl heq.symm))
      · rw [show perm312.perm.symm ⟨2, by decide⟩ = ⟨0, by decide⟩ from by decide] at heq
        exact Or.inl heq.symm
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, (blockPointMem_iff e s t c).mpr ⟨ht, hs⟩⟩))

private lemma blockCol312_zero_of_lt {π : PatternPerm} (e : PatternEmbedding perm312 π)
    {s t : Fin (perm312.size + 1)} {x : Fin π.size}
    (hx : x < e ⟨0, by decide⟩) (hst : BlockPointMem e s t x) : t = ⟨0, by decide⟩ := by
  have hcol := blockCols312_iff e x
  have hc := ((blockPointMem_iff e s t x).mp hst).1
  rcases emb312_vals e with ⟨he01, he12, _⟩
  rcases fin4_eq_cases (by decide) t with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (lt_trans (hcol.2.1.mp hc).1 hx) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he01 (hcol.2.2.1.mp hc).1) hx) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he01 (lt_trans he12 (hcol.2.2.2.mp hc))) hx) (lt_irrefl _)

private lemma blockCol312_one_of_between {π : PatternPerm} (e : PatternEmbedding perm312 π)
    {s t : Fin (perm312.size + 1)} {x : Fin π.size}
    (hx0 : e ⟨0, by decide⟩ < x) (hx1 : x < e ⟨1, by decide⟩) (hst : BlockPointMem e s t x) :
    t = ⟨1, by decide⟩ := by
  have hcol := blockCols312_iff e x
  have hc := ((blockPointMem_iff e s t x).mp hst).1
  rcases emb312_vals e with ⟨_, he12, _⟩
  rcases fin4_eq_cases (by decide) t with rfl | rfl | rfl | rfl
  · exact absurd (lt_trans hx0 (hcol.1.mp hc)) (lt_irrefl _)
  · rfl
  · exact absurd (lt_trans (hcol.2.2.1.mp hc).1 hx1) (lt_irrefl _)
  · exact absurd (lt_trans (lt_trans he12 (hcol.2.2.2.mp hc)) hx1) (lt_irrefl _)

private lemma blockCol312_three_of_gt {π : PatternPerm} (e : PatternEmbedding perm312 π)
    {s t : Fin (perm312.size + 1)} {x : Fin π.size}
    (hx : e ⟨2, by decide⟩ < x) (hst : BlockPointMem e s t x) : t = ⟨3, by decide⟩ := by
  have hcol := blockCols312_iff e x
  have hc := ((blockPointMem_iff e s t x).mp hst).1
  rcases emb312_vals e with ⟨he01, he12, _⟩
  rcases fin4_eq_cases (by decide) t with rfl | rfl | rfl | rfl
  · exact absurd (lt_trans (lt_trans he01 he12) (lt_trans hx (hcol.1.mp hc))) (lt_irrefl _)
  · exact absurd (lt_trans he12 (lt_trans hx (hcol.2.1.mp hc).2)) (lt_irrefl _)
  · exact absurd (lt_trans hx (hcol.2.2.1.mp hc).2) (lt_irrefl _)
  · rfl

private lemma elim_omitted_312 {π : PatternPerm} (hπ : π.AvoidsPOP popLambda)
    (e : PatternEmbedding perm312 π) (s t : Fin (perm312.size + 1))
    (hnot : ¬ ((t.val = 0 ∧ (s.val = 1 ∨ s.val = 2 ∨ s.val = 3)) ∨
        (s.val = 0 ∧ (t.val = 1 ∨ t.val = 3)))) :
    ∀ c : Fin π.size, ¬ BlockPointMem e s t c := by
  intro c hpt
  rw [blockPointMem_iff] at hpt
  rcases emb312_vals e with ⟨he01, he12, hv12, hv20⟩
  have hcol := blockCols312_iff e c
  have hval := blockVals312_iff e (π.perm c)
  rw [avoidsPOP_popLambda_iff] at hπ
  rcases fin4_eq_cases (by decide) t with rfl | rfl | rfl | rfl
  · have hs0 : s = ⟨0, by decide⟩ := by
      rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (Or.inl ⟨rfl, Or.inl rfl⟩) hnot
      · exact absurd (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩) hnot
      · exact absurd (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) hnot
    subst hs0
    exact hπ c (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) (e ⟨2, by decide⟩)
      (hcol.1.mp hpt.1) he01 he12 ⟨hval.1.mp hpt.2, lt_trans hv20 (hval.1.mp hpt.2)⟩
  · have hc1 := hcol.2.1.mp hpt.1
    have hv_lt : π.perm c < π.perm (e ⟨0, by decide⟩) := by
      rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
      · exact absurd (Or.inr ⟨rfl, Or.inl rfl⟩) hnot
      · exact (hval.2.1.mp hpt.2).2
      · exact lt_trans (hval.2.2.1.mp hpt.2).2 hv20
      · exact lt_trans (lt_trans (hval.2.2.2.mp hpt.2) hv12) hv20
    exact hπ (e ⟨0, by decide⟩) c (e ⟨1, by decide⟩) (e ⟨2, by decide⟩)
      hc1.1 hc1.2 he12 ⟨hv_lt, hv20⟩
  · have hc2 := hcol.2.2.1.mp hpt.1
    exact hπ (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) c (e ⟨2, by decide⟩)
      he01 hc2.1 hc2.2 ⟨lt_trans hv12 hv20, hv20⟩
  · have hc3 := hcol.2.2.2.mp hpt.1
    have hv_lt : π.perm c < π.perm (e ⟨0, by decide⟩) := by
      rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
      · exact absurd (Or.inr ⟨rfl, Or.inr rfl⟩) hnot
      · exact (hval.2.1.mp hpt.2).2
      · exact lt_trans (hval.2.2.1.mp hpt.2).2 hv20
      · exact lt_trans (lt_trans (hval.2.2.2.mp hpt.2) hv12) hv20
    exact hπ (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) (e ⟨2, by decide⟩) c
      he01 he12 hc3 ⟨lt_trans hv12 hv20, hv_lt⟩

private lemma simple_312_avoiding_lambda_eq {π : PatternPerm} (hsimp : π.IsSimplePerm)
    (hπ : π.AvoidsPOP popLambda) (e : PatternEmbedding perm312 π) :
    π = perm2413 := by
  have helim := elim_omitted_312 hπ e
  rcases emb312_vals e with ⟨he01, he12, hv12, hv20⟩
  have hcol := blockCols312_iff e
  have hval := blockVals312_iff e
  have h4 : 4 ≤ π.size := by
    by_contra hlt
    have h3 : π.size = 3 := by
      have := e.card_img; have hle := Finset.card_le_univ e.img
      simp only [Fintype.card_fin, size_perm312] at hle this; omega
    exact not_isSimplePerm_of_size_eq_three h3 hsimp
  have hsum := hsimp.isSumIrreducible (by omega)
  rw [isSumIrreducible_iff] at hsum
  have hpop := (avoidsPOP_popLambda_iff π).mp hπ
  have hsimp_int := (isSimplePerm_iff π).mp hsimp
  let e0 := e ⟨0, by decide⟩; let e1 := e ⟨1, by decide⟩; let e2 := e ⟨2, by decide⟩
  -- (a) α_{41} = (3, 0) is trivial
  have h30 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨3, by decide⟩ ⟨0, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    have hwest : ∀ c₁ c₂ : Fin π.size, BlockPointMem e ⟨3, by decide⟩ ⟨0, by decide⟩ c₁ →
        (BlockPointMem e ⟨1, by decide⟩ ⟨0, by decide⟩ c₂ ∨
          BlockPointMem e ⟨2, by decide⟩ ⟨0, by decide⟩ c₂) → c₁ < c₂ := by
      intro c₁ c₂ h₁ h₂
      have h1m := (blockPointMem_iff e ⟨3, by decide⟩ ⟨0, by decide⟩ c₁).mp h₁
      have h1v := (hval (π.perm c₁)).2.2.2.mp h1m.2
      have h1c := (hcol c₁).1.mp h1m.1
      rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
      · exact hlt
      · rcases h₂ with h₂ | h₂
        · have h2v := (hval (π.perm c₁)).2.1.mp ((blockPointMem_iff _ _ _ _).mp h₂).2
          exact absurd (lt_trans h1v (lt_trans hv12 h2v.1)) (lt_irrefl _)
        · have h2v := (hval (π.perm c₁)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp h₂).2
          exact absurd (lt_trans h1v h2v.1) (lt_irrefl _)
      · rcases h₂ with h₂ | h₂
        · have h2v := (hval (π.perm c₂)).2.1.mp ((blockPointMem_iff _ _ _ _).mp h₂).2
          exact absurd ⟨lt_trans h1v (lt_trans hv12 h2v.1), lt_trans hv12 h2v.1⟩
            (hpop c₂ c₁ e0 e1 hgt h1c he01)
        · have h2v := (hval (π.perm c₂)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp h₂).2
          exact absurd ⟨lt_trans h1v h2v.1, h2v.1⟩ (hpop c₂ c₁ e0 e1 hgt h1c he01)
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨3, by decide⟩ ⟨0, by decide⟩ c)
    let cmax := S.max' ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    have hcmax : BlockPointMem e ⟨3, by decide⟩ ⟨0, by decide⟩ cmax :=
      (Finset.mem_filter.mp (S.max'_mem _)).2
    have hcm := (hcol cmax).1.mp ((blockPointMem_iff _ _ _ _).mp hcmax).1
    refine hsum ((isSumReducible_iff π).mpr ⟨cmax.val + 1, Nat.succ_pos _,
      by have := Fin.lt_def.mp hcm; have := e0.isLt; omega, fun i j hi hj ↦ ?_⟩)
    have hi_le : i ≤ cmax := Fin.le_def.mpr (by omega)
    have hcmax_lt : cmax < j := Fin.lt_def.mpr (by omega)
    have hi_lt : i < e0 := lt_of_le_of_lt hi_le hcm
    have hi_30 : BlockPointMem e ⟨3, by decide⟩ ⟨0, by decide⟩ i := by
      rcases classify312_col e i with rfl | rfl | rfl | ⟨s, t, hst⟩
      · exact absurd hi_lt (lt_irrefl _)
      · exact absurd (lt_trans hi_lt he01) (lt_irrefl _)
      · exact absurd (lt_trans hi_lt (lt_trans he01 he12)) (lt_irrefl _)
      · obtain rfl := blockCol312_zero_of_lt e hi_lt hst
        rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
        · exact absurd hst (helim ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) i)
        · exact absurd (hwest cmax i hcmax (Or.inl hst)) (not_lt_of_ge hi_le)
        · exact absurd (hwest cmax i hcmax (Or.inr hst)) (not_lt_of_ge hi_le)
        · exact hst
    have hi_v : π.perm i < π.perm e1 :=
      (hval (π.perm i)).2.2.2.mp ((blockPointMem_iff _ _ _ _).mp hi_30).2
    refine lt_of_lt_of_le hi_v ?_
    rcases classify312_col e j with rfl | rfl | rfl | ⟨s, t, hst⟩
    · exact le_of_lt (lt_trans hv12 hv20)
    · exact le_rfl
    · exact le_of_lt hv12
    · have hst' := (blockPointMem_iff e s t j).mp hst
      rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
      · exact le_of_lt (lt_trans (lt_trans hv12 hv20) ((hval (π.perm j)).1.mp hst'.2))
      · exact le_of_lt (lt_trans hv12 ((hval (π.perm j)).2.1.mp hst'.2).1)
      · exact le_of_lt ((hval (π.perm j)).2.2.1.mp hst'.2).1
      · rcases fin4_eq_cases (by decide) t with rfl | rfl | rfl | rfl
        · exact absurd hcmax_lt (not_lt_of_ge (S.le_max' j (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hst⟩)))
        · exact absurd hst (helim ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide) j)
  -- (b) α_{21} = (1, 0) is trivial
  have h10 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨1, by decide⟩ ⟨0, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    have horder : ∀ c₂ c₃ : Fin π.size, BlockPointMem e ⟨1, by decide⟩ ⟨0, by decide⟩ c₂ →
        BlockPointMem e ⟨2, by decide⟩ ⟨0, by decide⟩ c₃ → c₃ < c₂ := by
      intro c₂ c₃ h₂ h₃
      have h2m := (blockPointMem_iff _ _ _ _).mp h₂
      have h3m := (blockPointMem_iff _ _ _ _).mp h₃
      have h2v := (hval (π.perm c₂)).2.1.mp h2m.2
      have h3v := (hval (π.perm c₃)).2.2.1.mp h3m.2
      rcases lt_trichotomy c₂ c₃ with hlt | rfl | hgt
      · exact absurd ⟨lt_trans h3v.2 h2v.1, lt_trans hv12 h2v.1⟩
          (hpop c₂ c₃ e0 e1 hlt ((hcol c₃).1.mp h3m.1) he01)
      · exact absurd (lt_trans h3v.2 h2v.1) (lt_irrefl _)
      · exact hgt
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨1, by decide⟩ ⟨0, by decide⟩ c)
    let cmin := S.min' ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    have hcmin : BlockPointMem e ⟨1, by decide⟩ ⟨0, by decide⟩ cmin :=
      (Finset.mem_filter.mp (S.min'_mem _)).2
    have hlt_e0 : cmin < e0 := (hcol cmin).1.mp ((blockPointMem_iff _ _ _ _).mp hcmin).1
    have hmin_v := (hval (π.perm cmin)).2.1.mp ((blockPointMem_iff _ _ _ _).mp hcmin).2
    let lo_v : Fin π.size := ⟨(π.perm e2).val + 1, lt_of_le_of_lt hmin_v.1 (π.perm cmin).isLt⟩
    have hlo_le : lo_v ≤ π.perm e0 := by
      rw [Fin.le_def]; dsimp [lo_v, e2, e0] at *; rw [Fin.lt_def] at hv20; omega
    have hint : π.IsInterval cmin e0 := by
      refine isInterval_of_perm_iff (le_of_lt hlt_e0) hlo_le (fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨hx1, hx2⟩
        rcases lt_or_eq_of_le hx2 with hxe | rfl
        · rcases classify312_col e x with rfl | rfl | rfl | ⟨s, t, hst⟩
          · exact absurd hxe (lt_irrefl _)
          · exact absurd (lt_trans hxe he01) (lt_irrefl _)
          · exact absurd (lt_trans hxe (lt_trans he01 he12)) (lt_irrefl _)
          · obtain rfl := blockCol312_zero_of_lt e hxe hst
            rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
            · exact absurd hst (helim ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) x)
            · have hxv := (hval (π.perm x)).2.1.mp ((blockPointMem_iff _ _ _ _).mp hst).2
              exact ⟨Nat.succ_le_of_lt hxv.1, le_of_lt hxv.2⟩
            · exact absurd (horder cmin x hcmin hst) (not_lt_of_ge hx1)
            · exact absurd hst (h30 x)
        · exact ⟨Nat.succ_le_of_lt hv20, le_rfl⟩
      · rintro ⟨hv1, hv2⟩
        rcases lt_or_eq_of_le hv2 with hve0 | hve0
        · have hv_mem : π.perm x ∈ blockVals e ⟨1, by decide⟩ :=
            (hval (π.perm x)).2.1.mpr ⟨hv1, hve0⟩
          have hx_col : x ∈ blockCols e ⟨0, by decide⟩ := by
            rcases exists_mem_img_or_blockCols e x with himg | ⟨t, ht, _⟩
            · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
              rcases fin3_eq_cases size_perm312 k with rfl | rfl | rfl
              · exact absurd hve0 (lt_irrefl _)
              · have := Fin.le_def.mp hv1; have := Fin.lt_def.mp hv12
                dsimp [lo_v, e2, e1] at *; omega
              · have := Fin.le_def.mp hv1; dsimp [lo_v, e2] at *; omega
            · rcases fin4_eq_cases (by decide) t with rfl | rfl | rfl | rfl
              · exact ht
              · exact absurd ((blockPointMem_iff e ⟨1, by decide⟩ ⟨1, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨1, by decide⟩ ⟨2, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨1, by decide⟩ ⟨3, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) x)
          exact ⟨S.min'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (blockPointMem_iff _ _ _ _).mpr ⟨hx_col, hv_mem⟩⟩), le_of_lt ((hcol x).1.mp hx_col)⟩
        · exact (π.perm.injective hve0).symm ▸ ⟨le_of_lt hlt_e0, le_rfl⟩
    rcases hsimp_int cmin e0 hint with heq | ⟨_, hlast⟩
    · exact hlt_e0.ne heq
    · have := Fin.lt_def.mp he01; have := e1.isLt; omega
  -- (c) α_{14} = (0, 3) is trivial
  have h03 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    have hsup : ∀ c₂ c₄ : Fin π.size, BlockPointMem e ⟨0, by decide⟩ ⟨1, by decide⟩ c₂ →
        BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ c₄ → π.perm c₂ < π.perm c₄ := by
      intro c₂ c₄ h₂ h₄
      rcases lt_trichotomy (π.perm c₂) (π.perm c₄) with hlt | heq | hgt
      · exact hlt
      · have hc24 := π.perm.injective heq; subst hc24
        have hc2 := ((hcol c₂).2.1.mp ((blockPointMem_iff _ _ _ _).mp h₂).1).2
        have hc4 := (hcol c₂).2.2.2.mp ((blockPointMem_iff _ _ _ _).mp h₄).1
        exact absurd (lt_trans hc2 (lt_trans he12 hc4)) (lt_irrefl _)
      · have h2m := (blockPointMem_iff _ _ _ _).mp h₂
        have h4m := (blockPointMem_iff _ _ _ _).mp h₄
        exact absurd ⟨lt_trans (lt_trans hv12 hv20) ((hval (π.perm c₂)).1.mp h2m.2), hgt⟩
          (hpop c₂ e1 e2 c₄ ((hcol c₂).2.1.mp h2m.1).2 he12 ((hcol c₄).2.2.2.mp h4m.1))
    let S := Finset.univ.filter (fun c ↦ BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ c)
    let cmin := S.min' ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩⟩
    have hcmin : BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ cmin :=
      (Finset.mem_filter.mp (S.min'_mem _)).2
    have hcmin_gt : e2 < cmin := (hcol cmin).2.2.2.mp ((blockPointMem_iff _ _ _ _).mp hcmin).1
    refine hsum ((isSumReducible_iff π).mpr ⟨cmin.val,
      by have := Fin.lt_def.mp he01; have := Fin.lt_def.mp he12
         have := Fin.lt_def.mp hcmin_gt; omega, cmin.isLt, fun i j hi hj ↦ ?_⟩)
    have hi_lt : i < cmin := Fin.lt_def.mpr hi
    have hj_gt : e2 < j := lt_of_lt_of_le hcmin_gt (Fin.le_def.mpr hj)
    have hj_03 : BlockPointMem e ⟨0, by decide⟩ ⟨3, by decide⟩ j := by
      rcases classify312_col e j with rfl | rfl | rfl | ⟨s, t, hst⟩
      · exact absurd (lt_trans (lt_trans he01 he12) hj_gt) (lt_irrefl _)
      · exact absurd (lt_trans he12 hj_gt) (lt_irrefl _)
      · exact absurd hj_gt (lt_irrefl _)
      · obtain rfl := blockCol312_three_of_gt e hj_gt hst
        rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
        · exact hst
        · exact absurd hst (helim ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) j)
        · exact absurd hst (helim ⟨3, by decide⟩ ⟨3, by decide⟩ (by decide) j)
    have hj_v : π.perm e0 < π.perm j :=
      (hval (π.perm j)).1.mp ((blockPointMem_iff _ _ _ _).mp hj_03).2
    rcases classify312_col e i with rfl | rfl | rfl | ⟨s, t, hst⟩
    · exact hj_v
    · exact lt_trans (lt_trans hv12 hv20) hj_v
    · exact lt_trans hv20 hj_v
    · have hst' := (blockPointMem_iff e s t i).mp hst
      rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
      · rcases fin4_eq_cases (by decide) t with rfl | rfl | rfl | rfl
        · exact absurd hst (helim ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) i)
        · exact hsup i j hst hj_03
        · exact absurd hst (helim ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) i)
        · exact absurd hi_lt (not_lt_of_ge (S.min'_le i (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hst⟩)))
      · exact lt_trans ((hval (π.perm i)).2.1.mp hst'.2).2 hj_v
      · exact lt_trans (lt_trans ((hval (π.perm i)).2.2.1.mp hst'.2).2 hv20) hj_v
      · exact lt_trans (lt_trans (lt_trans ((hval (π.perm i)).2.2.2.mp hst'.2) hv12) hv20) hj_v
  -- (d) α_{12} = (0, 1) is trivial
  have h01 : ∀ c : Fin π.size, ¬ BlockPointMem e ⟨0, by decide⟩ ⟨1, by decide⟩ c := by
    by_contra hex; push Not at hex; rcases hex with ⟨c0, hc0⟩
    have hc0_col := (hcol c0).2.1.mp ((blockPointMem_iff _ _ _ _).mp hc0).1
    let b : Fin π.size := ⟨e1.val - 1, by omega⟩
    have ha_le_b : e0 ≤ b := by
      rw [Fin.le_def]; dsimp [b]; have := Fin.lt_def.mp he01; omega
    let hi_v : Fin π.size := ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩
    have hcd : π.perm e0 ≤ hi_v := by
      rw [Fin.le_def]; dsimp [hi_v]; have := (π.perm e0).isLt; omega
    have hint : π.IsInterval e0 b := by
      refine isInterval_of_perm_iff ha_le_b hcd (fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨hx1, hx2⟩
        refine ⟨?_, by rw [Fin.le_def]; dsimp [hi_v]; have := (π.perm x).isLt; omega⟩
        rcases eq_or_lt_of_le hx1 with rfl | hlt
        · exact le_rfl
        · have hx_lt : x < e1 := Fin.lt_def.mpr
            (by have := Fin.le_def.mp hx2; dsimp [b] at *; omega)
          rcases classify312_col e x with rfl | rfl | rfl | ⟨s, t, hst⟩
          · exact absurd hlt (lt_irrefl _)
          · exact absurd hx_lt (lt_irrefl _)
          · exact absurd (lt_trans hx_lt he12) (lt_irrefl _)
          · obtain rfl := blockCol312_one_of_between e hlt hx_lt hst
            rcases fin4_eq_cases (by decide) s with rfl | rfl | rfl | rfl
            · exact le_of_lt ((hval (π.perm x)).1.mp ((blockPointMem_iff _ _ _ _).mp hst).2)
            · exact absurd hst (helim ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) x)
            · exact absurd hst (helim ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide) x)
            · exact absurd hst (helim ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) x)
      · rintro ⟨hv1, _⟩
        rcases eq_or_lt_of_le hv1 with hve0 | hlt
        · have hx : x = e0 := π.perm.injective hve0.symm
          subst hx; exact ⟨le_rfl, ha_le_b⟩
        · have hv_mem : π.perm x ∈ blockVals e ⟨0, by decide⟩ := (hval (π.perm x)).1.mpr hlt
          have hx_col : x ∈ blockCols e ⟨1, by decide⟩ := by
            rcases exists_mem_img_or_blockCols e x with himg | ⟨t, ht, _⟩
            · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
              rcases fin3_eq_cases size_perm312 k with rfl | rfl | rfl
              · exact absurd hlt (lt_irrefl _)
              · exact absurd (lt_trans (lt_trans hv12 hv20) hlt) (lt_irrefl _)
              · exact absurd (lt_trans hv20 hlt) (lt_irrefl _)
            · rcases fin4_eq_cases (by decide) t with rfl | rfl | rfl | rfl
              · exact absurd ((blockPointMem_iff e ⟨0, by decide⟩ ⟨0, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) x)
              · exact ht
              · exact absurd ((blockPointMem_iff e ⟨0, by decide⟩ ⟨2, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (helim ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) x)
              · exact absurd ((blockPointMem_iff e ⟨0, by decide⟩ ⟨3, by decide⟩ x).mpr
                  ⟨ht, hv_mem⟩) (h03 x)
          have hxc := (hcol x).2.1.mp hx_col
          exact ⟨le_of_lt hxc.1, Fin.le_def.mpr
            (by have := Fin.lt_def.mp hxc.2; dsimp [b, e1] at *; omega)⟩
    rcases hsimp_int e0 b hint with heq | ⟨_, hlast⟩
    · have hlt_b : e0.val < b.val := by
        have := Fin.lt_def.mp hc0_col.1; have := Fin.lt_def.mp hc0_col.2; dsimp [b]; omega
      exact hlt_b.ne (congrArg Fin.val heq)
    · have := Fin.lt_def.mp hc0_col.2; have := Fin.lt_def.mp he12; have := e2.isLt
      dsimp [b] at hlast; omega
  -- All 15 blocks other than (2, 0) have weight 0!
  have hall_zero : ∀ s t : Fin (perm312.size + 1),
      (s, t) ≠ (⟨2, by decide⟩, ⟨0, by decide⟩) → latticeBlockWeight e s t = 0 := by
    intro s t hne; rw [latticeBlockWeight_eq_zero_iff]; intro c hc
    by_cases hst : (t.val = 0 ∧ (s.val = 1 ∨ s.val = 2 ∨ s.val = 3)) ∨
        (s.val = 0 ∧ (t.val = 1 ∨ t.val = 3))
    · rcases hst with ⟨ht0, hs1 | hs2 | hs3⟩ | ⟨hs0, ht1 | ht3⟩
      · exact h10 c (by rwa [show s = ⟨1, by decide⟩ from Fin.ext hs1,
          show t = ⟨0, by decide⟩ from Fin.ext ht0] at hc)
      · exact hne (Prod.ext (Fin.ext hs2) (Fin.ext ht0))
      · exact h30 c (by rwa [show s = ⟨3, by decide⟩ from Fin.ext hs3,
          show t = ⟨0, by decide⟩ from Fin.ext ht0] at hc)
      · exact h01 c (by rwa [show s = ⟨0, by decide⟩ from Fin.ext hs0,
          show t = ⟨1, by decide⟩ from Fin.ext ht1] at hc)
      · exact h03 c (by rwa [show s = ⟨0, by decide⟩ from Fin.ext hs0,
          show t = ⟨3, by decide⟩ from Fin.ext ht3] at hc)
    · exact helim s t hst c hc
  have hwt_eq : latticeBlockWeight e ⟨2, by decide⟩ ⟨0, by decide⟩ = π.size - 3 := by
    have hsum_w : ∑ s : Fin (perm312.size + 1), ∑ t : Fin (perm312.size + 1),
        latticeBlockWeight e s t = π.size - 3 := by
      simpa [size_perm312] using sum_latticeBlockWeight_eq e
    rw [← hsum_w, Finset.sum_eq_single ⟨2, by decide⟩]
    · rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · intro t _ ht; exact hall_zero ⟨2, by decide⟩ t (fun h ↦ ht (congrArg Prod.snd h))
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; rw [Finset.sum_eq_zero]; intro t _; exact hall_zero s t
        (fun h ↦ hs (congrArg Prod.fst h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle1 : latticeBlockWeight e ⟨2, by decide⟩ ⟨0, by decide⟩ ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ latticeBlockWeight e ⟨2, by decide⟩ ⟨0, by decide⟩ := by omega
    rcases exists_lt_of_two_le_latticeBlockWeight e h2 with ⟨c₁, c₂, h12, hm1, hm2⟩
    have hc2_lt : c₂ < e0 := (hcol c₂).1.mp ((blockPointMem_iff _ _ _ _).mp hm2).1
    have he0_ge2 : 2 ≤ e0.val := by
      have := Fin.lt_def.mp h12; have := Fin.lt_def.mp hc2_lt; omega
    let b : Fin π.size := ⟨e0.val - 1, by omega⟩
    let clo : Fin π.size := ⟨(π.perm e1).val + 1, by
      have := (hval (π.perm c₁)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hm1).2
      exact lt_of_le_of_lt this.1 (π.perm c₁).isLt⟩
    let chi : Fin π.size := ⟨(π.perm e2).val - 1, by
      have := Fin.lt_def.mp ((hval (π.perm c₁)).2.2.1.mp
        ((blockPointMem_iff _ _ _ _).mp hm1).2).2; omega⟩
    have hclo_le : clo ≤ chi := by
      have hmid := (hval (π.perm c₁)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hm1).2
      have hm_lt1 := Fin.lt_def.mp hmid.1
      have hm_lt2 := Fin.lt_def.mp hmid.2
      rw [Fin.le_def]; dsimp [clo, chi, e1, e2] at *; omega
    have hint : π.IsInterval 0 b := by
      refine isInterval_of_perm_iff (Fin.zero_le b) hclo_le (fun x ↦ ⟨?_, ?_⟩)
      · rintro ⟨_, hx2⟩
        have hx_lt : x < e0 := Fin.lt_def.mpr
          (by have := Fin.le_def.mp hx2; dsimp [b] at *; omega)
        rcases classify312_col e x with rfl | rfl | rfl | ⟨s, t, hst⟩
        · exact absurd hx_lt (lt_irrefl _)
        · exact absurd (lt_trans hx_lt he01) (lt_irrefl _)
        · exact absurd (lt_trans hx_lt (lt_trans he01 he12)) (lt_irrefl _)
        · obtain rfl := blockCol312_zero_of_lt e hx_lt hst
          have hs2 : s = ⟨2, by decide⟩ := by
            by_contra hsne
            have h0 := hall_zero s ⟨0, by decide⟩ (fun heq ↦ hsne (congrArg Prod.fst heq))
            rw [latticeBlockWeight_eq_zero_iff] at h0; exact h0 x hst
          subst hs2
          have hxv := (hval (π.perm x)).2.2.1.mp ((blockPointMem_iff _ _ _ _).mp hst).2
          have h1 := Fin.lt_def.mp hxv.1; have h2 := Fin.lt_def.mp hxv.2
          rw [Fin.le_def, Fin.le_def]; dsimp [clo, chi, e1, e2] at *; omega
      · rintro ⟨hv1, hv2⟩
        have hxv : π.perm e1 < π.perm x ∧ π.perm x < π.perm e2 := by
          rw [Fin.le_def] at hv1 hv2
          change (π.perm e1).val + 1 ≤ (π.perm x).val at hv1
          change (π.perm x).val ≤ (π.perm e2).val - 1 at hv2
          have := Fin.lt_def.mp hv12
          change (π.perm e1).val < (π.perm e2).val at this
          rw [Fin.lt_def, Fin.lt_def]
          change (π.perm e1).val < (π.perm x).val ∧ (π.perm x).val < (π.perm e2).val
          omega
        have hv_mem : π.perm x ∈ blockVals e ⟨2, by decide⟩ := (hval (π.perm x)).2.2.1.mpr hxv
        have hx_col : x ∈ blockCols e ⟨0, by decide⟩ := by
          rcases exists_mem_img_or_blockCols e x with himg | ⟨t, ht, _⟩
          · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
            rcases fin3_eq_cases size_perm312 k with rfl | rfl | rfl
            · exact absurd (lt_trans hxv.2 hv20) (lt_irrefl _)
            · exact absurd hxv.1 (lt_irrefl _)
            · exact absurd hxv.2 (lt_irrefl _)
          · by_cases ht0 : t = ⟨0, by decide⟩
            · rwa [ht0] at ht
            · have h0 := hall_zero ⟨2, by decide⟩ t (fun heq ↦ ht0 (congrArg Prod.snd heq))
              rw [latticeBlockWeight_eq_zero_iff] at h0
              exact absurd ((blockPointMem_iff _ _ _ _).mpr ⟨ht, hv_mem⟩) (h0 x)
        exact ⟨Fin.zero_le x, Fin.le_def.mpr
          (by have := Fin.lt_def.mp ((hcol x).1.mp hx_col); dsimp [b]; omega)⟩
    rcases hsimp_int 0 b hint with heq | ⟨_, hlast⟩
    · have : (0 : Fin π.size).val < b.val := by dsimp [b]; omega
      exact this.ne (congrArg Fin.val heq)
    · have : b.val + 1 = e0.val := by dsimp [b]; omega
      have := Fin.lt_def.mp he01; have := Fin.lt_def.mp he12; have := e2.isLt; omega
  have hsz4 : π.size = 4 := by omega
  obtain ⟨c0, hc0⟩ := (latticeBlockWeight_pos_iff e ⟨2, by decide⟩ ⟨0, by decide⟩).mp (by omega)
  have hc0_m := (blockPointMem_iff _ _ _ _).mp hc0
  have hc0_lt : c0 < e0 := (hcol c0).1.mp hc0_m.1
  have hc0_v := (hval (π.perm c0)).2.2.1.mp hc0_m.2
  have hc0_0 : c0.val = 0 := by
    have := Fin.lt_def.mp hc0_lt; have := Fin.lt_def.mp he01
    have := Fin.lt_def.mp he12; have := e2.isLt; omega
  have he0_1 : e0.val = 1 := by
    have := Fin.lt_def.mp hc0_lt; have := Fin.lt_def.mp he01
    have := Fin.lt_def.mp he12; have := e2.isLt; omega
  have he1_2 : e1.val = 2 := by
    have := Fin.lt_def.mp hc0_lt; have := Fin.lt_def.mp he01
    have := Fin.lt_def.mp he12; have := e2.isLt; omega
  have he2_3 : e2.val = 3 := by
    have := Fin.lt_def.mp hc0_lt; have := Fin.lt_def.mp he01
    have := Fin.lt_def.mp he12; have := e2.isLt; omega
  have hv_lt1 : (π.perm ⟨2 % π.size, Nat.mod_lt _ π.size_pos⟩).val <
      (π.perm ⟨0 % π.size, Nat.mod_lt _ π.size_pos⟩).val := by
    rw [show (⟨2 % π.size, Nat.mod_lt _ π.size_pos⟩ : Fin π.size) = e1 from
        Fin.ext (by dsimp only; rw [he1_2, Nat.mod_eq_of_lt (by omega)]),
      show (⟨0 % π.size, Nat.mod_lt _ π.size_pos⟩ : Fin π.size) = c0 from
        Fin.ext (by dsimp only; rw [hc0_0, Nat.mod_eq_of_lt (by omega)])]
    exact hc0_v.1
  have hv_lt2 : (π.perm ⟨0 % π.size, Nat.mod_lt _ π.size_pos⟩).val <
      (π.perm ⟨3 % π.size, Nat.mod_lt _ π.size_pos⟩).val := by
    rw [show (⟨0 % π.size, Nat.mod_lt _ π.size_pos⟩ : Fin π.size) = c0 from
        Fin.ext (by dsimp only; rw [hc0_0, Nat.mod_eq_of_lt (by omega)]),
      show (⟨3 % π.size, Nat.mod_lt _ π.size_pos⟩ : Fin π.size) = e2 from
        Fin.ext (by dsimp only; rw [he2_3, Nat.mod_eq_of_lt (by omega)])]
    exact hc0_v.2
  have hv_lt3 : (π.perm ⟨3 % π.size, Nat.mod_lt _ π.size_pos⟩).val <
      (π.perm ⟨1 % π.size, Nat.mod_lt _ π.size_pos⟩).val := by
    rw [show (⟨3 % π.size, Nat.mod_lt _ π.size_pos⟩ : Fin π.size) = e2 from
        Fin.ext (by dsimp only; rw [he2_3, Nat.mod_eq_of_lt (by omega)]),
      show (⟨1 % π.size, Nat.mod_lt _ π.size_pos⟩ : Fin π.size) = e0 from
        Fin.ext (by dsimp only; rw [he0_1, Nat.mod_eq_of_lt (by omega)])]
    exact hv20
  have hmem := mem_permsOfSize.mpr hsz4
  rw [permsOfSize_four_eq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert hv_lt1 hv_lt2 hv_lt3; decide)


/-- **Lemma 2.1 (`\label{Av1(lambda):simple}`)**: A simple permutation avoids $\lambda$ if and only
if it belongs to `{perm1, perm12, perm21, perm2413}`. -/
theorem isSimplePerm_avoids_popLambda_iff {π : PatternPerm} (hsimp : π.IsSimplePerm) :
    π.AvoidsPOP popLambda ↔ π = perm1 ∨ π = perm12 ∨ π = perm21 ∨ π = perm2413 := by
  constructor
  · intro hπ
    by_cases h4 : 4 ≤ π.size
    · obtain ⟨e⟩ := le_iff_nonempty_embedding.mp (cor_separable h4 hsimp).2.2.2
      exact Or.inr (Or.inr (Or.inr (simple_312_avoiding_lambda_eq hsimp hπ e)))
    · have hle3 : π.size ≤ 3 := by omega
      have hpos := π.size_pos
      rcases (by omega : π.size = 1 ∨ π.size = 2 ∨ π.size = 3) with h1 | h2 | h3
      · exact Or.inl (eq_perm1_of_size_eq_one h1)
      · rcases eq_of_size_eq_two h2 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hsimp (not_isSimplePerm_of_size_eq_three h3)
  · rintro (rfl | rfl | rfl | rfl)
    · exact avoidsPOP_of_size_lt (by decide)
    · exact avoidsPOP_of_size_lt (by decide)
    · exact avoidsPOP_of_size_lt (by decide)
    · decide

end Papers.arxiv_2101_12061
