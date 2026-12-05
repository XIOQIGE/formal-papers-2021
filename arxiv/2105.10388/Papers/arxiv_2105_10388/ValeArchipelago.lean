module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.ValeExcess

/-!
# Archipelago Decomposition and Repaired Vale Enumeration

Archipelago decomposition of `[1, k]` into disjoint duplicate-free word components tracking peaks
and boundary-inclusive vales, prefix non-underflow bound, and the repaired
Diaz-Lopez–Harris–Huang–Insko–Nilsen vale-enumeration formula in `ℕ` and `ℚ` under standard Lean
axioms (re-exporting `ValeExcess`).

## Main declarations

- `Papers.arxiv_2105_10388.IsArchipelago`, `Papers.arxiv_2105_10388.archipelagos`,
  `Papers.arxiv_2105_10388.card_perm_fiber_eq_valeExcess_prod`.
- `Papers.arxiv_2105_10388.card_filter_lt_le_of_mem_admissibleValeSets`.
- `Papers.arxiv_2105_10388.pinnaclePermCount_eq_sum_admissibleValeSets`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_eq_sum_admissibleValeSets_rat`.

## Source correspondence

`main.tex` (Section 4, lines 1357–1367):
- `` and prefix excess `N_{ST}(i)` non-underflow: `IsArchipelago`, `archipelagos`,
  `card_perm_fiber_eq_valeExcess_prod`, `card_filter_lt_le_of_mem_admissibleValeSets`,
  `pinnaclePermCount_eq_sum_admissibleValeSets`,
  `pinnaclePermCount_eq_sum_admissibleValeSets_rat`.

## Formalization Notes

`main.tex`, Section 4, `` (line 1361): the stated
prefactor `2^{n - 2d - 1}` omits `2^d` relative to `[DLHHIN21]` (disproved in
`Papers.arxiv_2105_10388.pinnaclePermCount_ne_paper_vale_formula_three`). The sharp repaired
prefactor is `2^{n - d - 1}`
(`Papers.arxiv_2105_10388.pinnaclePermCount_eq_sum_admissibleValeSets`,
`Papers.arxiv_2105_10388.pinnaclePermCount_eq_sum_admissibleValeSets_rat`) under
boundary-inclusive `Papers.arxiv_2105_10388.valeSet`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Archipelago recursion and repaired vale-enumeration formula -/

section ArchipelagosAndValeFormula

private def splitAtVal (k : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs => if x = k then ([], xs) else ((x :: (splitAtVal k xs).1), (splitAtVal k xs).2)
private lemma splitAtVal_of_mem {k : ℕ} : ∀ {u : List ℕ}, k ∈ u →
      (splitAtVal k u).1 ++ [k] ++ (splitAtVal k u).2 = u ∧ k ∉ (splitAtVal k u).1
  | [], hk => absurd hk List.not_mem_nil
  | x :: xs, hk => by
    by_cases hxk : x = k
    · subst hxk; simp [splitAtVal]
    · obtain ⟨heq, hnot⟩ := splitAtVal_of_mem ((List.mem_cons.mp hk).resolve_left (Ne.symm hxk))
      simp only [splitAtVal, hxk, ↓reduceIte, List.cons_append, List.append_assoc] at heq ⊢
      exact ⟨congrArg (List.cons x) heq,
        fun hm ↦ (List.mem_cons.mp hm).elim (fun h ↦ hxk h.symm) hnot⟩
private lemma splitAtVal_merge {k : ℕ} :
    ∀ (u₁ u₂ : List ℕ), k ∉ u₁ → splitAtVal k (u₁ ++ [k] ++ u₂) = (u₁, u₂)
  | [], _, _ => by simp [splitAtVal]
  | x :: xs, u₂, hk₁ => by
    have hxk : x ≠ k := fun h ↦ hk₁ (List.mem_cons.mpr (Or.inl h.symm))
    have ih := splitAtVal_merge xs u₂ (fun h ↦ hk₁ (List.mem_cons.mpr (Or.inr h)))
    simp only [List.cons_append, splitAtVal, hxk, ↓reduceIte]
    rw [show xs ++ [k] ++ u₂ = xs ++ ([k] ++ u₂) by simp] at ih
    simp only [List.append_assoc] at ih ⊢; rw [ih]
private def optSingleton (u : List ℕ) : Finset (List ℕ) := if u = [] then ∅ else {u}
private lemma mem_optSingleton_iff {u v : List ℕ} :
    v ∈ optSingleton u ↔ u ≠ [] ∧ v = u := by by_cases hu : u = [] <;> simp [optSingleton, hu]
private lemma biUnion_optSingleton {f : List ℕ → Finset ℕ} (hf : f [] = ∅) (u : List ℕ) :
    (optSingleton u).biUnion f = f u := by by_cases hu : u = [] <;> simp [optSingleton, hu, hf]
private lemma optSingleton_union_optSingleton {p s : List ℕ} (hp : p ≠ []) (hs : s ≠ [])
    (R : Finset (List ℕ)) : optSingleton p ∪ optSingleton s ∪ R = insert p (insert s R) := by
  ext v; simp only [optSingleton, hp, hs, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert]; tauto
private noncomputable def eraseMaxFromWord (k : ℕ) (u : List ℕ) : Finset (List ℕ) := by
  classical
  exact if k ∈ u then optSingleton (splitAtVal k u).1 ∪ optSingleton (splitAtVal k u).2 else {u}
private lemma eraseMaxFromWord_of_notMem {k : ℕ} {u : List ℕ} (hk : k ∉ u) :
    eraseMaxFromWord k u = {u} := by classical simp [eraseMaxFromWord, hk]
private lemma eraseMaxFromWord_merge {k : ℕ} (u₁ u₂ : List ℕ) (hk₁ : k ∉ u₁) :
    eraseMaxFromWord k (u₁ ++ [k] ++ u₂) = optSingleton u₁ ∪ optSingleton u₂ := by
  classical
  rw [eraseMaxFromWord, ite_eq_left (by simp : k ∈ u₁ ++ [k] ++ u₂), splitAtVal_merge u₁ u₂ hk₁]
private noncomputable def restrictArchipelago (k : ℕ) (A : Finset (List ℕ)) : Finset (List ℕ) := by
  classical exact A.biUnion (eraseMaxFromWord k)

/-- A finset `A` of nonempty duplicate-free words is an `(S, T, k)`-archipelago when its components
partition `Finset.Icc 1 k` with pairwise disjoint supports, union of `wordPeaks` equal to
`S ∩ [1, k]`, and union of `wordVales` equal to `T ∩ [1, k]`. -/
def IsArchipelago (S T : Finset ℕ) (k : ℕ) (A : Finset (List ℕ)) : Prop :=
  (∀ u ∈ A, u ≠ [] ∧ u.Nodup) ∧
    (∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → Disjoint u₁.toFinset u₂.toFinset) ∧
    A.biUnion List.toFinset = Finset.Icc 1 k ∧
    A.biUnion wordPeaks = S ∩ Finset.Icc 1 k ∧ A.biUnion wordVales = T ∩ Finset.Icc 1 k

/-- The finset of all `(S, T, k)`-archipelagos on `Finset.Icc 1 k`. -/
noncomputable def archipelagos (S T : Finset ℕ) (k : ℕ) : Finset (Finset (List ℕ)) := by
  classical exact ((Finset.Icc 1 k).powerset.biUnion fun B ↦
    (B.sort (· ≤ ·)).permutations.toFinset).powerset.filter (IsArchipelago S T k)

/-- Membership in `archipelagos S T k` is equivalent to `IsArchipelago S T k`. -/
@[simp, grind =] theorem mem_archipelagos_iff {S T : Finset ℕ} {k : ℕ} {A : Finset (List ℕ)} :
    A ∈ archipelagos S T k ↔ IsArchipelago S T k A := by
  classical rw [archipelagos, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨And.right, fun hA ↦ ⟨fun u hu ↦ Finset.mem_biUnion.mpr ⟨u.toFinset,
    Finset.mem_powerset.mpr (hA.2.2.1 ▸ Finset.subset_biUnion_of_mem List.toFinset hu), ?_⟩, hA⟩⟩
  rw [List.mem_toFinset, List.mem_permutations]
  exact (List.perm_ext_iff_of_nodup (hA.1 u hu).2 (u.toFinset.sort_nodup (· ≤ ·))).mpr fun x ↦ by
    rw [Finset.mem_sort, List.mem_toFinset]

private lemma archipelagos_zero (S T : Finset ℕ) : archipelagos S T 0 = {∅} := by
  ext A; rw [mem_archipelagos_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hne, _, hpart, _, _⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_,
    fun h ↦ h ▸ ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _), by simp, by simp, by simp⟩⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil u (hne u hu).1
  have hm : x ∈ Finset.Icc 1 0 := hpart ▸ Finset.mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr hx⟩
  simp at hm
private lemma inter_Icc_pred_eq_filter_lt {X : Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (h0 : 0 ∉ X) :
    X ∩ Finset.Icc 1 (k - 1) = X.filter (· < k) := by
  ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter]
  exact ⟨fun ⟨hx, _, h2⟩ ↦ ⟨hx, by omega⟩,
    fun ⟨hx, hlt⟩ ↦ ⟨hx, Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hx), by omega⟩⟩
private lemma mem_Icc_of_isArchipelago {S T : Finset ℕ} {j : ℕ} {A : Finset (List ℕ)}
    (hA : IsArchipelago S T j A) {u : List ℕ} (hu : u ∈ A) {x : ℕ} (hx : x ∈ u) :
    1 ≤ x ∧ x ≤ j :=
  Finset.mem_Icc.mp (hA.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr hx⟩)
private lemma biUnion_eraseMaxFromWord_of_forall_notMem {k : ℕ} {B : Finset (List ℕ)}
    (hB : ∀ v ∈ B, k ∉ v) : B.biUnion (eraseMaxFromWord k) = B := by
  ext v; simp only [Finset.mem_biUnion]
  exact ⟨fun ⟨w, hw, hv⟩ ↦ (Finset.mem_singleton.mp (eraseMaxFromWord_of_notMem (hB w hw) ▸ hv)) ▸
      hw, fun hv ↦ ⟨v, hv, by rw [eraseMaxFromWord_of_notMem (hB v hv), Finset.mem_singleton]⟩⟩
private lemma inter_Icc_succ_of_mem {X : Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (hm : k ∈ X) :
    insert k (X ∩ Finset.Icc 1 (k - 1)) = X ∩ Finset.Icc 1 k := by
  ext x; simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_Icc]
  refine ⟨?_, fun ⟨hx, h1, h2⟩ ↦ if hxk : x = k then Or.inl hxk else Or.inr ⟨hx, h1, by omega⟩⟩
  rintro (rfl | ⟨hx, h1, h2⟩)
  · exact ⟨hm, hk, le_rfl⟩
  · exact ⟨hx, h1, by omega⟩
private lemma inter_Icc_succ_of_notMem {X : Finset ℕ} {k : ℕ} (hm : k ∉ X) :
    X ∩ Finset.Icc 1 (k - 1) = X ∩ Finset.Icc 1 k := by
  ext x; simp only [Finset.mem_inter, Finset.mem_Icc]
  exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, by omega⟩,
    fun ⟨hx, h1, h2⟩ ↦ ⟨hx, h1, by have : x ≠ k := fun h ↦ hm (h ▸ hx); omega⟩⟩

private lemma nodup_merge {k : ℕ} {u₁ u₂ : List ℕ} (nd₁ : u₁.Nodup) (nd₂ : u₂.Nodup)
    (hdisj : Disjoint u₁.toFinset u₂.toFinset) (hk₁ : k ∉ u₁) (hk₂ : k ∉ u₂) :
    (u₁ ++ [k] ++ u₂).Nodup := by
  rw [List.append_assoc, List.nodup_append]
  refine ⟨nd₁, List.nodup_cons.mpr ⟨hk₂, nd₂⟩, fun x hx₁ y hy₂ heq ↦ ?_⟩; subst heq
  exact (List.mem_cons.mp hy₂).elim (fun h ↦ hk₁ (h ▸ hx₁)) fun hx₂ ↦
    Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx₁) (List.mem_toFinset.mpr hx₂)

private lemma strip_max_elem_iff {k : ℕ} (hk : 1 ≤ k) {B X : Finset ℕ} {P : Prop} [Decidable P]
    (hkB : k ∉ B) : (if P then {k} else ∅) ∪ B = X ∩ Finset.Icc 1 k ↔
      (k ∈ X ↔ P) ∧ B = X ∩ Finset.Icc 1 (k - 1) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hiff, hB⟩ ↦ ?_⟩
  · have hk_lhs := Finset.ext_iff.mp heq k
    have hiff : k ∈ X ↔ P := by
      by_cases hP : P
      · rw [ite_eq_left hP, Finset.mem_union, Finset.mem_singleton, Finset.mem_inter,
          Finset.mem_Icc] at hk_lhs
        exact ⟨fun _ ↦ hP, fun _ ↦ (hk_lhs.mp (Or.inl rfl)).1⟩
      · rw [ite_eq_right hP, Finset.empty_union, Finset.mem_inter, Finset.mem_Icc] at hk_lhs
        exact ⟨fun h ↦ absurd (hk_lhs.mpr ⟨h, hk, le_rfl⟩) hkB, fun h ↦ absurd h hP⟩
    refine ⟨hiff, Finset.ext fun x ↦ ?_⟩
    have hx_eq := Finset.ext_iff.mp heq x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc] at hx_eq ⊢
    refine ⟨fun hxB ↦ ?_, fun ⟨hxX, h1, h2⟩ ↦ ?_⟩
    · have hxk : x ≠ k := fun h ↦ hkB (h ▸ hxB)
      obtain ⟨hxX, h1, h2⟩ := hx_eq.mp (Or.inr hxB); exact ⟨hxX, h1, by omega⟩
    · have hxk : x ≠ k := by omega
      rcases hx_eq.mpr ⟨hxX, h1, by omega⟩ with hif | hxB
      · by_cases hP : P
        · rw [ite_eq_left hP, Finset.mem_singleton] at hif; exact absurd hif hxk
        · rw [ite_eq_right hP] at hif; exact absurd hif (Finset.notMem_empty _)
      · exact hxB
  · rw [hB]; by_cases hP : P
    · rw [ite_eq_left hP, Finset.singleton_union, inter_Icc_succ_of_mem hk (hiff.mpr hP)]
    · rw [ite_eq_right hP, Finset.empty_union, inter_Icc_succ_of_notMem (mt hiff.mp hP)]

private lemma isArchipelago_insert_split_iff {S T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (p s : List ℕ) (R : Finset (List ℕ)) (hp_nd : p.Nodup) (hs_nd : s.Nodup)
    (hps : Disjoint p.toFinset s.toFinset) (hp_lt : ∀ x ∈ p, x < k) (hs_lt : ∀ x ∈ s, x < k)
    (hk_not_R : ∀ v ∈ R, k ∉ v) (hpR : ∀ v ∈ R, Disjoint p.toFinset v.toFinset)
    (hsR : ∀ v ∈ R, Disjoint s.toFinset v.toFinset) :
    IsArchipelago S T k (insert (p ++ [k] ++ s) R) ↔
      IsArchipelago S T (k - 1) (optSingleton p ∪ optSingleton s ∪ R) ∧
        (k ∈ S ↔ p ≠ [] ∧ s ≠ []) ∧ (k ∈ T ↔ p = [] ∧ s = []) := by
  classical
  set A' := optSingleton p ∪ optSingleton s ∪ R
  have hk_not_p : k ∉ p := fun hm ↦ Nat.lt_irrefl k (hp_lt k hm)
  have hk_not_s : k ∉ s := fun hm ↦ Nat.lt_irrefl k (hs_lt k hm)
  set w := p ++ [k] ++ s
  have hw_fin : w.toFinset = {k} ∪ (p.toFinset ∪ s.toFinset) := by
    ext x; simp only [w, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.mem_union, Finset.mem_singleton]; tauto
  have hbi_A' : ∀ f : List ℕ → Finset ℕ, f [] = ∅ →
      A'.biUnion f = f p ∪ f s ∪ R.biUnion f := fun f hf0 ↦ by
    dsimp only [A']; rw [Finset.union_biUnion, Finset.union_biUnion, biUnion_optSingleton hf0,
      biUnion_optSingleton hf0]
  have hk_not_fin : k ∉ A'.biUnion List.toFinset := fun hm ↦ by
    rw [hbi_A' List.toFinset List.toFinset_nil] at hm
    rcases Finset.mem_union.mp hm with hps' | hr
    · exact (Finset.mem_union.mp hps').elim (fun h ↦ hk_not_p (List.mem_toFinset.mp h))
        (fun h ↦ hk_not_s (List.mem_toFinset.mp h))
    · obtain ⟨v, hv, hkv⟩ := Finset.mem_biUnion.mp hr
      exact hk_not_R v hv (List.mem_toFinset.mp hkv)
  have hk_not_peaks : k ∉ A'.biUnion wordPeaks := fun hm ↦ by
    obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp hm
    exact hk_not_fin (Finset.mem_biUnion.mpr ⟨v, hv, wordPeaks_subset_toFinset v h⟩)
  have hk_not_vales : k ∉ A'.biUnion wordVales := fun hm ↦ by
    obtain ⟨v, hv, h⟩ := Finset.mem_biUnion.mp hm
    exact hk_not_fin (Finset.mem_biUnion.mpr ⟨v, hv, wordVales_subset_toFinset v h⟩)
  have hdisj_w : ∀ v ∈ R, Disjoint w.toFinset v.toFinset := fun v hv ↦ by
    rw [hw_fin, Finset.singleton_union, Finset.disjoint_insert_left, List.mem_toFinset]
    exact ⟨hk_not_R v hv, Finset.disjoint_union_left.mpr ⟨hpR v hv, hsR v hv⟩⟩
  have hpart_iff : (insert w R).biUnion List.toFinset = Finset.Icc 1 k ↔
      A'.biUnion List.toFinset = Finset.Icc 1 (k - 1) := by
    have ht : ({k} : Finset ℕ) = if True then {k} else ∅ := by simp
    rw [Finset.biUnion_insert, hw_fin, Finset.union_assoc,
      ← hbi_A' List.toFinset List.toFinset_nil, ht, ← Finset.inter_self (Finset.Icc 1 k),
      strip_max_elem_iff hk hk_not_fin,
      Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc_right (Nat.sub_le k 1))]
    exact ⟨And.right, fun h ↦ ⟨⟨fun _ ↦ trivial, fun _ ↦ Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩, h⟩⟩
  have hpeaks_iff : (insert w R).biUnion wordPeaks = S ∩ Finset.Icc 1 k ↔
      (k ∈ S ↔ p ≠ [] ∧ s ≠ []) ∧ A'.biUnion wordPeaks = S ∩ Finset.Icc 1 (k - 1) := by
    rw [Finset.biUnion_insert, wordPeaks_split p s hp_lt hs_lt, Finset.union_assoc,
      ← hbi_A' wordPeaks wordPeaks_nil, strip_max_elem_iff hk hk_not_peaks]
  have hvales_iff : (insert w R).biUnion wordVales = T ∩ Finset.Icc 1 k ↔
      (k ∈ T ↔ p = [] ∧ s = []) ∧ A'.biUnion wordVales = T ∩ Finset.Icc 1 (k - 1) := by
    rw [Finset.biUnion_insert, wordVales_split p s hp_lt hs_lt, Finset.union_assoc,
      ← hbi_A' wordVales wordVales_nil, strip_max_elem_iff hk hk_not_vales]
  refine ⟨fun ⟨hne, hdisj, hp_eq, hpk_eq, hvl_eq⟩ ↦ ⟨⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hne' ↦ ?_,
      hpart_iff.mp hp_eq, (hpeaks_iff.mp hpk_eq).2, (hvales_iff.mp hvl_eq).2⟩,
      (hpeaks_iff.mp hpk_eq).1, (hvales_iff.mp hvl_eq).1⟩,
    fun ⟨⟨hne, hdisj, hp_eq, hpk_eq, hvl_eq⟩, hkS, hkT⟩ ↦ ⟨fun v hv ↦ (Finset.mem_insert.mp hv).elim
      (fun h ↦ h ▸ ⟨by simp [w], nodup_merge hp_nd hs_nd hps hk_not_p hk_not_s⟩)
      (fun hvR ↦ hne v (Finset.mem_union_right _ hvR)),
      fun v₁ hv₁ v₂ hv₂ hne' ↦ ?_, hpart_iff.mpr hp_eq, hpeaks_iff.mpr ⟨hkS, hpk_eq⟩,
      hvales_iff.mpr ⟨hkT, hvl_eq⟩⟩⟩
  · rcases Finset.mem_union.mp hv with hps' | hvR
    · rcases Finset.mem_union.mp hps' with hvp | hvs
      · obtain ⟨hne', rfl⟩ := mem_optSingleton_iff.mp hvp; exact ⟨hne', hp_nd⟩
      · obtain ⟨hne', rfl⟩ := mem_optSingleton_iff.mp hvs; exact ⟨hne', hs_nd⟩
    · exact hne v (Finset.mem_insert_of_mem hvR)
  · rcases Finset.mem_union.mp hv₁ with hps₁ | hv₁R <;>
      rcases Finset.mem_union.mp hv₂ with hps₂ | hv₂R
    · rcases Finset.mem_union.mp hps₁ with hp₁ | hs₁ <;>
        rcases Finset.mem_union.mp hps₂ with hp₂ | hs₂
      · exact absurd ((mem_optSingleton_iff.mp hp₁).2.trans (mem_optSingleton_iff.mp hp₂).2.symm)
          hne'
      · rw [(mem_optSingleton_iff.mp hp₁).2, (mem_optSingleton_iff.mp hs₂).2]; exact hps
      · rw [(mem_optSingleton_iff.mp hs₁).2, (mem_optSingleton_iff.mp hp₂).2]; exact hps.symm
      · exact absurd ((mem_optSingleton_iff.mp hs₁).2.trans (mem_optSingleton_iff.mp hs₂).2.symm)
          hne'
    · exact (Finset.mem_union.mp hps₁).elim
        (fun hp₁ ↦ (mem_optSingleton_iff.mp hp₁).2 ▸ hpR v₂ hv₂R)
        (fun hs₁ ↦ (mem_optSingleton_iff.mp hs₁).2 ▸ hsR v₂ hv₂R)
    · exact (Finset.mem_union.mp hps₂).elim
        (fun hp₂ ↦ (mem_optSingleton_iff.mp hp₂).2 ▸ (hpR v₁ hv₁R).symm)
        (fun hs₂ ↦ (mem_optSingleton_iff.mp hs₂).2 ▸ (hsR v₁ hv₁R).symm)
    · exact hdisj v₁ (Finset.mem_insert_of_mem hv₁R) v₂ (Finset.mem_insert_of_mem hv₂R) hne'
  · rcases Finset.mem_insert.mp hv₁ with rfl | hv₁R <;>
      rcases Finset.mem_insert.mp hv₂ with rfl | hv₂R
    · exact absurd rfl hne'
    · exact hdisj_w v₂ hv₂R
    · exact (hdisj_w v₁ hv₁R).symm
    · exact hdisj v₁ (Finset.mem_union_right _ hv₁R) v₂ (Finset.mem_union_right _ hv₂R) hne'

private lemma isArchipelago_insert_merge {S T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (p s : List ℕ) (R : Finset (List ℕ))
    (hA' : IsArchipelago S T (k - 1) (optSingleton p ∪ optSingleton s ∪ R))
    (hp_nd : p.Nodup) (hs_nd : s.Nodup) (hps : Disjoint p.toFinset s.toFinset)
    (hpR : ∀ v ∈ R, Disjoint p.toFinset v.toFinset)
    (hsR : ∀ v ∈ R, Disjoint s.toFinset v.toFinset)
    (hkS : k ∈ S ↔ p ≠ [] ∧ s ≠ []) (hkT : k ∈ T ↔ p = [] ∧ s = []) :
    IsArchipelago S T k (insert (p ++ [k] ++ s) R) ∧
      restrictArchipelago k (insert (p ++ [k] ++ s) R) = optSingleton p ∪ optSingleton s ∪ R := by
  classical set A' := optSingleton p ∪ optSingleton s ∪ R
  have hp_lt : ∀ x ∈ p, x < k := fun x hxp ↦ by
    have hm : p ∈ A' := Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_optSingleton_iff.mpr ⟨List.ne_nil_of_mem hxp, rfl⟩))
    have := (mem_Icc_of_isArchipelago hA' hm hxp).2; omega
  have hs_lt : ∀ x ∈ s, x < k := fun x hxs ↦ by
    have hm : s ∈ A' := Finset.mem_union_left _ (Finset.mem_union_right _
      (mem_optSingleton_iff.mpr ⟨List.ne_nil_of_mem hxs, rfl⟩))
    have := (mem_Icc_of_isArchipelago hA' hm hxs).2; omega
  have hk_not_R : ∀ v ∈ R, k ∉ v := fun v hv hm ↦ by
    have := (mem_Icc_of_isArchipelago hA' (Finset.mem_union_right _ hv) hm).2; omega
  refine ⟨(isArchipelago_insert_split_iff hk p s R hp_nd hs_nd hps hp_lt hs_lt hk_not_R hpR
    hsR).mpr ⟨hA', hkS, hkT⟩, ?_⟩
  rw [restrictArchipelago, Finset.biUnion_insert,
    eraseMaxFromWord_merge p s (fun hm ↦ Nat.lt_irrefl k (hp_lt k hm)),
    biUnion_eraseMaxFromWord_of_forall_notMem hk_not_R]

private lemma isArchipelago_merge {S T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hkS : k ∈ S) (hkT : k ∉ T) {A' : Finset (List ℕ)} (hA' : IsArchipelago S T (k - 1) A')
    {u₁ u₂ : List ℕ} (hu₁ : u₁ ∈ A') (hu₂ : u₂ ∈ A') (hne₁₂ : u₁ ≠ u₂) :
    IsArchipelago S T k (insert (u₁ ++ [k] ++ u₂) ((A'.erase u₁).erase u₂)) ∧
      restrictArchipelago k (insert (u₁ ++ [k] ++ u₂) ((A'.erase u₁).erase u₂)) = A' := by
  classical have hu₁_ne := (hA'.1 u₁ hu₁).1; have hu₂_ne := (hA'.1 u₂ hu₂).1
  have hA'_eq : optSingleton u₁ ∪ optSingleton u₂ ∪ (A'.erase u₁).erase u₂ = A' := by
    rw [optSingleton_union_optSingleton hu₁_ne hu₂_ne,
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hne₁₂.symm, hu₂⟩), Finset.insert_erase hu₁]
  simpa only [hA'_eq] using isArchipelago_insert_merge hk u₁ u₂ ((A'.erase u₁).erase u₂)
    (by rwa [hA'_eq]) (hA'.1 u₁ hu₁).2 (hA'.1 u₂ hu₂).2 (hA'.2.1 u₁ hu₁ u₂ hu₂ hne₁₂)
    (fun v hv ↦ hA'.2.1 u₁ hu₁ v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1.symm)
    (fun v hv ↦ hA'.2.1 u₂ hu₂ v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
      (Finset.mem_erase.mp hv).1.symm)
    ⟨fun _ ↦ ⟨hu₁_ne, hu₂_ne⟩, fun _ ↦ hkS⟩ ⟨fun hm ↦ absurd hm hkT, fun ⟨h1, _⟩ ↦ absurd h1 hu₁_ne⟩

private lemma isArchipelago_attach {S T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hkS : k ∉ S) (hkT : k ∉ T) {A' : Finset (List ℕ)} (hA' : IsArchipelago S T (k - 1) A')
    {u : List ℕ} (hu : u ∈ A') (b : Bool) :
    IsArchipelago S T k (insert (if b then k :: u else u ++ [k]) (A'.erase u)) ∧
      restrictArchipelago k (insert (if b then k :: u else u ++ [k]) (A'.erase u)) = A' := by
  classical have hu_ne := (hA'.1 u hu).1
  have hdisj : ∀ v ∈ A'.erase u, Disjoint u.toFinset v.toFinset := fun v hv ↦
    hA'.2.1 u hu v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm
  cases b
  · have heq : optSingleton u ∪ optSingleton [] ∪ A'.erase u = A' := by
      simpa [optSingleton, hu_ne] using Finset.insert_erase hu
    simpa [heq] using isArchipelago_insert_merge hk u [] (A'.erase u) (by rwa [heq])
      (hA'.1 u hu).2 List.nodup_nil (by simp) hdisj (by simp)
      ⟨fun hm ↦ absurd hm hkS, fun ⟨_, h2⟩ ↦ absurd rfl h2⟩
      ⟨fun hm ↦ absurd hm hkT, fun ⟨h1, _⟩ ↦ absurd h1 hu_ne⟩
  · have heq : optSingleton [] ∪ optSingleton u ∪ A'.erase u = A' := by
      simpa [optSingleton, hu_ne] using Finset.insert_erase hu
    simpa [heq] using isArchipelago_insert_merge hk [] u (A'.erase u) (by rwa [heq])
      List.nodup_nil (hA'.1 u hu).2 (by simp) (by simp) hdisj
      ⟨fun hm ↦ absurd hm hkS, fun ⟨h1, _⟩ ↦ absurd rfl h1⟩
      ⟨fun hm ↦ absurd hm hkT, fun ⟨_, h2⟩ ↦ absurd h2 hu_ne⟩

private lemma archipelago_decompose {S T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    {A : Finset (List ℕ)} (hA : IsArchipelago S T k A) :
    IsArchipelago S T (k - 1) (restrictArchipelago k A) ∧
      ((k ∉ S ∧ k ∈ T ∧ A = insert [k] (restrictArchipelago k A)) ∨
        (k ∈ S ∧ k ∉ T ∧ ∃ q ∈ (restrictArchipelago k A).offDiag,
          A = insert (q.1 ++ [k] ++ q.2) (((restrictArchipelago k A).erase q.1).erase q.2)) ∨
        (k ∉ S ∧ k ∉ T ∧ ∃ u ∈ restrictArchipelago k A, ∃ b : Bool,
          A = insert (if b then k :: u else u ++ [k]) ((restrictArchipelago k A).erase u))) := by
  classical
  obtain ⟨u, huA, hk_u_fin⟩ := Finset.mem_biUnion.mp
    (hA.2.2.1.symm ▸ Finset.mem_Icc.mpr ⟨hk, le_rfl⟩ : k ∈ A.biUnion List.toFinset)
  let R := A.erase u; have hA_eq : A = insert u R := (Finset.insert_erase huA).symm
  have hk_not_R : ∀ v ∈ R, k ∉ v := fun v hv hkv ↦ Finset.disjoint_left.mp
    (hA.2.1 u huA v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm)
    hk_u_fin (List.mem_toFinset.mpr hkv)
  let p := (splitAtVal k u).1; let s := (splitAtVal k u).2
  obtain ⟨hu_eq, hk_not_p⟩ : p ++ [k] ++ s = u ∧ k ∉ p :=
    splitAtVal_of_mem (List.mem_toFinset.mp hk_u_fin)
  have hp_mem_u : ∀ x ∈ p, x ∈ u := fun x hx ↦
    hu_eq ▸ List.mem_append_left _ (List.mem_append_left _ hx)
  have hs_mem_u : ∀ x ∈ s, x ∈ u := fun x hx ↦ hu_eq ▸ List.mem_append_right _ hx
  obtain ⟨hp_nd, hks_nd, hp_ks⟩ := List.nodup_append.mp
    (by rw [← List.append_assoc]; exact hu_eq.symm ▸ (hA.1 u huA).2 : (p ++ ([k] ++ s)).Nodup)
  obtain ⟨hk_not_s, hs_nd⟩ := List.nodup_cons.mp hks_nd
  have hps_disj : Disjoint p.toFinset s.toFinset := Finset.disjoint_left.mpr fun x hxp hxs ↦
    hp_ks x (List.mem_toFinset.mp hxp) x (List.mem_cons_of_mem k (List.mem_toFinset.mp hxs)) rfl
  have hp_lt : ∀ x ∈ p, x < k := fun x hxp ↦
    lt_of_le_of_ne (mem_Icc_of_isArchipelago hA huA (hp_mem_u x hxp)).2 fun h ↦ hk_not_p (h ▸ hxp)
  have hs_lt : ∀ x ∈ s, x < k := fun x hxs ↦
    lt_of_le_of_ne (mem_Icc_of_isArchipelago hA huA (hs_mem_u x hxs)).2 fun h ↦ hk_not_s (h ▸ hxs)
  have hp_sub_u : p.toFinset ⊆ u.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (hp_mem_u x (List.mem_toFinset.mp hx))
  have hs_sub_u : s.toFinset ⊆ u.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (hs_mem_u x (List.mem_toFinset.mp hx))
  have hdisj_R : ∀ q : List ℕ, q.toFinset ⊆ u.toFinset → ∀ v ∈ R, Disjoint q.toFinset v.toFinset :=
    fun q hqu v hv ↦
      (hA.2.1 u huA v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm).mono_left hqu
  set A' := optSingleton p ∪ optSingleton s ∪ R
  have hrest_eq : restrictArchipelago k A = A' := by
    rw [restrictArchipelago, hA_eq, Finset.biUnion_insert, ← hu_eq,
      eraseMaxFromWord_merge p s hk_not_p, biUnion_eraseMaxFromWord_of_forall_notMem hk_not_R]
  obtain ⟨hA'_arch, hkS_iff, hkT_iff⟩ := (isArchipelago_insert_split_iff hk p s R hp_nd hs_nd
    hps_disj hp_lt hs_lt hk_not_R (hdisj_R p hp_sub_u) (hdisj_R s hs_sub_u)).mp
    (by rwa [hu_eq, ← hA_eq])
  have hnot_mem_R : ∀ q : List ℕ, q ≠ [] → q.toFinset ⊆ u.toFinset → q ∉ R := fun q hq hqu hm ↦ by
    obtain ⟨x, hxq⟩ := List.exists_mem_of_ne_nil q hq
    exact Finset.disjoint_left.mp (hdisj_R q hqu q hm) (List.mem_toFinset.mpr hxq)
      (List.mem_toFinset.mpr hxq)
  rw [hrest_eq]; refine ⟨hA'_arch, ?_⟩
  by_cases hp0 : p = [] <;> by_cases hs0 : s = []
  · left; have hA'_R : A' = R := by simp [A', optSingleton, hp0, hs0]
    have hu_k : u = [k] := by simpa [hp0, hs0] using hu_eq.symm
    exact ⟨mt hkS_iff.mp (by simp [hp0]), hkT_iff.mpr ⟨hp0, hs0⟩, by rw [hA'_R, ← hu_k, ← hA_eq]⟩
  · right; right; have hA'_sR : A' = insert s R := by simp [A', optSingleton, hp0, hs0]
    have hu_ks : u = k :: s := by simpa [hp0] using hu_eq.symm
    refine ⟨mt hkS_iff.mp (by simp [hp0]), mt hkT_iff.mp (by simp [hs0]), s,
      hA'_sR.symm ▸ Finset.mem_insert_self _ _, true, ?_⟩
    simp only [↓reduceIte]; rw [hA'_sR, Finset.erase_insert (hnot_mem_R s hs0 hs_sub_u), ← hu_ks,
      ← hA_eq]
  · right; right; have hA'_pR : A' = insert p R := by simp [A', optSingleton, hp0, hs0]
    have hu_pk : u = p ++ [k] := by simpa [hs0] using hu_eq.symm
    refine ⟨mt hkS_iff.mp (by simp [hs0]), mt hkT_iff.mp (by simp [hp0]), p,
      hA'_pR.symm ▸ Finset.mem_insert_self _ _, false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hA'_pR, Finset.erase_insert (hnot_mem_R p hp0 hp_sub_u), ← hu_pk, ← hA_eq]
  · right; left
    have hps_ne : p ≠ s := fun heq ↦ by
      obtain ⟨x, hxp⟩ := List.exists_mem_of_ne_nil p hp0
      exact Finset.disjoint_left.mp hps_disj (List.mem_toFinset.mpr hxp)
        (heq ▸ List.mem_toFinset.mpr hxp)
    have hA'_psR : A' = insert p (insert s R) := optSingleton_union_optSingleton hp0 hs0 R
    have hp_not_ins : p ∉ insert s R := fun hm ↦
      (Finset.mem_insert.mp hm).elim hps_ne (hnot_mem_R p hp0 hp_sub_u)
    refine ⟨hkS_iff.mpr ⟨hp0, hs0⟩, mt hkT_iff.mp (by simp [hp0]), (p, s),
      Finset.mem_offDiag.mpr ⟨hA'_psR.symm ▸ Finset.mem_insert_self _ _,
        hA'_psR.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hps_ne⟩, ?_⟩
    dsimp only; rw [hA'_psR, Finset.erase_insert hp_not_ins,
      Finset.erase_insert (hnot_mem_R s hs0 hs_sub_u), hu_eq, ← hA_eq]

private lemma card_inter_Icc_add_card_archipelago {S T : Finset ℕ} :
    ∀ {j : ℕ} {A : Finset (List ℕ)}, IsArchipelago S T j A →
      (S ∩ Finset.Icc 1 j).card + A.card = (T ∩ Finset.Icc 1 j).card
  | 0, A, hA => by
    have h0 : A = ∅ := Finset.mem_singleton.mp (archipelagos_zero S T ▸ mem_archipelagos_iff.mpr hA)
    subst h0; simp
  | m + 1, A, hA => by
    classical have hm1 : 1 ≤ m + 1 := by omega
    obtain ⟨hA', hcases⟩ := archipelago_decompose hm1 hA
    have ih := card_inter_Icc_add_card_archipelago (j := m) hA'
    have hnot : ∀ w : List ℕ, m + 1 ∈ w → ∀ B ⊆ restrictArchipelago (m + 1) A, w ∉ B :=
      fun w hw B hB hmB ↦ by have := (mem_Icc_of_isArchipelago hA' (hB hmB) hw).2; omega
    have hnot_Icc : ∀ X : Finset ℕ, m + 1 ∉ X ∩ Finset.Icc 1 m := fun X hm ↦ by
      have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hm).2).2; omega
    rcases hcases with
      ⟨hkS, hkT, heqA⟩ | ⟨hkS, hkT, ⟨u₁, u₂⟩, hp, heqA⟩ | ⟨hkS, hkT, u, hu, b, heqA⟩
    · rw [heqA, ← inter_Icc_succ_of_notMem (k := m + 1) hkS, ← inter_Icc_succ_of_mem hm1 hkT,
        Nat.add_sub_cancel, Finset.card_insert_of_notMem (hnot [m + 1] (by simp) _
          Finset.Subset.rfl), Finset.card_insert_of_notMem (hnot_Icc T)]; omega
    · obtain ⟨hu₁, hu₂, hne⟩ := Finset.mem_offDiag.mp hp
      have hc2 : 2 ≤ (restrictArchipelago (m + 1) A).card := by
        simpa [Finset.card_pair hne] using Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨hu₁, Finset.singleton_subset_iff.mpr hu₂⟩)
      have herase : (((restrictArchipelago (m + 1) A).erase u₁).erase u₂).card =
          (restrictArchipelago (m + 1) A).card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩),
          Finset.card_erase_of_mem hu₁]; omega
      rw [heqA, ← inter_Icc_succ_of_mem hm1 hkS, ← inter_Icc_succ_of_notMem (k := m + 1) hkT,
        Nat.add_sub_cancel, Finset.card_insert_of_notMem (hnot_Icc S),
        Finset.card_insert_of_notMem (hnot _ (by simp) _ ((Finset.erase_subset _ _).trans
          (Finset.erase_subset _ _))), herase]; omega
    · have hc1 : 1 ≤ (restrictArchipelago (m + 1) A).card := Finset.card_pos.mpr ⟨u, hu⟩
      rw [heqA, ← inter_Icc_succ_of_notMem (k := m + 1) hkS,
        ← inter_Icc_succ_of_notMem (k := m + 1) hkT, Nat.add_sub_cancel,
        Finset.card_insert_of_notMem (hnot _ (by cases b <;> simp) _ (Finset.erase_subset _ _)),
        Finset.card_erase_of_mem hu]; omega

private noncomputable def stepFactor (S T : Finset ℕ) (k : ℕ) : ℕ := by
  classical exact if k ∈ T then 1 else if k ∈ S then 2 * (valeExcess S T k).choose 2
    else 2 * valeExcess S T k

private lemma card_archipelagos_step {S T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hdisj : Disjoint S T) (hS0 : 0 ∉ S) (hT0 : 0 ∉ T) :
    (archipelagos S T k).card = stepFactor S T k * (archipelagos S T (k - 1)).card := by
  classical
  have hmaps_to : ∀ A ∈ archipelagos S T k,
      restrictArchipelago k A ∈ archipelagos S T (k - 1) := fun A hA ↦
    mem_archipelagos_iff.mpr (archipelago_decompose hk (mem_archipelagos_iff.mp hA)).1
  by_cases hne_prev : (archipelagos S T (k - 1)).Nonempty
  · have hcard_prev : ∀ A' ∈ archipelagos S T (k - 1), A'.card = valeExcess S T k := fun A' hA' ↦ by
      have hc := card_inter_Icc_add_card_archipelago (mem_archipelagos_iff.mp hA')
      rw [inter_Icc_pred_eq_filter_lt hk hS0, inter_Icc_pred_eq_filter_lt hk hT0] at hc
      rw [valeExcess_def]; omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps_to]
    have hfib : ∀ A' ∈ archipelagos S T (k - 1),
        ((archipelagos S T k).filter (fun A ↦ restrictArchipelago k A = A')).card =
          stepFactor S T k := fun A' hA' ↦ by
      have hA'_arch := mem_archipelagos_iff.mp hA'
      have hk_not : ∀ v ∈ A', k ∉ v := fun v hv hkv ↦ by
        have := (mem_Icc_of_isArchipelago hA'_arch hv hkv).2; omega
      by_cases hkT : k ∈ T
      · have hkS : k ∉ S := Finset.disjoint_right.mp hdisj hkT
        have hins : IsArchipelago S T k (insert [k] A') ∧
            restrictArchipelago k (insert [k] A') = A' := by
          simpa [optSingleton] using isArchipelago_insert_merge hk [] [] A'
            (by simpa [optSingleton] using hA'_arch) List.nodup_nil List.nodup_nil (by simp)
            (by simp) (by simp) ⟨fun hm ↦ absurd hm hkS, fun ⟨h1, _⟩ ↦ absurd rfl h1⟩
            ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ hkT⟩
        have heq : (archipelagos S T k).filter (fun A ↦ restrictArchipelago k A = A') =
            {insert [k] A'} := by
          ext A; rw [Finset.mem_filter, Finset.mem_singleton, mem_archipelagos_iff]
          exact ⟨fun ⟨hA, h⟩ ↦ h ▸ ((archipelago_decompose hk hA).2.elim (fun h1 ↦ h1.2.2)
            (fun h2 ↦ h2.elim (fun hS ↦ absurd hS.1 hkS) (fun hN ↦ absurd hkT hN.2.1))),
            fun h ↦ h ▸ hins⟩
        rw [heq, Finset.card_singleton]; simp [stepFactor, hkT]
      · by_cases hkS : k ∈ S
        · let g : List ℕ × List ℕ → Finset (List ℕ) :=
            fun p ↦ insert (p.1 ++ [k] ++ p.2) ((A'.erase p.1).erase p.2)
          have heq : (archipelagos S T k).filter (fun A ↦ restrictArchipelago k A = A') =
              A'.offDiag.image g := by
            ext A; rw [Finset.mem_filter, Finset.mem_image, mem_archipelagos_iff]
            refine ⟨fun ⟨hA, h⟩ ↦ ?_, fun ⟨⟨u₁, u₂⟩, hp, h⟩ ↦ h ▸ isArchipelago_merge hk hkS hkT
              hA'_arch (Finset.mem_offDiag.mp hp).1 (Finset.mem_offDiag.mp hp).2.1
              (Finset.mem_offDiag.mp hp).2.2⟩
            subst h; exact ((archipelago_decompose hk hA).2.resolve_left (fun h ↦ h.1 hkS)).elim
              (fun ⟨_, _, p, hp, h⟩ ↦ ⟨p, hp, h.symm⟩) fun h ↦ absurd hkS h.1
          have hinj : Set.InjOn g ↑A'.offDiag := fun ⟨u₁, u₂⟩ hp₁ ⟨v₁, v₂⟩ hp₂ hgeq ↦ by
            rcases Finset.mem_insert.mp (hgeq ▸ Finset.mem_insert_self _ _ :
              u₁ ++ [k] ++ u₂ ∈ g (v₁, v₂)) with hw_eq | hR
            · have hsp := congrArg (splitAtVal k) hw_eq
              rwa [splitAtVal_merge u₁ u₂ (hk_not u₁ (Finset.mem_offDiag.mp hp₁).1),
                splitAtVal_merge v₁ v₂ (hk_not v₁ (Finset.mem_offDiag.mp hp₂).1)] at hsp
            · exact absurd (by simp : k ∈ u₁ ++ [k] ++ u₂)
                (hk_not _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR)))
          rw [heq, Finset.card_image_of_injOn hinj, Finset.offDiag_card, ← Nat.mul_sub_one,
            hcard_prev A' hA']
          simp only [stepFactor, hkT, hkS, ↓reduceIte, Nat.choose_two_right,
            Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        · let g : List ℕ × Bool → Finset (List ℕ) :=
            fun p ↦ insert (if p.2 then k :: p.1 else p.1 ++ [k]) (A'.erase p.1)
          have heq : (archipelagos S T k).filter (fun A ↦ restrictArchipelago k A = A') =
              (A' ×ˢ ({false, true} : Finset Bool)).image g := by
            ext A; rw [Finset.mem_filter, Finset.mem_image, mem_archipelagos_iff]
            refine ⟨fun ⟨hA, h⟩ ↦ ?_, fun ⟨⟨u, b⟩, hp, h⟩ ↦ h ▸
              isArchipelago_attach hk hkS hkT hA'_arch (Finset.mem_product.mp hp).1 b⟩
            subst h; obtain ⟨_, _, u, hu, b, h⟩ := ((archipelago_decompose hk hA).2.resolve_left
              (fun h ↦ hkT h.2.1)).resolve_left (fun h ↦ hkS h.1)
            exact ⟨(u, b), Finset.mem_product.mpr ⟨hu, by cases b <;> simp⟩, h.symm⟩
          have hsp_b : ∀ {u : List ℕ} (hu : u ∈ A') (b : Bool),
              splitAtVal k (if b then k :: u else u ++ [k]) = if b then ([], u) else (u, []) :=
            fun {u} hu b ↦ by
              cases b
              · simpa using splitAtVal_merge u [] (hk_not u hu)
              · simpa using splitAtVal_merge [] u List.not_mem_nil
          have hinj : Set.InjOn g ↑(A' ×ˢ ({false, true} : Finset Bool)) :=
            fun ⟨u₁, b₁⟩ hp₁ ⟨u₂, b₂⟩ hp₂ hgeq ↦ by
              have hu₁ := (Finset.mem_product.mp hp₁).1; have hu₂ := (Finset.mem_product.mp hp₂).1
              rcases Finset.mem_insert.mp (hgeq ▸ Finset.mem_insert_self _ _ :
                (if b₁ then k :: u₁ else u₁ ++ [k]) ∈ g (u₂, b₂)) with hw_eq | hR
              · have hsp := (hsp_b hu₁ b₁).symm.trans ((congrArg (splitAtVal k) hw_eq).trans
                  (hsp_b hu₂ b₂))
                cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte,
                  Prod.mk.injEq] at hsp
                · exact Prod.ext hsp.1 rfl
                · exact absurd hsp.1 (hA'_arch.1 u₁ hu₁).1
                · exact absurd hsp.1.symm (hA'_arch.1 u₂ hu₂).1
                · exact Prod.ext hsp.2 rfl
              · exact absurd (by cases b₁ <;> simp : k ∈ if b₁ then k :: u₁ else u₁ ++ [k])
                  (hk_not _ (Finset.mem_of_mem_erase hR))
          rw [heq, Finset.card_image_of_injOn hinj, Finset.card_product, hcard_prev A' hA']
          have hc2 : ({false, true} : Finset Bool).card = 2 := by decide
          simp only [stepFactor, hkT, hkS, ↓reduceIte, hc2, Nat.mul_comm]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  · have hemp_prev : archipelagos S T (k - 1) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_prev
    have hemp_cur : archipelagos S T k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      have hm := hmaps_to A hA; rw [hemp_prev] at hm; exact Finset.notMem_empty _ hm
    rw [hemp_cur, hemp_prev, Finset.card_empty, Nat.mul_zero]

private lemma card_archipelagos_eq_prod {S T : Finset ℕ} (hdisj : Disjoint S T)
    (hS0 : 0 ∉ S) (hT0 : 0 ∉ T) (m : ℕ) :
    (archipelagos S T m).card = ∏ k ∈ Finset.Icc 1 m, stepFactor S T k := by
  induction m with
  | zero => simp [archipelagos_zero]
  | succ m ih =>
    rw [card_archipelagos_step (Nat.succ_pos m) hdisj hS0 hT0, Nat.succ_sub_one, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]

private lemma card_perm_fiber_eq_card_archipelagos {n : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hT : T ⊆ Finset.Icc 1 n) (hcard : T.card = S.card + 1) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
      pinnacleSet π = S ∧ valeSet π = T)).card = (archipelagos S T n).card := by
  classical have hS_inter : S ∩ Finset.Icc 1 n = S := Finset.inter_eq_left.mpr hS
  have hT_inter : T ∩ Finset.Icc 1 n = T := Finset.inter_eq_left.mpr hT
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hn : 1 ≤ n := le_trans (Finset.mem_Icc.mp (hT ht₀)).1 (Finset.mem_Icc.mp (hT ht₀)).2
  refine Finset.card_bij (fun π _ ↦ {permToNatWord π})
    (fun π hπ ↦ ?_) (fun _ _ _ _ heq ↦ Equiv.Perm.toWord_injective
      (List.map_injective_iff.mpr (fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h))
        (Finset.singleton_injective heq))) (fun A hA ↦ ?_)
  · obtain ⟨_, hp, hv⟩ := Finset.mem_filter.mp hπ
    refine mem_archipelagos_iff.mpr ⟨fun u hu ↦ Finset.mem_singleton.mp hu ▸
      ⟨List.ne_nil_of_length_pos (by rw [length_permToNatWord]; omega), nodup_permToNatWord π⟩,
      fun u₁ hu₁ u₂ hu₂ hne ↦ absurd
        ((Finset.mem_singleton.mp hu₁).trans (Finset.mem_singleton.mp hu₂).symm) hne,
      by rw [Finset.singleton_biUnion, toFinset_permToNatWord],
      by rw [Finset.singleton_biUnion, wordPeaks_permToNatWord, hp, hS_inter],
      by rw [Finset.singleton_biUnion, wordVales_permToNatWord, hv, hT_inter]⟩
  · have hA_arch := mem_archipelagos_iff.mp hA
    have hc := card_inter_Icc_add_card_archipelago hA_arch; rw [hS_inter, hT_inter, hcard] at hc
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
    have hw_nd : w.Nodup := (hA_arch.1 w (Finset.mem_singleton_self w)).2
    have hw_fin : w.toFinset = Finset.Icc 1 n := by simpa using hA_arch.2.2.1
    have hw_len : w.length = n := by
      rw [← List.toFinset_card_of_nodup hw_nd, hw_fin, Nat.card_Icc]; omega
    have hw_mem : ∀ (k : ℕ) (hk : k < n), 1 ≤ w[k]'(by omega) ∧ w[k]'(by omega) ≤ n :=
      fun k hk ↦ Finset.mem_Icc.mp (hw_fin ▸ List.mem_toFinset.mpr
        (List.getElem_mem (by omega : k < w.length)))
    let wFin : List (Fin n) := List.ofFn fun i : Fin n ↦
      ⟨w[i.val]'(by omega) - 1, by have := hw_mem i.val i.isLt; omega⟩
    have hwFin_nd : wFin.Nodup := List.nodup_iff_injective_getElem.mpr fun i₁ i₂ h ↦ by
      have hi₁ : i₁.val < n := by simpa [wFin] using i₁.isLt
      have hi₂ : i₂.val < n := by simpa [wFin] using i₂.isLt
      simp only [wFin, List.getElem_ofFn, Fin.ext_iff] at h
      have := (hw_mem i₁.val hi₁).1; have := (hw_mem i₂.val hi₂).1
      exact Fin.ext (hw_nd.getElem_inj_iff.mp (by omega))
    have hwFin_perm : wFin.Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup hwFin_nd (List.nodup_finRange n)).mpr fun v ↦ by
        simp only [List.mem_finRange, iff_true, wFin, List.mem_ofFn]
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp
          (hw_fin.symm ▸ Finset.mem_Icc.mpr ⟨by omega, by have := v.isLt; omega⟩ :
            v.val + 1 ∈ w.toFinset))
        exact ⟨⟨idx, hidx.trans_eq hw_len⟩, Fin.ext (by dsimp; omega)⟩
    let π : Equiv.Perm (Fin n) := Equiv.Perm.ofWord wFin hwFin_perm
    have hπ_word : permToNatWord π = w := List.ext_getElem
      (by rw [length_permToNatWord, hw_len]) fun i hi₁ hi₂ ↦ by
        rw [getElem_permToNatWord π i hi₁]; simp only [π, Equiv.Perm.ofWord_apply, wFin,
          List.getElem_ofFn]; have := (hw_mem i (hi₂.trans_eq hw_len)).1; omega
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by rw [hπ_word]⟩
    · rw [← wordPeaks_permToNatWord, hπ_word]
      have hp := hA_arch.2.2.2.1; rwa [Finset.singleton_biUnion, hS_inter] at hp
    · rw [← wordVales_permToNatWord, hπ_word]
      have hv := hA_arch.2.2.2.2; rwa [Finset.singleton_biUnion, hT_inter] at hv

/-- For disjoint `S, T ⊆ Finset.Icc 1 n` with `|T| = |S| + 1`, the number of permutations
`π : Equiv.Perm (Fin n)` having `pinnacleSet π = S` and `valeSet π = T` equals
`(∏ s ∈ S, 2 * (valeExcess S T s).choose 2) * ∏ t ∈ Finset.Icc 1 n \ (S ∪ T), 2 * valeExcess S T t`.
-/
theorem card_perm_fiber_eq_valeExcess_prod {n : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hT : T ⊆ Finset.Icc 1 n) (hdisj : Disjoint S T)
    (hcard : T.card = S.card + 1) : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
      pinnacleSet π = S ∧ valeSet π = T)).card = (∏ s ∈ S, 2 * (valeExcess S T s).choose 2) *
        ∏ t ∈ Finset.Icc 1 n \ (S ∪ T), 2 * valeExcess S T t := by
  classical
  have hS0 : 0 ∉ S := fun h ↦ absurd (Finset.mem_Icc.mp (hS h)).1 (by decide)
  have hT0 : 0 ∉ T := fun h ↦ absurd (Finset.mem_Icc.mp (hT h)).1 (by decide)
  rw [card_perm_fiber_eq_card_archipelagos hS hT hcard, card_archipelagos_eq_prod hdisj hS0 hT0 n]
  let R := Finset.Icc 1 n \ (S ∪ T)
  have hpart : Finset.Icc 1 n = T ∪ (S ∪ R) := by
    ext x; simp only [R, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hx ↦ if hxT : x ∈ T then Or.inl hxT else if hxS : x ∈ S then Or.inr (Or.inl hxS)
      else Or.inr (Or.inr ⟨hx, fun h ↦ h.elim hxS hxT⟩),
      fun h ↦ h.elim (fun hxT ↦ hT hxT) (fun h' ↦ h'.elim (fun hxS ↦ hS hxS) And.left)⟩
  have hdisj_TSR : Disjoint T (S ∪ R) := Finset.disjoint_union_right.mpr
    ⟨hdisj.symm, Finset.disjoint_left.mpr fun _ hxT hxR ↦
      (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right _ hxT)⟩
  have hdisj_SR : Disjoint S R := Finset.disjoint_left.mpr fun _ hxS hxR ↦
    (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left _ hxS)
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisj_TSR, Finset.prod_union hdisj_SR,
    Finset.prod_eq_one (fun x hxT ↦ by simp [stepFactor, hxT]), one_mul]; congr 1
  · exact Finset.prod_congr rfl fun s hsS ↦ by
      simp [stepFactor, Finset.disjoint_left.mp hdisj hsS, hsS]
  · exact Finset.prod_congr rfl fun t htR ↦ by have hnot := (Finset.mem_sdiff.mp htR).2; simp
      [stepFactor, show t ∉ T from fun h ↦ hnot (Finset.mem_union_right _ h),
        show t ∉ S from fun h ↦ hnot (Finset.mem_union_left _ h)]

/-- For every `T ∈ admissibleValeSets n S` and every threshold `i : ℕ`, the number of pinnacles in
`S` strictly below `i` never exceeds the number of vales in `T` strictly below `i`, ensuring that
`valeExcess S T i` never suffers natural-number subtraction underflow. -/
theorem card_filter_lt_le_of_mem_admissibleValeSets {n : ℕ} {S T : Finset ℕ}
    (hT : T ∈ admissibleValeSets n S) (i : ℕ) :
    (S.filter (· < i)).card ≤ (T.filter (· < i)).card := by
  obtain ⟨π, rfl, rfl⟩ := mem_admissibleValeSets_iff.mp hT
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hS_sub : pinnacleSet π ⊆ Finset.Icc 1 n :=
      (pinnacleSet_subset_Icc π).trans (Finset.Icc_subset_Icc_left (by decide))
    have hT_sub : valeSet π ⊆ Finset.Icc 1 n := valeSet_subset_Icc π
    have hS0 : 0 ∉ pinnacleSet π := fun h ↦ absurd (Finset.mem_Icc.mp (hS_sub h)).1 (by decide)
    have hT0 : 0 ∉ valeSet π := fun h ↦ absurd (Finset.mem_Icc.mp (hT_sub h)).1 (by decide)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · by_cases hi_le : i ≤ n
      · have hfib_pos : 0 < (archipelagos (pinnacleSet π) (valeSet π) n).card := by
          rw [← card_perm_fiber_eq_card_archipelagos hS_sub hT_sub (card_valeSet hn π)]
          exact Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
        have hpos_i : 0 < (archipelagos (pinnacleSet π) (valeSet π) (i - 1)).card := by
          by_contra h0; have hz : (archipelagos (pinnacleSet π) (valeSet π) (i - 1)).card = 0 := by
            omega
          have hzero_top : ∀ m, i - 1 ≤ m →
              (archipelagos (pinnacleSet π) (valeSet π) m).card = 0 := fun m hle ↦ by
            induction m, hle using Nat.le_induction with
            | base => exact hz
            | succ m _ ih =>
              rw [card_archipelagos_step (Nat.succ_pos m) (disjoint_pinnacleSet_valeSet π) hS0 hT0,
                Nat.succ_sub_one, ih, Nat.mul_zero]
          have := hzero_top n (by omega); omega
        obtain ⟨A', hA'⟩ := Finset.card_pos.mp hpos_i
        have hc := card_inter_Icc_add_card_archipelago (mem_archipelagos_iff.mp hA')
        rw [inter_Icc_pred_eq_filter_lt hi_pos hS0,
          inter_Icc_pred_eq_filter_lt hi_pos hT0] at hc; omega
      · rw [Finset.filter_eq_self.mpr fun x hx ↦ by
            have := (Finset.mem_Icc.mp (hS_sub hx)).2; omega,
          Finset.filter_eq_self.mpr fun x hx ↦ by
            have := (Finset.mem_Icc.mp (hT_sub hx)).2; omega, card_valeSet hn π]; omega

/-- Repaired Diaz-Lopez–Harris–Huang–Insko–Nilsen vale-enumeration formula in `ℕ`: for `1 ≤ n` and
`S ∈ admissiblePinnacleSets n`, `pinnaclePermCount S n` equals `2 ^ (n - |S| - 1)` times the sum
over `T ∈ admissibleValeSets n S` of
`(∏_{s ∈ S} (valeExcess S T s).choose 2) * (∏_{t ∈ [1, n] \ (S ∪ T)} valeExcess S T t)`. -/
theorem pinnaclePermCount_eq_sum_admissibleValeSets {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : S ∈ admissiblePinnacleSets n) : pinnaclePermCount S n =
      2 ^ (n - S.card - 1) * ∑ T ∈ admissibleValeSets n S,
        (∏ s ∈ S, (valeExcess S T s).choose 2) *
          ∏ t ∈ Finset.Icc 1 n \ (S ∪ T), valeExcess S T t := by
  have h2d := two_mul_card_add_one_le_of_mem_admissiblePinnacleSets hn hS
  have hS_sub : S ⊆ Finset.Icc 1 n := ((mem_admissiblePinnacleSets_iff_admissible hn).mp hS).2
  rw [pinnaclePermCount_def, admissibleValeSets_def]
  set P := Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ pinnacleSet π = S)
  rw [Finset.card_eq_sum_card_fiberwise (f := valeSet) (t := P.image valeSet)
    (fun π hπ ↦ Finset.mem_image_of_mem _ hπ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨π₀, hπ₀P, rfl⟩ := Finset.mem_image.mp hT
  have hπ₀S : pinnacleSet π₀ = S := (Finset.mem_filter.mp hπ₀P).2
  have hT_sub : valeSet π₀ ⊆ Finset.Icc 1 n := valeSet_subset_Icc π₀
  have hdisj : Disjoint S (valeSet π₀) := hπ₀S ▸ disjoint_pinnacleSet_valeSet π₀
  have hcard_T : (valeSet π₀).card = S.card + 1 := hπ₀S ▸ card_valeSet hn π₀
  have hfib_eq : P.filter (fun π ↦ valeSet π = valeSet π₀) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
        pinnacleSet π = S ∧ valeSet π = valeSet π₀) := by ext π; simp [P]
  rw [hfib_eq, card_perm_fiber_eq_valeExcess_prod hS_sub hT_sub hdisj hcard_T,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard_R : (Finset.Icc 1 n \ (S ∪ valeSet π₀)).card = n - 2 * S.card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hS_sub hT_sub),
      Finset.card_union_of_disjoint hdisj, Nat.card_Icc, hcard_T]; omega
  have hexp : S.card + (n - 2 * S.card - 1) = n - S.card - 1 := by omega
  rw [hcard_R, ← mul_assoc, mul_right_comm (2 ^ S.card), ← pow_add, hexp, mul_assoc]

/-- Repaired Diaz-Lopez–Harris–Huang–Insko–Nilsen vale-enumeration formula in `ℚ`: for every
`1 ≤ n` and every admissible pinnacle set `S` (whether or not `S ⊆ Finset.Icc 1 n`),
`(pinnaclePermCount S n : ℚ)` equals `(2 : ℚ) ^ (n - |S| - 1)` times the vale-enumeration sum over
`admissibleValeSets n S`. -/
theorem pinnaclePermCount_eq_sum_admissibleValeSets_rat {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hS : IsAdmissiblePinnacleSet S) : (pinnaclePermCount S n : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - (S.card : ℤ) - 1) * ∑ T ∈ admissibleValeSets n S,
        ((∏ s ∈ S, (valeExcess S T s).choose 2 : ℕ) : ℚ) *
          ((∏ t ∈ Finset.Icc 1 n \ (S ∪ T), valeExcess S T t : ℕ) : ℚ) := by
  by_cases hsub : S ⊆ Finset.Icc 1 n
  · have hmem : S ∈ admissiblePinnacleSets n :=
      (mem_admissiblePinnacleSets_iff_admissible hn).mpr ⟨hS, hsub⟩
    have h2d := two_mul_card_add_one_le_of_mem_admissiblePinnacleSets hn hmem
    have hnat := congrArg (Nat.cast (R := ℚ)) (pinnaclePermCount_eq_sum_admissibleValeSets hn hmem)
    rw [show ((n : ℤ) - (S.card : ℤ) - 1) = ((n - S.card - 1 : ℕ) : ℤ) by omega, zpow_natCast, hnat]
    push_cast; rfl
  · have hemp : Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ pinnacleSet π = S) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦ hsub ((Finset.mem_filter.mp hπ).2 ▸
        (pinnacleSet_subset_Icc π).trans (Finset.Icc_subset_Icc_left (by decide)))
    rw [pinnaclePermCount_def, admissibleValeSets_def, hemp, Finset.card_empty, Finset.image_empty,
      Finset.sum_empty, mul_zero, Nat.cast_zero]

end ArchipelagosAndValeFormula

end Papers.arxiv_2105_10388
