module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.PatternOccurrence

/-!
# Occurrence Subsequences and Refined Subword-Length Bounds

Formalizes the occurrence subsequence definition, minimality/uniqueness, and the `occ_{21}(35239)`
example from Section 1 (lines 172--175), together with the refined occurrence-subsequence-length
decomposition and upper bounds from Section 3 (`\label{f_decom1}`, `\label{f_decom2}`,
lines 523--540) and counterexamples to the literal lower summation limit and left inequality, of
`main.tex` (`arXiv:2102.00443`) under standard Lean axioms.

## Main declarations

- `occSupport`, `mem_occSupport`, `card_occSupport_le`, `occSubword`, `length_occSubword`,
  `patternOccCount_extractSubword_eq_card_filter`, `patternOccCount_occSubword`,
  `occSupport_subset_of_patternOccCount_extractSubword_eq`,
  `length_occSubword_le_of_patternOccCount_extractSubword_eq`,
  `exists_extractSubword_of_sublist`, `length_occSubword_le_of_sublist`,
  `occSupport_eq_of_patternOccCount_extractSubword_eq_of_length_le`,
  `avoidsWordPattern_extractSubword_compl_occSupport`, `occSubword_example_21`.
- `exactOccWordsWithSubwordLen`, `mem_exactOccWordsWithSubwordLen`,
  `card_exactOccWords_eq_sum_subwordLen`, `card_exactOccWords_eq_sum_subwordLen_min`,
  `card_exactOccWordsWithSubwordLen_le`, `card_exactOccWords_le_sum_avoid`,
  `eq13_counterexample`, `eq14_left_counterexample`, `eq14_left_large_n_counterexample`,
  `not_eq13`, `not_eq14_left`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`):
- Section 1 (lines 172--175): `occSupport`, `occSubword`, `patternOccCount_occSubword`,
  `occSupport_subset_of_patternOccCount_extractSubword_eq`, `length_occSubword_le_of_sublist`,
  `occSubword_example_21`.
- Section 3 (`\label{f_decom1}`, `\label{f_decom2}`, lines 523--540):
  `exactOccWordsWithSubwordLen`, `card_exactOccWords_eq_sum_subwordLen`,
  `card_exactOccWordsWithSubwordLen_le`, `card_exactOccWords_le_sum_avoid`,
  `eq13_counterexample`, `eq14_left_counterexample`, `eq14_left_large_n_counterexample`,
  `not_eq13`, `not_eq14_left`.

## Formalization notes

See `Papers/arxiv-2102.00443/README.md` (`## Formalization Notes`, Section 1): `eq13_counterexample`
and `not_eq13` refute starting Eq. (13) at `s = ℓ + r - 1` (repaired to `0 ≤ s ≤ r * ℓ` in
`card_exactOccWords_eq_sum_subwordLen`), and `eq14_left_counterexample`,
`eq14_left_large_n_counterexample` (`n = 7`), and `not_eq14_left` refute the left inequality of
Eq. (14) even under all standing and large-`n` hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

section OccurrenceSubsequence

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The support of all pattern occurrences of `v` in `w`: the union of the index images of all
order-isomorphic embeddings of `v` into `w`. -/
def occSupport (v : List α) (w : List β) : Finset (Fin w.length) :=
  (patternOccFinset v w).biUnion PatternOccEmbedding.img

lemma occSupport_def (v : List α) (w : List β) :
    occSupport v w = (patternOccFinset v w).biUnion PatternOccEmbedding.img := rfl

@[simp, grind =] theorem mem_occSupport {v : List α} {w : List β} {i : Fin w.length} :
    i ∈ occSupport v w ↔ ∃ (f : PatternOccEmbedding v w) (j : Fin v.length), f j = i := by
  simp [occSupport_def]

/-- The cardinality of the occurrence support is bounded by `patternOccCount v w * v.length`. -/
theorem card_occSupport_le (v : List α) (w : List β) :
    (occSupport v w).card ≤ patternOccCount v w * v.length := by
  rw [occSupport_def]
  calc ((patternOccFinset v w).biUnion PatternOccEmbedding.img).card
    _ ≤ ∑ f ∈ patternOccFinset v w, f.img.card := Finset.card_biUnion_le
    _ = ∑ _f ∈ patternOccFinset v w, v.length := Finset.sum_congr rfl fun f _ ↦ f.card_img
    _ = patternOccCount v w * v.length := by rw [Finset.sum_const, smul_eq_mul, patternOccCount_def]

/-- The occurrence subsequence of `w` with respect to `v`: the subword extracted at
`occSupport v w`. -/
def occSubword (v : List α) (w : List β) : List β := w.extractSubword (occSupport v w)

lemma occSubword_def (v : List α) (w : List β) :
    occSubword v w = w.extractSubword (occSupport v w) := rfl

@[simp, grind =] theorem length_occSubword (v : List α) (w : List β) :
    (occSubword v w).length = (occSupport v w).card := length_extractSubword w (occSupport v w)

private def patternOccExtractSubwordEquiv (v : List α) (w : List β) (I : Finset (Fin w.length)) :
    PatternOccEmbedding v (w.extractSubword I) ≃ {f : PatternOccEmbedding v w // f.img ⊆ I} :=
  let c : Fin (w.extractSubword I).length ≃o Fin I.card :=
    Fin.castOrderIso (w.length_extractSubword I)
  let ι : Fin (w.extractSubword I).length ↪o Fin w.length :=
    c.toOrderEmbedding.trans (I.orderEmbOfFin rfl)
  let hget : ∀ k, (w.extractSubword I).get k = w.get (ι k) := w.get_extractSubword I
  let back : {x : Fin w.length // x ∈ I} → Fin (w.extractSubword I).length :=
    fun x ↦ c.symm ((I.orderIsoOfFin rfl).symm x)
  have hι_back : ∀ x : {x : Fin w.length // x ∈ I}, ι (back x) = x.1 := fun x ↦ by
    change I.orderEmbOfFin rfl (c (c.symm ((I.orderIsoOfFin rfl).symm x))) = x.1
    rw [c.apply_symm_apply]; exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply x)
  { toFun := fun g ↦
      ⟨{ toOrderEmbedding := g.toOrderEmbedding.trans ι
         orderIso_values := fun i j ↦ by
           change w.get (ι (g i)) < w.get (ι (g j)) ↔ v.get i < v.get j
           rw [← hget (g i), ← hget (g j)]; exact g.get_apply_lt_iff i j },
       fun x hx ↦ by
         obtain ⟨i, rfl⟩ := PatternOccEmbedding.mem_img.mp hx
         exact Finset.orderEmbOfFin_mem I rfl (c (g i))⟩
    invFun := fun f ↦
      let eFun : Fin v.length → Fin (w.extractSubword I).length := fun i ↦
        back ⟨f.1 i, f.2 (PatternOccEmbedding.mem_img.mpr ⟨i, rfl⟩)⟩
      { toOrderEmbedding := OrderEmbedding.ofStrictMono eFun fun i j hij ↦
          ι.lt_iff_lt.mp (by rw [hι_back, hι_back]; exact f.1.strictMono hij)
        orderIso_values := fun i j ↦ by
          change (w.extractSubword I).get (eFun i) < (w.extractSubword I).get (eFun j) ↔
            v.get i < v.get j
          rw [hget, hget, hι_back, hι_back]; exact f.1.get_apply_lt_iff i j }
    left_inv := fun g ↦ PatternOccEmbedding.ext fun i ↦ ι.injective (hι_back ⟨ι (g i), _⟩)
    right_inv := fun f ↦ Subtype.ext <| PatternOccEmbedding.ext fun i ↦ hι_back ⟨f.1 i, _⟩ }

/-- Pattern occurrences of `v` in `w.extractSubword I` are in bijection with occurrences of `v`
in `w` whose index image lies inside `I`. -/
theorem patternOccCount_extractSubword_eq_card_filter (v : List α) (w : List β)
    (I : Finset (Fin w.length)) :
    patternOccCount v (w.extractSubword I) =
      ((patternOccFinset v w).filter fun f ↦ f.img ⊆ I).card := by
  rw [patternOccCount_eq_card_fintype, Fintype.card_congr (patternOccExtractSubwordEquiv v w I),
    Fintype.card_subtype]; rfl

/-- The occurrence subsequence `occSubword v w` preserves the full pattern occurrence count. -/
theorem patternOccCount_occSubword (v : List α) (w : List β) :
    patternOccCount v (occSubword v w) = patternOccCount v w := by
  rw [occSubword_def, patternOccCount_extractSubword_eq_card_filter, patternOccCount_def]
  congr 1; rw [Finset.filter_eq_self]
  exact fun f hf ↦ Finset.subset_biUnion_of_mem PatternOccEmbedding.img hf

/-- Any index subset `I` whose extracted subword retains all occurrences of `v` contains
`occSupport v w`. -/
theorem occSupport_subset_of_patternOccCount_extractSubword_eq {v : List α} {w : List β}
    {I : Finset (Fin w.length)} (h : patternOccCount v (w.extractSubword I) = patternOccCount v w) :
    occSupport v w ⊆ I := by
  rw [patternOccCount_extractSubword_eq_card_filter, patternOccCount_def] at h
  have hfilt : (patternOccFinset v w).filter (fun f ↦ f.img ⊆ I) = patternOccFinset v w :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
  rw [occSupport_def, Finset.biUnion_subset]
  intro f hf
  have hf' : f ∈ (patternOccFinset v w).filter fun g ↦ g.img ⊆ I := hfilt.symm ▸ hf
  exact (Finset.mem_filter.mp hf').2

/-- The occurrence subsequence `occSubword v w` has minimal length among all extracted subwords
preserving `patternOccCount v w`. -/
theorem length_occSubword_le_of_patternOccCount_extractSubword_eq {v : List α} {w : List β}
    {I : Finset (Fin w.length)} (h : patternOccCount v (w.extractSubword I) = patternOccCount v w) :
    (occSubword v w).length ≤ (w.extractSubword I).length := by
  rw [length_occSubword, length_extractSubword]
  exact Finset.card_le_card (occSupport_subset_of_patternOccCount_extractSubword_eq h)

/-- Every sublist `u <+ w` arises as `w.extractSubword I` for some index subset `I`. -/
theorem exists_extractSubword_of_sublist {γ : Type*} {u w : List γ} (h : u <+ w) :
    ∃ I : Finset (Fin w.length), w.extractSubword I = u := by
  obtain ⟨e⟩ := Subword.le_iff_nonempty_embedding.mp (Subword.toSubword_le_toSubword.mpr h)
  exact ⟨e.img, congrArg Subword.ofSubword (Subword.extract_img e)⟩

/-- The occurrence subsequence `occSubword v w` has minimal length among all sublists of `w`
preserving `patternOccCount v w`. -/
theorem length_occSubword_le_of_sublist {v : List α} {u w : List β} (huw : u <+ w)
    (h : patternOccCount v u = patternOccCount v w) :
    (occSubword v w).length ≤ u.length := by
  obtain ⟨I, rfl⟩ := exists_extractSubword_of_sublist huw
  exact length_occSubword_le_of_patternOccCount_extractSubword_eq h

/-- Uniqueness of the minimal occurrence support: an index subset retaining all occurrences of `v`
with length at most `(occSubword v w).length` must equal `occSupport v w`. -/
theorem occSupport_eq_of_patternOccCount_extractSubword_eq_of_length_le {v : List α} {w : List β}
    {I : Finset (Fin w.length)} (h : patternOccCount v (w.extractSubword I) = patternOccCount v w)
    (hlen : (w.extractSubword I).length ≤ (occSubword v w).length) :
    I = occSupport v w := by
  rw [length_extractSubword, length_occSubword] at hlen
  exact (Finset.eq_of_subset_of_card_le
    (occSupport_subset_of_patternOccCount_extractSubword_eq h) hlen).symm

/-- For every nonempty pattern `v`, deleting the occurrence support from `w` yields a `v`-avoiding
subword. -/
theorem avoidsWordPattern_extractSubword_compl_occSupport {v : List α} (hv : v ≠ []) (w : List β) :
    AvoidsWordPattern v (w.extractSubword (occSupport v w)ᶜ) := by
  rw [avoidsWordPattern_iff_isEmpty]
  refine ⟨fun g ↦ ?_⟩
  obtain ⟨f, hf⟩ := patternOccExtractSubwordEquiv v w (occSupport v w)ᶜ g
  let i₀ : Fin v.length := ⟨0, List.length_pos_of_ne_nil hv⟩
  exact (Finset.mem_compl.mp (hf (PatternOccEmbedding.mem_img.mpr ⟨i₀, rfl⟩)))
    (mem_occSupport.mpr ⟨f, i₀, rfl⟩)

/-- Concrete witness: `[3, 5, 2, 3, 9]` has `3` occurrences of `[2, 1]` and occurrence subsequence
`[3, 5, 2, 3]`. -/
theorem occSubword_example_21 :
    patternOccCount ([2, 1] : List ℕ) [3, 5, 2, 3, 9] = 3 ∧
      occSubword ([2, 1] : List ℕ) [3, 5, 2, 3, 9] = [3, 5, 2, 3] := by
  refine ⟨by decide, ?_⟩
  have hsupp : occSupport ([2, 1] : List ℕ) [3, 5, 2, 3, 9] = {0, 1, 2, 3} := by decide
  rw [occSubword_def, hsupp]
  let I : Finset (Fin ([3, 5, 2, 3, 9] : List ℕ).length) := {0, 1, 2, 3}
  have hcard : I.card = 4 := by decide
  let e : Fin 4 ↪o Fin 5 := Fin.castLEOrderEmb (by decide : 4 ≤ 5)
  have hemb : I.orderEmbOfFin hcard = e :=
    (Finset.orderEmbOfFin_unique' hcard fun k ↦ by fin_cases k <;> decide).symm
  refine List.ext_getElem (by rw [length_extractSubword, hcard]; rfl) fun k hk1 _ ↦ ?_
  rw [getElem_extractSubword]
  have hk4 : k < 4 := by simpa [length_extractSubword, hcard] using hk1
  have hord : I.orderEmbOfFin rfl ⟨k, by simpa only [length_extractSubword] using hk1⟩ =
      e ⟨k, hk4⟩ := by rw [← hemb]; simp [Finset.orderEmbOfFin_apply]
  rw [hord]; rcases k with _ | _ | _ | _ | k <;> first | rfl | omega

end OccurrenceSubsequence

section RefinedSubwordEnumeration

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Words of length `n` over `A : Finset β` with exactly `r` occurrences of `v` whose occurrence
subsequence has exact length `s`. -/
def exactOccWordsWithSubwordLen (v : List α) (r s : ℕ) (A : Finset β) (n : ℕ) :
    Finset (List β) :=
  (exactOccWords v r A n).filter fun w ↦ (occSupport v w).card = s

lemma exactOccWordsWithSubwordLen_def (v : List α) (r s : ℕ) (A : Finset β) (n : ℕ) :
    exactOccWordsWithSubwordLen v r s A n =
      (exactOccWords v r A n).filter fun w ↦ (occSupport v w).card = s := rfl

@[simp, grind =]
theorem mem_exactOccWordsWithSubwordLen {v : List α} {r s : ℕ} {A : Finset β} {n : ℕ}
    {w : List β} :
    w ∈ exactOccWordsWithSubwordLen v r s A n ↔
      w ∈ exactOccWords v r A n ∧ (occSupport v w).card = s := by
  simp [exactOccWordsWithSubwordLen_def]

/-- Decomposition of `exactOccWords` by occurrence-subsequence length `s ≤ r * v.length`. -/
theorem card_exactOccWords_eq_sum_subwordLen (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) :
    (exactOccWords v r A n).card =
      ∑ s ∈ Finset.range (r * v.length + 1), (exactOccWordsWithSubwordLen v r s A n).card := by
  refine Finset.card_eq_sum_card_fiberwise fun w hw ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  have hcnt : patternOccCount v w = r := (mem_exactOccWords.mp (Finset.mem_coe.mp hw)).2
  simpa only [hcnt] using card_occSupport_le v w

/-- Refined decomposition of `exactOccWords` by occurrence-subsequence length
`s ≤ min n (r * v.length)`. -/
theorem card_exactOccWords_eq_sum_subwordLen_min (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) :
    (exactOccWords v r A n).card =
      ∑ s ∈ Finset.range (min n (r * v.length) + 1),
        (exactOccWordsWithSubwordLen v r s A n).card := by
  refine Finset.card_eq_sum_card_fiberwise fun w hw ↦ ?_
  obtain ⟨hw_on, hcnt⟩ := mem_exactOccWords.mp (Finset.mem_coe.mp hw)
  have hlen : w.length = n := (mem_wordsOn.mp hw_on).1
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
  refine ⟨?_, by simpa only [hcnt] using card_occSupport_le v w⟩
  calc
    (occSupport v w).card ≤ (Finset.univ : Finset (Fin w.length)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp [hlen]

end RefinedSubwordEnumeration

section ExtractSubwordReconstruction

private lemma get_extractSubword_cast {β : Type*} {n : ℕ} {w : List β} (hw : w.length = n)
    (T : Finset (Fin n)) (k : Fin T.card) :
    (w.extractSubword (T.map (Fin.castOrderIso hw.symm).toEmbedding)).get
        (k.cast ((length_extractSubword _ _).trans (Finset.card_map _)).symm) =
      w.get ((T.orderEmbOfFin rfl k).cast hw.symm) := by
  rw [get_extractSubword]; congr 1
  let T' := T.map (Fin.castOrderIso hw.symm).toEmbedding
  have huniq : T'.orderEmbOfFin (Finset.card_map _) =
      (T.orderEmbOfFin rfl).trans (Fin.castOrderIso hw.symm).toOrderEmbedding :=
    (Finset.orderEmbOfFin_unique' (Finset.card_map _) fun j ↦
      Finset.mem_map.mpr ⟨T.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem T rfl j, rfl⟩).symm
  have hcast : T'.orderEmbOfFin rfl ((k.cast ((length_extractSubword _ _).trans
        (Finset.card_map _)).symm).cast (length_extractSubword w T')) =
      T'.orderEmbOfFin (Finset.card_map _) k := by simp [Finset.orderEmbOfFin_apply]
  rw [hcast, huniq]; rfl

private lemma getElem_eq_of_extractSubword_eq {β : Type*} {n : ℕ} {w₁ w₂ : List β}
    (hw₁ : w₁.length = n) (hw₂ : w₂.length = n) (T : Finset (Fin n))
    (hext : w₁.extractSubword (T.map (Fin.castOrderIso hw₁.symm).toEmbedding) =
      w₂.extractSubword (T.map (Fin.castOrderIso hw₂.symm).toEmbedding))
    {p : ℕ} (hp : p < n) (hpT : (⟨p, hp⟩ : Fin n) ∈ T) :
    w₁[p]'(hw₁ ▸ hp) = w₂[p]'(hw₂ ▸ hp) := by
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ((Finset.image_orderEmbOfFin_univ T rfl).symm ▸ hpT)
  have hlt1 : k.val <
      (w₁.extractSubword (T.map (Fin.castOrderIso hw₁.symm).toEmbedding)).length := by
    rw [length_extractSubword, Finset.card_map]; exact k.isLt
  have hlt2 : k.val <
      (w₂.extractSubword (T.map (Fin.castOrderIso hw₂.symm).toEmbedding)).length := by
    rw [length_extractSubword, Finset.card_map]; exact k.isLt
  have hg := congrArg (fun l : List β ↦ l[k.val]?) hext
  rw [getElem?_eq_getElem hlt1, getElem?_eq_getElem hlt2, Option.some.injEq] at hg
  have g1 := get_extractSubword_cast hw₁ T k
  have g2 := get_extractSubword_cast hw₂ T k
  rw [List.get_eq_getElem, List.get_eq_getElem] at g1 g2
  have hkp : (T.orderEmbOfFin rfl k).val = p := congrArg Fin.val hk
  simp only [Fin.val_cast, hkp] at g1 g2
  exact g1.symm.trans (hg.trans g2)

private lemma compl_map_castOrderIso {n m : ℕ} (h : n = m) (S : Finset (Fin n)) :
    (S.map (Fin.castOrderIso h).toEmbedding)ᶜ = Sᶜ.map (Fin.castOrderIso h).toEmbedding := by
  subst h; ext x; simp

private lemma eq_of_extractSubword_compl_eq {β : Type*} {n : ℕ} {w₁ w₂ : List β}
    (hw₁ : w₁.length = n) (hw₂ : w₂.length = n) (S : Finset (Fin n))
    (h1 : w₁.extractSubword (S.map (Fin.castOrderIso hw₁.symm).toEmbedding) =
      w₂.extractSubword (S.map (Fin.castOrderIso hw₂.symm).toEmbedding))
    (h2 : w₁.extractSubword (S.map (Fin.castOrderIso hw₁.symm).toEmbedding)ᶜ =
      w₂.extractSubword (S.map (Fin.castOrderIso hw₂.symm).toEmbedding)ᶜ) :
    w₁ = w₂ := by
  refine List.ext_getElem (hw₁.trans hw₂.symm) fun p hp₁ _ ↦ ?_
  have hp : p < n := hw₁ ▸ hp₁
  by_cases hpS : (⟨p, hp⟩ : Fin n) ∈ S
  · exact getElem_eq_of_extractSubword_eq hw₁ hw₂ S h1 hp hpS
  · rw [compl_map_castOrderIso, compl_map_castOrderIso] at h2
    exact getElem_eq_of_extractSubword_eq hw₁ hw₂ Sᶜ h2 hp (Finset.mem_compl.mpr hpS)

private lemma map_castOrderIso_symm_map {n m : ℕ} (h : m = n) (T : Finset (Fin m)) :
    (T.map (Fin.castOrderIso h).toEmbedding).map (Fin.castOrderIso h.symm).toEmbedding = T := by
  subst h; ext x; simp

end ExtractSubwordReconstruction

section RefinedSubwordUpperBounds

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Upper bound for `exactOccWordsWithSubwordLen` in terms of `v`-avoiding words, holding for every
nonempty pattern `v` and all `r, s, n : ℕ`. -/
theorem card_exactOccWordsWithSubwordLen_le {v : List α} (hv : v ≠ []) (r s : ℕ) (A : Finset β)
    (n : ℕ) :
    (exactOccWordsWithSubwordLen v r s A n).card ≤
      A.card ^ s * n.choose s * (exactOccWords v 0 A (n - s)).card := by
  let tgt := (wordsOn A s) ×ˢ
    ((Finset.powersetCard s (Finset.univ : Finset (Fin n))) ×ˢ exactOccWords v 0 A (n - s))
  let Φ : exactOccWordsWithSubwordLen v r s A n → tgt := fun w ↦
    let hw_on := (mem_exactOccWords.mp (mem_exactOccWordsWithSubwordLen.mp w.2).1).1
    let hw_len : w.1.length = n := (mem_wordsOn.mp hw_on).1
    let hw_mem : ∀ x ∈ w.1, x ∈ A := (mem_wordsOn.mp hw_on).2
    let hw_card : (occSupport v w.1).card = s := (mem_exactOccWordsWithSubwordLen.mp w.2).2
    let S_n : Finset (Fin n) := (occSupport v w.1).map (Fin.castOrderIso hw_len).toEmbedding
    ⟨(occSubword v w.1, S_n, w.1.extractSubword (occSupport v w.1)ᶜ), by
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · rw [mem_wordsOn]
        exact ⟨by rw [length_occSubword, hw_card], fun x hx ↦
          hw_mem x ((extractSubword_sublist w.1 (occSupport v w.1)).mem hx)⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hw_card⟩
      · rw [mem_exactOccWords, mem_wordsOn]
        refine ⟨⟨?_, fun x hx ↦
            hw_mem x ((extractSubword_sublist w.1 (occSupport v w.1)ᶜ).mem hx)⟩,
          (avoidsWordPattern_def _ _).mp (avoidsWordPattern_extractSubword_compl_occSupport hv w.1)⟩
        rw [length_extractSubword, Finset.card_compl, Fintype.card_fin, hw_card, hw_len]⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have hp := congrArg Subtype.val heq
    have hsub : occSubword v w₁ = occSubword v w₂ := congrArg Prod.fst hp
    have hS : (occSupport v w₁).map
        (Fin.castOrderIso (mem_wordsOn.mp (mem_exactOccWords.mp
          (mem_exactOccWordsWithSubwordLen.mp hw₁).1).1).1).toEmbedding =
        (occSupport v w₂).map
        (Fin.castOrderIso (mem_wordsOn.mp (mem_exactOccWords.mp
          (mem_exactOccWordsWithSubwordLen.mp hw₂).1).1).1).toEmbedding :=
      congrArg (Prod.fst ∘ Prod.snd) hp
    have hcompl : w₁.extractSubword (occSupport v w₁)ᶜ =
        w₂.extractSubword (occSupport v w₂)ᶜ := congrArg (Prod.snd ∘ Prod.snd) hp
    have hl₁ : w₁.length = n :=
      (mem_wordsOn.mp (mem_exactOccWords.mp (mem_exactOccWordsWithSubwordLen.mp hw₁).1).1).1
    have hl₂ : w₂.length = n :=
      (mem_wordsOn.mp (mem_exactOccWords.mp (mem_exactOccWordsWithSubwordLen.mp hw₂).1).1).1
    let S : Finset (Fin n) := (occSupport v w₁).map (Fin.castOrderIso hl₁).toEmbedding
    have hS₁ : S.map (Fin.castOrderIso hl₁.symm).toEmbedding = occSupport v w₁ :=
      map_castOrderIso_symm_map hl₁ (occSupport v w₁)
    have hS₂ : S.map (Fin.castOrderIso hl₂.symm).toEmbedding = occSupport v w₂ := by
      change ((occSupport v w₁).map (Fin.castOrderIso hl₁).toEmbedding).map
        (Fin.castOrderIso hl₂.symm).toEmbedding = occSupport v w₂
      rw [hS]
      exact map_castOrderIso_symm_map hl₂ (occSupport v w₂)
    exact Subtype.ext <| eq_of_extractSubword_compl_eq hl₁ hl₂ S
      (by rw [hS₁, hS₂]; exact hsub) (by rw [hS₁, hS₂]; exact hcompl)
  have hle := Fintype.card_le_of_injective Φ hΦ_inj
  simpa only [Fintype.card_coe, tgt, Finset.card_product, card_wordsOn, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, ← mul_assoc] using hle

/-- Corrected total upper bound on `exactOccWords v r A n` in terms of `v`-avoiding word counts. -/
theorem card_exactOccWords_le_sum_avoid {v : List α} (hv : v ≠ []) (r : ℕ) (A : Finset β) (n : ℕ) :
    (exactOccWords v r A n).card ≤
      ∑ s ∈ Finset.range (min n (r * v.length) + 1),
        A.card ^ s * n.choose s * (exactOccWords v 0 A (n - s)).card := by
  rw [card_exactOccWords_eq_sum_subwordLen_min]
  exact Finset.sum_le_sum fun s _ ↦ card_exactOccWordsWithSubwordLen_le hv r s A n

end RefinedSubwordUpperBounds

section Eqs13And14Counterexamples

private def inc2OccOfPair {w : List (Fin 3)} {p q : Fin w.length} (hpq : p < q)
    (hlt : w.get p < w.get q) : PatternOccEmbedding ([0, 1] : List (Fin 2)) w where
  toOrderEmbedding := OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then p else q)
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hpq
  orderIso_values := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simp
    · change w.get p < w.get q ↔ ([0, 1] : List (Fin 2)).get 0 < ([0, 1] : List (Fin 2)).get 1
      simpa using hlt
    · change w.get q < w.get p ↔ ([0, 1] : List (Fin 2)).get 1 < ([0, 1] : List (Fin 2)).get 0
      exact ⟨fun h ↦ absurd (lt_trans hlt h) (lt_irrefl _), fun h ↦ absurd h (by decide)⟩
    · simp

private lemma inc2OccOfPair_img {w : List (Fin 3)} {p q : Fin w.length} (hpq : p < q)
    (hlt : w.get p < w.get q) : (inc2OccOfPair hpq hlt).img = {p, q} := by
  ext x
  simp only [PatternOccEmbedding.mem_img, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma eq13_witness_mem :
    ([0, 1, 2, 0, 0, 0, 0] : List (Fin 3)) ∈
      exactOccWordsWithSubwordLen ([0, 1] : List (Fin 2)) 3 3
        (Finset.univ : Finset (Fin 3)) 7 := by
  let w : List (Fin 3) := [0, 1, 2, 0, 0, 0, 0]
  let f₀₁ := inc2OccOfPair (w := w) (p := ⟨0, by decide⟩) (q := ⟨1, by decide⟩)
    (by decide) (by decide)
  let f₀₂ := inc2OccOfPair (w := w) (p := ⟨0, by decide⟩) (q := ⟨2, by decide⟩)
    (by decide) (by decide)
  let f₁₂ := inc2OccOfPair (w := w) (p := ⟨1, by decide⟩) (q := ⟨2, by decide⟩)
    (by decide) (by decide)
  have hfin : patternOccFinset ([0, 1] : List (Fin 2)) w = {f₀₁, f₀₂, f₁₂} := by
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun _ ↦ mem_patternOccFinset _ _ g⟩
    have hlt0 : w.get (g 0) < w.get (g 1) := (g.get_apply_lt_iff 0 1).mpr (by decide)
    have hg01 : g 0 < g 1 := g.strictMono (by decide)
    rcases h0 : g 0 with ⟨a, ha⟩
    rcases h1 : g 1 with ⟨b, hb⟩
    rw [h0, h1] at hlt0 hg01
    have hab : a < b := Fin.lt_def.mp hg01
    have hwb : 0 < (w.get ⟨b, hb⟩).val :=
      lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hlt0)
    have hb3 : b < 3 := by
      by_contra hge
      have hlen : w.length = 7 := rfl
      rw [hlen] at hb
      have hb' : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
      rcases hb' with rfl | rfl | rfl | rfl <;> simp [w] at hwb
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      exact PatternOccEmbedding.ext fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1
    · right; left
      exact PatternOccEmbedding.ext fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1
    · right; right
      exact PatternOccEmbedding.ext fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1
  have h01_02 : f₀₁ ≠ f₀₂ := fun h ↦ by
    have hv := congrArg (fun f ↦ (f 1).val) h
    change (1 : ℕ) = 2 at hv
    omega
  have h01_12 : f₀₁ ≠ f₁₂ := fun h ↦ by
    have hv := congrArg (fun f ↦ (f 0).val) h
    change (0 : ℕ) = 1 at hv
    omega
  have h02_12 : f₀₂ ≠ f₁₂ := fun h ↦ by
    have hv := congrArg (fun f ↦ (f 0).val) h
    change (0 : ℕ) = 1 at hv
    omega
  have hcnt : patternOccCount ([0, 1] : List (Fin 2)) w = 3 := by
    rw [patternOccCount_def, hfin, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr h02_12
    · simp [h01_02, h01_12]
  have hf01_img : f₀₁.img = {⟨0, by decide⟩, ⟨1, by decide⟩} := inc2OccOfPair_img _ _
  have hf02_img : f₀₂.img = {⟨0, by decide⟩, ⟨2, by decide⟩} := inc2OccOfPair_img _ _
  have hf12_img : f₁₂.img = {⟨1, by decide⟩, ⟨2, by decide⟩} := inc2OccOfPair_img _ _
  have hsupp : occSupport ([0, 1] : List (Fin 2)) w =
      ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin w.length)) := by
    rw [occSupport_def, hfin, Finset.biUnion_insert, Finset.biUnion_insert,
      Finset.singleton_biUnion, hf01_img, hf02_img, hf12_img]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  have hsupp_card : (occSupport ([0, 1] : List (Fin 2)) w).card = 3 := by
    rw [hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  rw [mem_exactOccWordsWithSubwordLen, mem_exactOccWords, mem_wordsOn]
  exact ⟨⟨⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩, hcnt⟩, hsupp_card⟩

/-- Counterexample showing that occurrence-subsequence length can be strictly smaller than
`v.length + r - 1`: for `v = [0, 1]`, `k = 3`, `r = 3`, `n = 7`, the word `[0, 1, 2, 0, 0, 0, 0]`
has `3` occurrences supported on `3 < 4` positions, so the `s = 3` count is positive and the sum
over `4 ≤ s ≤ 6` is strictly smaller than the total count. -/
theorem eq13_counterexample :
    0 < (exactOccWordsWithSubwordLen ([0, 1] : List (Fin 2)) 3 3
      (Finset.univ : Finset (Fin 3)) 7).card ∧
      ∑ s ∈ Finset.Icc (([0, 1] : List (Fin 2)).length + 3 - 1)
          (3 * ([0, 1] : List (Fin 2)).length),
        (exactOccWordsWithSubwordLen ([0, 1] : List (Fin 2)) 3 s
          (Finset.univ : Finset (Fin 3)) 7).card <
        (exactOccWords ([0, 1] : List (Fin 2)) 3 (Finset.univ : Finset (Fin 3)) 7).card := by
  let f : ℕ → ℕ := fun s ↦ (exactOccWordsWithSubwordLen ([0, 1] : List (Fin 2)) 3 s
    (Finset.univ : Finset (Fin 3)) 7).card
  have hpos : 0 < f 3 := Finset.card_pos.mpr ⟨_, eq13_witness_mem⟩
  refine ⟨hpos, ?_⟩
  rw [card_exactOccWords_eq_sum_subwordLen]
  have h4 : ([0, 1] : List (Fin 2)).length + 3 - 1 = 4 := rfl
  have h6 : 3 * ([0, 1] : List (Fin 2)).length = 6 := rfl
  have h7 : 3 * ([0, 1] : List (Fin 2)).length + 1 = 7 := rfl
  change ∑ s ∈ Finset.Icc (([0, 1] : List (Fin 2)).length + 3 - 1)
      (3 * ([0, 1] : List (Fin 2)).length), f s <
    ∑ s ∈ Finset.range (3 * ([0, 1] : List (Fin 2)).length + 1), f s
  rw [h4, h7, h6]
  have hrange : ∑ s ∈ Finset.range 7, f s =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hicc : Finset.Icc 4 6 = ({4, 5, 6} : Finset ℕ) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum_icc : ∑ s ∈ Finset.Icc 4 6, f s = f 4 + (f 5 + f 6) := by
    rw [hicc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  rw [hrange, hsum_icc]
  omega

private lemma inc2_le_of_cross_disjoint {w : List (Fin 3)}
    {f₁ f₂ f₃ : PatternOccEmbedding ([0, 1] : List (Fin 2)) w}
    (hF : patternOccFinset ([0, 1] : List (Fin 2)) w = {f₁, f₂, f₃})
    (hd12 : _root_.Disjoint f₁.img f₂.img) (hd13 : _root_.Disjoint f₁.img f₃.img)
    (hd23 : _root_.Disjoint f₂.img f₃.img)
    {a b : PatternOccEmbedding ([0, 1] : List (Fin 2)) w}
    (ha : a = f₁ ∨ a = f₂ ∨ a = f₃) (hb : b = f₁ ∨ b = f₂ ∨ b = f₃) (hab : a ≠ b)
    (hpos : a 0 < b 1) :
    w.get (b 1) ≤ w.get (a 0) := by
  by_contra hnot
  let g := inc2OccOfPair hpos (lt_of_not_ge hnot)
  have hg_in : g = f₁ ∨ g = f₂ ∨ g = f₃ := by
    have hmem : g ∈ ({f₁, f₂, f₃} : Finset _) := hF ▸ mem_patternOccFinset _ _ g
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hdisj : ∀ {x y : PatternOccEmbedding ([0, 1] : List (Fin 2)) w},
      (x = f₁ ∨ x = f₂ ∨ x = f₃) → (y = f₁ ∨ y = f₂ ∨ y = f₃) → x ≠ y →
        _root_.Disjoint x.img y.img := by
    rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;>
      first | exact absurd rfl hne | exact hd12 | exact hd12.symm | exact hd13 | exact hd13.symm |
        exact hd23 | exact hd23.symm
  have hga : g = a := by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hg_in ha hne)
    (PatternOccEmbedding.mem_img.mpr ⟨0, rfl⟩) (PatternOccEmbedding.mem_img.mpr ⟨0, rfl⟩)
  have hgb : g = b := by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hg_in hb hne)
    (PatternOccEmbedding.mem_img.mpr ⟨1, rfl⟩) (PatternOccEmbedding.mem_img.mpr ⟨1, rfl⟩)
  exact hab (hga.symm.trans hgb)

private lemma inc2_three_disjoint_contradiction {w : List (Fin 3)}
    {f₁ f₂ f₃ : PatternOccEmbedding ([0, 1] : List (Fin 2)) w}
    (hF : patternOccFinset ([0, 1] : List (Fin 2)) w = {f₁, f₂, f₃})
    (hd12 : _root_.Disjoint f₁.img f₂.img) (hd13 : _root_.Disjoint f₁.img f₃.img)
    (hd23 : _root_.Disjoint f₂.img f₃.img)
    {a b c : PatternOccEmbedding ([0, 1] : List (Fin 2)) w}
    (ha : a = f₁ ∨ a = f₂ ∨ a = f₃) (hb : b = f₁ ∨ b = f₂ ∨ b = f₃) (hc : c = f₁ ∨ c = f₂ ∨ c = f₃)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) : False := by
  have hwa : w.get (a 0) < w.get (a 1) := (a.get_apply_lt_iff 0 1).mpr (by decide)
  have hwb : w.get (b 0) < w.get (b 1) := (b.get_apply_lt_iff 0 1).mpr (by decide)
  have hwc : w.get (c 0) < w.get (c 1) := (c.get_apply_lt_iff 0 1).mpr (by decide)
  have hba : w.get (b 1) ≤ w.get (a 0) := inc2_le_of_cross_disjoint hF hd12 hd13 hd23 ha hb
    (fun h ↦ hab.ne (congrArg (fun f ↦ f 0) h)) (hab.trans (b.strictMono (by decide)))
  have hcb : w.get (c 1) ≤ w.get (b 0) := inc2_le_of_cross_disjoint hF hd12 hd13 hd23 hb hc
    (fun h ↦ hbc.ne (congrArg (fun f ↦ f 0) h)) (hbc.trans (c.strictMono (by decide)))
  simp only [Fin.lt_def, Fin.le_def] at hwa hwb hwc hba hcb
  have := (w.get (a 1)).isLt
  omega

private lemma disjoint_of_union3_card_eq_six {ι : Type*} [DecidableEq ι]
    {A B C : Finset ι} (hA : A.card = 2) (hB : B.card = 2) (hC : C.card = 2)
    (hU : (A ∪ B ∪ C).card = 6) : _root_.Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  have h1 := Finset.card_union_le (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  omega

private lemma card_exactOccWordsWithSubwordLen_inc2_3_6_eq_zero (n : ℕ) :
    (exactOccWordsWithSubwordLen ([0, 1] : List (Fin 2)) 3 6
      (Finset.univ : Finset (Fin 3)) n).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hw_occ, hsupp⟩ := mem_exactOccWordsWithSubwordLen.mp hw
  obtain ⟨f₁, f₂, f₃, _, _, _, hF⟩ := Finset.card_eq_three.mp (mem_exactOccWords.mp hw_occ).2
  have hU : (f₁.img ∪ f₂.img ∪ f₃.img).card = 6 := by
    rw [occSupport_def, hF, Finset.biUnion_insert, Finset.biUnion_insert,
      Finset.singleton_biUnion] at hsupp
    simpa [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hsupp
  have hd12 := disjoint_of_union3_card_eq_six f₁.card_img f₂.card_img f₃.card_img hU
  have hd13 := disjoint_of_union3_card_eq_six f₁.card_img f₃.card_img f₂.card_img
    (by simpa [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hU)
  have hd23 := disjoint_of_union3_card_eq_six f₂.card_img f₃.card_img f₁.card_img
    (by simpa [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hU)
  have hne : ∀ {x y : PatternOccEmbedding ([0, 1] : List (Fin 2)) w},
      _root_.Disjoint x.img y.img → x 0 ≠ y 0 := fun hd h ↦
    Finset.disjoint_left.mp hd (PatternOccEmbedding.mem_img.mpr ⟨0, rfl⟩)
      (h ▸ PatternOccEmbedding.mem_img.mpr ⟨0, rfl⟩)
  have h1 : f₁ = f₁ ∨ f₁ = f₂ ∨ f₁ = f₃ := Or.inl rfl
  have h2 : f₂ = f₁ ∨ f₂ = f₂ ∨ f₂ = f₃ := Or.inr (Or.inl rfl)
  have h3 : f₃ = f₁ ∨ f₃ = f₂ ∨ f₃ = f₃ := Or.inr (Or.inr rfl)
  rcases lt_or_gt_of_ne (hne hd12) with h12_lt | h21_lt
  · rcases lt_or_gt_of_ne (hne hd23) with h23_lt | h32_lt
    · exact inc2_three_disjoint_contradiction hF hd12 hd13 hd23 h1 h2 h3 h12_lt h23_lt
    · rcases lt_or_gt_of_ne (hne hd13) with h13_lt | h31_lt
      · exact inc2_three_disjoint_contradiction hF hd12 hd13 hd23 h1 h3 h2 h13_lt h32_lt
      · exact inc2_three_disjoint_contradiction hF hd12 hd13 hd23 h3 h1 h2 h31_lt h12_lt
  · rcases lt_or_gt_of_ne (hne hd13) with h13_lt | h31_lt
    · exact inc2_three_disjoint_contradiction hF hd12 hd13 hd23 h2 h1 h3 h21_lt h13_lt
    · rcases lt_or_gt_of_ne (hne hd23) with h23_lt | h32_lt
      · exact inc2_three_disjoint_contradiction hF hd12 hd13 hd23 h2 h3 h1 h23_lt h31_lt
      · exact inc2_three_disjoint_contradiction hF hd12 hd13 hd23 h3 h2 h1 h32_lt h21_lt

/-- Counterexample showing that `exactOccWordsWithSubwordLen v r s A n` need not be bounded below
by `exactOccWords v 0 A (n - s)`: for `v = [0, 1]`, `k = 3`, `r = 3`, `s = 6 = r * v.length`, and
`n = 6`, no length-6 word over `Fin 3` has `3` pairwise disjoint occurrences of `[0, 1]` without
creating a 4th occurrence, so the refined count is `0` whereas the avoidance count at length `0` is
`1`. -/
theorem eq14_left_counterexample :
    (exactOccWordsWithSubwordLen ([0, 1] : List (Fin 2)) 3 6
      (Finset.univ : Finset (Fin 3)) 6).card = 0 ∧
      (exactOccWords ([0, 1] : List (Fin 2)) 0
        (Finset.univ : Finset (Fin 3)) (6 - 6)).card = 1 :=
  ⟨card_exactOccWordsWithSubwordLen_inc2_3_6_eq_zero 6, by decide⟩

/-- Large-`n` counterexample showing that `exactOccWordsWithSubwordLen v r s A n` need not be
bounded below by `exactOccWords v 0 A (n - s)` even when `s < n` and
`v.length * k.choose v.toFinset.card < n`: for `v = [0, 1]`, `k = 3`, `r = 3`, `s = 6`, and
`n = 7 > 2 * 3`, no length-7 word over `Fin 3` has `3` pairwise disjoint occurrences of `[0, 1]`
without creating a 4th occurrence, so the refined count is `0` whereas the avoidance count at
length `1` is `3`. -/
theorem eq14_left_large_n_counterexample :
    (exactOccWordsWithSubwordLen ([0, 1] : List (Fin 2)) 3 6
      (Finset.univ : Finset (Fin 3)) 7).card = 0 ∧
      (exactOccWords ([0, 1] : List (Fin 2)) 0
        (Finset.univ : Finset (Fin 3)) (7 - 6)).card = 3 := by
  refine ⟨card_exactOccWordsWithSubwordLen_inc2_3_6_eq_zero 7, ?_⟩
  have h1 : (7 - 6 : ℕ) = 1 := rfl
  have heq : exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin 3)) 1 =
      wordsOn (Finset.univ : Finset (Fin 3)) 1 := by
    ext w
    rw [mem_exactOccWords, and_iff_left_iff_imp]
    intro hw
    exact patternOccCount_eq_zero_of_length_lt (by rw [(mem_wordsOn.mp hw).1]; decide)
  rw [h1, heq, card_wordsOn, Finset.card_univ, Fintype.card_fin, pow_one]

private lemma occSupport_map_left_of_strictMono {α β γ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] {f : α → γ} (hf : StrictMono f)
    (v : List α) (w : List β) :
    occSupport (v.map f) w = occSupport v w := by
  let c : Fin (v.map f).length ≃o Fin v.length := Fin.castOrderIso (v.length_map f)
  have hget : ∀ i : Fin (v.map f).length, (v.map f).get i = f (v.get (c i)) :=
    fun i ↦ by simp [c]
  ext i
  simp only [mem_occSupport]
  constructor
  · rintro ⟨g, j, rfl⟩
    refine ⟨{ toOrderEmbedding := c.symm.toOrderEmbedding.trans g.toOrderEmbedding
              orderIso_values := fun a b ↦ by
                have hg := g.get_apply_lt_iff (c.symm a) (c.symm b)
                rwa [hget (c.symm a), hget (c.symm b), c.apply_symm_apply, c.apply_symm_apply,
                  hf.lt_iff_lt] at hg }, c j, ?_⟩
    change g (c.symm (c j)) = g j
    rw [c.symm_apply_apply]
  · rintro ⟨g, j, rfl⟩
    refine ⟨{ toOrderEmbedding := c.toOrderEmbedding.trans g.toOrderEmbedding
              orderIso_values := fun a b ↦ by
                rw [hget a, hget b, hf.lt_iff_lt]; exact g.get_apply_lt_iff (c a) (c b) },
      c.symm j, ?_⟩
    change g (c (c.symm j)) = g j
    rw [c.apply_symm_apply]

private lemma exactOccWords_map_left_of_strictMono {α β γ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] {f : α → γ} (hf : StrictMono f)
    (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) :
    exactOccWords (v.map f) r A n = exactOccWords v r A n := by
  ext w
  simp only [mem_exactOccWords, patternOccCount_map_left_of_strictMono hf]

private lemma exactOccWordsWithSubwordLen_map_left_of_strictMono {α β γ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] {f : α → γ} (hf : StrictMono f)
    (v : List α) (r s : ℕ) (A : Finset β) (n : ℕ) :
    exactOccWordsWithSubwordLen (v.map f) r s A n = exactOccWordsWithSubwordLen v r s A n := by
  ext w
  simp only [mem_exactOccWordsWithSubwordLen, exactOccWords_map_left_of_strictMono hf,
    occSupport_map_left_of_strictMono hf]

/-- Universal refutation of decomposing `exactOccWords v r Finset.univ n` starting at subword
length `s = v.length + r - 1` under all standing and large-`n` hypotheses, instantiated at
`k = 3`, `v = [0, 1]`, `r = 3`, `n = 7`. -/
theorem not_eq13 :
    ¬ (∀ (k : ℕ) (v : List (Fin k)) (r n : ℕ),
      1 ≤ k → 2 ≤ v.length → v.toFinset.card < k → 1 ≤ r → 1 ≤ n → r * v.length ≤ n →
      v.length * k.choose v.toFinset.card < n →
      (exactOccWords v r (Finset.univ : Finset (Fin k)) n).card =
        ∑ s ∈ Finset.Icc (v.length + r - 1) (r * v.length),
          (exactOccWordsWithSubwordLen v r s (Finset.univ : Finset (Fin k)) n).card) := by
  intro h
  have hinst := h 3 ([0, 1] : List (Fin 3)) 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv : ([0, 1] : List (Fin 3)) = ([0, 1] : List (Fin 2)).map Fin.castSucc := rfl
  rw [hv] at hinst
  simp only [List.length_map,
    exactOccWords_map_left_of_strictMono Fin.strictMono_castSucc,
    exactOccWordsWithSubwordLen_map_left_of_strictMono Fin.strictMono_castSucc] at hinst
  exact eq13_counterexample.2.ne' hinst

/-- Universal refutation of bounding `exactOccWordsWithSubwordLen v r s Finset.univ n` below by
`(exactOccWords v 0 Finset.univ (n - s)).card` under all standing and large-`n` hypotheses,
instantiated at `k = 3`, `v = [0, 1]`, `r = 3`, `s = 6`, `n = 7`. -/
theorem not_eq14_left :
    ¬ (∀ (k : ℕ) (v : List (Fin k)) (r s n : ℕ),
      1 ≤ k → 2 ≤ v.length → v.toFinset.card < k → 1 ≤ r →
      v.length + r - 1 ≤ s → s ≤ r * v.length → s < n →
      v.length * k.choose v.toFinset.card < n →
      (exactOccWords v 0 (Finset.univ : Finset (Fin k)) (n - s)).card ≤
        (exactOccWordsWithSubwordLen v r s (Finset.univ : Finset (Fin k)) n).card) := by
  intro h
  have hinst := h 3 ([0, 1] : List (Fin 3)) 3 6 7
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hv : ([0, 1] : List (Fin 3)) = ([0, 1] : List (Fin 2)).map Fin.castSucc := rfl
  rw [hv] at hinst
  simp only [exactOccWords_map_left_of_strictMono Fin.strictMono_castSucc,
    exactOccWordsWithSubwordLen_map_left_of_strictMono Fin.strictMono_castSucc] at hinst
  have h1 := eq14_left_large_n_counterexample.1
  have h2 := eq14_left_large_n_counterexample.2
  omega

end Eqs13And14Counterexamples

end Papers.arxiv_2102_00443
