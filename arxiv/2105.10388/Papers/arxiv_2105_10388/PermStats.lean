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

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# One-Based Peak, Pinnacle, and Vale Statistics on Permutations

One-based peak index sets, pinnacle value sets, pinnacle words, and boundary-inclusive vale sets on
the symmetric group `Equiv.Perm (Fin n)` under standard Lean axioms:

- 1-based peak index sets (`Papers.arxiv_2105_10388.peakSet`) and their interval and
  non-consecutiveness properties.
- 1-based pinnacle value sets (`Papers.arxiv_2105_10388.pinnacleSet`) and ordered pinnacle words
  (`Papers.arxiv_2105_10388.pinnacleWord`).
- Boundary-inclusive vale positions (`Papers.arxiv_2105_10388.IsValeAt`) and vale value sets
  (`Papers.arxiv_2105_10388.valeSet`) satisfying `|valeSet π| = |pinnacleSet π| + 1` for `1 ≤ n`.

## Main declarations

- `Papers.arxiv_2105_10388.peakSet`, `Papers.arxiv_2105_10388.peakSet_subset_Icc`,
  `Papers.arxiv_2105_10388.not_mem_peakSet_add_one`, `Papers.arxiv_2105_10388.card_peakSet`.
- `Papers.arxiv_2105_10388.pinnacleSet`, `Papers.arxiv_2105_10388.pinnacleSet_subset_Icc`,
  `Papers.arxiv_2105_10388.card_pinnacleSet_eq_card_peakSet`,
  `Papers.arxiv_2105_10388.pinnacleWord`, `Papers.arxiv_2105_10388.nodup_pinnacleWord`,
  `Papers.arxiv_2105_10388.perm_pinnacleWord_sort`.
- `Papers.arxiv_2105_10388.IsValeAt`, `Papers.arxiv_2105_10388.valeSet`,
  `Papers.arxiv_2105_10388.one_mem_valeSet`,
  `Papers.arxiv_2105_10388.disjoint_pinnacleSet_valeSet`,
  `Papers.arxiv_2105_10388.card_valeSet`.

## Source correspondence

`main.tex`:
- Section 1 (lines 615–675): `peakSet` (`\mathrm{Pk}\,\pi`), `pinnacleSet` (`\mathrm{Pin}\,\pi`),
  and `pinnacleWord`.
- Section 4 (lines 1350–1356): `IsValeAt` and `valeSet` (`\mathrm{Val}\,\pi`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

section PeakAndPinnacle

variable {n : ℕ}

/-- The 1-based peak index set `\mathrm{Pk}\,\pi = \{i + 1 \mid \pi_{i-1} < \pi_i > \pi_{i+1}\}`
of a permutation `π : Equiv.Perm (Fin n)`. -/
def peakSet (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.univ.filter π.IsPeakAt).image (fun i ↦ i.val + 1)

theorem peakSet_def (π : Equiv.Perm (Fin n)) :
    peakSet π = (Finset.univ.filter π.IsPeakAt).image (fun i ↦ i.val + 1) := rfl

@[simp, grind =] theorem mem_peakSet_iff (π : Equiv.Perm (Fin n)) {k : ℕ} :
    k ∈ peakSet π ↔ ∃ i : Fin n, π.IsPeakAt i ∧ i.val + 1 = k := by simp [peakSet_def]

/-- Every 1-based peak index of `π : Equiv.Perm (Fin n)` lies in `[2, n - 1]`. -/
theorem peakSet_subset_Icc (π : Equiv.Perm (Fin n)) :
    peakSet π ⊆ Finset.Icc 2 (n - 1) := fun _ hk ↦ by
  obtain ⟨i, hi, rfl⟩ := (mem_peakSet_iff π).mp hk
  obtain ⟨h1, h2, _⟩ := (Equiv.Perm.isPeakAt_iff π i).mp hi
  rw [Finset.mem_Icc]; omega

/-- No two elements of `peakSet π` are consecutive integers. -/
theorem not_mem_peakSet_add_one (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ∈ peakSet π) :
    k + 1 ∉ peakSet π := fun hk1 ↦ by
  obtain ⟨i, hi, rfl⟩ := (mem_peakSet_iff π).mp hk
  obtain ⟨j, hj, hj_eq⟩ := (mem_peakSet_iff π).mp hk1
  obtain ⟨_, h2, _, hlt_right⟩ := (Equiv.Perm.isPeakAt_iff π i).mp hi
  obtain ⟨_, _, hlt_left, _⟩ := (Equiv.Perm.isPeakAt_iff π j).mp hj
  have hji : (⟨i.val + 1, h2⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  have hij : (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n) = i :=
    Fin.ext (by dsimp; omega)
  rw [hji] at hlt_right; rw [hij] at hlt_left
  exact lt_asymm hlt_right hlt_left

/-- The cardinality of `peakSet π` equals the number of peak positions of `π`. -/
theorem card_peakSet (π : Equiv.Perm (Fin n)) :
    (peakSet π).card = (Finset.univ.filter π.IsPeakAt).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)

@[simp, grind =] theorem peakSet_zero (π : Equiv.Perm (Fin 0)) : peakSet π = ∅ :=
  Finset.subset_empty.mp ((peakSet_subset_Icc π).trans (by decide))
@[simp, grind =] theorem peakSet_one (π : Equiv.Perm (Fin 1)) : peakSet π = ∅ :=
  Finset.subset_empty.mp ((peakSet_subset_Icc π).trans (by decide))
@[simp, grind =] theorem peakSet_two (π : Equiv.Perm (Fin 2)) : peakSet π = ∅ :=
  Finset.subset_empty.mp ((peakSet_subset_Icc π).trans (by decide))

/-- The 1-based pinnacle set `\mathrm{Pin}\,\pi = \{\pi_i + 1 \mid \pi_{i-1} < \pi_i > \pi_{i+1}\}`
of a permutation `π : Equiv.Perm (Fin n)`. -/
def pinnacleSet (π : Equiv.Perm (Fin n)) : Finset ℕ := π.peakValSet.image (fun v ↦ v.val + 1)

theorem pinnacleSet_def (π : Equiv.Perm (Fin n)) :
    pinnacleSet π = π.peakValSet.image (fun v ↦ v.val + 1) := rfl

theorem mem_pinnacleSet_iff_peakValSet (π : Equiv.Perm (Fin n)) {x : ℕ} :
    x ∈ pinnacleSet π ↔ ∃ v ∈ π.peakValSet, v.val + 1 = x := by simp [pinnacleSet_def]

@[simp, grind =] theorem mem_pinnacleSet_iff (π : Equiv.Perm (Fin n)) {x : ℕ} :
    x ∈ pinnacleSet π ↔ ∃ i : Fin n, π.IsPeakAt i ∧ (π i).val + 1 = x := by
  rw [mem_pinnacleSet_iff_peakValSet]
  exact ⟨fun ⟨_, hv, hx⟩ ↦
      let ⟨i, hi, hv'⟩ := (Equiv.Perm.mem_peakValSet_iff π _).mp hv
      ⟨i, hi, hv' ▸ hx⟩,
    fun ⟨i, hi, hx⟩ ↦ ⟨π i, (Equiv.Perm.mem_peakValSet_iff π (π i)).mpr ⟨i, hi, rfl⟩, hx⟩⟩

/-- Every 1-based pinnacle value of `π : Equiv.Perm (Fin n)` lies in `[3, n]`. -/
theorem pinnacleSet_subset_Icc (π : Equiv.Perm (Fin n)) :
    pinnacleSet π ⊆ Finset.Icc 3 n := fun _ hx ↦ by
  obtain ⟨i, hi, rfl⟩ := (mem_pinnacleSet_iff π).mp hx
  obtain ⟨h1, h2, hlt1, hlt2⟩ := (Equiv.Perm.isPeakAt_iff π i).mp hi
  let i₁ : Fin n := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  let i₂ : Fin n := ⟨i.val + 1, h2⟩
  have hne : (π i₁).val ≠ (π i₂).val := fun h ↦ by
    have hval : i.val - 1 = i.val + 1 := congrArg Fin.val (π.injective (Fin.ext h))
    omega
  have ha : (π i₁).val < (π i).val := hlt1
  have hb : (π i₂).val < (π i).val := hlt2
  have hc : (π i).val < n := (π i).isLt
  rw [Finset.mem_Icc]; omega

/-- The cardinality of `pinnacleSet π` equals the cardinality of `π.peakValSet`. -/
theorem card_pinnacleSet_eq_card_peakValSet (π : Equiv.Perm (Fin n)) :
    (pinnacleSet π).card = π.peakValSet.card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)

/-- A permutation has the same number of pinnacles as peaks. -/
theorem card_pinnacleSet_eq_card_peakSet (π : Equiv.Perm (Fin n)) :
    (pinnacleSet π).card = (peakSet π).card := by
  rw [card_pinnacleSet_eq_card_peakValSet, Equiv.Perm.peakValSet_def,
    Finset.card_image_of_injective _ π.injective, card_peakSet]

@[simp, grind =] theorem pinnacleSet_zero (π : Equiv.Perm (Fin 0)) : pinnacleSet π = ∅ :=
  Finset.subset_empty.mp ((pinnacleSet_subset_Icc π).trans (by decide))
@[simp, grind =] theorem pinnacleSet_one (π : Equiv.Perm (Fin 1)) : pinnacleSet π = ∅ :=
  Finset.subset_empty.mp ((pinnacleSet_subset_Icc π).trans (by decide))
@[simp, grind =] theorem pinnacleSet_two (π : Equiv.Perm (Fin 2)) : pinnacleSet π = ∅ :=
  Finset.subset_empty.mp ((pinnacleSet_subset_Icc π).trans (by decide))

/-- Reversing `π` preserves its 1-based pinnacle set. -/
@[simp, grind =] theorem pinnacleSet_mul_revPerm (π : Equiv.Perm (Fin n)) :
    pinnacleSet (π * Fin.revPerm) = pinnacleSet π := by
  rw [pinnacleSet_def, Equiv.Perm.peakValSet_mul_revPerm, ← pinnacleSet_def]

/-- The 1-based pinnacle word of `π : Equiv.Perm (Fin n)`, listing the pinnacle values from left to
right. -/
def pinnacleWord (π : Equiv.Perm (Fin n)) : List ℕ := π.peakWord.map (fun v ↦ v.val + 1)

theorem pinnacleWord_def (π : Equiv.Perm (Fin n)) :
    pinnacleWord π = π.peakWord.map (fun v ↦ v.val + 1) := rfl

@[simp, grind =] theorem toFinset_pinnacleWord (π : Equiv.Perm (Fin n)) :
    (pinnacleWord π).toFinset = pinnacleSet π := by
  ext x
  simp only [pinnacleWord_def, pinnacleSet_def, List.mem_toFinset, List.mem_map, Finset.mem_image,
    ← Equiv.Perm.toFinset_peakWord]

/-- The 1-based pinnacle word of a permutation is duplicate-free. -/
theorem nodup_pinnacleWord (π : Equiv.Perm (Fin n)) : (pinnacleWord π).Nodup :=
  π.nodup_peakWord.map fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)

@[simp, grind =] theorem length_pinnacleWord (π : Equiv.Perm (Fin n)) :
    (pinnacleWord π).length = (pinnacleSet π).card := by
  rw [← toFinset_pinnacleWord, List.toFinset_card_of_nodup (nodup_pinnacleWord π)]

/-- The pinnacle word `pinnacleWord π` is a list permutation of the sorted pinnacle set
`(pinnacleSet π).sort (· ≤ ·)`. -/
theorem perm_pinnacleWord_sort (π : Equiv.Perm (Fin n)) :
    (pinnacleWord π).Perm ((pinnacleSet π).sort (· ≤ ·)) :=
  (List.perm_ext_iff_of_nodup (nodup_pinnacleWord π) ((pinnacleSet π).sort_nodup (· ≤ ·))).mpr
    fun x ↦ by rw [← List.mem_toFinset, toFinset_pinnacleWord, Finset.mem_sort]

/-- Reversing `π` reverses its 1-based pinnacle word. -/
@[simp, grind =] theorem pinnacleWord_mul_revPerm (π : Equiv.Perm (Fin n)) :
    pinnacleWord (π * Fin.revPerm) = (pinnacleWord π).reverse := by
  rw [pinnacleWord_def, Equiv.Perm.peakWord_mul_revPerm, List.map_reverse, ← pinnacleWord_def]

end PeakAndPinnacle

section Vales

variable {n : ℕ}

/-- Position `i : Fin n` is a (boundary-inclusive) vale of `π : Equiv.Perm (Fin n)` when `π i` is
strictly smaller than every existing adjacent entry in the one-line word (under the boundary
convention `π_0 = π_{n+1} = ∞`). -/
def IsValeAt (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  (0 < i.val → π i < π ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∧
    (∀ h : i.val + 1 < n, π i < π ⟨i.val + 1, h⟩)

@[simp, grind =] theorem isValeAt_iff (π : Equiv.Perm (Fin n)) (i : Fin n) :
    IsValeAt π i ↔
      (0 < i.val → π i < π ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∧
        (∀ h : i.val + 1 < n, π i < π ⟨i.val + 1, h⟩) := Iff.rfl

/-- Computable decidability of `IsValeAt`. -/
instance instDecidablePredIsValeAt (π : Equiv.Perm (Fin n)) (i : Fin n) :
    Decidable (IsValeAt π i) :=
  let d1 : Decidable
      (0 < i.val → π i < π ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) :=
    inferInstance
  let d2 : Decidable (∀ h : i.val + 1 < n, π i < π ⟨i.val + 1, h⟩) :=
    if h2 : i.val + 1 < n then
      decidable_of_iff (π i < π ⟨i.val + 1, h2⟩) ⟨fun h _ ↦ h, fun h ↦ h h2⟩
    else isTrue fun h ↦ absurd h h2
  @instDecidableAnd _ _ d1 d2

/-- The 1-based vale set `\mathrm{Val}\,\pi` of a permutation `π : Equiv.Perm (Fin n)`, consisting
of all values `(π i).val + 1` at vale positions `i`. -/
def valeSet (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.univ.filter (IsValeAt π)).image (fun i ↦ (π i).val + 1)

theorem valeSet_def (π : Equiv.Perm (Fin n)) :
    valeSet π = (Finset.univ.filter (IsValeAt π)).image (fun i ↦ (π i).val + 1) := rfl

@[simp, grind =] theorem mem_valeSet_iff (π : Equiv.Perm (Fin n)) {x : ℕ} :
    x ∈ valeSet π ↔ ∃ i : Fin n, IsValeAt π i ∧ (π i).val + 1 = x := by simp [valeSet_def]

/-- Every 1-based vale value of `π : Equiv.Perm (Fin n)` lies in `[1, n]`. -/
theorem valeSet_subset_Icc (π : Equiv.Perm (Fin n)) : valeSet π ⊆ Finset.Icc 1 n := fun _ hx ↦ by
  obtain ⟨i, _, rfl⟩ := (mem_valeSet_iff π).mp hx
  have hi : (π i).val < n := (π i).isLt
  rw [Finset.mem_Icc]; omega

/-- For `1 ≤ n`, the minimum value `1` always belongs to `valeSet π`. -/
theorem one_mem_valeSet (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : 1 ∈ valeSet π := by
  let v₀ : Fin n := ⟨0, hn⟩
  let i : Fin n := π.symm v₀
  have hπi : π i = v₀ := π.apply_symm_apply v₀
  have hlt_of_ne : ∀ j : Fin n, j ≠ i → π i < π j := fun j hj ↦ by
    have hne : π j ≠ v₀ := fun h ↦ hj (π.injective (h.trans hπi.symm))
    rw [hπi]; exact Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
  refine (mem_valeSet_iff π).mpr ⟨i, ⟨fun h1 ↦ hlt_of_ne _ fun heq ↦ ?_,
    fun h2 ↦ hlt_of_ne _ fun heq ↦ ?_⟩, by rw [hπi]⟩
  · have hval : i.val - 1 = i.val := congrArg Fin.val heq; omega
  · have hval : i.val + 1 = i.val := congrArg Fin.val heq; omega

/-- The pinnacle set and vale set of any permutation are disjoint. -/
theorem disjoint_pinnacleSet_valeSet (π : Equiv.Perm (Fin n)) :
    Disjoint (pinnacleSet π) (valeSet π) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨i, hi, rfl⟩ := (mem_pinnacleSet_iff π).mp hx1
  obtain ⟨j, hj, hj_eq⟩ := (mem_valeSet_iff π).mp hx2
  have hji : j = i := π.injective (Fin.ext (Nat.add_right_cancel hj_eq))
  subst hji
  obtain ⟨h1, _, hlt1, _⟩ := (Equiv.Perm.isPeakAt_iff π j).mp hi
  exact lt_asymm hlt1 (hj.1 h1)

private lemma card_bool_transitions :
    ∀ (m : ℕ) (b : Fin (m + 1) → Bool),
      (Finset.univ.filter (fun i : Fin m ↦ b i.castSucc = false ∧ b i.succ = true)).card +
          (b 0).toNat =
        (Finset.univ.filter (fun i : Fin m ↦ b i.castSucc = true ∧ b i.succ = false)).card +
          (b (Fin.last m)).toNat
  | 0, _ => rfl
  | m + 1, b => by
    let b' : Fin (m + 1) → Bool := fun j ↦ b j.castSucc
    have ih := card_bool_transitions m b'
    have hup :
        (Finset.univ.filter (fun i : Fin (m + 1) ↦ b i.castSucc = false ∧ b i.succ = true)).card =
          (Finset.univ.filter (fun i : Fin m ↦ b' i.castSucc = false ∧ b' i.succ = true)).card +
            if b (Fin.last m).castSucc = false ∧ b (Fin.last (m + 1)) = true then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc,
        Finset.card_eq_sum_ones, Finset.sum_filter]; rfl
    have hdown :
        (Finset.univ.filter (fun i : Fin (m + 1) ↦ b i.castSucc = true ∧ b i.succ = false)).card =
          (Finset.univ.filter (fun i : Fin m ↦ b' i.castSucc = true ∧ b' i.succ = false)).card +
            if b (Fin.last m).castSucc = true ∧ b (Fin.last (m + 1)) = false then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc,
        Finset.card_eq_sum_ones, Finset.sum_filter]; rfl
    have hb0 : b' 0 = b 0 := rfl
    have hblast : b' (Fin.last m) = b (Fin.last m).castSucc := rfl
    rw [hup, hdown]; rw [hb0, hblast] at ih
    cases h1 : b (Fin.last m).castSucc <;> cases h2 : b (Fin.last (m + 1)) <;> simp_all; omega

/-- Every nonempty permutation `π : Equiv.Perm (Fin n)` (`1 ≤ n`) has exactly one more vale than
pinnacle: `|valeSet π| = |pinnacleSet π| + 1`. -/
theorem card_valeSet (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (valeSet π).card = (pinnacleSet π).card + 1 := by
  have hcard_vale : (valeSet π).card = (Finset.univ.filter (IsValeAt π)).card :=
    Finset.card_image_of_injective _ fun i j h ↦ π.injective (Fin.ext (Nat.add_right_cancel h))
  rw [hcard_vale, card_pinnacleSet_eq_card_peakSet, card_peakSet]
  let dir : Fin (n + 1) → Bool := fun k ↦
    if h : 0 < k.val ∧ k.val < n then decide (π ⟨k.val - 1, by omega⟩ < π ⟨k.val, h.2⟩)
    else decide (0 < k.val)
  have hdir0 : dir 0 = false := by
    dsimp only [dir]; split_ifs with h
    · exact absurd h.1 (Nat.lt_irrefl 0)
    · rfl
  have hdir_last : dir (Fin.last n) = true := by
    dsimp only [dir]; split_ifs with h
    · exact absurd h.2 (by simp [Fin.val_last])
    · simp [Fin.val_last]; omega
  have hdir_castSucc : ∀ i : Fin n,
      dir i.castSucc =
        if 0 < i.val then decide (π ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ < π i)
        else false := fun i ↦ by
    dsimp only [dir]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, i.isLt⟩ h1
    · simp [Fin.val_castSucc, h2]
  have hdir_succ : ∀ i : Fin n,
      dir i.succ =
        if hi : i.val + 1 < n then decide (π i < π ⟨i.val + 1, hi⟩)
        else true := fun i ↦ by
    dsimp only [dir]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.2 h2
    · exact absurd ⟨Nat.succ_pos _, h2⟩ h1
    · simp [Fin.val_succ]
  have hvale_eq :
      Finset.univ.filter (IsValeAt π) =
        Finset.univ.filter (fun i : Fin n ↦ dir i.castSucc = false ∧ dir i.succ = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isValeAt_iff,
      hdir_castSucc i, hdir_succ i]
    constructor
    · rintro ⟨hleft, hright⟩
      refine ⟨?_, ?_⟩
      · split_ifs with hi
        · exact decide_eq_false (not_lt_of_gt (hleft hi))
        · rfl
      · split_ifs with hi
        · exact decide_eq_true (hright hi)
        · rfl
    · rintro ⟨hd1, hd2⟩
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · simp only [hi, ↓reduceIte, decide_eq_false_iff_not] at hd1
        refine lt_of_le_of_ne (le_of_not_gt hd1) fun heq ↦ ?_
        have hval : i.val = i.val - 1 := congrArg Fin.val (π.injective heq); omega
      · simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hd2
        exact hd2
  have hpeak_eq :
      Finset.univ.filter π.IsPeakAt =
        Finset.univ.filter (fun i : Fin n ↦ dir i.castSucc = true ∧ dir i.succ = false) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.isPeakAt_iff,
      hdir_castSucc i, hdir_succ i]
    constructor
    · rintro ⟨hi, hi1, hlt1, hlt2⟩
      simp only [hi, hi1, ↓reduceIte, ↓reduceDIte]
      exact ⟨decide_eq_true hlt1, decide_eq_false (not_lt_of_gt hlt2)⟩
    · rintro ⟨hd1, hd2⟩
      split_ifs at hd1 with hi
      split_ifs at hd2 with hi1
      refine ⟨hi, hi1, of_decide_eq_true hd1,
        lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hd2)) fun heq ↦ ?_⟩
      have hval : i.val + 1 = i.val := congrArg Fin.val (π.injective heq); omega
  rw [hvale_eq, hpeak_eq]
  have htrans := card_bool_transitions n dir
  rw [hdir0, hdir_last] at htrans
  simpa using htrans

end Vales

end Papers.arxiv_2105_10388
