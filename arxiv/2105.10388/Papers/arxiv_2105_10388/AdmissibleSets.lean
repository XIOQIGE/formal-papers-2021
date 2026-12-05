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

public import Papers.arxiv_2105_10388.PermStats

/-!
# Admissible Pinnacle Sets and the `s_i > 2i` Characterization

Admissible pinnacle sets, realization extension and restriction across symmetric groups, and the
Davis–Nelson–Petersen–Tenner inequality criterion `s_i > 2i` under standard Lean axioms:

- Definition of admissible pinnacle sets (`Papers.arxiv_2105_10388.IsAdmissiblePinnacleSet`) and
  invariance of pinnacle sets and pinnacle words under prepending or deleting maximum elements
  (`Papers.arxiv_2105_10388.extendPerm`,
  `Papers.arxiv_2105_10388.exists_perm_pinnacleWord_eq_of_subset`).
- Characterization `s_i > 2i` (`Papers.arxiv_2105_10388.isAdmissiblePinnacleSet_iff_of_pos`,
  `Papers.arxiv_2105_10388.isAdmissiblePinnacleSet_iff`,
  `Papers.arxiv_2105_10388.isAdmissiblePinnacleSet_iff_forall_mem`).

## Main declarations

- `Papers.arxiv_2105_10388.IsAdmissiblePinnacleSet`,
  `Papers.arxiv_2105_10388.isAdmissiblePinnacleSet_empty`,
  `Papers.arxiv_2105_10388.three_le_of_mem_of_isAdmissiblePinnacleSet`.
- `Papers.arxiv_2105_10388.prependMaxPerm`, `Papers.arxiv_2105_10388.extendPerm`,
  `Papers.arxiv_2105_10388.exists_perm_pinnacleWord_eq_of_le`,
  `Papers.arxiv_2105_10388.exists_perm_pinnacleWord_eq_of_subset`.
- `Papers.arxiv_2105_10388.isAdmissiblePinnacleSet_iff_of_pos`,
  `Papers.arxiv_2105_10388.isAdmissiblePinnacleSet_iff`,
  `Papers.arxiv_2105_10388.isAdmissiblePinnacleSet_iff_forall_mem`,
  `Papers.arxiv_2105_10388.instDecidablePredIsAdmissiblePinnacleSet`.

## Source correspondence

`main.tex`:
- Section 1 (``, lines 635–660): `IsAdmissiblePinnacleSet`,
  `isAdmissiblePinnacleSet_iff_of_pos`, `isAdmissiblePinnacleSet_iff`, and `extendPerm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

section AdmissiblePinnacleSets

/-- A finset `S : Finset ℕ` is an admissible pinnacle set if `S = pinnacleSet π` for some
permutation `π : Equiv.Perm (Fin n)` with `1 ≤ n`. -/
def IsAdmissiblePinnacleSet (S : Finset ℕ) : Prop :=
  ∃ (n : ℕ) (π : Equiv.Perm (Fin n)), 1 ≤ n ∧ pinnacleSet π = S

theorem isAdmissiblePinnacleSet_def (S : Finset ℕ) :
    IsAdmissiblePinnacleSet S ↔
      ∃ (n : ℕ) (π : Equiv.Perm (Fin n)), 1 ≤ n ∧ pinnacleSet π = S := Iff.rfl

/-- The empty finset is an admissible pinnacle set, witnessed by `1 : Equiv.Perm (Fin 1)`. -/
theorem isAdmissiblePinnacleSet_empty : IsAdmissiblePinnacleSet ∅ :=
  ⟨1, 1, le_rfl, pinnacleSet_one 1⟩

/-- Every element of an admissible pinnacle set is at least `3`. -/
theorem three_le_of_mem_of_isAdmissiblePinnacleSet {S : Finset ℕ} (hS : IsAdmissiblePinnacleSet S) :
    ∀ s ∈ S, 3 ≤ s := fun s hs ↦ by
  obtain ⟨_, π, _, rfl⟩ := hS
  exact (Finset.mem_Icc.mp (pinnacleSet_subset_Icc π hs)).1

/-- Prepend the new maximum `Fin.last n` at position `0` of `π : Equiv.Perm (Fin n)`, shifting all
existing positions and values cleanly into `Fin (n + 1)`. -/
def prependMaxPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases (Fin.last n) (fun i ↦ (π i).castSucc)
  invFun := fun v ↦ if hv : v = Fin.last n then 0 else (π.symm (v.castPred hv)).succ
  left_inv := Fin.cases (by simp) (fun i ↦ by simp [Fin.castSucc_ne_last (π i)])
  right_inv := fun v ↦ by by_cases hv : v = Fin.last n <;> simp [hv]

@[simp, grind =] theorem prependMaxPerm_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    prependMaxPerm π 0 = Fin.last n := rfl
@[simp, grind =] theorem prependMaxPerm_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    prependMaxPerm π i.succ = (π i).castSucc := rfl

private lemma isPeakAt_prependMaxPerm_succ_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (prependMaxPerm π).IsPeakAt i.succ ↔ π.IsPeakAt i := by
  rw [Equiv.Perm.isPeakAt_iff, Equiv.Perm.isPeakAt_iff]
  by_cases hi0 : 0 < i.val
  · constructor
    · rintro ⟨_, h2, hlt1, hlt2⟩
      have hi2 : i.val + 1 < n := by simp only [Fin.val_succ] at h2; omega
      have hleft :
          (⟨i.succ.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.succ.isLt⟩ : Fin (n + 1)) =
            (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n).succ :=
        Fin.ext (by simp; omega)
      have hright : (⟨i.succ.val + 1, h2⟩ : Fin (n + 1)) = (⟨i.val + 1, hi2⟩ : Fin n).succ :=
        Fin.ext (by simp)
      rw [hleft, prependMaxPerm_succ, prependMaxPerm_succ, Fin.castSucc_lt_castSucc_iff] at hlt1
      rw [hright, prependMaxPerm_succ, prependMaxPerm_succ, Fin.castSucc_lt_castSucc_iff] at hlt2
      exact ⟨hi0, hi2, hlt1, hlt2⟩
    · rintro ⟨_, hi2, hlt1, hlt2⟩
      have h2 : i.succ.val + 1 < n + 1 := by simp; omega
      have hleft :
          (⟨i.succ.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.succ.isLt⟩ : Fin (n + 1)) =
            (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n).succ :=
        Fin.ext (by simp; omega)
      have hright : (⟨i.succ.val + 1, h2⟩ : Fin (n + 1)) = (⟨i.val + 1, hi2⟩ : Fin n).succ :=
        Fin.ext (by simp)
      refine ⟨by simp, h2, ?_, ?_⟩
      · rw [hleft, prependMaxPerm_succ, prependMaxPerm_succ, Fin.castSucc_lt_castSucc_iff]
        exact hlt1
      · rw [hright, prependMaxPerm_succ, prependMaxPerm_succ, Fin.castSucc_lt_castSucc_iff]
        exact hlt2
  · have hi_eq : i.val = 0 := by omega
    refine ⟨fun ⟨_, _, hlt1, _⟩ ↦ ?_, fun ⟨h, _⟩ ↦ absurd h hi0⟩
    have hleft :
        (⟨i.succ.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.succ.isLt⟩ : Fin (n + 1)) = 0 :=
      Fin.ext (by simp [hi_eq])
    rw [hleft, prependMaxPerm_zero, prependMaxPerm_succ] at hlt1
    exact absurd hlt1 (not_lt_of_ge (Fin.le_last _))

/-- Prepending `n + 1` at the start of `π : Equiv.Perm (Fin n)` preserves `pinnacleWord`. -/
@[simp, grind =] theorem pinnacleWord_prependMaxPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    pinnacleWord (prependMaxPerm π) = pinnacleWord π := by
  rw [pinnacleWord_def, Equiv.Perm.peakWord_def, List.finRange_succ,
    List.filter_cons_of_neg (by simp), List.filter_map]
  have hfilt :
      (List.finRange n).filter ((fun i ↦ decide ((prependMaxPerm π).IsPeakAt i)) ∘ Fin.succ) =
        (List.finRange n).filter (fun i ↦ decide (π.IsPeakAt i)) :=
    List.filter_congr fun i _ ↦ decide_eq_decide.mpr (isPeakAt_prependMaxPerm_succ_iff π i)
  rw [hfilt, List.map_map, List.map_map, pinnacleWord_def, Equiv.Perm.peakWord_def, List.map_map]
  rfl

/-- Prepending `n + 1` at the start of `π : Equiv.Perm (Fin n)` preserves `pinnacleSet`. -/
@[simp, grind =] theorem pinnacleSet_prependMaxPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    pinnacleSet (prependMaxPerm π) = pinnacleSet π := by
  rw [← toFinset_pinnacleWord, pinnacleWord_prependMaxPerm, toFinset_pinnacleWord]

/-- Iteratively prepend `k` new maximum values `n + k, …, n + 1` in decreasing order at the start
of `π : Equiv.Perm (Fin n)`. -/
def prependMaxIter (n : ℕ) : ∀ k : ℕ, Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + k))
  | 0, π => π
  | k + 1, π => prependMaxPerm (prependMaxIter n k π)

@[simp, grind =] theorem pinnacleWord_prependMaxIter (n k : ℕ) (π : Equiv.Perm (Fin n)) :
    pinnacleWord (prependMaxIter n k π) = pinnacleWord π := by
  induction k with
  | zero => rfl
  | succ _ ih => exact (pinnacleWord_prependMaxPerm _).trans ih

private lemma permCongr_finCongr_pinnacleWord {n m : ℕ} (h : n = m) (π : Equiv.Perm (Fin n)) :
    pinnacleWord (Equiv.permCongr (finCongr h) π) = pinnacleWord π := by
  subst h; have hid : Equiv.permCongr (finCongr rfl) π = π := by ext i; rfl
  rw [hid]

/-- Extend `π : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin n')` for `n ≤ n'` by prepending
`n', n' - 1, …, n + 1` in decreasing order at the start of the one-line word. -/
def extendPerm {n n' : ℕ} (hle : n ≤ n') (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n') :=
  Equiv.permCongr (finCongr (Nat.add_sub_of_le hle)) (prependMaxIter n (n' - n) π)

@[simp, grind =] theorem pinnacleWord_extendPerm {n n' : ℕ} (hle : n ≤ n')
    (π : Equiv.Perm (Fin n)) :
    pinnacleWord (extendPerm hle π) = pinnacleWord π := by
  rw [extendPerm, permCongr_finCongr_pinnacleWord, pinnacleWord_prependMaxIter]

@[simp, grind =] theorem pinnacleSet_extendPerm {n n' : ℕ} (hle : n ≤ n')
    (π : Equiv.Perm (Fin n)) :
    pinnacleSet (extendPerm hle π) = pinnacleSet π := by
  rw [← toFinset_pinnacleWord, pinnacleWord_extendPerm, toFinset_pinnacleWord]

/-- Any permutation `π : Equiv.Perm (Fin n)` with `n ≤ n'` extends to a permutation
`π' : Equiv.Perm (Fin n')` with the exact same `pinnacleWord` and `pinnacleSet`. -/
theorem exists_perm_pinnacleWord_eq_of_le {n n' : ℕ} (hle : n ≤ n') (π : Equiv.Perm (Fin n)) :
    ∃ π' : Equiv.Perm (Fin n'),
      pinnacleWord π' = pinnacleWord π ∧ pinnacleSet π' = pinnacleSet π :=
  ⟨extendPerm hle π, pinnacleWord_extendPerm hle π, pinnacleSet_extendPerm hle π⟩

private lemma exists_perm_pred_of_not_mem_pinnacleSet {n : ℕ} (π' : Equiv.Perm (Fin (n + 1)))
    (hmax : n + 1 ∉ pinnacleSet π') :
    ∃ π : Equiv.Perm (Fin n),
      pinnacleWord π = pinnacleWord π' ∧ pinnacleSet π = pinnacleSet π' := by
  have hdrop_zero : ∀ ω : Equiv.Perm (Fin (n + 1)), ω 0 = Fin.last n →
      ∃ ρ : Equiv.Perm (Fin n), prependMaxPerm ρ = ω := fun ω hω0 ↦ by
    have hne : ∀ i : Fin n, ω i.succ ≠ Fin.last n := fun i h ↦
      Fin.succ_ne_zero i (ω.injective (h.trans hω0.symm))
    have hback_ne : ∀ u : Fin n, ω.symm u.castSucc ≠ 0 := fun u h ↦
      Fin.castSucc_ne_last u
        ((ω.apply_symm_apply u.castSucc).symm.trans ((congrArg ω h).trans hω0))
    let ρ : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ (ω i.succ).castPred (hne i)
        invFun := fun u ↦ (ω.symm u.castSucc).pred (hback_ne u)
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by simp }
    exact ⟨ρ, Equiv.ext (Fin.cases hω0.symm fun _ ↦ by simp [ρ])⟩
  let m : Fin (n + 1) := π'.symm (Fin.last n)
  have hπm : π' m = Fin.last n := π'.apply_symm_apply (Fin.last n)
  have hm_edge : m = 0 ∨ m = Fin.last n := by
    by_contra hnot; push Not at hnot; obtain ⟨hm0, hmlast⟩ := hnot
    have hpos : 0 < m.val := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
    have h2 : m.val + 1 < n + 1 := Nat.succ_lt_succ
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp m.isLt) fun h ↦ hmlast (Fin.ext h))
    have hm1 : π' ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ < π' m :=
      lt_of_le_of_ne (hπm ▸ Fin.le_last _) fun h ↦ by
        have hv : m.val - 1 = m.val := congrArg Fin.val (π'.injective h); omega
    have hm2 : π' ⟨m.val + 1, h2⟩ < π' m :=
      lt_of_le_of_ne (hπm ▸ Fin.le_last _) fun h ↦ by
        have hv : m.val + 1 = m.val := congrArg Fin.val (π'.injective h); omega
    exact hmax ((mem_pinnacleSet_iff π').mpr ⟨m, ⟨hpos, h2, hm1, hm2⟩, by simp [hπm]⟩)
  rcases hm_edge with hm0 | hmlast
  · rw [hm0] at hπm; obtain ⟨π, hπ⟩ := hdrop_zero π' hπm
    exact ⟨π, by rw [← hπ, pinnacleWord_prependMaxPerm],
      by rw [← hπ, pinnacleSet_prependMaxPerm]⟩
  · let ω : Equiv.Perm (Fin (n + 1)) := π' * Fin.revPerm
    have hω0 : ω 0 = Fin.last n := (congrArg π' (Fin.rev_zero n)).trans (hmlast ▸ hπm)
    obtain ⟨ρ, hρ⟩ := hdrop_zero ω hω0
    refine ⟨ρ * Fin.revPerm, ?_, ?_⟩
    · have hw : pinnacleWord ρ = (pinnacleWord π').reverse :=
        (pinnacleWord_prependMaxPerm ρ).symm.trans
          ((congrArg pinnacleWord hρ).trans (pinnacleWord_mul_revPerm π'))
      rw [pinnacleWord_mul_revPerm, hw, List.reverse_reverse]
    · rw [pinnacleSet_mul_revPerm, ← pinnacleSet_prependMaxPerm ρ, hρ]
      exact pinnacleSet_mul_revPerm π'

/-- If `n ≤ n'` and `π' : Equiv.Perm (Fin n')` satisfies `pinnacleSet π' ⊆ Finset.Icc 1 n`, then
repeatedly deleting values above `n` restricts `π'` to some `π : Equiv.Perm (Fin n)` with the same
`pinnacleWord` and `pinnacleSet`. -/
theorem exists_perm_pinnacleWord_eq_of_subset {n n' : ℕ} (hle : n ≤ n')
    (π' : Equiv.Perm (Fin n')) (hsub : pinnacleSet π' ⊆ Finset.Icc 1 n) :
    ∃ π : Equiv.Perm (Fin n),
      pinnacleWord π = pinnacleWord π' ∧ pinnacleSet π = pinnacleSet π' := by
  induction n', hle using Nat.le_induction with
  | base => exact ⟨π', rfl, rfl⟩
  | succ k _ ih =>
    have hk1 : k + 1 ∉ pinnacleSet π' := fun hmem ↦ by
      have hle_n := (Finset.mem_Icc.mp (hsub hmem)).2; omega
    obtain ⟨π₀, hw, hs⟩ := exists_perm_pred_of_not_mem_pinnacleSet π' hk1
    obtain ⟨π, hw', hs'⟩ := ih π₀ (hs.symm ▸ hsub)
    exact ⟨π, hw'.trans hw, hs'.trans hs⟩

/-! ### Characterization `s_i > 2i` of admissible pinnacle sets -/

private lemma card_filter_le_orderEmbOfFin {S : Finset ℕ} (i : Fin S.card) :
    (S.filter (· ≤ S.orderEmbOfFin rfl i)).card = i.val + 1 := by
  have himg :
      (Finset.Iic i).image (S.orderEmbOfFin rfl) = S.filter (· ≤ S.orderEmbOfFin rfl i) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_filter]
    refine ⟨fun ⟨j, hji, hx⟩ ↦ hx ▸ ⟨Finset.orderEmbOfFin_mem S rfl j,
        (S.orderEmbOfFin rfl).map_rel_iff.mpr hji⟩, fun ⟨hxS, hle⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    exact ⟨j, (S.orderEmbOfFin rfl).map_rel_iff.mp hle, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, Fin.card_Iic]

private lemma card_filter_lt_orderEmbOfFin {S : Finset ℕ} (i : Fin S.card) :
    (S.filter (· < S.orderEmbOfFin rfl i)).card = i.val := by
  have himg :
      (Finset.Iio i).image (S.orderEmbOfFin rfl) = S.filter (· < S.orderEmbOfFin rfl i) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
    refine ⟨fun ⟨j, hji, hx⟩ ↦ hx ▸ ⟨Finset.orderEmbOfFin_mem S rfl j,
        (S.orderEmbOfFin rfl).lt_iff_lt.mpr hji⟩, fun ⟨hxS, hlt⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    exact ⟨j, (S.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective, Fin.card_Iio]

private lemma two_mul_lt_orderEmbOfFin_of_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin (pinnacleSet π).card) :
    2 * (i.val + 1) < (pinnacleSet π).orderEmbOfFin rfl i := by
  set s := (pinnacleSet π).orderEmbOfFin rfl i
  let P : Finset (Fin n) := Finset.univ.filter (fun p : Fin n ↦ π.IsPeakAt p ∧ (π p).val + 1 ≤ s)
  have hP_img : P.image (fun p ↦ (π p).val + 1) = (pinnacleSet π).filter (· ≤ s) := by
    ext x; simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_pinnacleSet_iff]
    constructor
    · rintro ⟨p, ⟨hp, hle⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, hle⟩
    · rintro ⟨⟨p, hp, rfl⟩, hle⟩; exact ⟨p, ⟨hp, hle⟩, rfl⟩
  have hinj_val : Function.Injective (fun q : Fin n ↦ (π q).val + 1) :=
    fun _ _ h ↦ π.injective (Fin.ext (Nat.add_right_cancel h))
  have hP_card : P.card = i.val + 1 := by
    rw [← Finset.card_image_of_injective P hinj_val, hP_img, card_filter_le_orderEmbOfFin]
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  let rightOf : Fin n → Fin n := fun p ↦ if h : p.val + 1 < n then ⟨p.val + 1, h⟩ else p
  have hright_val : ∀ p ∈ P, (rightOf p).val = p.val + 1 := fun p hp ↦ by
    obtain ⟨_, h2, _⟩ := (Equiv.Perm.isPeakAt_iff π p).mp (Finset.mem_filter.mp hp).2.1
    simp [rightOf, h2]
  have hright_lt : ∀ p ∈ P, (π (rightOf p)).val + 1 ≤ s := fun p hp ↦ by
    obtain ⟨⟨_, h2, _, hlt2⟩, _⟩ := (Finset.mem_filter.mp hp).2
    have hr : rightOf p = ⟨p.val + 1, h2⟩ := by simp [rightOf, h2]
    rw [hr]; have hlt_val : (π ⟨p.val + 1, h2⟩).val < (π p).val := hlt2; omega
  have hinj_on : Set.InjOn rightOf ↑P := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hv := congrArg Fin.val heq
    rw [hright_val p₁ hp₁, hright_val p₂ hp₂] at hv
    exact Fin.ext (Nat.add_right_cancel hv)
  have hdisj : Disjoint P (P.image rightOf) := by
    rw [Finset.disjoint_left]; intro q hqP hqR
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hqR
    exact not_mem_peakSet_add_one π
      ((mem_peakSet_iff π).mpr ⟨p, (Finset.mem_filter.mp hpP).2.1, rfl⟩)
      ((mem_peakSet_iff π).mpr
        ⟨rightOf p, (Finset.mem_filter.mp hqP).2.1, by rw [hright_val p hpP]⟩)
  let p₀ : Fin n := P.min' hP_ne
  obtain ⟨⟨hp₀_pos, _, hp₀_left, _⟩, hp₀_le⟩ := (Finset.mem_filter.mp (Finset.min'_mem P hP_ne)).2
  let q₀ : Fin n := ⟨p₀.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p₀.isLt⟩
  have hq₀_not_mem : q₀ ∉ P ∪ P.image rightOf := fun hmem ↦ by
    rcases Finset.mem_union.mp hmem with hqP | hqR
    · have hle : p₀.val ≤ p₀.val - 1 := Finset.min'_le P q₀ hqP; omega
    · obtain ⟨p, hpP, hpq⟩ := Finset.mem_image.mp hqR
      have hle : p₀.val ≤ p.val := Finset.min'_le P p hpP
      have hv : p.val + 1 = p₀.val - 1 := by
        simpa [q₀, hright_val p hpP] using congrArg Fin.val hpq
      omega
  let U : Finset (Fin n) := insert q₀ (P ∪ P.image rightOf)
  have hU_card : U.card = 2 * (i.val + 1) + 1 := by
    rw [Finset.card_insert_of_notMem hq₀_not_mem, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj_on, hP_card]; omega
  have hU_sub : U.image (fun q ↦ (π q).val + 1) ⊆ Finset.Icc 1 s := fun _ hx ↦ by
    obtain ⟨q, hqU, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Icc]
    rcases Finset.mem_insert.mp hqU with rfl | hqPR
    · have hlt_val : (π q₀).val < (π p₀).val := hp₀_left
      have hp₀_le' : (π p₀).val + 1 ≤ s := hp₀_le
      omega
    · rcases Finset.mem_union.mp hqPR with hqP | hqR
      · have hle := (Finset.mem_filter.mp hqP).2.2; omega
      · obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hqR
        have hle := hright_lt p hpP; omega
  have hcard_le : 2 * (i.val + 1) + 1 ≤ s := by
    calc
      2 * (i.val + 1) + 1 = (U.image (fun q ↦ (π q).val + 1)).card := by
        rw [Finset.card_image_of_injective U hinj_val, hU_card]
      _ ≤ (Finset.Icc 1 s).card := Finset.card_le_card hU_sub
      _ = s := by simp
  omega

private lemma isAdmissiblePinnacleSet_of_two_mul_lt {S : Finset ℕ} (hS : ∀ s ∈ S, 0 < s)
    (hadm : ∀ i : Fin S.card, 2 * (i.val + 1) < S.orderEmbOfFin rfl i) (hSne : S.Nonempty) :
    IsAdmissiblePinnacleSet S := by
  let d := S.card
  have hd_pos : 0 < d := hSne.card_pos
  let n := S.max' hSne
  have hS_sub : S ⊆ Finset.Icc 1 n := fun x hx ↦
    Finset.mem_Icc.mpr ⟨hS x hx, Finset.le_max' S x hx⟩
  let i_last : Fin d := ⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩
  have hn_ge : 2 * d + 1 ≤ n := by
    have h1 := hadm i_last
    have h2 := Finset.le_max' S _ (Finset.orderEmbOfFin_mem S rfl i_last)
    have hval : i_last.val + 1 = d := Nat.sub_add_cancel hd_pos; omega
  let T : Finset ℕ := Finset.Icc 1 n \ S
  have hT_card : T.card = n - d := by rw [Finset.card_sdiff_of_subset hS_sub, Nat.card_Icc]; omega
  let s : Fin d ↪o ℕ := S.orderEmbOfFin rfl
  let t : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
  have ht_lt_s : ∀ k : Fin d, t ⟨k.val + 1, by omega⟩ < s k := fun k ↦ by
    by_contra hnot
    have hsk_le : s k ≤ t ⟨k.val + 1, by omega⟩ := le_of_not_gt hnot
    have hsk_gt : 2 * (k.val + 1) < s k := hadm k
    have hsk_le_n : s k ≤ n := Finset.le_max' S _ (Finset.orderEmbOfFin_mem S rfl k)
    have hIcc_sub : Finset.Icc 1 (s k - 1) ⊆ S.filter (· < s k) ∪ T.filter (· < s k) :=
      fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        have hx_lt : x < s k := by omega
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxS, hx_lt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx.1, by omega⟩, hxS⟩, hx_lt⟩)
    have hT_filt_sub :
        T.filter (· < s k) ⊆ (Finset.Iic (⟨k.val, by omega⟩ : Fin T.card)).image t := fun x hx ↦ by
      obtain ⟨hxT, hx_lt⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, rfl⟩ : x ∈ Set.range t := by rwa [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Iic.mpr
        (Nat.lt_succ_iff.mp (t.lt_iff_lt.mp (lt_of_lt_of_le hx_lt hsk_le))), rfl⟩
    have hcard_S_lt : (S.filter (· < s k)).card = k.val := card_filter_lt_orderEmbOfFin k
    have hcard_T_lt : (T.filter (· < s k)).card ≤ k.val + 1 :=
      (Finset.card_le_card hT_filt_sub).trans_eq
        (by rw [Finset.card_image_of_injective _ t.injective, Fin.card_Iic])
    have hcard_Icc : s k - 1 ≤ k.val + (k.val + 1) := by
      calc
        s k - 1 = (Finset.Icc 1 (s k - 1)).card := by simp
        _ ≤ (S.filter (· < s k) ∪ T.filter (· < s k)).card := Finset.card_le_card hIcc_sub
        _ ≤ (S.filter (· < s k)).card + (T.filter (· < s k)).card := Finset.card_union_le _ _
        _ ≤ k.val + (k.val + 1) := by omega
    omega
  let f : Fin n → ℕ := fun j ↦
    if hj : j.val < 2 * d then
      if j.val % 2 = 1 then s ⟨j.val / 2, by omega⟩ else t ⟨j.val / 2, by omega⟩
    else t ⟨j.val - d, by omega⟩
  have hf_bounds : ∀ j : Fin n, 1 ≤ f j ∧ f j ≤ n := fun j ↦ by
    dsimp only [f]; split_ifs
    · exact Finset.mem_Icc.mp (hS_sub (Finset.orderEmbOfFin_mem S rfl _))
    · exact Finset.mem_Icc.mp (Finset.sdiff_subset (Finset.orderEmbOfFin_mem T rfl _))
    · exact Finset.mem_Icc.mp (Finset.sdiff_subset (Finset.orderEmbOfFin_mem T rfl _))
  have hf_mem_S_iff : ∀ j : Fin n, f j ∈ S ↔ j.val < 2 * d ∧ j.val % 2 = 1 := fun j ↦ by
    dsimp only [f]; split_ifs with h1 h2
    · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ Finset.orderEmbOfFin_mem S rfl _⟩
    · exact ⟨fun hm ↦ absurd hm (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem T rfl _)).2,
        fun ⟨_, h⟩ ↦ absurd h h2⟩
    · exact ⟨fun hm ↦ absurd hm (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem T rfl _)).2,
        fun ⟨h, _⟩ ↦ absurd h h1⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_cases hj₁S : f j₁ ∈ S
    · obtain ⟨h1a, h1b⟩ := (hf_mem_S_iff j₁).mp hj₁S
      obtain ⟨h2a, h2b⟩ := (hf_mem_S_iff j₂).mp (heq ▸ hj₁S)
      have hs_eq : s ⟨j₁.val / 2, by omega⟩ = s ⟨j₂.val / 2, by omega⟩ := by
        simpa [f, h1a, h1b, h2a, h2b] using heq
      have hdiv : j₁.val / 2 = j₂.val / 2 := by simpa using congrArg Fin.val (s.injective hs_eq)
      exact Fin.ext (by omega)
    · have hnot1 := mt (hf_mem_S_iff j₁).mpr hj₁S
      have hnot2 := mt (hf_mem_S_iff j₂).mpr (heq ▸ hj₁S)
      let idx : Fin n → Fin T.card := fun j ↦
        if hj : j.val < 2 * d then ⟨j.val / 2, by omega⟩ else ⟨j.val - d, by omega⟩
      have hft : ∀ j : Fin n, ¬ (j.val < 2 * d ∧ j.val % 2 = 1) → f j = t (idx j) :=
        fun j hnot ↦ by
          by_cases hj : j.val < 2 * d
          · have hmod : j.val % 2 ≠ 1 := fun hm ↦ hnot ⟨hj, hm⟩; simp [f, idx, hj, hmod]
          · simp [f, idx, hj]
      rw [hft j₁ hnot1, hft j₂ hnot2] at heq
      have hidx := congrArg Fin.val (t.injective heq)
      by_cases h1 : j₁.val < 2 * d <;> by_cases h2 : j₂.val < 2 * d <;>
        simp only [idx, h1, h2, ↓reduceDIte] at hidx
      · have hm1 : j₁.val % 2 = 0 := by omega
        have hm2 : j₂.val % 2 = 0 := by omega
        exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
  let g : Fin n → Fin n := fun j ↦ ⟨f j - 1, by have := hf_bounds j; omega⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
    have hv : f j₁ - 1 = f j₂ - 1 := congrArg Fin.val h
    have hb1 := (hf_bounds j₁).1; have hb2 := (hf_bounds j₂).1
    exact hf_inj (by omega)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hπ_val : ∀ j : Fin n, (π j).val + 1 = f j := fun j ↦ by
    change f j - 1 + 1 = f j; have := (hf_bounds j).1; omega
  have hlt_iff : ∀ j₁ j₂ : Fin n, π j₁ < π j₂ ↔ f j₁ < f j₂ := fun j₁ j₂ ↦ by
    rw [Fin.lt_def, ← Nat.add_lt_add_iff_right (k := 1), hπ_val, hπ_val]
  have hf_at_even : ∀ (j : Fin n) (k : Fin d), j.val = 2 * k.val → f j = t ⟨k.val, by omega⟩ :=
    fun j k hjk ↦ by
      have hlt : j.val < 2 * d := by omega
      have hmod : j.val % 2 = 0 := by omega
      have hdiv : j.val / 2 = k.val := by omega
      simp [f, hlt, hmod, hdiv]
  have hf_at_odd : ∀ (j : Fin n) (k : Fin d), j.val = 2 * k.val + 1 → f j = s k :=
    fun j k hjk ↦ by
      have hlt : j.val < 2 * d := by omega
      have hmod : j.val % 2 = 1 := by omega
      have hdiv : j.val / 2 = k.val := by omega
      simp [f, hlt, hmod, hdiv]
  have hf_at_even_succ : ∀ (j : Fin n) (k : Fin d), j.val = 2 * k.val + 2 →
      f j = t ⟨k.val + 1, by omega⟩ := fun j k hjk ↦ by
    by_cases hk : j.val < 2 * d
    · have hmod : j.val % 2 = 0 := by omega
      have hdiv : j.val / 2 = k.val + 1 := by omega
      simp [f, hk, hmod, hdiv]
    · have hsub : j.val - d = k.val + 1 := by omega
      simp [f, hk, hsub]
  have hpeak_iff : ∀ j : Fin n, π.IsPeakAt j ↔ j.val < 2 * d ∧ j.val % 2 = 1 := fun j ↦ by
    constructor
    · intro hp; obtain ⟨_, h2, _, hlt2⟩ := (Equiv.Perm.isPeakAt_iff π j).mp hp
      rw [hlt_iff] at hlt2; by_contra hnot
      by_cases hj : j.val < 2 * d
      · have hmod : j.val % 2 = 0 := by omega
        let k : Fin d := ⟨j.val / 2, by omega⟩
        rw [hf_at_even j k (by dsimp [k]; omega),
          hf_at_odd ⟨j.val + 1, h2⟩ k (by dsimp [k]; omega)] at hlt2
        exact lt_asymm hlt2 (lt_trans (t.lt_iff_lt.mpr (by simp)) (ht_lt_s k))
      · have hj1 : ¬ (j.val + 1 < 2 * d) := by omega
        have hfj : f j = t ⟨j.val - d, by omega⟩ := by simp [f, hj]
        have hfj1 : f ⟨j.val + 1, h2⟩ = t ⟨j.val + 1 - d, by omega⟩ := by simp [f, hj1]
        rw [hfj, hfj1] at hlt2
        exact lt_asymm hlt2 (t.lt_iff_lt.mpr (by simp; omega))
    · rintro ⟨hj, hmod⟩
      let k : Fin d := ⟨j.val / 2, by omega⟩
      have hj_val : j.val = 2 * k.val + 1 := by dsimp [k]; omega
      have h2 : j.val + 1 < n := by omega
      refine (Equiv.Perm.isPeakAt_iff π j).mpr ⟨by omega, h2, ?_, ?_⟩
      · rw [hlt_iff, hf_at_even _ k (by dsimp; omega), hf_at_odd j k hj_val]
        exact lt_trans (t.lt_iff_lt.mpr (by simp)) (ht_lt_s k)
      · rw [hlt_iff, hf_at_even_succ _ k (by dsimp; omega), hf_at_odd j k hj_val]
        exact ht_lt_s k
  refine ⟨n, π, by omega, ?_⟩
  ext x; rw [mem_pinnacleSet_iff]
  refine ⟨fun ⟨j, hj_peak, hx⟩ ↦
      hx ▸ (hπ_val j).symm ▸ (hf_mem_S_iff j).mpr ((hpeak_iff j).mp hj_peak),
    fun hxS ↦ ?_⟩
  obtain ⟨k, rfl⟩ : x ∈ Set.range s := by rwa [Finset.range_orderEmbOfFin]
  let j : Fin n := ⟨2 * k.val + 1, by omega⟩
  exact ⟨j, (hpeak_iff j).mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩,
    (hπ_val j).trans (hf_at_odd j k rfl)⟩

/-- A subset `S = {s_1 < s_2 < ⋯ < s_d}` of positive integers is an admissible pinnacle set if and
only if `s_i > 2i` for every `1 ≤ i ≤ d` (`2 * (i + 1) < S.orderEmbOfFin rfl i` in 0-based
indexing). -/
theorem isAdmissiblePinnacleSet_iff_of_pos {S : Finset ℕ} (hS : ∀ s ∈ S, 0 < s) :
    IsAdmissiblePinnacleSet S ↔
      ∀ i : Fin S.card, 2 * (i.val + 1) < S.orderEmbOfFin rfl i := by
  refine ⟨fun ⟨_, π, _, hπ⟩ i ↦ hπ ▸ two_mul_lt_orderEmbOfFin_of_perm π (hπ ▸ i), fun hadm ↦ ?_⟩
  by_cases hSne : S.Nonempty
  · exact isAdmissiblePinnacleSet_of_two_mul_lt hS hadm hSne
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; exact isAdmissiblePinnacleSet_empty

/-- Unconditional characterization of admissible pinnacle sets `S : Finset ℕ`: `S` is admissible
if and only if `2 * (i.val + 1) < S.orderEmbOfFin rfl i` for all `i : Fin S.card`. -/
@[simp] theorem isAdmissiblePinnacleSet_iff (S : Finset ℕ) :
    IsAdmissiblePinnacleSet S ↔
      ∀ i : Fin S.card, 2 * (i.val + 1) < S.orderEmbOfFin rfl i := by
  by_cases hpos : ∀ s ∈ S, 0 < s
  · exact isAdmissiblePinnacleSet_iff_of_pos hpos
  · push Not at hpos; obtain ⟨s, hs, hs0⟩ := hpos
    have h0 : 0 ∈ S := (Nat.le_zero.mp hs0) ▸ hs
    refine ⟨fun hadm ↦ absurd (three_le_of_mem_of_isAdmissiblePinnacleSet hadm 0 h0) (by decide),
      fun hadm ↦ ?_⟩
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
    have hmin : S.orderEmbOfFin rfl ⟨0, hcard_pos⟩ ≤ 0 := by
      rw [Finset.orderEmbOfFin_zero rfl hcard_pos]; exact Finset.min'_le S 0 h0
    have hgt := hadm ⟨0, hcard_pos⟩; omega

/-- Rank-free characterization of admissible pinnacle sets: `S` is admissible if and only if
`2 * |{x ∈ S | x ≤ s}| < s` for every `s ∈ S`. -/
theorem isAdmissiblePinnacleSet_iff_forall_mem {S : Finset ℕ} :
    IsAdmissiblePinnacleSet S ↔ ∀ s ∈ S, 2 * (S.filter (· ≤ s)).card < s := by
  rw [isAdmissiblePinnacleSet_iff]
  refine ⟨fun hadm s hs ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ : s ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    rw [card_filter_le_orderEmbOfFin]; exact hadm i
  · simpa only [card_filter_le_orderEmbOfFin] using h _ (Finset.orderEmbOfFin_mem S rfl i)

/-- Computable decidability of `IsAdmissiblePinnacleSet`. -/
instance instDecidablePredIsAdmissiblePinnacleSet (S : Finset ℕ) :
    Decidable (IsAdmissiblePinnacleSet S) :=
  decidable_of_iff (∀ s ∈ S, 2 * (S.filter (· ≤ s)).card < s)
    isAdmissiblePinnacleSet_iff_forall_mem.symm

end AdmissiblePinnacleSets

end Papers.arxiv_2105_10388
