module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "C-MinHash:
   Practically Reducing Two Permutations to Just One", arXiv:2109.04595,
   https://arxiv.org/abs/2109.04595. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04595.OnePermFormula
public import Papers.arxiv_2109_04595.TwoPerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A Fixed-Complement Permutation Counting for C-MinHash-$(\pi,\pi)$

This module establishes the collision decomposition (Appendix A, Eq. `\ref{thm4-eqn2}`) and the
exact conditional permutation counts given the complement set `C = \mathcal{M}_{\leftarrow k}^c`
for all nine subcases (Cases 1a–3c, `main.tex:865-967`) of Theorem 3.1 (``) in
Xiaoyun Li and Ping Li, *C-MinHash: Practically Reducing Two Permutations to Just One*
(`arXiv:2109.04595`).

## Main definitions

* `Papers.arxiv_2109_04595.mBackCompl`: the random complement set
  `\mathcal{M}_{\leftarrow k}^c(\pi) = \{t : \pi^{-1}(t^*) \in \mathcal{B}_3\}`.
* `Papers.arxiv_2109_04595.collEvent`: the collision event at `(j, i)` (Eq. `\ref{thm4-eqn2}`).
* `Papers.arxiv_2109_04595.countVecOfSet`: the 6-class intersection count vector `Z` of a
  subset `C`.

## Main results

* `Papers.arxiv_2109_04595.cMinHashOnePerm_eq_iff_exists_collEvent`:
  exact characterization of the `k`-th C-MinHash-$(\pi,\pi)$ hash collision via `collEvent`.
* `Papers.arxiv_2109_04595.prob_collEvent_given_C_lt`,
  `prob_collEvent_given_C_eq`, `prob_collEvent_given_C_gt`:
  exact conditional collision fractions given `C = \mathcal{M}_{\leftarrow k}^c(\pi)` for the
  three orderings `j < i^*`, `j = i^*`, and `j > i^*`.
-/

public section

namespace Papers.arxiv_2109_04595

open Finset
open scoped BigOperators

section CollisionDecomposition

variable {D : ℕ}

/-- The shifted-back dash set `\mathcal{M}_{\leftarrow k}^c(\pi)` of size `D - f`:
`t \in mBackCompl v w k π` iff `\pi^{-1}(t^*) \in \mathcal{B}_3` (`main.tex:840, 854`). -/
def mBackCompl (v w : Fin D → Bool) (k : ℕ) (π : Equiv.Perm (Fin D)) : Finset (Fin D) :=
  (locSet v w .dash).map (π.trans (circShift D k).symm).toEmbedding

/-- Membership characterization of `mBackCompl`. -/
theorem mem_mBackCompl {v w : Fin D → Bool} {k : ℕ} {π : Equiv.Perm (Fin D)} {t : Fin D} :
    t ∈ mBackCompl v w k π ↔ π.symm (circShift D k t) ∈ locSet v w .dash := by
  simp only [mBackCompl, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.trans_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨π.symm (circShift D k t), h, by simp⟩

/-- Cardinality of `mBackCompl v w k π` is `D - f`. -/
@[simp]
theorem card_mBackCompl (v w : Fin D → Bool) (k : ℕ) (π : Equiv.Perm (Fin D)) :
    (mBackCompl v w k π).card = D - unionCard v w := by
  rw [mBackCompl, Finset.card_map, card_locSet_dash]

/-- `mBackCompl v w k π = C` iff `\pi(\mathcal{B}_3) = C^*`. -/
theorem mBackCompl_eq_iff (v w : Fin D → Bool) (k : ℕ) (π : Equiv.Perm (Fin D))
    (C : Finset (Fin D)) :
    mBackCompl v w k π = C ↔
      (locSet v w .dash).map π.toEmbedding = C.map (circShift D k).toEmbedding := by
  constructor
  · intro h
    rw [← h, mBackCompl, Finset.map_map]
    ext m
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Function.Embedding.trans_apply,
      Equiv.trans_apply, Equiv.apply_symm_apply]
  · intro h
    ext t
    rw [mem_mBackCompl]
    have hmem : circShift D k t ∈ (locSet v w .dash).map π.toEmbedding ↔
        circShift D k t ∈ C.map (circShift D k).toEmbedding := by rw [h]
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, (circShift D k).injective.eq_iff,
      exists_eq_right] at hmem
    rw [← hmem]
    constructor
    · intro ht; exact ⟨π.symm (circShift D k t), ht, by simp⟩
    · rintro ⟨u, hu, heq⟩
      have : π.symm (circShift D k t) = u := by simpa using (congrArg π.symm heq).symm
      rwa [this]

/-- The collision event at `(j, i)` in Eq. (`\ref{thm4-eqn2}`): `i` is the argmin of `\pi` over
`\mathcal{M}_{\leftarrow k}(\pi)`, `\pi(i) = j`, and `\pi^{-1}(i^*) \in \mathcal{B}_1`. -/
@[expose] def collEvent (v w : Fin D → Bool) (k : ℕ) (j i : Fin D)
    (π : Equiv.Perm (Fin D)) : Prop :=
  π i = j ∧ (∀ t, t ∉ mBackCompl v w k π → j ≤ π t) ∧
    π.symm (circShift D k i) ∈ locSet v w .O

/-- Decidability of `collEvent`. -/
instance instDecidableCollEvent (v w : Fin D → Bool) (k : ℕ) (j i : Fin D)
    (π : Equiv.Perm (Fin D)) : Decidable (collEvent v w k j i π) :=
  inferInstanceAs (Decidable (π i = j ∧ (∀ t, t ∉ mBackCompl v w k π → j ≤ π t) ∧
    π.symm (circShift D k i) ∈ locSet v w .O))

/-- Uniqueness of `(j, i)` in `collEvent`. -/
theorem collEvent_unique {v w : Fin D → Bool} {k : ℕ} {π : Equiv.Perm (Fin D)}
    {j₁ i₁ j₂ i₂ : Fin D} (h₁ : collEvent v w k j₁ i₁ π) (h₂ : collEvent v w k j₂ i₂ π) :
    j₁ = j₂ ∧ i₁ = i₂ := by
  have hi1 : i₁ ∉ mBackCompl v w k π := by
    rw [mem_mBackCompl]
    intro hd
    exact Finset.disjoint_left.mp (disjoint_locSet v w (by decide : LocType.O ≠ LocType.dash))
      h₁.2.2 hd
  have hi2 : i₂ ∉ mBackCompl v w k π := by
    rw [mem_mBackCompl]
    intro hd
    exact Finset.disjoint_left.mp (disjoint_locSet v w (by decide : LocType.O ≠ LocType.dash))
      h₂.2.2 hd
  have hj : j₁ = j₂ := le_antisymm (h₂.1 ▸ h₁.2.1 i₂ hi2) (h₁.1 ▸ h₂.2.1 i₁ hi1)
  exact ⟨hj, π.injective (h₁.1.trans (hj.trans h₂.1.symm))⟩

/-- Characterization of the `k`-th C-MinHash-$(\pi,\pi)$ hash collision (Appendix A,
Eq. `\ref{thm4-eqn2}`): for `f > 0`, `h_k(v) = h_k(w)` iff `collEvent v w k j i π` holds for
some (necessarily unique) `(j, i)`. -/
theorem cMinHashOnePerm_eq_iff_exists_collEvent {v w : Fin D → Bool} (hf : 0 < unionCard v w)
    (k : ℕ) (π : Equiv.Perm (Fin D)) :
    cMinHashOnePermVal k π v = cMinHashOnePermVal k π w ↔
      ∃ j i : Fin D, collEvent v w k j i π := by
  let A := (support v).map π.toEmbedding
  let B := (support w).map π.toEmbedding
  have hAB_union : A ∪ B = (support v ∪ support w).map π.toEmbedding :=
    (Finset.map_union (f := π.toEmbedding) (support v) (support w)).symm
  have hAB_inter : A ∩ B = (locSet v w .O).map π.toEmbedding := by
    rw [locSet_O_eq, Finset.map_inter]
  have hAB_ne : (A ∪ B).Nonempty := by
    rw [hAB_union, Finset.map_nonempty]
    exact Finset.card_pos.mp (unionCard_eq v w ▸ hf)
  have hmem_union_iff : ∀ t : Fin D, circShift D k t ∈ A ∪ B ↔ t ∉ mBackCompl v w k π := by
    intro t
    rw [hAB_union, mem_mBackCompl, locSet_dash_eq, Finset.mem_compl, Finset.mem_map]
    simp only [Equiv.toEmbedding_apply, not_not]
    constructor
    · rintro ⟨u, hu, heq⟩
      have : π.symm (circShift D k t) = u := by simpa using (congrArg π.symm heq).symm
      rwa [this]
    · intro h; exact ⟨π.symm (circShift D k t), h, by simp⟩
  rw [cMinHashOnePermVal_eq, cMinHashOnePermVal_eq, cMinHashTwoPermVal_eq, cMinHashTwoPermVal_eq]
  change Cslib.Probability.minHash (shiftPerm k π) A =
      Cslib.Probability.minHash (shiftPerm k π) B ↔ _
  obtain ⟨m₀, hm₀⟩ := exists_isPermMin (shiftPerm k π) hAB_ne
  rw [minHash_eq_iff_mem_inter_of_isPermMin hm₀, hAB_inter]
  let i₀ := (circShift D k).symm m₀
  have hi₀_star : circShift D k i₀ = m₀ := Equiv.apply_symm_apply _ _
  constructor
  · intro hmO
    obtain ⟨u, hu, hum⟩ := Finset.mem_map.mp hmO
    refine ⟨π i₀, i₀, rfl, ?_, ?_⟩
    · intro t ht
      have hle := hm₀.2 (circShift D k t) ((hmem_union_iff t).mpr ht)
      rw [shiftPerm_circShift, ← hi₀_star, shiftPerm_circShift] at hle
      exact hle
    · have : π.symm (circShift D k i₀) = u := by
        rw [hi₀_star]; simpa [Equiv.toEmbedding_apply] using (congrArg π.symm hum).symm
      rwa [this]
  · rintro ⟨j, i, hij, hmin, hiO⟩
    have hm_i : IsPermMin (shiftPerm k π) (A ∪ B) (circShift D k i) := by
      refine ⟨(hmem_union_iff i).mpr ?_, fun m hm ↦ ?_⟩
      · rw [mem_mBackCompl]
        intro hd
        exact Finset.disjoint_left.mp (disjoint_locSet v w (by decide : LocType.O ≠ LocType.dash))
          hiO hd
      · let t := (circShift D k).symm m
        have ht : circShift D k t = m := Equiv.apply_symm_apply _ _
        have hnt : t ∉ mBackCompl v w k π := (hmem_union_iff t).mp (ht.symm ▸ hm)
        rw [← ht, shiftPerm_circShift, shiftPerm_circShift, hij]
        exact hmin t hnt
    rw [isPermMin_unique hm₀ hm_i]
    exact Finset.mem_map.mpr ⟨π.symm (circShift D k i), hiO, by simp⟩

/-- The 6-class intersection count vector `Z` associated to a subset `C ⊆ Fin D`. -/
def countVecOfSet (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (C : Finset (Fin D)) :
    Side × LocType → ℕ :=
  fun c ↦ (C ∩ cell v w k j c).card

/-- Evaluation of `countVecOfSet`. -/
theorem countVecOfSet_apply (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (C : Finset (Fin D))
    (c : Side × LocType) :
    countVecOfSet v w k j C c = (C ∩ cell v w k j c).card := by
  rfl

/-- For any `(D - f)`-subset `C`, `countVecOfSet v w k j C` lies in `thetaDomain v w k j`. -/
theorem countVecOfSet_mem_thetaDomain {v w : Fin D → Bool} {k : ℕ} {j : Fin D}
    {C : Finset (Fin D)} (hC : C.card = D - unionCard v w) :
    countVecOfSet v w k j C ∈ thetaDomain v w k j := by
  rw [mem_thetaDomain]
  refine ⟨?_, fun c ↦ ?_⟩
  · have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Side × LocType))
        (fun c ↦ C ∩ cell v w k j c) := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (pairwiseDisjoint_cell v w k j (Finset.mem_univ c₁) (Finset.mem_univ c₂) hne)
    have hunion : Finset.univ.biUnion (fun c ↦ C ∩ cell v w k j c) = C := by
      rw [← Finset.inter_biUnion, biUnion_cell, Finset.inter_univ]
    have hcard := Finset.card_biUnion hdisj
    rw [hunion, hC] at hcard
    exact hcard.symm
  · rw [countVecOfSet_apply, classCounts_eq]
    exact Finset.card_le_card Finset.inter_subset_right

end CollisionDecomposition

section AlgebraHelpers

private theorem choose_mul_fact_div_fact {n r b : ℕ} (hrn : r ≤ n) :
    ((b.choose r * r.factorial * (n - r).factorial : ℕ) : ℝ) / (n.factorial : ℝ) =
      (b.choose r : ℝ) / (n.choose r : ℝ) := by
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
  have hfacR : (n.choose r : ℝ) * (r.factorial : ℝ) * ((n - r).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrn
  push_cast
  rw [div_eq_div_iff hn_ne hch_ne]
  nlinarith

private theorem choose_sub_one_mul_fact_div_fact {n r b : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((b.choose (r - 1) * (r - 1).factorial * (n - r).factorial : ℕ) : ℝ) / (n.factorial : ℝ) =
      (1 / (r : ℝ)) * ((b.choose (r - 1) : ℝ) / (n.choose r : ℝ)) := by
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch_ne : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrn).ne'
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac := Nat.choose_mul_factorial_mul_factorial hrn
  have hrfac : r.factorial = r * (r - 1).factorial := by
    cases r with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  rw [hrfac] at hfac
  have hfacR : (n.choose r : ℝ) * ((r : ℝ) * ((r - 1).factorial : ℝ)) * ((n - r).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hfac
  push_cast
  field_simp [hn_ne, hch_ne, hr_ne]
  nlinarith

private theorem mul_choose_sub_one_sub_one {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    M * (M - 1).choose (k - 1) = k * M.choose k := by
  by_cases hkM : k ≤ M
  · have h := choose_sub_one_sub_one_div_choose (n := M) (z := k) (by omega) hkM
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte] at h
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchne : (M.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkM).ne'
    rw [div_eq_div_iff hchne hMne] at h
    have hR : ((M * (M - 1).choose (k - 1) : ℕ) : ℝ) = ((k * M.choose k : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  · rw [Nat.choose_eq_zero_of_lt (by omega : M - 1 < k - 1),
      Nat.choose_eq_zero_of_lt (by omega : M < k), mul_zero, mul_zero]

private theorem mul_choose_sub_one {M k : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) * ((M - 1).choose k : ℝ) = ((M : ℝ) - (k : ℝ)) * (M.choose k : ℝ) := by
  by_cases hkM : k ≤ M
  · have h := choose_sub_one_div_choose (n := M) (z := k) (by omega) hkM
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchne : (M.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkM).ne'
    field_simp [hMne, hchne] at h
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : M - 1 < k),
      Nat.choose_eq_zero_of_lt (by omega : M < k)]
    simp

/-- Shared `J^*` reduction when `L₁` contributes `c * (b.choose R * R! * (f - 1 - R)!) / f!`. -/
private theorem sdiff_choose_fact_div_fact {f R b c : ℕ} (hRf : R ≤ f) (hc : c ≤ f - R) :
    ((c * (b.choose R * R.factorial * (f - 1 - R).factorial) : ℕ) : ℝ) / (f.factorial : ℝ) =
      ((b.choose R : ℝ) / (f.choose R : ℝ)) * ((c : ℝ) / ((f - R : ℕ) : ℝ)) := by
  by_cases hc0 : c = 0
  · simp [hc0]
  · have hfR : 1 ≤ f - R := by omega
    have hfac := choose_mul_fact_div_fact (n := f) (r := R) (b := b) hRf
    have hfac_sub : (f - R).factorial = (f - R) * (f - 1 - R).factorial := by
      have h1 : f - R = (f - 1 - R) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    have hfR_ne : ((f - R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : ((f - R : ℕ) : ℝ) *
        (((b.choose R * R.factorial * (f - 1 - R).factorial : ℕ) : ℝ) / (f.factorial : ℝ)) =
        (b.choose R : ℝ) / (f.choose R : ℝ) := by
      rw [← hfac]
      have hnat : (f - R) * (b.choose R * R.factorial * (f - 1 - R).factorial) =
          b.choose R * R.factorial * (f - R).factorial := by rw [hfac_sub]; ring
      have hR : ((f - R : ℕ) : ℝ) * ((b.choose R * R.factorial * (f - 1 - R).factorial : ℕ) : ℝ) =
          ((b.choose R * R.factorial * (f - R).factorial : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [← mul_div_assoc, hR]
    have hdiv : ((b.choose R * R.factorial * (f - 1 - R).factorial : ℕ) : ℝ) / (f.factorial : ℝ) =
        ((b.choose R : ℝ) / (f.choose R : ℝ)) / ((f - R : ℕ) : ℝ) := by
      rw [eq_div_iff hfR_ne, mul_comm]; exact hstep
    calc
      ((c * (b.choose R * R.factorial * (f - 1 - R).factorial) : ℕ) : ℝ) / (f.factorial : ℝ)
        = (c : ℝ) * (((b.choose R * R.factorial * (f - 1 - R).factorial : ℕ) : ℝ) /
            (f.factorial : ℝ)) := by push_cast; ring
      _ = (c : ℝ) * (((b.choose R : ℝ) / (f.choose R : ℝ)) / ((f - R : ℕ) : ℝ)) := by rw [hdiv]
      _ = ((b.choose R : ℝ) / (f.choose R : ℝ)) * ((c : ℝ) / ((f - R : ℕ) : ℝ)) := by ring

/-- Shifted `J^*` reduction when `L₁` contributes
`c * (b.choose (R-1) * (R-1)! * (f-1-R)!) / f!`. -/
private theorem sdiff_choose_sub_one_fact_div_fact {f R b c : ℕ}
    (hR1 : 1 ≤ R) (hRf : R ≤ f) (hc : c ≤ f - R) :
    ((c * (b.choose (R - 1) * (R - 1).factorial * (f - 1 - R).factorial) : ℕ) : ℝ) /
        (f.factorial : ℝ) =
      (1 / (R : ℝ)) * ((b.choose (R - 1) : ℝ) / (f.choose R : ℝ)) *
        ((c : ℝ) / ((f - R : ℕ) : ℝ)) := by
  by_cases hc0 : c = 0
  · simp [hc0]
  · have hfR : 1 ≤ f - R := by omega
    have hfac := choose_sub_one_mul_fact_div_fact (n := f) (r := R) (b := b) hR1 hRf
    have hfac_sub : (f - R).factorial = (f - R) * (f - 1 - R).factorial := by
      have h1 : f - R = (f - 1 - R) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    have hfR_ne : ((f - R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : ((f - R : ℕ) : ℝ) *
        (((b.choose (R - 1) * (R - 1).factorial * (f - 1 - R).factorial : ℕ) : ℝ) /
          (f.factorial : ℝ)) =
        (1 / (R : ℝ)) * ((b.choose (R - 1) : ℝ) / (f.choose R : ℝ)) := by
      rw [← hfac]
      have hnat : (f - R) * (b.choose (R - 1) * (R - 1).factorial * (f - 1 - R).factorial) =
          b.choose (R - 1) * (R - 1).factorial * (f - R).factorial := by rw [hfac_sub]; ring
      have hR : ((f - R : ℕ) : ℝ) *
          ((b.choose (R - 1) * (R - 1).factorial * (f - 1 - R).factorial : ℕ) : ℝ) =
          ((b.choose (R - 1) * (R - 1).factorial * (f - R).factorial : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [← mul_div_assoc, hR]
    have hdiv : ((b.choose (R - 1) * (R - 1).factorial * (f - 1 - R).factorial : ℕ) : ℝ) /
        (f.factorial : ℝ) =
        ((1 / (R : ℝ)) * ((b.choose (R - 1) : ℝ) / (f.choose R : ℝ))) / ((f - R : ℕ) : ℝ) := by
      rw [eq_div_iff hfR_ne, mul_comm]; exact hstep
    calc
      ((c * (b.choose (R - 1) * (R - 1).factorial * (f - 1 - R).factorial) : ℕ) : ℝ) /
          (f.factorial : ℝ)
        = (c : ℝ) * (((b.choose (R - 1) * (R - 1).factorial * (f - 1 - R).factorial : ℕ) : ℝ) /
            (f.factorial : ℝ)) := by push_cast; ring
      _ = (c : ℝ) * (((1 / (R : ℝ)) * ((b.choose (R - 1) : ℝ) / (f.choose R : ℝ))) /
            ((f - R : ℕ) : ℝ)) := by rw [hdiv]
      _ = (1 / (R : ℝ)) * ((b.choose (R - 1) : ℝ) / (f.choose R : ℝ)) *
            ((c : ℝ) / ((f - R : ℕ) : ℝ)) := by ring

end AlgebraHelpers

section FiberBijection

variable {D : ℕ}

/-- Splitting `Fib(C) = {π | mBackCompl v w k π = C}` into independent bijections
`(B3 ≃ C*) × (B12 ≃ (C*)ᶜ)`. -/
private noncomputable def fiberEquiv (v w : Fin D → Bool) (k : ℕ) (C : Finset (Fin D)) :
    {π : Equiv.Perm (Fin D) // mBackCompl v w k π = C} ≃
      ({t : Fin D // t ∈ locSet v w .dash} ≃
        {m : Fin D // m ∈ C.map (circShift D k).toEmbedding}) ×
      ({t : Fin D // t ∉ locSet v w .dash} ≃
        {m : Fin D // m ∉ C.map (circShift D k).toEmbedding}) :=
  { toFun := fun ⟨π, hπ⟩ ↦
      have hmap : (locSet v w .dash).map π.toEmbedding = C.map (circShift D k).toEmbedding :=
        (mBackCompl_eq_iff v w k π C).mp hπ
      ( { toFun := fun ⟨t, ht⟩ ↦
            ⟨π t, by rw [← hmap]; exact Finset.mem_map.mpr ⟨t, ht, rfl⟩⟩
          invFun := fun ⟨m, hm⟩ ↦
            ⟨π.symm m, by
              have hm' : m ∈ (locSet v w .dash).map π.toEmbedding := by rwa [hmap]
              obtain ⟨t, ht, htm⟩ := Finset.mem_map.mp hm'
              have : π.symm m = t := by
                simpa [Equiv.toEmbedding_apply] using (congrArg π.symm htm).symm
              rwa [this]⟩
          left_inv := fun ⟨t, _⟩ ↦ by simp
          right_inv := fun ⟨m, _⟩ ↦ by simp },
        { toFun := fun ⟨t, ht⟩ ↦
            ⟨π t, fun hCs ↦ by
              have hm' : π t ∈ (locSet v w .dash).map π.toEmbedding := by rwa [hmap]
              obtain ⟨u, hu, hueq⟩ := Finset.mem_map.mp hm'
              exact ht (π.injective hueq ▸ hu)⟩
          invFun := fun ⟨m, hm⟩ ↦
            ⟨π.symm m, fun hB3 ↦
              hm (by rw [← hmap]; exact Finset.mem_map.mpr ⟨π.symm m, hB3, by simp⟩)⟩
          left_inv := fun ⟨t, _⟩ ↦ by simp
          right_inv := fun ⟨m, _⟩ ↦ by simp } )
    invFun := fun ⟨e₃, e₁₂⟩ ↦
      ⟨ (Equiv.sumCompl (· ∈ locSet v w .dash)).symm.trans
          ((Equiv.sumCongr e₃ e₁₂).trans
            (Equiv.sumCompl (· ∈ C.map (circShift D k).toEmbedding))),
        (mBackCompl_eq_iff v w k _ C).mpr (by
          ext m
          constructor
          · intro hm
            obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hm
            simp only [Equiv.toEmbedding_apply, Equiv.trans_apply,
              Equiv.sumCompl_symm_apply_of_pos ht, Equiv.sumCongr_apply, Sum.map_inl,
              Equiv.sumCompl_apply_inl]
            exact (e₃ ⟨t, ht⟩).2
          · intro hm
            refine Finset.mem_map.mpr ⟨(e₃.symm ⟨m, hm⟩).1, (e₃.symm ⟨m, hm⟩).2, ?_⟩
            simp only [Equiv.toEmbedding_apply, Equiv.trans_apply,
              Equiv.sumCompl_symm_apply_of_pos (e₃.symm ⟨m, hm⟩).2, Equiv.sumCongr_apply,
              Sum.map_inl, Equiv.sumCompl_apply_inl, Subtype.coe_eta, Equiv.apply_symm_apply]) ⟩
    left_inv := fun ⟨π, _⟩ ↦ by
      ext t
      by_cases ht : t ∈ locSet v w .dash <;> simp [ht]
    right_inv := fun ⟨e₃, e₁₂⟩ ↦
      Prod.ext (by ext ⟨t, ht⟩; simp) (by ext ⟨t, ht⟩; simp) }

/-- Master product-factorization lemma: any predicate on `Fib(C)` that splits into independent
conditions `P3` on `e₃ : B3 ≃ C*` and `P12` on `e₁₂ : B12 ≃ (C*)ᶜ` has cardinality equal to
`|{P3}| * |{P12}|`. -/
private theorem card_fiber_filter_eq_prod {v w : Fin D → Bool} {k : ℕ} {C : Finset (Fin D)}
    {P : Equiv.Perm (Fin D) → Prop} [DecidablePred P]
    {P3 : ({t : Fin D // t ∈ locSet v w .dash} ≃
      {m : Fin D // m ∈ C.map (circShift D k).toEmbedding}) → Prop} [DecidablePred P3]
    {P12 : ({t : Fin D // t ∉ locSet v w .dash} ≃
      {m : Fin D // m ∉ C.map (circShift D k).toEmbedding}) → Prop} [DecidablePred P12]
    (hiff : ∀ (π : Equiv.Perm (Fin D)) (hπ : mBackCompl v w k π = C),
      P π ↔ P3 (fiberEquiv v w k C ⟨π, hπ⟩).1 ∧ P12 (fiberEquiv v w k C ⟨π, hπ⟩).2) :
    ((Finset.univ.filter fun π ↦ mBackCompl v w k π = C).filter P).card =
      (Finset.univ.filter P3).card * (Finset.univ.filter P12).card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun π hπ ↦ fiberEquiv v w k C ⟨π, (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2⟩)
    ?_ ?_ ?_
  · intro π hπ
    obtain ⟨hfib, hP⟩ := Finset.mem_filter.mp hπ
    have hπC := (Finset.mem_filter.mp hfib).2
    have h312 := (hiff π hπC).mp hP
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h312.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h312.2⟩⟩
  · intro π₁ _ π₂ _ heq
    exact congrArg Subtype.val ((fiberEquiv v w k C).injective heq)
  · intro p hp
    rw [Finset.mem_product] at hp
    let πsub := (fiberEquiv v w k C).symm p
    have hfp : fiberEquiv v w k C πsub = p := Equiv.apply_symm_apply _ _
    refine ⟨πsub.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, πsub.2⟩,
      (hiff πsub.1 πsub.2).mpr ?_⟩, hfp⟩
    rw [hfp]
    exact ⟨(Finset.mem_filter.mp hp.1).2, (Finset.mem_filter.mp hp.2).2⟩

/-- Counting bijections `e : α ≃ β` sending `U` into `T` with `e.symm b₁ ∈ A` (`b₁ ∈ T`). -/
private theorem card_equiv_maps_subset_and_symm_mem_in_T {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β)
    (U A : Finset α) (T : Finset β) (b₁ : β) (hb₁ : b₁ ∈ T) :
    (Finset.univ.filter fun e : α ≃ β ↦ (∀ u ∈ U, e u ∈ T) ∧ e.symm b₁ ∈ A).card =
      (A ∩ U).card * ((T.card - 1).choose (U.card - 1) * (U.card - 1).factorial *
        (Fintype.card α - U.card).factorial) +
      (A \ U).card * ((T.card - 1).choose U.card * U.card.factorial *
        (Fintype.card α - 1 - U.card).factorial) := by
  classical
  let E := Finset.univ.filter fun e : α ≃ β ↦ (∀ u ∈ U, e u ∈ T) ∧ e.symm b₁ ∈ A
  let F : α → Finset (α ≃ β) := fun a ↦
    Finset.univ.filter fun e : α ≃ β ↦ e a = b₁ ∧ ∀ u ∈ U, e u ∈ T
  have hcover : E = A.biUnion F := by
    ext e
    simp only [E, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hUT, hbA⟩ ↦ ⟨e.symm b₁, hbA, by simp, hUT⟩,
      fun ⟨a, ha, hea, hUT⟩ ↦ ⟨hUT, by rw [← hea, Equiv.symm_apply_apply]; exact ha⟩⟩
  have hdisj : Set.PairwiseDisjoint (A : Set α) F := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (e.injective (h₁.1.trans h₂.1.symm))
  have hsplit : (A ∩ U) ∪ (A \ U) = A := by
    rw [Finset.union_comm]; exact Finset.sdiff_union_inter A U
  have hdisjA : Disjoint (A ∩ U) (A \ U) := (Finset.disjoint_sdiff_inter A U).symm
  have hpart1 : ∀ a ∈ A ∩ U,
      (F a).card = (T.card - 1).choose (U.card - 1) * (U.card - 1).factorial *
        (Fintype.card α - U.card).factorial := by
    intro a ha
    have haU : a ∈ U := (Finset.mem_inter.mp ha).2
    have hFeq : F a = Finset.univ.filter fun e : α ≃ β ↦
        e a = b₁ ∧ ∀ u ∈ U.erase a, e u ∈ T.erase b₁ := by
      ext e
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      refine ⟨fun ⟨hea, hUT⟩ ↦ ⟨hea, fun u ⟨hua, huU⟩ ↦ ⟨fun h ↦ hua (e.injective
        (h.trans hea.symm)), hUT u huU⟩⟩, fun ⟨hea, hUT⟩ ↦ ⟨hea, fun u huU ↦ ?_⟩⟩
      by_cases hua : u = a
      · subst hua; rwa [hea]
      · exact (hUT u ⟨hua, huU⟩).2
    rw [hFeq, card_equiv_fix_and_maps_subset hcard a b₁ (U.erase a) (T.erase b₁)
      (Finset.notMem_erase a U) (Finset.notMem_erase b₁ T),
      Finset.card_erase_of_mem hb₁, Finset.card_erase_of_mem haU]
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨a, haU⟩
    have hUle : U.card ≤ Fintype.card α := Finset.card_le_univ U
    have hsub : Fintype.card α - 1 - (U.card - 1) = Fintype.card α - U.card := by omega
    rw [hsub]
  have hpart2 : ∀ a ∈ A \ U,
      (F a).card = (T.card - 1).choose U.card * U.card.factorial *
        (Fintype.card α - 1 - U.card).factorial := by
    intro a ha
    have haU : a ∉ U := (Finset.mem_sdiff.mp ha).2
    have hFeq : F a = Finset.univ.filter fun e : α ≃ β ↦
        e a = b₁ ∧ ∀ u ∈ U, e u ∈ T.erase b₁ := by
      ext e
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun ⟨hea, hUT⟩ ↦ ⟨hea, fun u huU ↦ ⟨fun h ↦ haU (e.injective
        (h.trans hea.symm) ▸ huU), hUT u huU⟩⟩, fun ⟨hea, hUT⟩ ↦ ⟨hea, fun u huU ↦ (hUT u huU).2⟩⟩
    rw [hFeq, card_equiv_fix_and_maps_subset hcard a b₁ U (T.erase b₁) haU
      (Finset.notMem_erase b₁ T), Finset.card_erase_of_mem hb₁]
  change E.card = _
  rw [hcover, Finset.card_biUnion hdisj]
  have hsum : ∑ a ∈ A, (F a).card = ∑ a ∈ A ∩ U, (F a).card + ∑ a ∈ A \ U, (F a).card := by
    rw [← Finset.sum_union hdisjA, hsplit]
  rw [hsum, Finset.sum_congr rfl hpart1, Finset.sum_congr rfl hpart2,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]

/-- Counting bijections `e : α ≃ β` sending `U` into `T` with `e.symm b₁ ∈ A` (`b₁ ∉ T`). -/
private theorem card_equiv_maps_subset_and_symm_mem_notMem_T {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β)
    (U A : Finset α) (T : Finset β) (b₁ : β) (hb₁ : b₁ ∉ T) :
    (Finset.univ.filter fun e : α ≃ β ↦ (∀ u ∈ U, e u ∈ T) ∧ e.symm b₁ ∈ A).card =
      (A \ U).card * (T.card.choose U.card * U.card.factorial *
        (Fintype.card α - 1 - U.card).factorial) := by
  classical
  let E := Finset.univ.filter fun e : α ≃ β ↦ (∀ u ∈ U, e u ∈ T) ∧ e.symm b₁ ∈ A
  let F : α → Finset (α ≃ β) := fun a ↦
    Finset.univ.filter fun e : α ≃ β ↦ e a = b₁ ∧ ∀ u ∈ U, e u ∈ T
  have hcover : E = (A \ U).biUnion F := by
    ext e
    simp only [E, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_sdiff]
    exact ⟨fun ⟨hUT, hbA⟩ ↦ ⟨e.symm b₁, ⟨hbA, fun hU ↦ hb₁ (by simpa using hUT (e.symm b₁) hU)⟩,
      by simp, hUT⟩,
      fun ⟨a, ⟨ha, _⟩, hea, hUT⟩ ↦ ⟨hUT, by rw [← hea, Equiv.symm_apply_apply]; exact ha⟩⟩
  have hdisj : Set.PairwiseDisjoint ((A \ U : Finset α) : Set α) F := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (e.injective (h₁.1.trans h₂.1.symm))
  have hpart : ∀ a ∈ A \ U,
      (F a).card = T.card.choose U.card * U.card.factorial *
        (Fintype.card α - 1 - U.card).factorial := fun a ha ↦
    card_equiv_fix_and_maps_subset hcard a b₁ U T (Finset.mem_sdiff.mp ha).2 hb₁
  change E.card = _
  rw [hcover, Finset.card_biUnion hdisj, Finset.sum_congr rfl hpart, Finset.sum_const, smul_eq_mul]

/-- Reducing a fixed-point constraint `e a₀ = b₀` to bijections on `{a // a ≠ a₀} ≃ {b // b ≠ b₀}`
while preserving `U.erase a₀ ↦ T` and `e.symm b₁ ∈ A`. -/
private theorem card_equiv_fix_and_symm_mem_reduce {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a₀ : α) (b₀ b₁ : β) (U A : Finset α) (T : Finset β) (hb₀₁ : b₁ ≠ b₀) :
    (Finset.univ.filter fun e : α ≃ β ↦
        e a₀ = b₀ ∧ (∀ u ∈ U.erase a₀, e u ∈ T) ∧ e.symm b₁ ∈ A).card =
      (Finset.univ.filter fun e' : {a : α // a ≠ a₀} ≃ {b : β // b ≠ b₀} ↦
        (∀ u ∈ (U.erase a₀).subtype (· ≠ a₀), e' u ∈ T.subtype (· ≠ b₀)) ∧
        e'.symm ⟨b₁, hb₀₁⟩ ∈ (A.erase a₀).subtype (· ≠ a₀)).card := by
  classical
  refine Finset.card_bij'
    (fun e he ↦
      { toFun := fun ⟨a, ha⟩ ↦
          ⟨e a, fun h ↦ ha (e.injective (h.trans (Finset.mem_filter.mp he).2.1.symm))⟩
        invFun := fun ⟨b, hb⟩ ↦
          ⟨e.symm b, fun h ↦ hb (by rw [← (Finset.mem_filter.mp he).2.1, ← h,
            Equiv.apply_symm_apply])⟩
        left_inv := fun ⟨a, _⟩ ↦ by simp
        right_inv := fun ⟨b, _⟩ ↦ by simp })
    (fun e' _ ↦
      { toFun := fun a ↦ if ha : a = a₀ then b₀ else (e' ⟨a, ha⟩).1
        invFun := fun b ↦ if hb : b = b₀ then a₀ else (e'.symm ⟨b, hb⟩).1
        left_inv := fun a ↦ by
          by_cases ha : a = a₀
          · subst ha; simp
          · simp only [ha, ↓reduceDIte, (e' ⟨a, ha⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun b ↦ by
          by_cases hb : b = b₀
          · subst hb; simp
          · simp only [hb, ↓reduceDIte, (e'.symm ⟨b, hb⟩).2, Subtype.coe_eta,
              Equiv.apply_symm_apply] })
    ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨fun ⟨u, hu⟩ huU ↦ Finset.mem_subtype.mpr (he.2.1 u (Finset.mem_subtype.mp huU)), ?_⟩
    apply Finset.mem_subtype.mpr
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, he.2.2⟩
    have h' : e (e.symm b₁) = e a₀ := congrArg e h
    rw [Equiv.apply_symm_apply, he.1] at h'
    exact hb₀₁ h'
  · intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
    refine ⟨by simp, fun u hu ↦ ?_, ?_⟩
    · have hne : u ≠ a₀ := (Finset.mem_erase.mp hu).1
      simp only [Equiv.coe_fn_mk, hne, ↓reduceDIte]
      exact Finset.mem_subtype.mp (he'.1 ⟨u, hne⟩ (Finset.mem_subtype.mpr hu))
    · simp only [Equiv.coe_fn_symm_mk, hb₀₁, ↓reduceDIte]
      exact Finset.mem_of_mem_erase (Finset.mem_subtype.mp he'.2)
  · intro e he
    ext a
    by_cases ha : a = a₀
    · subst ha; simp [(Finset.mem_filter.mp he).2.1]
    · simp [ha]
  · intro e' _
    ext ⟨a, ha⟩; simp [ha]

end FiberBijection

section FixedComplementCounts

variable {D : ℕ}

private theorem set_counts_of_C {v w : Fin D → Bool} {k : ℕ} {j : Fin D}
    {C : Finset (Fin D)} :
    let z := countVecOfSet v w k j C
    let Cs := C.map (circShift D k).toEmbedding
    (Cs.filter fun m ↦ j < m).card = bZero z ∧
    ((Csᶜ).filter fun m ↦ j < m).card = D - (j.val + 1) - bZero z ∧
    (∀ q : LocType, (locSet v w q \ C).card = remCount v w z q) ∧
    (locSet v w .O ∩ C).card = commonCard v w - remCount v w z .O ∧
    ((support v ∪ support w) \ C).card = remCount v w z .O + remCount v w z .X ∧
    ((support v ∪ support w) ∩ C).card =
      unionCard v w - remCount v w z .O - remCount v w z .X := by
  intro z Cs
  have hC_plus : (C ∩ region k j .plus).card = bZero z := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset LocType)
        (fun q ↦ C ∩ cell v w k j (.plus, q)) := by
      intro q₁ _ q₂ _ hq
      dsimp only [Function.onFun]
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (pairwiseDisjoint_cell v w k j (Finset.mem_univ _) (Finset.mem_univ _) (by simp [hq]))
    have hunion : Finset.univ.biUnion (fun q ↦ C ∩ cell v w k j (.plus, q)) =
        C ∩ region k j .plus := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, mem_cell]
      exact ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨locVec v w i, h1, h2, rfl⟩⟩
    have h := Finset.card_biUnion hdisj
    rw [hunion] at h
    rw [bZero_eq]; exact h
  have hCs_plus : (Cs.filter fun m ↦ j < m).card = bZero z := by
    rw [← hC_plus]
    refine Finset.card_bij (fun m _ ↦ (circShift D k).symm m) ?_ ?_ ?_
    · intro m hm
      simp only [Cs, Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply] at hm
      obtain ⟨⟨i, hi, rfl⟩, hjm⟩ := hm
      simp [hi, hjm]
    · intro _ _ _ _ h; exact (circShift D k).symm.injective h
    · intro i hi
      simp only [Finset.mem_inter, mem_region_plus] at hi
      exact ⟨circShift D k i, by simp [Cs, hi.1, hi.2], by simp⟩
  have hCs_compl_plus : ((Csᶜ).filter fun m ↦ j < m).card = D - (j.val + 1) - bZero z := by
    have hdisj : Disjoint (Cs.filter fun m ↦ j < m) ((Csᶜ).filter fun m ↦ j < m) := by
      rw [Finset.disjoint_left]
      intro m h₁ h₂
      exact Finset.mem_compl.mp (Finset.mem_filter.mp h₂).1 (Finset.mem_filter.mp h₁).1
    have hunion : (Cs.filter fun m ↦ j < m) ∪ ((Csᶜ).filter fun m ↦ j < m) =
        Finset.univ.filter fun m : Fin D ↦ j < m := by
      ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
        true_and]; tauto
    have htot : (Finset.univ.filter fun m : Fin D ↦ j < m).card = D - (j.val + 1) := by
      rw [← card_region_plus k j]
      refine Finset.card_bij (fun m _ ↦ (circShift D k).symm m) ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; simp [hm]
      · intro _ _ _ _ h; exact (circShift D k).symm.injective h
      · intro i hi; rw [mem_region_plus] at hi; exact ⟨circShift D k i, by simp [hi], by simp⟩
    have hadd : (Cs.filter fun m ↦ j < m).card + ((Csᶜ).filter fun m ↦ j < m).card =
        D - (j.val + 1) := by rw [← Finset.card_union_of_disjoint hdisj, hunion, htot]
    rw [hCs_plus] at hadd; omega
  have hCq : ∀ q : LocType, (C ∩ locSet v w q).card = z (.minus, q) + z (.plus, q) := by
    intro q
    have hdisj : Disjoint (C ∩ cell v w k j (.minus, q)) (C ∩ cell v w k j (.plus, q)) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (pairwiseDisjoint_cell v w k j (Finset.mem_univ _) (Finset.mem_univ _) (by simp))
    have hunion : (C ∩ cell v w k j (.minus, q)) ∪ (C ∩ cell v w k j (.plus, q)) =
        C ∩ locSet v w q := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, mem_cell, mem_region_minus, mem_region_plus,
        mem_locSet]
      refine ⟨fun h ↦ by rcases h with (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ by rcases le_or_gt (circShift D k i) j with h | h
                          · exact Or.inl ⟨h1, h, h2⟩
                          · exact Or.inr ⟨h1, h, h2⟩⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]; rfl
  have hrem : ∀ q : LocType, (locSet v w q \ C).card = remCount v w z q := by
    intro q
    have hadd := Finset.card_sdiff_add_card_inter (locSet v w q) C
    rw [Finset.inter_comm, hCq q] at hadd; rw [remCount_eq]; omega
  have hO_inter : (locSet v w .O ∩ C).card = commonCard v w - remCount v w z .O := by
    have hadd := Finset.card_sdiff_add_card_inter (locSet v w .O) C
    rw [hrem .O, card_locSet_O] at hadd; omega
  have hU12_sdiff : ((support v ∪ support w) \ C).card =
      remCount v w z .O + remCount v w z .X := by
    rw [← locSet_O_union_X, Finset.union_sdiff_distrib,
      Finset.card_union_of_disjoint (Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
        (disjoint_locSet v w (by decide : LocType.O ≠ LocType.X))),
      hrem .O, hrem .X]
  have hU12_inter : ((support v ∪ support w) ∩ C).card =
      unionCard v w - remCount v w z .O - remCount v w z .X := by
    have hadd := Finset.card_sdiff_add_card_inter (support v ∪ support w) C
    rw [hU12_sdiff, ← unionCard_eq v w] at hadd; omega
  exact ⟨hCs_plus, hCs_compl_plus, hrem, hO_inter, hU12_sdiff, hU12_inter⟩

/-- Necessary membership condition on `i` and `j^#` for `collEvent v w k j i π` on `Fib(C)`. -/
private theorem collEvent_mem_cond_of_fib {v w : Fin D → Bool} {k : ℕ} {j i : Fin D}
    {C : Finset (Fin D)} {π : Equiv.Perm (Fin D)}
    (hπC : mBackCompl v w k π = C) (he : collEvent v w k j i π) :
    i ∉ C ∧ (if locVec v w i = .dash then (circShift D k).symm j ∈ C
      else (circShift D k).symm j ∉ C) := by
  have hi_nC : i ∉ C := by
    rw [← hπC, mem_mBackCompl]
    intro hd
    exact Finset.disjoint_left.mp
      (disjoint_locSet v w (by decide : LocType.O ≠ LocType.dash)) he.2.2 hd
  refine ⟨hi_nC, ?_⟩
  have hmap : (locSet v w .dash).map π.toEmbedding = C.map (circShift D k).toEmbedding :=
    (mBackCompl_eq_iff v w k π C).mp hπC
  have hj_mem : j ∈ C.map (circShift D k).toEmbedding ↔ (circShift D k).symm j ∈ C := by
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨t, ht, h⟩ ↦ by rw [(circShift D k).symm_apply_eq.mpr h.symm]; exact ht,
      fun h ↦ ⟨(circShift D k).symm j, h, by simp⟩⟩
  by_cases hq : locVec v w i = .dash
  · simp only [hq, ↓reduceIte]
    rw [← hj_mem, ← hmap, ← he.1]
    exact Finset.mem_map.mpr ⟨i, mem_locSet.mpr hq, rfl⟩
  · simp only [hq, ↓reduceIte]
    intro hmem
    have hjCs := hj_mem.mpr hmem
    rw [← hmap] at hjCs
    obtain ⟨u, hu, huj⟩ := Finset.mem_map.mp hjCs
    exact hq (mem_locSet.mp (π.injective (huj.trans he.1.symm) ▸ hu))

/-- Shorthand for the shifted complement set `C^* = C.map (circShift D k)`. -/
private abbrev shiftedSet (k : ℕ) (C : Finset (Fin D)) : Finset (Fin D) :=
  C.map (circShift D k).toEmbedding

/-- Shorthand for the subtype subset `U_3 = (B_3 \ C)` inside `{t // t ∈ B_3}`. -/
private abbrev fibU3 (v w : Fin D → Bool) (C : Finset (Fin D)) :
    Finset {t : Fin D // t ∈ locSet v w .dash} :=
  (locSet v w .dash \ C).subtype (· ∈ locSet v w .dash)

/-- Shorthand for the subtype target `T_3 = {m ∈ C^* | j < m}` inside `{m // m ∈ C^*}`. -/
private abbrev fibT3 (k : ℕ) (j : Fin D) (C : Finset (Fin D)) :
    Finset {m : Fin D // m ∈ shiftedSet k C} :=
  ((shiftedSet k C).filter fun m ↦ j < m).subtype (· ∈ shiftedSet k C)

/-- Shorthand for `U_{12} = (support v ∪ support w) \ C` inside `{t // t ∉ B_3}`. -/
private abbrev fibU12 (v w : Fin D → Bool) (C : Finset (Fin D)) :
    Finset {t : Fin D // t ∉ locSet v w .dash} :=
  ((support v ∪ support w) \ C).subtype (· ∉ locSet v w .dash)

/-- Shorthand for the subtype set `A_{12} = B_1` inside `{t // t ∉ B_3}`. -/
private abbrev fibA12 (v w : Fin D → Bool) :
    Finset {t : Fin D // t ∉ locSet v w .dash} :=
  (locSet v w .O).subtype (· ∉ locSet v w .dash)

/-- Shorthand for the subtype target `T_{12} = {m ∉ C^* | j < m}` inside `{m // m ∉ C^*}`. -/
private abbrev fibT12 (k : ℕ) (j : Fin D) (C : Finset (Fin D)) :
    Finset {m : Fin D // m ∉ shiftedSet k C} :=
  (((shiftedSet k C)ᶜ).filter fun m ↦ j < m).subtype (· ∉ shiftedSet k C)

/-- Shared subtype cardinality and membership setup for the fiber decomposition of `Fib(C)`. -/
private theorem fiber_subtype_setup {v w : Fin D → Bool} {k : ℕ} {j : Fin D}
    {C : Finset (Fin D)} (hC : C.card = D - unionCard v w) :
    let z := countVecOfSet v w k j C
    (∀ t : Fin D, t ∉ locSet v w .dash ↔ t ∈ support v ∪ support w) ∧
    Fintype.card {t : Fin D // t ∈ locSet v w .dash} = D - unionCard v w ∧
    Fintype.card {m : Fin D // m ∈ shiftedSet k C} = D - unionCard v w ∧
    Fintype.card {t : Fin D // t ∉ locSet v w .dash} = unionCard v w ∧
    Fintype.card {m : Fin D // m ∉ shiftedSet k C} = unionCard v w ∧
    (j ∈ shiftedSet k C ↔ (circShift D k).symm j ∈ C) ∧
    (fibU3 v w C).card = remCount v w z .dash ∧
    (fibT3 k j C).card = bZero z ∧
    (fibU12 v w C).card = remCount v w z .O + remCount v w z .X ∧
    (fibT12 k j C).card = D - (j.val + 1) - bZero z ∧
    (fibA12 v w ∩ fibU12 v w C).card = remCount v w z .O ∧
    (fibA12 v w \ fibU12 v w C).card = commonCard v w - remCount v w z .O ∧
    remCount v w z .dash ≤ D - unionCard v w ∧
    remCount v w z .O + remCount v w z .X ≤ unionCard v w ∧
    commonCard v w - remCount v w z .O ≤
      unionCard v w - (remCount v w z .O + remCount v w z .X) := by
  intro z
  have hB3_card : (locSet v w .dash).card = D - unionCard v w := card_locSet_dash v w
  have hCs_card : (shiftedSet k C).card = D - unionCard v w := by simp [shiftedSet, hC]
  have hB12_eq : ∀ t : Fin D, t ∉ locSet v w .dash ↔ t ∈ support v ∪ support w := fun t ↦ by
    cases hv : v t <;> cases hw : w t <;> simp [locSet_dash_eq, hv, hw]
  have hα3 : Fintype.card {t : Fin D // t ∈ locSet v w .dash} = D - unionCard v w := by
    rw [Fintype.card_coe, hB3_card]
  have hβ3 : Fintype.card {m : Fin D // m ∈ shiftedSet k C} = D - unionCard v w := by
    rw [Fintype.card_coe, hCs_card]
  have hα12 : Fintype.card {t : Fin D // t ∉ locSet v w .dash} = unionCard v w := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hB3_card, Fintype.card_fin]
    have := unionCard_le_dim v w; omega
  have hβ12 : Fintype.card {m : Fin D // m ∉ shiftedSet k C} = unionCard v w := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hCs_card, Fintype.card_fin]
    have := unionCard_le_dim v w; omega
  have hj_mem_Cs : j ∈ shiftedSet k C ↔ (circShift D k).symm j ∈ C := by
    simp only [shiftedSet, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨t, ht, h⟩ ↦ by rw [(circShift D k).symm_apply_eq.mpr h.symm]; exact ht,
      fun h ↦ ⟨(circShift D k).symm j, h, by simp⟩⟩
  obtain ⟨hCs_plus, hCs_compl_plus, hrem, hO_inter, hU12_sdiff, hU12_inter⟩ :=
    set_counts_of_C (v := v) (w := w) (k := k) (j := j) (C := C)
  have hU3c : (fibU3 v w C).card = remCount v w z .dash := by
    rw [fibU3, Finset.card_subtype, Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_sdiff.mp hx).1,
      hrem .dash]
  have hT3c : (fibT3 k j C).card = bZero z := by
    rw [fibT3, Finset.card_subtype,
      Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_filter.mp hx).1, hCs_plus]
  have hU12c : (fibU12 v w C).card = remCount v w z .O + remCount v w z .X := by
    rw [fibU12, Finset.card_subtype,
      Finset.filter_true_of_mem fun x hx ↦ (hB12_eq x).mpr (Finset.mem_sdiff.mp hx).1,
      hU12_sdiff]
  have hT12c : (fibT12 k j C).card = D - (j.val + 1) - bZero z := by
    rw [fibT12, Finset.card_subtype,
      Finset.filter_true_of_mem fun x hx ↦ Finset.mem_compl.mp (Finset.mem_filter.mp hx).1,
      hCs_compl_plus]
  have hAU12c : (fibA12 v w ∩ fibU12 v w C).card = remCount v w z .O := by
    have heq : fibA12 v w ∩ fibU12 v w C = (locSet v w .O \ C).subtype (· ∉ locSet v w .dash) := by
      ext ⟨t, ht⟩
      simp only [fibA12, fibU12, Finset.mem_inter, Finset.mem_subtype, Finset.mem_sdiff]
      exact ⟨fun ⟨hO, _, hnC⟩ ↦ ⟨hO, hnC⟩, fun ⟨hO, hnC⟩ ↦ ⟨hO, (hB12_eq t).mp ht, hnC⟩⟩
    rw [heq, Finset.card_subtype,
      Finset.filter_true_of_mem fun x hx ↦
        (hB12_eq x).mpr (Finset.mem_union_left _
          (Finset.mem_inter.mp (locSet_O_eq v w ▸ (Finset.mem_sdiff.mp hx).1)).1), hrem .O]
  have hAsU12c : (fibA12 v w \ fibU12 v w C).card = commonCard v w - remCount v w z .O := by
    have heq : fibA12 v w \ fibU12 v w C = (locSet v w .O ∩ C).subtype (· ∉ locSet v w .dash) := by
      ext ⟨t, ht⟩
      simp only [fibA12, fibU12, Finset.mem_sdiff, Finset.mem_subtype, Finset.mem_inter]
      exact ⟨fun ⟨hO, hn⟩ ↦ ⟨hO, by by_contra h; exact hn ⟨(hB12_eq t).mp ht, h⟩⟩,
        fun ⟨hO, hC'⟩ ↦ ⟨hO, fun h ↦ h.2 hC'⟩⟩
    rw [heq, Finset.card_subtype,
      Finset.filter_true_of_mem fun x hx ↦
        (hB12_eq x).mpr (Finset.mem_union_left _
          (Finset.mem_inter.mp (locSet_O_eq v w ▸ (Finset.mem_inter.mp hx).1)).1), hO_inter]
  have hr3_le : remCount v w z .dash ≤ D - unionCard v w := by
    rw [← hU3c, ← hα3]; exact Finset.card_le_univ _
  have hR_le : remCount v w z .O + remCount v w z .X ≤ unionCard v w := by
    rw [← hU12c, ← hα12]; exact Finset.card_le_univ _
  have hle_aR : commonCard v w - remCount v w z .O ≤
      unionCard v w - (remCount v w z .O + remCount v w z .X) := by
    have hsub : unionCard v w - remCount v w z .O - remCount v w z .X =
        unionCard v w - (remCount v w z .O + remCount v w z .X) := by omega
    rw [← hO_inter, ← hsub, ← hU12_inter]
    have hsubO : locSet v w .O ⊆ support v ∪ support w := by
      rw [locSet_O_eq]; exact Finset.inter_subset_union
    exact Finset.card_le_card (Finset.inter_subset_inter_right hsubO)
  exact ⟨hB12_eq, hα3, hβ3, hα12, hβ12, hj_mem_Cs, hU3c, hT3c, hU12c, hT12c,
    hAU12c, hAsU12c, hr3_le, hR_le, hle_aR⟩

/-- Product factorization of `collEvent` on `Fib(C)` when `i ∈ B3` (`q = .dash`). -/
private theorem collEvent_fib_prod_dash {v w : Fin D → Bool} {k : ℕ} {j i : Fin D}
    {C : Finset (Fin D)} (hB12_eq : ∀ t : Fin D, t ∉ locSet v w .dash ↔ t ∈ support v ∪ support w)
    (hiB3 : i ∈ locSet v w .dash) (hjCs : j ∈ shiftedSet k C)
    (histar_nCs : circShift D k i ∉ shiftedSet k C) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ mBackCompl v w k π = C).filter
        (collEvent v w k j i)).card =
      (Finset.univ.filter fun e₃ : {t : Fin D // t ∈ locSet v w .dash} ≃
          {m : Fin D // m ∈ shiftedSet k C} ↦
        e₃ ⟨i, hiB3⟩ = ⟨j, hjCs⟩ ∧ ∀ u ∈ (fibU3 v w C).erase ⟨i, hiB3⟩, e₃ u ∈ fibT3 k j C).card *
      (Finset.univ.filter fun e₁₂ : {t : Fin D // t ∉ locSet v w .dash} ≃
          {m : Fin D // m ∉ shiftedSet k C} ↦
        (∀ u ∈ fibU12 v w C, e₁₂ u ∈ fibT12 k j C) ∧
        e₁₂.symm ⟨circShift D k i, histar_nCs⟩ ∈ fibA12 v w).card := by
  classical
  let i' : {t : Fin D // t ∈ locSet v w .dash} := ⟨i, hiB3⟩
  let j' : {m : Fin D // m ∈ shiftedSet k C} := ⟨j, hjCs⟩
  let iStar' : {m : Fin D // m ∉ shiftedSet k C} := ⟨circShift D k i, histar_nCs⟩
  refine card_fiber_filter_eq_prod (v := v) (w := w) (k := k) (C := C)
    (P := collEvent v w k j i)
    (P3 := fun e₃ ↦ e₃ i' = j' ∧ ∀ u ∈ (fibU3 v w C).erase i', e₃ u ∈ fibT3 k j C)
    (P12 := fun e₁₂ ↦ (∀ u ∈ fibU12 v w C, e₁₂ u ∈ fibT12 k j C) ∧ e₁₂.symm iStar' ∈ fibA12 v w)
    (fun π hπC ↦ ?_)
  constructor
  · rintro ⟨hij, hmin, hiO⟩
    refine ⟨⟨by ext; simp [fiberEquiv, i', j', hij], fun ⟨u, huB3⟩ hu ↦ ?_⟩,
      ⟨fun ⟨u, hu⟩ huU ↦ ?_,
        by apply Finset.mem_subtype.mpr; simpa [fiberEquiv, iStar'] using hiO⟩⟩
    · have hu' := Finset.mem_erase.mp hu
      have hu_nC := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu'.2)).2
      have hlt : j < π u := lt_of_le_of_ne (hmin u (hπC.symm ▸ hu_nC))
        (fun h ↦ hu'.1 (Subtype.ext (π.injective (h.symm.trans hij.symm))))
      exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr
        ⟨((fiberEquiv v w k C ⟨π, hπC⟩).1 ⟨u, huB3⟩).2, by simpa [fiberEquiv] using hlt⟩)
    · have hu_nC := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp huU)).2
      have hlt : j < π u := lt_of_le_of_ne (hmin u (hπC.symm ▸ hu_nC))
        (fun h ↦ hu (π.injective (h.symm.trans hij.symm) ▸ hiB3))
      exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_compl.mpr ((fiberEquiv v w k C ⟨π, hπC⟩).2 ⟨u, hu⟩).2,
          by simpa [fiberEquiv] using hlt⟩)
  · rintro ⟨⟨he3i, he3u⟩, ⟨he12u, he12s⟩⟩
    have hij : π i = j := by simpa [fiberEquiv, i', j'] using congrArg Subtype.val he3i
    refine ⟨hij, fun t ht ↦ ?_, ?_⟩
    · have ht_nC : t ∉ C := hπC ▸ ht
      by_cases htB3 : t ∈ locSet v w .dash
      · by_cases hti : t = i
        · subst hti; exact le_of_eq hij.symm
        · have hmem : ⟨t, htB3⟩ ∈ (fibU3 v w C).erase i' :=
            Finset.mem_erase.mpr ⟨fun h ↦ hti (congrArg Subtype.val h),
              Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨htB3, ht_nC⟩)⟩
          have hlt := (Finset.mem_filter.mp (Finset.mem_subtype.mp (he3u _ hmem))).2
          exact le_of_lt (by simpa [fiberEquiv] using hlt)
      · have hmem : ⟨t, htB3⟩ ∈ fibU12 v w C :=
          Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨(hB12_eq t).mp htB3, ht_nC⟩)
        have hlt := (Finset.mem_filter.mp (Finset.mem_subtype.mp (he12u _ hmem))).2
        exact le_of_lt (by simpa [fiberEquiv] using hlt)
    · simpa [fiberEquiv, iStar'] using Finset.mem_subtype.mp he12s

/-- Product factorization of `collEvent` on `Fib(C)` when `i ∉ B3` (`q ≠ .dash`). -/
private theorem collEvent_fib_prod_nonDash {v w : Fin D → Bool} {k : ℕ} {j i : Fin D}
    {C : Finset (Fin D)} (hB12_eq : ∀ t : Fin D, t ∉ locSet v w .dash ↔ t ∈ support v ∪ support w)
    (hiB12 : i ∉ locSet v w .dash) (hj_nCs : j ∉ shiftedSet k C)
    (histar_nCs : circShift D k i ∉ shiftedSet k C) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ mBackCompl v w k π = C).filter
        (collEvent v w k j i)).card =
      (Finset.univ.filter fun e₃ : {t : Fin D // t ∈ locSet v w .dash} ≃
          {m : Fin D // m ∈ shiftedSet k C} ↦
        ∀ u ∈ fibU3 v w C, e₃ u ∈ fibT3 k j C).card *
      (Finset.univ.filter fun e₁₂ : {t : Fin D // t ∉ locSet v w .dash} ≃
          {m : Fin D // m ∉ shiftedSet k C} ↦
        e₁₂ ⟨i, hiB12⟩ = ⟨j, hj_nCs⟩ ∧
        (∀ u ∈ (fibU12 v w C).erase ⟨i, hiB12⟩, e₁₂ u ∈ fibT12 k j C) ∧
        e₁₂.symm ⟨circShift D k i, histar_nCs⟩ ∈ fibA12 v w).card := by
  classical
  let i' : {t : Fin D // t ∉ locSet v w .dash} := ⟨i, hiB12⟩
  let j' : {m : Fin D // m ∉ shiftedSet k C} := ⟨j, hj_nCs⟩
  let iStar' : {m : Fin D // m ∉ shiftedSet k C} := ⟨circShift D k i, histar_nCs⟩
  refine card_fiber_filter_eq_prod (v := v) (w := w) (k := k) (C := C)
    (P := collEvent v w k j i)
    (P3 := fun e₃ ↦ ∀ u ∈ fibU3 v w C, e₃ u ∈ fibT3 k j C)
    (P12 := fun e₁₂ ↦ e₁₂ i' = j' ∧ (∀ u ∈ (fibU12 v w C).erase i', e₁₂ u ∈ fibT12 k j C) ∧
      e₁₂.symm iStar' ∈ fibA12 v w)
    (fun π hπC ↦ ?_)
  constructor
  · rintro ⟨hij, hmin, hiO⟩
    refine ⟨fun ⟨u, huB3⟩ hu ↦ ?_, ⟨by ext; simp [fiberEquiv, i', j', hij],
      fun ⟨u, hu⟩ huU ↦ ?_,
        by apply Finset.mem_subtype.mpr; simpa [fiberEquiv, iStar'] using hiO⟩⟩
    · have hu_nC := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu)).2
      have hlt : j < π u := lt_of_le_of_ne (hmin u (hπC.symm ▸ hu_nC))
        (fun h ↦ hiB12 (π.injective (h.symm.trans hij.symm) ▸ huB3))
      exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr
        ⟨((fiberEquiv v w k C ⟨π, hπC⟩).1 ⟨u, huB3⟩).2, by simpa [fiberEquiv] using hlt⟩)
    · have hu' := Finset.mem_erase.mp huU
      have hu_nC := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu'.2)).2
      have hlt : j < π u := lt_of_le_of_ne (hmin u (hπC.symm ▸ hu_nC))
        (fun h ↦ hu'.1 (Subtype.ext (π.injective (h.symm.trans hij.symm))))
      exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_compl.mpr ((fiberEquiv v w k C ⟨π, hπC⟩).2 ⟨u, hu⟩).2,
          by simpa [fiberEquiv] using hlt⟩)
  · rintro ⟨he3u, ⟨he12i, he12u, he12s⟩⟩
    have hij : π i = j := by simpa [fiberEquiv, i', j'] using congrArg Subtype.val he12i
    refine ⟨hij, fun t ht ↦ ?_, ?_⟩
    · have ht_nC : t ∉ C := hπC ▸ ht
      by_cases htB3 : t ∈ locSet v w .dash
      · have hmem : ⟨t, htB3⟩ ∈ fibU3 v w C :=
          Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨htB3, ht_nC⟩)
        have hlt := (Finset.mem_filter.mp (Finset.mem_subtype.mp (he3u _ hmem))).2
        exact le_of_lt (by simpa [fiberEquiv] using hlt)
      · by_cases hti : t = i
        · subst hti; exact le_of_eq hij.symm
        · have hmem : ⟨t, htB3⟩ ∈ (fibU12 v w C).erase i' :=
            Finset.mem_erase.mpr ⟨fun h ↦ hti (congrArg Subtype.val h),
              Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨(hB12_eq t).mp htB3, ht_nC⟩)⟩
          have hlt := (Finset.mem_filter.mp (Finset.mem_subtype.mp (he12u _ hmem))).2
          exact le_of_lt (by simpa [fiberEquiv] using hlt)
    · simpa [fiberEquiv, iStar'] using Finset.mem_subtype.mp he12s

/-- Shared erased-subtype counts for the `q ≠ .dash` branches (`i ∉ B_3`, `j ∉ C^*`). -/
private theorem nonDash_erased_counts {v w : Fin D → Bool} {k : ℕ} {j i : Fin D}
    {C : Finset (Fin D)} (hC : C.card = D - unionCard v w)
    (hi_nC : i ∉ C) (hiB12 : i ∉ locSet v w .dash) (hj_nCs : j ∉ shiftedSet k C) :
    let z := countVecOfSet v w k j C
    let i' : {t : Fin D // t ∉ locSet v w .dash} := ⟨i, hiB12⟩
    let j' : {m : Fin D // m ∉ shiftedSet k C} := ⟨j, hj_nCs⟩
    i' ∈ fibU12 v w C ∧
    j' ∉ fibT12 k j C ∧
    1 ≤ remCount v w z .O + remCount v w z .X ∧
    (Finset.univ.filter fun e₃ : {t : Fin D // t ∈ locSet v w .dash} ≃
        {m : Fin D // m ∈ shiftedSet k C} ↦
      ∀ u ∈ fibU3 v w C, e₃ u ∈ fibT3 k j C).card =
      (bZero z).choose (remCount v w z .dash) * (remCount v w z .dash).factorial *
        (D - unionCard v w - remCount v w z .dash).factorial ∧
    Fintype.card {a : {t : Fin D // t ∉ locSet v w .dash} // a ≠ i'} = unionCard v w - 1 ∧
    Fintype.card {b : {m : Fin D // m ∉ shiftedSet k C} // b ≠ j'} = unionCard v w - 1 ∧
    (((fibU12 v w C).erase i').subtype (· ≠ i')).card =
      remCount v w z .O + remCount v w z .X - 1 ∧
    ((fibT12 k j C).subtype (· ≠ j')).card = D - (j.val + 1) - bZero z ∧
    (((fibA12 v w).erase i').subtype (· ≠ i') \
      ((fibU12 v w C).erase i').subtype (· ≠ i')).card =
      commonCard v w - remCount v w z .O := by
  intro z i' j'
  classical
  obtain ⟨hB12_eq, hα3, hβ3, hα12, hβ12, _, hU3c, hT3c, hU12c, hT12c,
    _, hAsU12c, _, _, _⟩ := fiber_subtype_setup (v := v) (w := w) (k := k) (j := j) hC
  have hi'_U12 : i' ∈ fibU12 v w C :=
    Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨(hB12_eq i).mp hiB12, hi_nC⟩)
  have hj'_nT12 : j' ∉ fibT12 k j C := by simp [fibT12, j']
  have hR_pos : 1 ≤ remCount v w z .O + remCount v w z .X := by
    rw [← hU12c]; exact Finset.card_pos.mpr ⟨i', hi'_U12⟩
  have hE3 := card_equiv_maps_subset (hα3.trans hβ3.symm) (fibU3 v w C) (fibT3 k j C)
  rw [hU3c, hT3c, hα3] at hE3
  have hα12' : Fintype.card {a : {t : Fin D // t ∉ locSet v w .dash} // a ≠ i'} =
      unionCard v w - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hα12]
  have hβ12' : Fintype.card {b : {m : Fin D // m ∉ shiftedSet k C} // b ≠ j'} =
      unionCard v w - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hβ12]
  have hU12'c : (((fibU12 v w C).erase i').subtype (· ≠ i')).card =
      remCount v w z .O + remCount v w z .X - 1 := by
    rw [Finset.card_subtype,
      Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_erase.mp hx).1,
      Finset.card_erase_of_mem hi'_U12, hU12c]
  have hT12'c : ((fibT12 k j C).subtype (· ≠ j')).card = D - (j.val + 1) - bZero z := by
    rw [Finset.card_subtype,
      Finset.filter_true_of_mem (p := (· ≠ j')) fun x hx (h : x = j') ↦ hj'_nT12 (h ▸ hx),
      hT12c]
  have hAsU'c : (((fibA12 v w).erase i').subtype (· ≠ i') \
      ((fibU12 v w C).erase i').subtype (· ≠ i')).card = commonCard v w - remCount v w z .O := by
    have heq : ((fibA12 v w).erase i').subtype (· ≠ i') \
        ((fibU12 v w C).erase i').subtype (· ≠ i') =
        (fibA12 v w \ fibU12 v w C).subtype (· ≠ i') := by
      ext ⟨x, hx⟩; simp [Finset.mem_erase, hx]
    rw [heq, Finset.card_subtype,
      Finset.filter_true_of_mem (p := (· ≠ i'))
        fun x hx (h : x = i') ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ hi'_U12), hAsU12c]
  exact ⟨hi'_U12, hj'_nT12, hR_pos, hE3, hα12', hβ12', hU12'c, hT12'c, hAsU'c⟩

/-- Exact conditional collision fraction given `C = mBackCompl v w k π` when `j < i^*`
(Appendix A, Cases 1a, 2a, 3a). -/
theorem prob_collEvent_given_C_lt {v w : Fin D → Bool}
    {k : ℕ} {j i : Fin D} (hji : j < circShift D k i)
    {C : Finset (Fin D)} (hC : C.card = D - unionCard v w) :
    (((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ mBackCompl v w k π = C).filter
        (collEvent v w k j i)).card : ℝ) /
        (((D - unionCard v w).factorial * (unionCard v w).factorial : ℕ) : ℝ) =
      if i ∉ C ∧ (if locVec v w i = .dash then (circShift D k).symm j ∈ C
          else (circShift D k).symm j ∉ C) then
        tildeP v w j (countVecOfSet v w k j C) (locVec v w i) *
          jBar v w j (countVecOfSet v w k j C) (locVec v w i)
      else 0 := by
  classical
  set q := locVec v w i
  set z := countVecOfSet v w k j C
  set fib := Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ mBackCompl v w k π = C
  obtain ⟨hB12_eq, hα3, hβ3, hα12, hβ12, hj_mem_Cs, hU3c, hT3c, hU12c, hT12c,
    hAU12c, hAsU12c, hr3_le, hR_le, hle_aR⟩ :=
    fiber_subtype_setup (v := v) (w := w) (k := k) (j := j) hC
  obtain ⟨_, _, hrem, _, _, _⟩ := set_counts_of_C (v := v) (w := w) (k := k) (j := j) (C := C)
  by_cases hcond : i ∉ C ∧ (if q = .dash then (circShift D k).symm j ∈ C
      else (circShift D k).symm j ∉ C)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hi_nC : i ∉ C := hcond.1
    have histar_nCs : circShift D k i ∉ shiftedSet k C := by simp [shiftedSet, hi_nC]
    let iStar' : {m : Fin D // m ∉ shiftedSet k C} := ⟨circShift D k i, histar_nCs⟩
    have hiStar'_T12 : iStar' ∈ fibT12 k j C := by simp [fibT12, iStar', shiftedSet, hi_nC, hji]
    set r₁ := remCount v w z .O
    set r₂ := remCount v w z .X
    set r₃ := remCount v w z .dash
    set M := D - (j.val + 1) - bZero z
    set f := unionCard v w
    set a := commonCard v w
    have hM_pos : 1 ≤ M := by rw [← hT12c]; exact Finset.card_pos.mpr ⟨iStar', hiStar'_T12⟩
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_eq : f - r₁ - r₂ = f - (r₁ + r₂) := by omega
    have hden12_ne : (f.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hchf_ne : (f.choose (r₁ + r₂) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hR_le).ne'
    by_cases hq : q = .dash
    · -- Case 3a
      have hiB3 : i ∈ locSet v w .dash := mem_locSet.mpr hq
      have hjCs : j ∈ shiftedSet k C := hj_mem_Cs.mpr (by simpa [hq] using hcond.2)
      let i' : {t : Fin D // t ∈ locSet v w .dash} := ⟨i, hiB3⟩
      let j' : {m : Fin D // m ∈ shiftedSet k C} := ⟨j, hjCs⟩
      have hi'_U3 : i' ∈ fibU3 v w C :=
        Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hiB3, hi_nC⟩)
      have hj'_nT3 : j' ∉ fibT3 k j C := by simp [fibT3, j']
      have hprod := collEvent_fib_prod_dash (j := j) hB12_eq hiB3 hjCs histar_nCs
      have hr3_pos : 1 ≤ r₃ := by rw [← hU3c]; exact Finset.card_pos.mpr ⟨i', hi'_U3⟩
      have hE3 := card_equiv_fix_and_maps_subset (hα3.trans hβ3.symm)
        i' j' ((fibU3 v w C).erase i') (fibT3 k j C) (Finset.notMem_erase i' _) hj'_nT3
      rw [Finset.card_erase_of_mem hi'_U3, hU3c, hT3c, hα3,
        show D - f - 1 - (r₃ - 1) = D - f - r₃ from by omega] at hE3
      have hE12 := card_equiv_maps_subset_and_symm_mem_in_T (hα12.trans hβ12.symm)
        (fibU12 v w C) (fibA12 v w) (fibT12 k j C) iStar' hiStar'_T12
      rw [hAU12c, hAsU12c, hU12c, hT12c, hα12] at hE12
      have hfrac3 :
          ((Finset.univ.filter fun e₃ : {t // t ∈ locSet v w .dash} ≃
              {m // m ∈ shiftedSet k C} ↦
            e₃ i' = j' ∧ ∀ u ∈ (fibU3 v w C).erase i', e₃ u ∈ fibT3 k j C).card : ℝ) /
              ((D - f).factorial : ℝ) =
          (1 / (r₃ : ℝ)) * (((bZero z).choose (r₃ - 1) : ℝ) / ((D - f).choose r₃ : ℝ)) := by
        rw [hE3]; exact choose_sub_one_mul_fact_div_fact hr3_pos hr3_le
      have hpart1 :
          ((r₁ * ((M - 1).choose (r₁ + r₂ - 1) * (r₁ + r₂ - 1).factorial *
              (f - (r₁ + r₂)).factorial) : ℕ) : ℝ) / (f.factorial : ℝ) =
            ((M.choose (r₁ + r₂) : ℝ) / (f.choose (r₁ + r₂) : ℝ)) * ((r₁ : ℝ) / (M : ℝ)) := by
        by_cases hr1 : r₁ = 0
        · simp [hr1]
        · have hR1 : 1 ≤ r₁ + r₂ := by omega
          have hchR : (M : ℝ) * ((M - 1).choose (r₁ + r₂ - 1) : ℝ) =
              ((r₁ + r₂ : ℕ) : ℝ) * (M.choose (r₁ + r₂) : ℝ) := by
            exact_mod_cast mul_choose_sub_one_sub_one hM_pos hR1
          have hfac := choose_sub_one_mul_fact_div_fact (b := M - 1) hR1 hR_le
          have hR_ne : ((r₁ + r₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc
            ((r₁ * ((M - 1).choose (r₁ + r₂ - 1) * (r₁ + r₂ - 1).factorial *
                (f - (r₁ + r₂)).factorial) : ℕ) : ℝ) / (f.factorial : ℝ)
              = (r₁ : ℝ) * ((((M - 1).choose (r₁ + r₂ - 1) * (r₁ + r₂ - 1).factorial *
                  (f - (r₁ + r₂)).factorial : ℕ) : ℝ) / (f.factorial : ℝ)) := by push_cast; ring
            _ = (r₁ : ℝ) * ((1 / ((r₁ + r₂ : ℕ) : ℝ)) *
                  (((M - 1).choose (r₁ + r₂ - 1) : ℝ) / (f.choose (r₁ + r₂) : ℝ))) := by rw [hfac]
            _ = ((M.choose (r₁ + r₂) : ℝ) / (f.choose (r₁ + r₂) : ℝ)) * ((r₁ : ℝ) / (M : ℝ)) := by
                field_simp [hR_ne, hchf_ne, hM_ne]; nlinarith
      have hpart2 :
          (((a - r₁) * ((M - 1).choose (r₁ + r₂) * (r₁ + r₂).factorial *
              (f - 1 - (r₁ + r₂)).factorial) : ℕ) : ℝ) / (f.factorial : ℝ) =
            ((M.choose (r₁ + r₂) : ℝ) / (f.choose (r₁ + r₂) : ℝ)) *
              (1 - ((r₁ + r₂ : ℕ) : ℝ) / (M : ℝ)) * jStar v w z := by
        rw [sdiff_choose_fact_div_fact hR_le hle_aR, jStar_eq, hsub_eq]
        have hchR := mul_choose_sub_one (k := r₁ + r₂) hM_pos
        have : ((M - 1).choose (r₁ + r₂) : ℝ) =
            (1 - ((r₁ + r₂ : ℕ) : ℝ) / (M : ℝ)) * (M.choose (r₁ + r₂) : ℝ) := by
          field_simp [hM_ne]; linarith
        rw [this]; ring
      rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hfrac3, hE12, Nat.cast_add,
        add_div, hpart1, hpart2, hq, tildeP_dash, jBar_dash]
      ring
    · -- Cases 1a & 2a
      have hiB12 : i ∉ locSet v w .dash := fun h ↦ hq (mem_locSet.mp h)
      have hj_nC : (circShift D k).symm j ∉ C := by simpa [hq] using hcond.2
      have hj_nCs : j ∉ shiftedSet k C := fun h ↦ hj_nC (hj_mem_Cs.mp h)
      obtain ⟨hi'_U12, hj'_nT12, hR_pos, hE3, hα12', hβ12', hU12'c, hT12'c, hAsU'c⟩ :=
        nonDash_erased_counts (j := j) hC hi_nC hiB12 hj_nCs
      let i' : {t : Fin D // t ∉ locSet v w .dash} := ⟨i, hiB12⟩
      let j' : {m : Fin D // m ∉ shiftedSet k C} := ⟨j, hj_nCs⟩
      have hprod := collEvent_fib_prod_nonDash (j := j) hB12_eq hiB12 hj_nCs histar_nCs
      have hiStar'_ne_j' : iStar' ≠ j' := fun h ↦ ne_of_gt hji (congrArg Subtype.val h)
      have hE12_red := card_equiv_fix_and_symm_mem_reduce i' j' iStar'
        (fibU12 v w C) (fibA12 v w) (fibT12 k j C) hiStar'_ne_j'
      rw [card_equiv_maps_subset_and_symm_mem_in_T (hα12'.trans hβ12'.symm) _ _ _ _
        (Finset.mem_subtype.mpr hiStar'_T12)] at hE12_red
      have hAU'c : (((fibA12 v w).erase i').subtype (· ≠ i') ∩
          ((fibU12 v w C).erase i').subtype (· ≠ i')).card = if q = .O then r₁ - 1 else r₁ := by
        have heq : ((fibA12 v w).erase i').subtype (· ≠ i') ∩
            ((fibU12 v w C).erase i').subtype (· ≠ i') =
            ((fibA12 v w ∩ fibU12 v w C).erase i').subtype (· ≠ i') := by
          ext ⟨x, hx⟩; simp [Finset.mem_erase, hx]
        rw [heq, Finset.card_subtype,
          Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_erase.mp hx).1]
        by_cases hqO : q = .O
        · simp only [hqO, ↓reduceIte]
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr
            ⟨Finset.mem_subtype.mpr (mem_locSet.mpr hqO), hi'_U12⟩), hAU12c]
        · simp only [hqO, ↓reduceIte]
          rw [Finset.erase_eq_of_notMem fun h ↦
            hqO (mem_locSet.mp (Finset.mem_subtype.mp (Finset.mem_inter.mp h).1)), hAU12c]
      have hR_pos' : 1 ≤ r₁ + r₂ := hR_pos
      rw [hAU'c, hAsU'c, hU12'c, hT12'c, hα12',
        show r₁ + r₂ - 1 - 1 = r₁ + r₂ - 2 from by omega,
        show f - 1 - (r₁ + r₂ - 1) = f - (r₁ + r₂) from by omega,
        show f - 1 - 1 - (r₁ + r₂ - 1) = f - 1 - (r₁ + r₂) from by omega] at hE12_red
      set c₁ : ℕ := if q = .O then r₁ - 1 else r₁
      have hfrac3 :
          ((Finset.univ.filter fun e₃ : {t // t ∈ locSet v w .dash} ≃
              {m // m ∈ shiftedSet k C} ↦
            ∀ u ∈ fibU3 v w C, e₃ u ∈ fibT3 k j C).card : ℝ) / ((D - f).factorial : ℝ) =
          ((bZero z).choose r₃ : ℝ) / ((D - f).choose r₃ : ℝ) := by
        rw [hE3]; exact choose_mul_fact_div_fact hr3_le
      have hpart1 :
          ((c₁ * ((M - 1).choose (r₁ + r₂ - 2) * (r₁ + r₂ - 2).factorial *
              (f - (r₁ + r₂)).factorial) : ℕ) : ℝ) / (f.factorial : ℝ) =
            (1 / ((r₁ + r₂ : ℕ) : ℝ)) *
              ((M.choose (r₁ + r₂ - 1) : ℝ) / (f.choose (r₁ + r₂) : ℝ)) *
              ((c₁ : ℝ) / (M : ℝ)) := by
        by_cases hc1 : c₁ = 0
        · simp [hc1]
        · have hR2 : 2 ≤ r₁ + r₂ := by
            dsimp only [c₁] at hc1
            cases hqv : q with
            | O => simp only [hqv, ↓reduceIte] at hc1; omega
            | X =>
              have hr2_pos : 1 ≤ r₂ := by
                change 1 ≤ remCount v w z .X
                rw [← hrem .X]
                exact Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨mem_locSet.mpr hqv, hi_nC⟩⟩
              simp only [hqv, reduceCtorEq, ↓reduceIte] at hc1; omega
            | dash => exact absurd hqv hq
          have hch := mul_choose_sub_one_sub_one (k := r₁ + r₂ - 1) hM_pos (by omega)
          rw [show r₁ + r₂ - 1 - 1 = r₁ + r₂ - 2 from by omega] at hch
          have hfac := choose_sub_one_mul_fact_div_fact (b := M) hR_pos hR_le
          have hR1fac : (r₁ + r₂ - 1).factorial = (r₁ + r₂ - 1) * (r₁ + r₂ - 2).factorial := by
            rw [show r₁ + r₂ - 1 = (r₁ + r₂ - 2) + 1 from by omega, Nat.factorial_succ]
          have hnat : M * (c₁ * ((M - 1).choose (r₁ + r₂ - 2) * (r₁ + r₂ - 2).factorial *
              (f - (r₁ + r₂)).factorial)) =
              c₁ * (M.choose (r₁ + r₂ - 1) * (r₁ + r₂ - 1).factorial *
                (f - (r₁ + r₂)).factorial) := by
            rw [hR1fac]
            calc
              M * (c₁ * ((M - 1).choose (r₁ + r₂ - 2) * (r₁ + r₂ - 2).factorial *
                  (f - (r₁ + r₂)).factorial))
                = c₁ * ((M * (M - 1).choose (r₁ + r₂ - 2)) * (r₁ + r₂ - 2).factorial *
                    (f - (r₁ + r₂)).factorial) := by ring
              _ = c₁ * (((r₁ + r₂ - 1) * M.choose (r₁ + r₂ - 1)) * (r₁ + r₂ - 2).factorial *
                    (f - (r₁ + r₂)).factorial) := by rw [hch]
              _ = c₁ * (M.choose (r₁ + r₂ - 1) * ((r₁ + r₂ - 1) * (r₁ + r₂ - 2).factorial) *
                    (f - (r₁ + r₂)).factorial) := by ring
          have hnatR : (M : ℝ) * ((c₁ * ((M - 1).choose (r₁ + r₂ - 2) * (r₁ + r₂ - 2).factorial *
              (f - (r₁ + r₂)).factorial) : ℕ) : ℝ) =
              (c₁ : ℝ) * ((M.choose (r₁ + r₂ - 1) * (r₁ + r₂ - 1).factorial *
                (f - (r₁ + r₂)).factorial : ℕ) : ℝ) := by exact_mod_cast hnat
          have hstep :
              ((c₁ * ((M - 1).choose (r₁ + r₂ - 2) * (r₁ + r₂ - 2).factorial *
                  (f - (r₁ + r₂)).factorial) : ℕ) : ℝ) / (f.factorial : ℝ) =
                ((c₁ : ℝ) / (M : ℝ)) *
                  (((M.choose (r₁ + r₂ - 1) * (r₁ + r₂ - 1).factorial *
                    (f - (r₁ + r₂)).factorial : ℕ) : ℝ) / (f.factorial : ℝ)) := by
            field_simp [hM_ne, hden12_ne]; linarith
          rw [hstep, hfac]; ring
      have hpart2 :
          (((a - r₁) * ((M - 1).choose (r₁ + r₂ - 1) * (r₁ + r₂ - 1).factorial *
              (f - 1 - (r₁ + r₂)).factorial) : ℕ) : ℝ) / (f.factorial : ℝ) =
            (1 / ((r₁ + r₂ : ℕ) : ℝ)) *
              ((M.choose (r₁ + r₂ - 1) : ℝ) / (f.choose (r₁ + r₂) : ℝ)) *
              (1 - ((r₁ + r₂ - 1 : ℕ) : ℝ) / (M : ℝ)) * jStar v w z := by
        rw [sdiff_choose_sub_one_fact_div_fact hR_pos hR_le hle_aR, jStar_eq, hsub_eq]
        have hchR := mul_choose_sub_one (k := r₁ + r₂ - 1) hM_pos
        have : ((M - 1).choose (r₁ + r₂ - 1) : ℝ) =
            (1 - ((r₁ + r₂ - 1 : ℕ) : ℝ) / (M : ℝ)) * (M.choose (r₁ + r₂ - 1) : ℝ) := by
          field_simp [hM_ne]; linarith
        rw [this]; ring
      rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hfrac3, hE12_red, Nat.cast_add,
        add_div, hpart1, hpart2]
      cases hqv : q with
      | dash => exact absurd hqv hq
      | O => rw [tildeP_O, jBar_O]; simp only [c₁, hqv, ↓reduceIte]; ring
      | X => rw [tildeP_X, tildeP_O, jBar_X]; simp only [c₁, hqv, reduceCtorEq, ↓reduceIte]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hemp : fib.filter (fun π ↦ collEvent v w k j i π) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
        hcond (collEvent_mem_cond_of_fib (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
          (Finset.mem_filter.mp hπ).2)
    simp [hemp]

/-- Exact conditional collision fraction given `C = mBackCompl v w k π` when `j = i^*`
(Appendix A, Cases 1b, 2b, 3b). -/
theorem prob_collEvent_given_C_eq {v w : Fin D → Bool}
    {k : ℕ} {j i : Fin D} (hji : j = circShift D k i)
    {C : Finset (Fin D)} (hC : C.card = D - unionCard v w) :
    (((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ mBackCompl v w k π = C).filter
        (collEvent v w k j i)).card : ℝ) /
        (((D - unionCard v w).factorial * (unionCard v w).factorial : ℕ) : ℝ) =
      if locVec v w i = .O ∧ i ∉ C then tildeP v w j (countVecOfSet v w k j C) .O else 0 := by
  classical
  set q := locVec v w i
  set z := countVecOfSet v w k j C
  set fib := Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ mBackCompl v w k π = C
  obtain ⟨hB12_eq, hα3, hβ3, hα12, hβ12, _, hU3c, hT3c, hU12c, hT12c,
    _, _, hr3_le, hR_le, _⟩ :=
    fiber_subtype_setup (v := v) (w := w) (k := k) (j := j) hC
  by_cases hcond : q = .O ∧ i ∉ C
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hqO : q = .O := hcond.1
    have hi_nC : i ∉ C := hcond.2
    have hiB12 : i ∉ locSet v w .dash := fun h ↦ by
      have : q = .dash := mem_locSet.mp h; rw [hqO] at this; exact absurd this (by decide)
    have hj_nCs : j ∉ shiftedSet k C := by rw [hji]; simp [shiftedSet, hi_nC]
    obtain ⟨hi'_U12, hj'_nT12, hR_pos, hE3, _, _, _, _, _⟩ :=
      nonDash_erased_counts (j := j) hC hi_nC hiB12 hj_nCs
    let i' : {t : Fin D // t ∉ locSet v w .dash} := ⟨i, hiB12⟩
    let j' : {m : Fin D // m ∉ shiftedSet k C} := ⟨j, hj_nCs⟩
    have hprod := card_fiber_filter_eq_prod (v := v) (w := w) (k := k) (C := C)
      (P := collEvent v w k j i)
      (P3 := fun e₃ ↦ ∀ u ∈ fibU3 v w C, e₃ u ∈ fibT3 k j C)
      (P12 := fun e₁₂ ↦ e₁₂ i' = j' ∧ ∀ u ∈ (fibU12 v w C).erase i', e₁₂ u ∈ fibT12 k j C)
      (fun π hπC ↦ by
        constructor
        · rintro ⟨hij, hmin, _⟩
          refine ⟨fun ⟨u, huB3⟩ hu ↦ ?_, ⟨by ext; simp [fiberEquiv, i', j', hij],
            fun ⟨u, hu⟩ huU ↦ ?_⟩⟩
          · have hu_nC := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu)).2
            have hlt : j < π u := lt_of_le_of_ne (hmin u (hπC.symm ▸ hu_nC))
              (fun h ↦ hiB12 (π.injective (h.symm.trans hij.symm) ▸ huB3))
            exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr
              ⟨((fiberEquiv v w k C ⟨π, hπC⟩).1 ⟨u, huB3⟩).2, by simpa [fiberEquiv] using hlt⟩)
          · have hu' := Finset.mem_erase.mp huU
            have hu_nC := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu'.2)).2
            have hlt : j < π u := lt_of_le_of_ne (hmin u (hπC.symm ▸ hu_nC))
              (fun h ↦ hu'.1 (Subtype.ext (π.injective (h.symm.trans hij.symm))))
            exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_compl.mpr ((fiberEquiv v w k C ⟨π, hπC⟩).2 ⟨u, hu⟩).2,
                by simpa [fiberEquiv] using hlt⟩)
        · rintro ⟨he3u, ⟨he12i, he12u⟩⟩
          have hij : π i = j := by simpa [fiberEquiv, i', j'] using congrArg Subtype.val he12i
          refine ⟨hij, fun t ht ↦ ?_, ?_⟩
          · have ht_nC : t ∉ C := hπC ▸ ht
            by_cases htB3 : t ∈ locSet v w .dash
            · have hmem : ⟨t, htB3⟩ ∈ fibU3 v w C :=
                Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨htB3, ht_nC⟩)
              have hlt := (Finset.mem_filter.mp (Finset.mem_subtype.mp (he3u _ hmem))).2
              exact le_of_lt (by simpa [fiberEquiv] using hlt)
            · by_cases hti : t = i
              · subst hti; exact le_of_eq hij.symm
              · have hmem : ⟨t, htB3⟩ ∈ (fibU12 v w C).erase i' :=
                  Finset.mem_erase.mpr ⟨fun h ↦ hti (congrArg Subtype.val h),
                    Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨(hB12_eq t).mp htB3, ht_nC⟩)⟩
                have hlt := (Finset.mem_filter.mp (Finset.mem_subtype.mp (he12u _ hmem))).2
                exact le_of_lt (by simpa [fiberEquiv] using hlt)
          · rw [← hji, ← hij, Equiv.symm_apply_apply]; exact mem_locSet.mpr hqO)
    have hE12 := card_equiv_fix_and_maps_subset (hα12.trans hβ12.symm)
      i' j' ((fibU12 v w C).erase i') (fibT12 k j C) (Finset.notMem_erase i' _) hj'_nT12
    have hR_pos' : 1 ≤ remCount v w z .O + remCount v w z .X := hR_pos
    rw [Finset.card_erase_of_mem hi'_U12, hU12c, hT12c, hα12,
      show unionCard v w - 1 - (remCount v w z .O + remCount v w z .X - 1) =
        unionCard v w - (remCount v w z .O + remCount v w z .X) from by omega] at hE12
    rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hE3, hE12,
      choose_mul_fact_div_fact hr3_le, choose_sub_one_mul_fact_div_fact hR_pos hR_le, tildeP_O]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hemp : fib.filter (fun π ↦ collEvent v w k j i π) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      obtain ⟨hπfib, hij, _, hiO⟩ := Finset.mem_filter.mp hπ
      have hπC := (Finset.mem_filter.mp hπfib).2
      have hsymm : π.symm (circShift D k i) = i := by rw [← hji, ← hij, Equiv.symm_apply_apply]
      rw [hsymm, mem_locSet] at hiO
      exact hcond ⟨hiO, (collEvent_mem_cond_of_fib hπC (Finset.mem_filter.mp hπ).2).1⟩
    simp [hemp]

/-- Exact conditional collision fraction given `C = mBackCompl v w k π` when `j > i^*`
(Appendix A, Cases 1c, 2c, 3c). -/
theorem prob_collEvent_given_C_gt {v w : Fin D → Bool}
    {k : ℕ} {j i : Fin D} (hji : circShift D k i < j)
    {C : Finset (Fin D)} (hC : C.card = D - unionCard v w) :
    (((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ mBackCompl v w k π = C).filter
        (collEvent v w k j i)).card : ℝ) /
        (((D - unionCard v w).factorial * (unionCard v w).factorial : ℕ) : ℝ) =
      if i ∉ C ∧ (if locVec v w i = .dash then (circShift D k).symm j ∈ C
          else (circShift D k).symm j ∉ C) then
        tildeP v w j (countVecOfSet v w k j C) (locVec v w i) *
          jStar v w (countVecOfSet v w k j C)
      else 0 := by
  classical
  set q := locVec v w i
  set z := countVecOfSet v w k j C
  set fib := Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ mBackCompl v w k π = C
  obtain ⟨hB12_eq, hα3, hβ3, hα12, hβ12, hj_mem_Cs, hU3c, hT3c, hU12c, hT12c,
    _, hAsU12c, hr3_le, hR_le, hle_aR⟩ :=
    fiber_subtype_setup (v := v) (w := w) (k := k) (j := j) hC
  by_cases hcond : i ∉ C ∧ (if q = .dash then (circShift D k).symm j ∈ C
      else (circShift D k).symm j ∉ C)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hi_nC : i ∉ C := hcond.1
    have histar_nCs : circShift D k i ∉ shiftedSet k C := by simp [shiftedSet, hi_nC]
    let iStar' : {m : Fin D // m ∉ shiftedSet k C} := ⟨circShift D k i, histar_nCs⟩
    have hiStar'_nT12 : iStar' ∉ fibT12 k j C := by
      simp only [fibT12, iStar', Finset.mem_subtype, Finset.mem_filter, not_and]
      intro _; exact not_lt.mpr (le_of_lt hji)
    set r₁ := remCount v w z .O
    set r₂ := remCount v w z .X
    set r₃ := remCount v w z .dash
    set M := D - (j.val + 1) - bZero z
    set f := unionCard v w
    set a := commonCard v w
    have hsub_eq : f - r₁ - r₂ = f - (r₁ + r₂) := by omega
    by_cases hq : q = .dash
    · -- Case 3c
      have hiB3 : i ∈ locSet v w .dash := mem_locSet.mpr hq
      have hjCs : j ∈ shiftedSet k C := hj_mem_Cs.mpr (by simpa [hq] using hcond.2)
      let i' : {t : Fin D // t ∈ locSet v w .dash} := ⟨i, hiB3⟩
      let j' : {m : Fin D // m ∈ shiftedSet k C} := ⟨j, hjCs⟩
      have hi'_U3 : i' ∈ fibU3 v w C :=
        Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hiB3, hi_nC⟩)
      have hj'_nT3 : j' ∉ fibT3 k j C := by simp [fibT3, j']
      have hprod := collEvent_fib_prod_dash (j := j) hB12_eq hiB3 hjCs histar_nCs
      have hr3_pos : 1 ≤ r₃ := by rw [← hU3c]; exact Finset.card_pos.mpr ⟨i', hi'_U3⟩
      have hE3 := card_equiv_fix_and_maps_subset (hα3.trans hβ3.symm)
        i' j' ((fibU3 v w C).erase i') (fibT3 k j C) (Finset.notMem_erase i' _) hj'_nT3
      rw [Finset.card_erase_of_mem hi'_U3, hU3c, hT3c, hα3,
        show D - f - 1 - (r₃ - 1) = D - f - r₃ from by omega] at hE3
      have hE12 := card_equiv_maps_subset_and_symm_mem_notMem_T (hα12.trans hβ12.symm)
        (fibU12 v w C) (fibA12 v w) (fibT12 k j C) iStar' hiStar'_nT12
      rw [hAsU12c, hU12c, hT12c, hα12] at hE12
      rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hE3, hE12,
        choose_sub_one_mul_fact_div_fact hr3_pos hr3_le,
        sdiff_choose_fact_div_fact hR_le hle_aR, hq, tildeP_dash, jStar_eq, hsub_eq]
      ring
    · -- Cases 1c & 2c
      have hiB12 : i ∉ locSet v w .dash := fun h ↦ hq (mem_locSet.mp h)
      have hj_nC : (circShift D k).symm j ∉ C := by simpa [hq] using hcond.2
      have hj_nCs : j ∉ shiftedSet k C := fun h ↦ hj_nC (hj_mem_Cs.mp h)
      obtain ⟨_, _, hR_pos, hE3, hα12', hβ12', hU12'c, hT12'c, hAsU'c⟩ :=
        nonDash_erased_counts (j := j) hC hi_nC hiB12 hj_nCs
      let i' : {t : Fin D // t ∉ locSet v w .dash} := ⟨i, hiB12⟩
      let j' : {m : Fin D // m ∉ shiftedSet k C} := ⟨j, hj_nCs⟩
      have hiStar'_ne_j' : iStar' ≠ j' := fun h ↦ ne_of_lt hji (congrArg Subtype.val h)
      have hprod := collEvent_fib_prod_nonDash (j := j) hB12_eq hiB12 hj_nCs histar_nCs
      have hE12_red := card_equiv_fix_and_symm_mem_reduce i' j' iStar'
        (fibU12 v w C) (fibA12 v w) (fibT12 k j C) hiStar'_ne_j'
      rw [card_equiv_maps_subset_and_symm_mem_notMem_T (hα12'.trans hβ12'.symm) _ _ _ _
        (fun h ↦ hiStar'_nT12 (Finset.mem_subtype.mp h))] at hE12_red
      have hR_pos' : 1 ≤ r₁ + r₂ := hR_pos
      rw [hAsU'c, hU12'c, hT12'c, hα12',
        show f - 1 - 1 - (r₁ + r₂ - 1) = f - 1 - (r₁ + r₂) from by omega] at hE12_red
      rw [hprod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hE3, hE12_red,
        choose_mul_fact_div_fact hr3_le,
        sdiff_choose_sub_one_fact_div_fact hR_pos hR_le hle_aR, jStar_eq, hsub_eq]
      cases hqv : q with
      | dash => exact absurd hqv hq
      | O => rw [tildeP_O]; ring
      | X => rw [tildeP_X, tildeP_O]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hemp : fib.filter (fun π ↦ collEvent v w k j i π) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
        hcond (collEvent_mem_cond_of_fib (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
          (Finset.mem_filter.mp hπ).2)
    simp [hemp]

end FixedComplementCounts

end Papers.arxiv_2109_04595
