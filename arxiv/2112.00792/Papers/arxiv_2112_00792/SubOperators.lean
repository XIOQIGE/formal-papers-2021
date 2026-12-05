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

public import Papers.arxiv_2112_00792.BidetDefs

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Substitution Operators on Conjugate Semistandard Tableaux (CEP80)
-/
public section

namespace Papers.arxiv_2112_00792

section SubOperators

variable {n : ℕ}

/-- Single-row substitution operator `Sub_{i→j}`: if `i ∈ r` and `j ∉ r`, replace `i` with `j` and
sort in increasing order; otherwise leave `r` unchanged. -/
@[expose] def rowSub (i j : Fin n) (r : List (Fin n)) : List (Fin n) :=
  if i ∈ r ∧ j ∉ r then (r.map fun x => if x = i then j else x).mergeSort (· ≤ ·) else r

theorem rowSub_def (i j : Fin n) (r : List (Fin n)) :
    rowSub i j r =
      if i ∈ r ∧ j ∉ r then
        (r.map fun x => if x = i then j else x).mergeSort (· ≤ ·)
      else r := rfl

/-- Tableau substitution operator `Sub_{i→j}` applied row-by-row. -/
@[expose] def tabSub (i j : Fin n) (T : List (List (Fin n))) : List (List (Fin n)) :=
  T.map (rowSub i j)

theorem tabSub_def (i j : Fin n) (T : List (List (Fin n))) :
    tabSub i j T = T.map (rowSub i j) := rfl

/-- Number of rows of `T` changed by `Sub_{i→j}` (`h_i^j(T)`). -/
@[expose] def subCount (i j : Fin n) (T : List (List (Fin n))) : ℕ :=
  (T.filter fun r => decide (i ∈ r ∧ j ∉ r)).length

theorem subCount_def (i j : Fin n) (T : List (List (Fin n))) :
    subCount i j T = (T.filter fun r => decide (i ∈ r ∧ j ∉ r)).length := rfl

/-- The canonical tableau `K_σ` whose `k`-th row is `(0, 1, ..., σ_k - 1)` (0-indexed). -/
@[expose] def canonTableau (n : ℕ) (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ n) : List (List (Fin n)) :=
  σ.attach.map fun ⟨len, hmem⟩ =>
    (List.finRange len).map fun j => ⟨j.1, lt_of_lt_of_le j.2 (hσ len hmem)⟩

/-- The reverse canonical tableau `\overline{K}_σ` whose `k`-th row is
`(n - σ_k, n - σ_k + 1, ..., n - 1)` (0-indexed). -/
@[expose] def revCanonTableau (n : ℕ) (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ n) : List (List (Fin n)) :=
  σ.attach.map fun ⟨len, hmem⟩ =>
    (List.finRange len).map fun j => ⟨n - len + j.1, by have := hσ len hmem; omega⟩

theorem revCanonTableau_def (n : ℕ) (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ n) :
    revCanonTableau n σ hσ =
      σ.attach.map fun ⟨len, hmem⟩ =>
        (List.finRange len).map fun j => ⟨n - len + j.1, by have := hσ len hmem; omega⟩ := rfl

/-- The `CEP80` hypothesis for `(i, j)` on a row `r`: if `r` contains any `k ≤ i`, then `r`
contains every `x` with `i ≤ x < j`. -/
@[expose] def HasSubPropRow (i j : Fin n) (r : List (Fin n)) : Prop :=
  (∃ k ∈ r, k ≤ i) → ∀ x : Fin n, i ≤ x → x < j → x ∈ r

/-- The `CEP80` hypothesis for `(i, j)` on a tableau `T`. -/
@[expose] def HasSubProp (i j : Fin n) (T : List (List (Fin n))) : Prop :=
  ∀ r ∈ T, HasSubPropRow i j r

theorem length_rowSub (i j : Fin n) (r : List (Fin n)) : (rowSub i j r).length = r.length := by
  unfold rowSub
  split_ifs
  · exact (List.mergeSort_perm _ _).length_eq.trans (List.length_map _)
  · rfl

theorem tabShape_tabSub (i j : Fin n) (T : List (List (Fin n))) :
    tabShape (tabSub i j T) = tabShape T := by
  simp [tabShape_def, tabSub, List.map_map, Function.comp_def, length_rowSub]

theorem mem_rowSub_of_changed {i j : Fin n} {r : List (Fin n)} (hi : i ∈ r) (hj : j ∉ r)
    (x : Fin n) : x ∈ rowSub i j r ↔ (x = j ∨ (x ∈ r ∧ x ≠ i)) := by
  simp only [rowSub, hi, hj, not_false_eq_true, and_self, ↓reduceIte,
    (List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    split_ifs with hyi
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hyi⟩
  · rintro (rfl | ⟨hx, hxi⟩)
    · exact ⟨i, hi, by simp⟩
    · exact ⟨x, hx, by simp [hxi]⟩

theorem pairwise_lt_rowSub {i j : Fin n} {r : List (Fin n)} (hinc : r.Pairwise (· < ·)) :
    (rowSub i j r).Pairwise (· < ·) := by
  unfold rowSub
  split_ifs with h
  · refine pairwise_lt_mergeSort ?_
    have hnd : r.Nodup := hinc.imp ne_of_lt
    refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hEq
    split_ifs at hEq with hxi hyi
    · exact hxi.trans hyi.symm
    · exact absurd (hEq ▸ hy) h.2
    · exact absurd (hEq.symm ▸ hx) h.2
    · exact hEq
  · exact hinc

/-- Under `HasSubPropRow i j r` with `i < j`, if `i ∈ r` and `j ∉ r`, then `rowSub i j r` acts
entrywise by incrementing every entry in `[i, j - 1]` by `1` and leaving all other entries fixed! -/
theorem rowSub_getElem_of_changed {i j : Fin n} (hij : i < j) {r : List (Fin n)}
    (hinc : r.Pairwise (· < ·)) (hprop : HasSubPropRow i j r)
    (hi : i ∈ r) (hj : j ∉ r) (t : ℕ) (ht : t < r.length) :
    ((rowSub i j r)[t]'(by rw [length_rowSub]; exact ht) : ℕ) =
      if i ≤ r[t]'ht ∧ r[t]'ht < j then (r[t]'ht : ℕ) + 1 else (r[t]'ht : ℕ) := by
  -- Define `f : Fin n → Fin n` shifting `[i, j-1]` up by `1` and fixing everything else.
  let f : Fin n → Fin n := fun x =>
    if h : i ≤ x ∧ x < j then ⟨(x : ℕ) + 1, by have := j.isLt; omega⟩ else x
  -- Show `r.map f` is strictly increasing AND has the exact same elements as `rowSub i j r`!
  have hf_strict : ∀ x ∈ r, ∀ y ∈ r, x < y → f x < f y := by
    intro x hx y hy hxy
    simp only [f]
    split_ifs with h1 h2 h2
    · exact Fin.mk_lt_mk.2 (Nat.succ_lt_succ hxy)
    · have : ¬ (y < j) := fun hyj => h2 ⟨le_of_lt (lt_of_le_of_lt h1.1 hxy), hyj⟩
      have hge : j ≤ y := not_lt.1 this
      have hne : y ≠ j := fun hEq => hj (hEq ▸ hy)
      have hgt : j < y := lt_of_le_of_ne hge hne.symm
      change (x : ℕ) + 1 < (y : ℕ)
      have : (x : ℕ) < (j : ℕ) := h1.2
      have : (j : ℕ) < (y : ℕ) := hgt
      omega
    · change (x : ℕ) < (y : ℕ) + 1
      have : (x : ℕ) < (y : ℕ) := hxy
      omega
    · exact hxy
  have hmap_inc : (r.map f).Pairwise (· < ·) :=
    List.pairwise_map.2 (hinc.imp_of_mem fun hx hy hxy => hf_strict _ hx _ hy hxy)
  have hsub_inc : (rowSub i j r).Pairwise (· < ·) := pairwise_lt_rowSub hinc
  -- Show `r.map f` and `rowSub i j r` have identical membership, hence are equal!
  have hmem_eq : ∀ z : Fin n, z ∈ rowSub i j r ↔ z ∈ r.map f := by
    intro z
    rw [mem_rowSub_of_changed hi hj, List.mem_map]
    have hall_ij : ∀ x : Fin n, i ≤ x → x < j → x ∈ r := hprop ⟨i, hi, le_rfl⟩
    constructor
    · rintro (hzj | ⟨hz, hzi⟩)
      · rw [hzj]
        let x : Fin n := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
        have hxi : i ≤ x := by
          change (i : ℕ) ≤ (j : ℕ) - 1; have : (i : ℕ) < (j : ℕ) := hij; omega
        have hxj : x < j := by
          change (j : ℕ) - 1 < (j : ℕ); have : (i : ℕ) < (j : ℕ) := hij; omega
        refine ⟨x, hall_ij x hxi hxj, ?_⟩
        simp only [f, hxi, hxj, and_self, ↓reduceDIte]
        exact Fin.ext (by
          change (j : ℕ) - 1 + 1 = (j : ℕ); have : (i : ℕ) < (j : ℕ) := hij; omega)
      · by_cases hrange : i < z ∧ z < j
        · let x : Fin n := ⟨(z : ℕ) - 1, by have := z.isLt; omega⟩
          have hxi : i ≤ x := by
            change (i : ℕ) ≤ (z : ℕ) - 1; have : (i : ℕ) < (z : ℕ) := hrange.1; omega
          have hxj : x < j := by
            change (z : ℕ) - 1 < (j : ℕ); have : (z : ℕ) < (j : ℕ) := hrange.2; omega
          refine ⟨x, hall_ij x hxi hxj, ?_⟩
          simp only [f, hxi, hxj, and_self, ↓reduceDIte]
          exact Fin.ext (by
            change (z : ℕ) - 1 + 1 = (z : ℕ); have : (i : ℕ) < (z : ℕ) := hrange.1; omega)
        · refine ⟨z, hz, ?_⟩
          have hnot : ¬ (i ≤ z ∧ z < j) := fun h => hrange ⟨lt_of_le_of_ne h.1 hzi.symm, h.2⟩
          simp [f, hnot]
    · rintro ⟨x, hx, rfl⟩
      simp only [f]
      split_ifs with h1
      · by_cases htop : (x : ℕ) + 1 = (j : ℕ)
        · left; exact Fin.ext htop
        · right
          have hltj : (⟨(x : ℕ) + 1, by have := j.isLt; omega⟩ : Fin n) < j := by
            change (x : ℕ) + 1 < (j : ℕ); have := h1.2; omega
          have hgei : i ≤ (⟨(x : ℕ) + 1, by have := j.isLt; omega⟩ : Fin n) := by
            change (i : ℕ) ≤ (x : ℕ) + 1; have := h1.1; omega
          refine ⟨hall_ij _ hgei hltj, ?_⟩
          intro hEq
          have hval := congrArg Fin.val hEq
          dsimp at hval
          have : (i : ℕ) ≤ (x : ℕ) := h1.1
          omega
      · right
        refine ⟨hx, ?_⟩
        intro hEq
        subst hEq
        exact h1 ⟨le_rfl, hij⟩
  have hlist_eq : rowSub i j r = r.map f := by
    have hperm : (rowSub i j r).Perm (r.map f) :=
      (List.perm_ext_iff_of_nodup (hsub_inc.imp ne_of_lt) (hmap_inc.imp ne_of_lt)).2 hmem_eq
    exact hperm.eq_of_sortedLE
      (List.sortedLE_iff_pairwise.2 (hsub_inc.imp le_of_lt))
      (List.sortedLE_iff_pairwise.2 (hmap_inc.imp le_of_lt))
  have hget := congrArg (fun l : List (Fin n) => l[t]?) hlist_eq
  rw [List.getElem?_eq_getElem (by rw [length_rowSub]; exact ht),
    List.getElem?_eq_getElem (by simp [ht])] at hget
  have hval := congrArg Fin.val (Option.some.inj hget)
  simp only [List.getElem_map, f] at hval
  split_ifs at hval ⊢ <;> simpa using hval

/-- **Lemma `lem:S operator` (Part 1, `CEP80` Proposition 1.6).**
If `T` is conjugate semistandard and satisfies `HasSubProp i j T` with `i < j`, then `tabSub i j T`
is also conjugate semistandard. -/
theorem tabSub_isConjSemistandard {i j : Fin n} (hij : i < j)
    {T : List (List (Fin n))} (hcss : IsConjSemistandard T) (hprop : HasSubProp i j T) :
    IsConjSemistandard (tabSub i j T) := by
  refine ⟨by rw [tabShape_tabSub]; exact hcss.1, ?_, ?_⟩
  · intro r hr
    rcases List.mem_map.1 hr with ⟨r₀, hr₀, rfl⟩
    exact pairwise_lt_rowSub (hcss.2.1 r₀ hr₀)
  · intro i₁ i₂ h₁ h₂ hle c hc₁ hc₂
    simp only [tabSub, List.length_map] at h₁ h₂
    simp only [tabSub, List.getElem_map] at hc₁ hc₂ ⊢
    rw [length_rowSub] at hc₁ hc₂
    let r₁ := T[i₁]'h₁
    let r₂ := T[i₂]'h₂
    have hbase : r₁[c]'hc₁ ≤ r₂[c]'hc₂ := hcss.2.2 i₁ i₂ h₁ h₂ hle c hc₁ hc₂
    have hr₁_inc : r₁.Pairwise (· < ·) := hcss.2.1 r₁ (List.getElem_mem _)
    have hr₂_inc : r₂.Pairwise (· < ·) := hcss.2.1 r₂ (List.getElem_mem _)
    have hr₁_prop : HasSubPropRow i j r₁ := hprop r₁ (List.getElem_mem _)
    have hr₂_prop : HasSubPropRow i j r₂ := hprop r₂ (List.getElem_mem _)
    -- Note `rowSub i j r₂ [c] ≥ r₂[c]` always.
    have hr₂_ge :
        (r₂[c]'hc₂ : ℕ) ≤ ((rowSub i j r₂)[c]'(by rw [length_rowSub]; exact hc₂) : ℕ) := by
      by_cases hch₂ : i ∈ r₂ ∧ j ∉ r₂
      · rw [rowSub_getElem_of_changed hij hr₂_inc hr₂_prop hch₂.1 hch₂.2 c hc₂]
        split_ifs <;> omega
      · have hEq : rowSub i j r₂ = r₂ := by simp [rowSub, hch₂]
        simp [hEq]
    by_cases hch₁ : i ∈ r₁ ∧ j ∉ r₁
    · change ((rowSub i j r₁)[c]'(by rw [length_rowSub]; exact hc₁) : ℕ) ≤
        ((rowSub i j r₂)[c]'(by rw [length_rowSub]; exact hc₂) : ℕ)
      rw [rowSub_getElem_of_changed hij hr₁_inc hr₁_prop hch₁.1 hch₁.2 c hc₁]
      split_ifs with hc_in
      · by_cases hch₂ : i ∈ r₂ ∧ j ∉ r₂
        · rw [rowSub_getElem_of_changed hij hr₂_inc hr₂_prop hch₂.1 hch₂.2 c hc₂]
          split_ifs with hc₂_in
          · have : (r₁[c]'hc₁ : ℕ) ≤ (r₂[c]'hc₂ : ℕ) := hbase
            omega
          · have hnotlt : ¬ (r₂[c]'hc₂ < j) := fun hlt =>
              hc₂_in ⟨hc_in.1.trans hbase, hlt⟩
            have : (j : ℕ) ≤ (r₂[c]'hc₂ : ℕ) := not_lt.1 hnotlt
            have : (r₁[c]'hc₁ : ℕ) < (j : ℕ) := hc_in.2
            omega
        · -- `r₂` was NOT changed (`i ∉ r₂ ∨ j ∈ r₂`). We show `r₁[c] < r₂[c]`!
          suffices hstrict : (r₁[c]'hc₁ : ℕ) < (r₂[c]'hc₂ : ℕ) by omega
          by_contra hnotlt
          have hEq : r₁[c]'hc₁ = r₂[c]'hc₂ :=
            Fin.ext (by have : (r₁[c]'hc₁ : ℕ) ≤ (r₂[c]'hc₂ : ℕ) := hbase; omega)
          -- Can `r₂` contain `i`?
          by_cases hi₂ : i ∈ r₂
          · -- Then `j ∈ r₂` (since `¬ hch₂`).
            have hj₂ : j ∈ r₂ := by
              by_contra hnj; exact hch₂ ⟨hi₂, hnj⟩
            have hd_pos : 1 ≤ (j : ℕ) - (r₁[c]'hc₁ : ℕ) := by
              have : (r₁[c]'hc₁ : ℕ) < (j : ℕ) := hc_in.2; omega
            have hstep_r₂ : ∀ t : ℕ, t ≤ (j : ℕ) - (r₂[c]'hc₂ : ℕ) →
                ∃ (ht : c + t < r₂.length), (r₂[c + t]'ht : ℕ) = (r₂[c]'hc₂ : ℕ) + t := by
              intro t
              induction t with
              | zero => intro _; exact ⟨hc₂, by simp⟩
              | succ t iht =>
                intro htle
                rcases iht (by omega) with ⟨ht, hval⟩
                let nxt : Fin n := ⟨(r₂[c]'hc₂ : ℕ) + t + 1, by have := j.isLt; omega⟩
                have hnxt_mem : nxt ∈ r₂ := by
                  by_cases hlast : (r₂[c]'hc₂ : ℕ) + t + 1 = (j : ℕ)
                  · have : nxt = j := Fin.ext hlast
                    rw [this]; exact hj₂
                  · refine hr₂_prop ⟨i, hi₂, le_rfl⟩ nxt ?_ ?_
                    · change (i : ℕ) ≤ (r₂[c]'hc₂ : ℕ) + t + 1
                      have : (i : ℕ) ≤ (r₁[c]'hc₁ : ℕ) := hc_in.1
                      rw [hEq] at this; omega
                    · change (r₂[c]'hc₂ : ℕ) + t + 1 < (j : ℕ); omega
                rcases List.mem_iff_getElem.1 hnxt_mem with ⟨u, hu, huEq⟩
                have hu_gt : c + t < u := by
                  by_contra hle_u
                  push Not at hle_u
                  have : (r₂[u]'hu : ℕ) ≤ (r₂[c + t]'ht : ℕ) := by
                    rcases lt_or_eq_of_le hle_u with hlt | hEq'
                    · exact le_of_lt ((List.pairwise_iff_getElem.1 hr₂_inc) u (c + t) hu ht hlt)
                    · subst hEq'; exact le_rfl
                  have : (r₂[u]'hu : ℕ) = (r₂[c]'hc₂ : ℕ) + t + 1 := congrArg Fin.val huEq
                  omega
                have hcsucc : c + (t + 1) < r₂.length := by omega
                have hge1 : (r₂[c + t]'ht : ℕ) < (r₂[c + (t + 1)]'hcsucc : ℕ) :=
                  (List.pairwise_iff_getElem.1 hr₂_inc) (c + t) (c + (t + 1)) ht hcsucc (by omega)
                have hle1 : (r₂[c + (t + 1)]'hcsucc : ℕ) ≤ (r₂[u]'hu : ℕ) := by
                  rcases lt_or_eq_of_le (show c + (t + 1) ≤ u by omega) with hlt | hEq'
                  · exact le_of_lt ((List.pairwise_iff_getElem.1 hr₂_inc) _ u hcsucc hu hlt)
                  · subst hEq'; exact le_rfl
                have hu_val : (r₂[u]'hu : ℕ) = (r₂[c]'hc₂ : ℕ) + t + 1 := congrArg Fin.val huEq
                exact ⟨hcsucc, by omega⟩
            rcases hstep_r₂ ((j : ℕ) - (r₂[c]'hc₂ : ℕ)) le_rfl with ⟨hj_lt, hj_val⟩
            have hlen_ge : r₂.length ≤ r₁.length := by
              rcases lt_or_eq_of_le hle with hlt | rfl
              · have hpw := List.pairwise_iff_getElem.1 hcss.1.1
                simpa [tabShape_def, r₁, r₂] using hpw i₁ i₂ (by simpa [tabShape_def] using h₁)
                  (by simpa [tabShape_def] using h₂) hlt
              · exact le_rfl
            have hj_lt₁ : c + ((j : ℕ) - (r₂[c]'hc₂ : ℕ)) < r₁.length :=
              lt_of_lt_of_le hj_lt hlen_ge
            -- By strict monotonicity of `r₁`, `r₁[c + d] ≥ r₁[c] + d = j`!
            have hinc_step : ∀ (t : ℕ) (ht : c + t < r₁.length),
                (r₁[c]'hc₁ : ℕ) + t ≤ (r₁[c + t]'ht : ℕ) := by
              intro t
              induction t with
              | zero => intro _; simp
              | succ t iht =>
                intro ht
                have h1 := iht (by omega)
                have h2 : (r₁[c + t]'(by omega) : ℕ) < (r₁[c + (t + 1)]'ht : ℕ) :=
                  (List.pairwise_iff_getElem.1 hr₁_inc)
                    (c + t) (c + (t + 1)) (by omega) ht (by omega)
                omega
            have hlow := hinc_step ((j : ℕ) - (r₂[c]'hc₂ : ℕ)) hj_lt₁
            have hhigh : (r₁[c + ((j : ℕ) - (r₂[c]'hc₂ : ℕ))]'hj_lt₁ : ℕ) ≤
                (r₂[c + ((j : ℕ) - (r₂[c]'hc₂ : ℕ))]'hj_lt : ℕ) :=
              hcss.2.2 i₁ i₂ h₁ h₂ hle _ hj_lt₁ hj_lt
            have hEq_j : r₁[c + ((j : ℕ) - (r₂[c]'hc₂ : ℕ))]'hj_lt₁ = j := by
              apply Fin.ext
              have hrc_lt : (r₂[c]'hc₂ : ℕ) < (j : ℕ) := by rw [← hEq]; exact hc_in.2
              have : (r₁[c]'hc₁ : ℕ) = (r₂[c]'hc₂ : ℕ) := congrArg Fin.val hEq
              omega
            exact hch₁.2 (hEq_j ▸ List.getElem_mem hj_lt₁)
          · -- `i ∉ r₂`: then by `hr₂_prop`, `r₂` has NO element `≤ i`, so `r₂[0] ≥ i + 1`!
            have hr₂_gt_i : ∀ x ∈ r₂, i < x := by
              intro x hx
              by_contra hle_x
              exact hi₂ (hr₂_prop ⟨x, hx, not_lt.1 hle_x⟩ i le_rfl hij)
            -- And `r₂[c] ≥ r₂[0] + c ≥ (i + 1) + c`!
            have hr₂_lb : (i : ℕ) + 1 + c ≤ (r₂[c]'hc₂ : ℕ) := by
              have h0_lt : 0 < r₂.length := Nat.lt_of_le_of_lt (Nat.zero_le c) hc₂
              have h0 : (i : ℕ) + 1 ≤ (r₂[0]'h0_lt : ℕ) := by
                have := hr₂_gt_i (r₂[0]'h0_lt) (List.getElem_mem _)
                change (i : ℕ) < _; omega
              have hstep : ∀ (t : ℕ) (ht : t < r₂.length),
                  (r₂[0]'h0_lt : ℕ) + t ≤ (r₂[t]'ht : ℕ) := by
                intro t
                induction t with
                | zero => intro _; simp
                | succ t iht =>
                  intro ht
                  have h1 := iht (by omega)
                  have h2 : (r₂[t]'(by omega) : ℕ) < (r₂[t + 1]'ht : ℕ) :=
                    (List.pairwise_iff_getElem.1 hr₂_inc) t (t + 1) (by omega) ht (by omega)
                  omega
              have := hstep c hc₂
              omega
            -- `r₁` contains `{i, ..., r₁[c]}` consecutively, so `(r₁[c] : ℕ) ≤ i + c`!
            have hr₁_ub : (r₁[c]'hc₁ : ℕ) ≤ (i : ℕ) + c := by
              rcases List.mem_iff_getElem.1 hch₁.1 with ⟨p, hp, hpEq⟩
              have hp_le_c : p ≤ c := by
                by_contra hgt
                have := (List.pairwise_iff_getElem.1 hr₁_inc) c p hc₁ hp (not_le.1 hgt)
                rw [hpEq] at this
                exact not_lt_of_ge hc_in.1 this
              -- Show by induction on `t` that `r₁[p + t] = i + t` for `p + t ≤ c`!
              have hstep : ∀ t : ℕ, t ≤ (r₁[c]'hc₁ : ℕ) - (i : ℕ) →
                  ∃ (ht : p + t < r₁.length), (r₁[p + t]'ht : ℕ) = (i : ℕ) + t := by
                intro t
                induction t with
                | zero => intro _; exact ⟨hp, by simp [hpEq]⟩
                | succ t iht =>
                  intro htle
                  rcases iht (by omega) with ⟨ht, hval⟩
                  let nxt : Fin n := ⟨(i : ℕ) + t + 1, by have := j.isLt; have := hc_in.2; omega⟩
                  have hnxt_mem : nxt ∈ r₁ := hr₁_prop ⟨i, hch₁.1, le_rfl⟩ nxt
                    (by change (i : ℕ) ≤ (i : ℕ) + t + 1; omega)
                    (by
                      change (i : ℕ) + t + 1 < (j : ℕ)
                      have : (r₁[c]'hc₁ : ℕ) < (j : ℕ) := hc_in.2; omega)
                  rcases List.mem_iff_getElem.1 hnxt_mem with ⟨u, hu, huEq⟩
                  have hu_gt : p + t < u := by
                    by_contra hle_u
                    push Not at hle_u
                    have : (r₁[u]'hu : ℕ) ≤ (r₁[p + t]'ht : ℕ) := by
                      rcases lt_or_eq_of_le hle_u with hlt | hEq'
                      · exact le_of_lt ((List.pairwise_iff_getElem.1 hr₁_inc) u (p + t) hu ht hlt)
                      · subst hEq'; exact le_rfl
                    have : (r₁[u]'hu : ℕ) = (i : ℕ) + t + 1 := congrArg Fin.val huEq
                    omega
                  have hpsucc : p + (t + 1) < r₁.length := by omega
                  have hge1 : (r₁[p + t]'ht : ℕ) < (r₁[p + (t + 1)]'hpsucc : ℕ) :=
                    (List.pairwise_iff_getElem.1 hr₁_inc) (p + t) (p + (t + 1)) ht hpsucc (by omega)
                  have hle1 : (r₁[p + (t + 1)]'hpsucc : ℕ) ≤ (r₁[u]'hu : ℕ) := by
                    rcases lt_or_eq_of_le (show p + (t + 1) ≤ u by omega) with hlt | hEq'
                    · exact le_of_lt ((List.pairwise_iff_getElem.1 hr₁_inc) _ u hpsucc hu hlt)
                    · subst hEq'; exact le_rfl
                  have hu_val : (r₁[u]'hu : ℕ) = (i : ℕ) + t + 1 := congrArg Fin.val huEq
                  exact ⟨hpsucc, by omega⟩
              rcases hstep ((r₁[c]'hc₁ : ℕ) - (i : ℕ)) le_rfl with ⟨ht, hval⟩
              have hEq_idx : p + ((r₁[c]'hc₁ : ℕ) - (i : ℕ)) = c := by
                have hnd := List.nodup_iff_injective_getElem.1 (hr₁_inc.imp ne_of_lt)
                have hEqFin := hnd
                  (a₁ := ⟨p + ((r₁[c]'hc₁ : ℕ) - (i : ℕ)), ht⟩) (a₂ := ⟨c, hc₁⟩)
                  (Fin.ext (by dsimp; have : (i : ℕ) ≤ (r₁[c]'hc₁ : ℕ) := hc_in.1; omega))
                exact congrArg (fun x : Fin r₁.length => (x : ℕ)) hEqFin
              omega
            have : (r₁[c]'hc₁ : ℕ) = (r₂[c]'hc₂ : ℕ) := congrArg Fin.val hEq
            omega
      · have : (r₁[c]'hc₁ : ℕ) ≤ (r₂[c]'hc₂ : ℕ) := hbase
        omega
    · have hEq : rowSub i j r₁ = r₁ := by simp [rowSub, hch₁]
      change ((rowSub i j r₁)[c]'(by rw [length_rowSub]; exact hc₁) : ℕ) ≤
        ((rowSub i j r₂)[c]'(by rw [length_rowSub]; exact hc₂) : ℕ)
      simp only [hEq]
      exact (show (r₁[c]'hc₁ : ℕ) ≤ (r₂[c]'hc₂ : ℕ) from hbase).trans hr₂_ge

/-- **Lemma `lem:S operator` (Part 2, `CEP80` Proposition 1.6).**
If `T₁, T₂` are conjugate semistandard tableaux satisfying `HasSubProp i j` (`i < j`), then
`T₁ = T₂` whenever `tabSub i j T₁ = tabSub i j T₂` and `subCount i j T₁ = subCount i j T₂`. -/
theorem tabSub_injective {i j : Fin n} (hij : i < j)
    {T₁ T₂ : List (List (Fin n))}
    (hcss₁ : IsConjSemistandard T₁) (hcss₂ : IsConjSemistandard T₂)
    (hprop₁ : HasSubProp i j T₁) (hprop₂ : HasSubProp i j T₂)
    (hsub : tabSub i j T₁ = tabSub i j T₂)
    (hcnt : subCount i j T₁ = subCount i j T₂) :
    T₁ = T₂ := by
  have hlen : T₁.length = T₂.length := by
    have := congrArg List.length hsub
    simpa [tabSub] using this
  -- Key structural lemma: in any `T` with `hcss, hprop`, every changed row (`i ∈ r ∧ j ∉ r`)
  -- has `i ∉ rowSub i j r ∧ j ∈ rowSub i j r`, AND lies strictly before every unchanged row `r'`
  -- that satisfies `i ∉ r' ∧ j ∈ r'`!
  have horder : ∀ (T : List (List (Fin n))), IsConjSemistandard T → HasSubProp i j T →
      ∀ (a b : ℕ) (ha : a < T.length) (hb : b < T.length),
        (i ∉ T[a]'ha ∧ j ∈ T[a]'ha) → (i ∈ T[b]'hb ∧ j ∉ T[b]'hb) → b < a := by
    intro T hcss hprop a b ha hb hUa hCb
    by_contra hle
    push Not at hle
    have ha_pos : 0 < T[a].length :=
      hcss.1.2 _ (List.mem_map.2 ⟨T[a]'ha, List.getElem_mem ha, rfl⟩)
    have hb_pos : 0 < T[b].length :=
      hcss.1.2 _ (List.mem_map.2 ⟨T[b]'hb, List.getElem_mem hb, rfl⟩)
    -- `T[a]` has no element `≤ i` (else `i ∈ T[a]` by `hprop`), so `T[a][0] > i`.
    have ha0 : i < T[a][0]'ha_pos := by
      by_contra hle0
      exact hUa.1 (hprop _ (List.getElem_mem _) ⟨_, List.getElem_mem _, not_lt.1 hle0⟩ i le_rfl hij)
    -- `T[b]` contains `i`, so `T[b][0] ≤ i`.
    have hb0 : T[b][0]'hb_pos ≤ i := by
      rcases List.mem_iff_getElem.1 hCb.1 with ⟨u, hu, huEq⟩
      rcases Nat.eq_zero_or_pos u with rfl | hpos
      · exact le_of_eq huEq
      · exact le_of_lt (huEq ▸
          (List.pairwise_iff_getElem.1 (hcss.2.1 _ (List.getElem_mem _))) 0 u hb_pos hu hpos)
    have hcol := hcss.2.2 a b ha hb hle 0 ha_pos hb_pos
    exact not_lt_of_ge (hcol.trans hb0) ha0
  -- Helper: recovering `r` from `rowSub i j r` when changed (`rowSub j i (rowSub i j r) = r`).
  have hundo : ∀ (r : List (Fin n)), r.Pairwise (· < ·) → i ∈ r → j ∉ r →
      rowSub j i (rowSub i j r) = r := by
    intro r hinc hi hj
    have h1 : j ∈ rowSub i j r := (mem_rowSub_of_changed hi hj j).2 (Or.inl rfl)
    have h2 : i ∉ rowSub i j r := by
      rw [mem_rowSub_of_changed hi hj]
      rintro (hEq | ⟨_, hne⟩)
      · exact ne_of_lt hij hEq
      · exact hne rfl
    have hinc' : (rowSub j i (rowSub i j r)).Pairwise (· < ·) :=
      pairwise_lt_rowSub (pairwise_lt_rowSub hinc)
    have hmem : ∀ x, x ∈ rowSub j i (rowSub i j r) ↔ x ∈ r := by
      intro x
      rw [mem_rowSub_of_changed h1 h2, mem_rowSub_of_changed hi hj]
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · by_cases hxj : x = j
        · subst hxj; simp [hj, ne_of_gt hij]
        · simp [hxi, hxj]
    have hperm := (List.perm_ext_iff_of_nodup (hinc'.imp ne_of_lt) (hinc.imp ne_of_lt)).2 hmem
    exact hperm.eq_of_sortedLE
      (List.sortedLE_iff_pairwise.2 (hinc'.imp le_of_lt))
      (List.sortedLE_iff_pairwise.2 (hinc.imp le_of_lt))
  -- For any `a < T₁.length`, `T₁[a]` is changed iff `T₂[a]` is changed!
  let T' := tabSub i j T₁
  have hchanged_in_cand : ∀ (T : List (List (Fin n))) (a : ℕ) (ha : a < T.length),
      (i ∈ T[a]'ha ∧ j ∉ T[a]'ha) → (i ∉ rowSub i j (T[a]'ha) ∧ j ∈ rowSub i j (T[a]'ha)) := by
    intro T a ha ⟨hi, hj⟩
    refine ⟨?_, (mem_rowSub_of_changed hi hj j).2 (Or.inl rfl)⟩
    rw [mem_rowSub_of_changed hi hj]
    rintro (hEq | ⟨_, hne⟩)
    · exact ne_of_lt hij hEq
    · exact hne rfl
  -- Show that `changed₁ a ↔ changed₂ a` for all `a < T₁.length`.
  have hch_iff : ∀ (a : ℕ) (ha₁ : a < T₁.length) (ha₂ : a < T₂.length),
      (i ∈ T₁[a]'ha₁ ∧ j ∉ T₁[a]'ha₁) ↔ (i ∈ T₂[a]'ha₂ ∧ j ∉ T₂[a]'ha₂) := by
    let S₁ : Finset (Fin T₁.length) := Finset.univ.filter fun a => i ∈ T₁[a] ∧ j ∉ T₁[a]
    let S₂ : Finset (Fin T₁.length) :=
      Finset.univ.filter fun a => i ∈ T₂[a.cast hlen] ∧ j ∉ T₂[a.cast hlen]
    have hcard_eq : ∀ (T : List (List (Fin n))),
        (Finset.univ.filter fun a : Fin T.length => i ∈ T[a] ∧ j ∉ T[a]).card = subCount i j T := by
      intro T
      unfold subCount
      induction T with
      | nil => simp
      | cons r rest ih =>
        rw [List.filter_cons]
        have hfin : (Finset.univ.filter fun a : Fin (r :: rest).length =>
            i ∈ (r :: rest)[a] ∧ j ∉ (r :: rest)[a]).card =
            (if i ∈ r ∧ j ∉ r then 1 else 0) +
            (Finset.univ.filter fun a : Fin rest.length => i ∈ rest[a] ∧ j ∉ rest[a]).card := by
          let restS : Finset (Fin (rest.length + 1)) :=
            (Finset.univ.filter fun a : Fin rest.length => i ∈ rest[a] ∧ j ∉ rest[a]).map
              ⟨Fin.succ, Fin.succ_injective _⟩
          have hrestS : restS.card = (Finset.univ.filter fun a : Fin rest.length =>
              i ∈ rest[a] ∧ j ∉ rest[a]).card := Finset.card_map _
          change (Finset.univ.filter fun a : Fin (rest.length + 1) =>
            i ∈ (r :: rest)[a] ∧ j ∉ (r :: rest)[a]).card = _
          rw [← hrestS]
          by_cases h : i ∈ r ∧ j ∉ r
          · have hEq : Finset.univ.filter (fun a : Fin (rest.length + 1) =>
                i ∈ (r :: rest)[a] ∧ j ∉ (r :: rest)[a]) = insert 0 restS := by
              ext a
              refine Fin.cases ?_ (fun b => ?_) a
              · simp [restS, h]
              · simp [restS]
            rw [hEq, Finset.card_insert_of_notMem (by simp [restS])]
            simp [h, add_comm]
          · have hEq : Finset.univ.filter (fun a : Fin (rest.length + 1) =>
                i ∈ (r :: rest)[a] ∧ j ∉ (r :: rest)[a]) = restS := by
              ext a
              refine Fin.cases ?_ (fun b => ?_) a
              · simp [restS, h]
              · simp [restS]
            rw [hEq]
            simp [h]
        rw [hfin, ih]
        by_cases h : i ∈ r ∧ j ∉ r <;> simp [h, add_comm]
    have hS_card : S₁.card = S₂.card := by
      rw [hcard_eq T₁, hcnt, ← hcard_eq T₂]
      refine Finset.card_bij (fun a _ => a.cast hlen.symm) ?_ ?_ ?_
      · intro a ha
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
      · intro a₁ _ a₂ _ hEq
        exact Fin.ext (congrArg (fun x : Fin T₁.length => (x : ℕ)) hEq)
      · intro b hb
        refine ⟨b.cast hlen, ?_, by simp⟩
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb
    have hrow_eq : ∀ a : Fin T₁.length, rowSub i j T₁[a] = rowSub i j T₂[a.cast hlen] := by
      intro a
      have h := congrArg (fun l : List (List (Fin n)) => l[(a : ℕ)]?) hsub
      have hlt2 : (a : ℕ) < (tabSub i j T₂).length := by
        simpa [tabSub] using (a.cast hlen).isLt
      rw [List.getElem?_eq_getElem (by simp [tabSub, a.isLt]),
        List.getElem?_eq_getElem hlt2] at h
      simpa [tabSub] using Option.some.inj h
    have hS_eq : S₁ = S₂ := by
      by_contra hne
      have hex_diff : (∃ a ∈ S₁, a ∉ S₂) ∧ (∃ b ∈ S₂, b ∉ S₁) := by
        constructor
        · by_contra hsub12
          push Not at hsub12
          exact hne (Finset.eq_of_subset_of_card_le hsub12 hS_card.ge)
        · by_contra hsub21
          push Not at hsub21
          exact hne (Finset.eq_of_subset_of_card_le hsub21 hS_card.le).symm
      rcases hex_diff with ⟨⟨a, ha1, ha2⟩, ⟨b, hb2, hb1⟩⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2 hb2 hb1
      have ha2_cand : i ∉ T₂[a.cast hlen] ∧ j ∈ T₂[a.cast hlen] := by
        have h1 : i ∉ rowSub i j T₁[a] ∧ j ∈ rowSub i j T₁[a] := hchanged_in_cand T₁ a a.isLt ha1
        have h2 : rowSub i j T₂[a.cast hlen] = T₂[a.cast hlen] := by
          unfold rowSub; split_ifs; rfl
        rw [hrow_eq a, h2] at h1
        exact h1
      have hb1_cand : i ∉ T₁[b] ∧ j ∈ T₁[b] := by
        have h1 : i ∉ rowSub i j T₂[b.cast hlen] ∧ j ∈ rowSub i j T₂[b.cast hlen] :=
          hchanged_in_cand T₂ (b.cast hlen) (b.cast hlen).isLt hb2
        have h2 : rowSub i j T₁[b] = T₁[b] := by
          unfold rowSub; split_ifs; rfl
        rw [← hrow_eq b, h2] at h1
        exact h1
      have hba : (b : ℕ) < (a : ℕ) :=
        horder T₂ hcss₂ hprop₂ a b (a.cast hlen).isLt (b.cast hlen).isLt ha2_cand hb2
      have hab : (a : ℕ) < (b : ℕ) := horder T₁ hcss₁ hprop₁ b a b.isLt a.isLt hb1_cand ha1
      omega
    intro a ha₁ ha₂
    have hmem := Finset.ext_iff.1 hS_eq ⟨a, ha₁⟩
    simpa [S₁, S₂] using hmem
  -- Now `T₁[a] = T₂[a]` for every `a`!
  apply List.ext_getElem hlen
  intro a ha₁ ha₂
  have hrow : rowSub i j (T₁[a]'ha₁) = rowSub i j (T₂[a]'ha₂) := by
    have h := congrArg (fun l : List (List (Fin n)) => l[a]?) hsub
    rw [List.getElem?_eq_getElem (by simp [tabSub, ha₁]),
      List.getElem?_eq_getElem (by simp [tabSub, ha₂])] at h
    simpa [tabSub] using Option.some.inj h
  by_cases hch : i ∈ T₁[a]'ha₁ ∧ j ∉ T₁[a]'ha₁
  · have hch₂ := (hch_iff a ha₁ ha₂).1 hch
    rw [← hundo (T₁[a]'ha₁) (hcss₁.2.1 _ (List.getElem_mem _)) hch.1 hch.2,
      ← hundo (T₂[a]'ha₂) (hcss₂.2.1 _ (List.getElem_mem _)) hch₂.1 hch₂.2, hrow]
  · have hch₂ : ¬ (i ∈ T₂[a]'ha₂ ∧ j ∉ T₂[a]'ha₂) := fun h => hch ((hch_iff a ha₁ ha₂).2 h)
    simpa [rowSub, hch, hch₂] using hrow

/-- Ordered list of all pairs `(i, j)` with `i < j` in lexicographic order:
`(0, 1), (0, 2), ..., (0, n-1), (1, 2), ..., (n-2, n-1)`. -/
@[expose] def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

theorem orderedPairs_def (n : ℕ) :
    orderedPairs n =
      (List.finRange n).flatMap fun i =>
        ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j) := rfl

/-- Applying a list of substitution operators sequentially from left to right. -/
@[expose] def applySubList (ops : List (Fin n × Fin n)) (T : List (List (Fin n))) :
    List (List (Fin n)) :=
  ops.foldl (fun acc p => tabSub p.1 p.2 acc) T

theorem applySubList_def (ops : List (Fin n × Fin n)) (T : List (List (Fin n))) :
    applySubList ops T = ops.foldl (fun acc p => tabSub p.1 p.2 acc) T := rfl

/-- The full composite substitution operator `Sub_{n-2→n-1} ∘ ... ∘ Sub_{0→1}` (0-indexed). -/
@[expose] def compositeSub (T : List (List (Fin n))) : List (List (Fin n)) :=
  applySubList (orderedPairs n) T

/-- The vector of substitution counts along the sequence `ops`. -/
@[expose] def subCountTrace : List (Fin n × Fin n) → List (List (Fin n)) → List ℕ
  | [], _ => []
  | (i, j) :: rest, T => subCount i j T :: subCountTrace rest (tabSub i j T)

theorem subCountTrace_nil (T : List (List (Fin n))) :
    subCountTrace ([] : List (Fin n × Fin n)) T = [] := rfl

theorem subCountTrace_cons (p : Fin n × Fin n) (rest : List (Fin n × Fin n))
    (T : List (List (Fin n))) :
    subCountTrace (p :: rest) T = subCount p.1 p.2 T :: subCountTrace rest (tabSub p.1 p.2 T) := rfl

private theorem mem_orderedPairs {i j : Fin n} :
    (i, j) ∈ orderedPairs n ↔ i < j := by
  simp [orderedPairs]

private theorem applySubList_row (ops : List (Fin n × Fin n)) (T : List (List (Fin n))) :
    applySubList ops T = T.map (fun r => ops.foldl (fun acc p => rowSub p.1 p.2 acc) r) := by
  induction ops generalizing T with
  | nil => simp [applySubList]
  | cons p rest ih =>
    simp only [applySubList, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [tabSub, List.map_map, Function.comp_def]

private def pairLt (p q : Fin n × Fin n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private theorem pairLt_asymm {p q : Fin n × Fin n} (h1 : pairLt p q) (h2 : pairLt q p) : False := by
  rcases h1 with h1 | ⟨h1, h2'⟩
  · rcases h2 with h3 | ⟨h3, _⟩
    · exact lt_irrefl _ (lt_trans h1 h3)
    · rw [h3] at h1; exact lt_irrefl _ h1
  · rcases h2 with h3 | ⟨_, h4⟩
    · rw [h1] at h3; exact lt_irrefl _ h3
    · exact lt_irrefl _ (lt_trans h2' h4)

private theorem orderedPairs_pairwise (n : ℕ) : (orderedPairs n).Pairwise pairLt := by
  unfold orderedPairs
  refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
  · intro a _
    rw [List.pairwise_map]
    refine (List.Pairwise.filter _ (List.pairwise_lt_finRange n)).imp ?_
    intro x y hxy; exact Or.inr ⟨rfl, hxy⟩
  · exact (List.pairwise_lt_finRange n).imp fun {a b} hab p hp q hq => by
      rcases List.mem_map.1 hp with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hq with ⟨_, _, rfl⟩
      exact Or.inl hab

/-- Prefix-closed invariant for `rowSub` along any downward-closed sorted prefix `L` of
`orderedPairs n`: if `k` remains in the row after `L`, then every `x` with `(k, x) ∈ L` is also
in the row. -/
private theorem rowSub_prefix_invariant (L : List (Fin n × Fin n))
    (hpw : L.Pairwise pairLt)
    (hlt : ∀ p ∈ L, p.1 < p.2)
    (hdown : ∀ p ∈ L, ∀ q : Fin n × Fin n, q.1 < q.2 → pairLt q p → q ∈ L)
    (r : List (Fin n)) (k : Fin n)
    (hk : k ∈ L.foldl (fun acc p => rowSub p.1 p.2 acc) r)
    (x : Fin n) (hx : (k, x) ∈ L) :
    x ∈ L.foldl (fun acc p => rowSub p.1 p.2 acc) r := by
  induction L using List.reverseRecOn generalizing k x with
  | nil => simp at hx
  | append_singleton L' p ih =>
    rw [List.foldl_concat] at hk ⊢
    let r' := L'.foldl (fun acc q => rowSub q.1 q.2 acc) r
    have hpw' : L'.Pairwise pairLt := (List.pairwise_append.1 hpw).1
    have hlt' : ∀ q ∈ L', q.1 < q.2 := fun q hq => hlt q (List.mem_append_left _ hq)
    have hp_gt : ∀ q ∈ L', pairLt q p := fun q hq =>
      (List.pairwise_append.1 hpw).2.2 q hq p (List.mem_singleton_self p)
    have hp_lt : p.1 < p.2 := hlt p (List.mem_append_right _ (List.mem_singleton_self p))
    have hdown' : ∀ q ∈ L', ∀ w : Fin n × Fin n, w.1 < w.2 → pairLt w q → w ∈ L' := by
      intro q hq w hw hwq
      have hwL : w ∈ L' ++ [p] := hdown q (List.mem_append_left _ hq) w hw hwq
      rcases List.mem_append.1 hwL with h | h
      · exact h
      · rw [List.mem_singleton] at h
        subst h
        exact absurd (hp_gt q hq) (fun hqp => pairLt_asymm hwq hqp)
    by_cases hch : p.1 ∈ r' ∧ p.2 ∉ r'
    · have hk_le : k ≤ p.1 := by
        rcases List.mem_append.1 hx with hxL' | hxP
        · rcases hp_gt (k, x) hxL' with h1 | ⟨h1, _⟩
          · exact le_of_lt h1
          · exact le_of_eq h1
        · rw [List.mem_singleton] at hxP
          exact le_of_eq (congrArg Prod.fst hxP)
      have hk_ne : k ≠ p.1 := by
        intro hEq; subst hEq
        rw [mem_rowSub_of_changed hch.1 hch.2] at hk
        rcases hk with h1 | ⟨_, h2⟩
        · exact ne_of_lt hp_lt h1
        · exact h2 rfl
      have hk_lt : k < p.1 := lt_of_le_of_ne hk_le hk_ne
      have hk_in_r' : k ∈ r' := by
        rw [mem_rowSub_of_changed hch.1 hch.2] at hk
        rcases hk with h1 | ⟨h2, _⟩
        · exact absurd h1 (ne_of_lt (lt_trans hk_lt hp_lt))
        · exact h2
      have hkp2_in : (k, p.2) ∈ L' := by
        have hmem := hdown p (List.mem_append_right _ (List.mem_singleton_self p)) (k, p.2)
          (lt_trans hk_lt hp_lt) (Or.inl hk_lt)
        rcases List.mem_append.1 hmem with h | h
        · exact h
        · rw [List.mem_singleton] at h
          exact absurd (congrArg Prod.fst h) (ne_of_lt hk_lt)
      exact absurd (ih hpw' hlt' hdown' k hk_in_r' p.2 hkp2_in) hch.2
    · have hEq : rowSub p.1 p.2 r' = r' := by simp [rowSub, hch]
      rw [hEq] at hk ⊢
      rcases List.mem_append.1 hx with hxL' | hxP
      · exact ih hpw' hlt' hdown' k hk x hxL'
      · rw [List.mem_singleton] at hxP
        have hk1 : k = p.1 := congrArg Prod.fst hxP
        have hx2 : x = p.2 := congrArg Prod.snd hxP
        subst hk1; subst hx2
        by_contra hnot
        exact hch ⟨hk, hnot⟩

/-- Any prefix `(orderedPairs n).take m` satisfies the downward-closed property. -/
private theorem take_orderedPairs_downward (n m : ℕ) :
    ∀ p ∈ (orderedPairs n).take m, ∀ q : Fin n × Fin n, q.1 < q.2 → pairLt q p →
      q ∈ (orderedPairs n).take m := by
  intro p hp q hq hqp
  rcases List.mem_iff_getElem.1 hp with ⟨idx, hidx, hpEq⟩
  have hqmem : q ∈ orderedPairs n := mem_orderedPairs.2 hq
  rcases List.mem_iff_getElem.1 hqmem with ⟨jdx, hjdx, hqEq⟩
  have hpw := List.pairwise_iff_getElem.1 (orderedPairs_pairwise n)
  have hidx_full : idx < (orderedPairs n).length := by
    rw [List.length_take] at hidx; omega
  have hpEq' : (orderedPairs n)[idx]'hidx_full = p := by
    simpa [List.getElem_take] using hpEq
  have hj_lt : jdx < idx := by
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hlt | rfl
    · have hpq := hpw idx jdx hidx_full hjdx hlt
      rw [hpEq', hqEq] at hpq
      exact pairLt_asymm hqp hpq
    · rw [hpEq'] at hqEq
      subst hqEq
      exact pairLt_asymm hqp hqp
  have hj_take : jdx < ((orderedPairs n).take m).length := by
    rw [List.length_take] at hidx ⊢; omega
  exact List.mem_iff_getElem.2 ⟨jdx, hj_take, by simpa [List.getElem_take] using hqEq⟩

/-- **Claim `claim:S operator induction` (Andrews–Forbes §3.1; implicit in `CEP80` Cor 1.7).**
After applying the first `m` operators of `orderedPairs n`, if the `m`-th operator is `(i, j)`,
then the resulting tableau satisfies `HasSubProp i j`. -/
theorem tabSub_chain_prop (m : ℕ) (hm : m < (orderedPairs n).length)
    (T : List (List (Fin n))) :
    let p := (orderedPairs n)[m]'hm
    HasSubProp p.1 p.2 (applySubList ((orderedPairs n).take m) T) := by
  intro p r hr ⟨k, hk, hki⟩ x hix hxj
  rw [applySubList_row] at hr
  rcases List.mem_map.1 hr with ⟨r₀, _, rfl⟩
  have hpw := (orderedPairs_pairwise n).sublist (List.take_sublist m (orderedPairs n))
  have hlt : ∀ q ∈ (orderedPairs n).take m, q.1 < q.2 := fun q hq =>
    mem_orderedPairs.1 ((List.take_sublist m (orderedPairs n)).subset hq)
  have hdown := take_orderedPairs_downward n m
  by_cases hkx : k = x
  · subst hkx; exact hk
  · have hkx_lt : k < x := lt_of_le_of_ne (hki.trans hix) hkx
    have hkx_lt_p : pairLt (k, x) p := by
      rcases lt_or_eq_of_le hki with hk_lt_i | rfl
      · exact Or.inl hk_lt_i
      · exact Or.inr ⟨rfl, hxj⟩
    have hkx_in : (k, x) ∈ (orderedPairs n).take m := by
      have hqmem : (k, x) ∈ orderedPairs n := mem_orderedPairs.2 hkx_lt
      rcases List.mem_iff_getElem.1 hqmem with ⟨jdx, hjdx, hqEq⟩
      have hpw_full := List.pairwise_iff_getElem.1 (orderedPairs_pairwise n)
      have hj_lt : jdx < m := by
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hlt' | rfl
        · have hpq := hpw_full m jdx hm hjdx hlt'
          rw [hqEq] at hpq
          exact pairLt_asymm hkx_lt_p hpq
        · have hp_eq : p = (k, x) := hqEq
          rw [hp_eq] at hkx_lt_p
          exact pairLt_asymm hkx_lt_p hkx_lt_p
      have hj_take : jdx < ((orderedPairs n).take m).length := by
        rw [List.length_take]; omega
      exact List.mem_iff_getElem.2 ⟨jdx, hj_take, by simpa [List.getElem_take] using hqEq⟩
    exact rowSub_prefix_invariant _ hpw hlt hdown r₀ k hk x hkx_in

/-- Helper: every row of `T` has length `≤ n` when `T` is conjugate semistandard. -/
theorem row_length_le_of_pairwise_lt {r : List (Fin n)} (hinc : r.Pairwise (· < ·)) :
    r.length ≤ n := by
  have hnd : r.Nodup := hinc.imp ne_of_lt
  have hle : r.length ≤ Fintype.card (Fin n) := by
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ r.toFinset
  simpa using hle

/-- **Lemma `lem:composite S operator` (Part 1, `CEP80` Corollary 1.7).**
For any conjugate semistandard tableau `T` of shape `σ`, applying the full sequence
`Sub_{n-2→n-1} ∘ ... ∘ Sub_{0→1}` sends `T` to `\overline{K}_σ`. -/
theorem compositeSub_eq_revCanon {T : List (List (Fin n))} (hcss : IsConjSemistandard T) :
    compositeSub T = revCanonTableau n (tabShape T) (fun len hlen => by
      rcases List.mem_map.1 hlen with ⟨r, hr, rfl⟩
      exact row_length_le_of_pairwise_lt (hcss.2.1 r hr)) := by
  unfold compositeSub
  rw [applySubList_row]
  unfold revCanonTableau
  apply List.ext_getElem (by simp [tabShape_def])
  intro idx h₁ h₂
  simp only [List.length_map] at h₁
  simp only [List.getElem_map, List.getElem_attach, tabShape_def]
  let r₀ := T[idx]'h₁
  let r := (orderedPairs n).foldl (fun acc p => rowSub p.1 p.2 acc) r₀
  have hr_len : r.length = r₀.length := by
    have hfold : ∀ (ops : List (Fin n × Fin n)) (l : List (Fin n)),
        (ops.foldl (fun acc p => rowSub p.1 p.2 acc) l).length = l.length := by
      intro ops
      induction ops with
      | nil => intro l; rfl
      | cons p rest ih => intro l; rw [List.foldl_cons, ih, length_rowSub]
    exact hfold (orderedPairs n) r₀
  have hr_inc : r.Pairwise (· < ·) := by
    have hfold : ∀ (ops : List (Fin n × Fin n)) (l : List (Fin n)),
        l.Pairwise (· < ·) → (ops.foldl (fun acc p => rowSub p.1 p.2 acc) l).Pairwise (· < ·) := by
      intro ops
      induction ops with
      | nil => intro l hl; exact hl
      | cons p rest ih => intro l hl; rw [List.foldl_cons]; exact ih _ (pairwise_lt_rowSub hl)
    exact hfold (orderedPairs n) r₀ (hcss.2.1 r₀ (List.getElem_mem _))
  have hr_up : ∀ k ∈ r, ∀ x : Fin n, k < x → x ∈ r := fun k hk x hkx =>
    rowSub_prefix_invariant (orderedPairs n) (orderedPairs_pairwise n)
      (fun q hq => mem_orderedPairs.1 hq) (fun _ _ q hq _ => mem_orderedPairs.2 hq)
      r₀ k hk x (mem_orderedPairs.2 hkx)
  let target : List (Fin n) :=
    (List.finRange r₀.length).map fun j =>
      ⟨n - r₀.length + j.1,
        by have := row_length_le_of_pairwise_lt (hcss.2.1 r₀ (List.getElem_mem _)); omega⟩
  have htarget_inc : target.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange r₀.length).imp fun {a b} hab => by
      change n - r₀.length + (a : ℕ) < n - r₀.length + (b : ℕ); omega
  have hmem_eq : ∀ x : Fin n, x ∈ r ↔ x ∈ target := by
    intro x
    have htarget_mem : x ∈ target ↔ n - r₀.length ≤ (x : ℕ) := by
      simp only [target, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨j, hj⟩
        have := congrArg Fin.val hj
        dsimp at this; omega
      · intro hx
        have hle := row_length_le_of_pairwise_lt (hcss.2.1 r₀ (List.getElem_mem _))
        refine ⟨⟨(x : ℕ) - (n - r₀.length), by omega⟩, Fin.ext (by dsimp; omega)⟩
    rw [htarget_mem]
    constructor
    · intro hx
      have hsub : (Finset.Ico (x : ℕ) n).image
          (fun m => if hm : m < n then (⟨m, hm⟩ : Fin n) else x) ⊆ r.toFinset := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨m, hm, rfl⟩
        rw [Finset.mem_Ico] at hm
        simp only [hm.2, ↓reduceDIte, List.mem_toFinset]
        rcases lt_or_eq_of_le hm.1 with hlt | hEq
        · exact hr_up x hx ⟨m, hm.2⟩ hlt
        · have : (⟨m, hm.2⟩ : Fin n) = x := Fin.ext hEq.symm
          rw [this]; exact hx
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (hr_inc.imp ne_of_lt), hr_len,
        Finset.card_image_of_injOn] at hcard
      · rw [Nat.card_Ico] at hcard; omega
      · intro a ha b hb hEq
        rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
        simp only [ha.2, hb.2, ↓reduceDIte] at hEq
        exact congrArg Fin.val hEq
    · intro hx
      by_contra hnot
      have hsub : r.toFinset.image Fin.val ⊆ Finset.Ioo (x : ℕ) n := by
        intro m hm
        rcases Finset.mem_image.1 hm with ⟨y, hy, rfl⟩
        rw [List.mem_toFinset] at hy
        rw [Finset.mem_Ioo]
        refine ⟨?_, y.isLt⟩
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt | hEq
        · exact hnot (hr_up y hy x hlt)
        · exact hnot (Fin.ext hEq ▸ hy)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective,
        List.toFinset_card_of_nodup (hr_inc.imp ne_of_lt), hr_len, Nat.card_Ioo] at hcard
      omega
  have hperm :=
    (List.perm_ext_iff_of_nodup (hr_inc.imp ne_of_lt) (htarget_inc.imp ne_of_lt)).2 hmem_eq
  have hr_eq : r = target := hperm.eq_of_sortedLE
    (List.sortedLE_iff_pairwise.2 (hr_inc.imp le_of_lt))
    (List.sortedLE_iff_pairwise.2 (htarget_inc.imp le_of_lt))
  refine hr_eq.trans ?_
  apply List.ext_getElem (by simp [target, r₀])
  intro k hk₁ hk₂
  apply Fin.ext
  simp [target, r₀]

/-- **Lemma `lem:composite S operator` (Part 2, `CEP80` Corollary 1.7).**
Any conjugate semistandard tableau `T` is uniquely determined by its shape `tabShape T` and its
substitution count trace `subCountTrace (orderedPairs n) T`. -/
theorem compositeSub_injective {T₁ T₂ : List (List (Fin n))}
    (hcss₁ : IsConjSemistandard T₁) (hcss₂ : IsConjSemistandard T₂)
    (hshape : tabShape T₁ = tabShape T₂)
    (htrace : subCountTrace (orderedPairs n) T₁ = subCountTrace (orderedPairs n) T₂) :
    T₁ = T₂ := by
  have hcss_take : ∀ (T : List (List (Fin n))), IsConjSemistandard T →
      ∀ k ≤ (orderedPairs n).length,
        IsConjSemistandard (applySubList ((orderedPairs n).take k) T) := by
    intro T hcss k
    induction k with
    | zero => intro _; simpa [applySubList] using hcss
    | succ k ih =>
      intro hkle
      have hk : k < (orderedPairs n).length := by omega
      rw [List.take_succ_eq_append_getElem hk, applySubList, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact tabSub_isConjSemistandard (mem_orderedPairs.1 (List.getElem_mem hk))
        (ih (by omega)) (tabSub_chain_prop k hk T)
  have htrace_drop : ∀ (k : ℕ) (hk : k < (orderedPairs n).length),
      subCount ((orderedPairs n)[k]'hk).1 ((orderedPairs n)[k]'hk).2
        (applySubList ((orderedPairs n).take k) T₁) =
      subCount ((orderedPairs n)[k]'hk).1 ((orderedPairs n)[k]'hk).2
        (applySubList ((orderedPairs n).take k) T₂) := by
    have hget_trace : ∀ (ops : List (Fin n × Fin n)) (T : List (List (Fin n)))
        (k : ℕ) (hk : k < ops.length),
        (subCountTrace ops T)[k]? =
          some (subCount (ops[k]'hk).1 (ops[k]'hk).2 (applySubList (ops.take k) T)) := by
      intro ops
      induction ops with
      | nil => intro _ _ hk; simp at hk
      | cons p rest ih =>
        intro T k hk
        cases k with
        | zero => simp [subCountTrace, applySubList]
        | succ k' =>
          simp only [subCountTrace, List.getElem?_cons_succ, List.getElem_cons_succ,
            List.take_succ_cons, applySubList, List.foldl_cons]
          exact ih (tabSub p.1 p.2 T) k' (Nat.lt_of_succ_lt_succ hk)
    intro k hk
    have h1 := hget_trace (orderedPairs n) T₁ k hk
    have h2 := hget_trace (orderedPairs n) T₂ k hk
    rw [htrace] at h1
    exact Option.some.inj (h1.symm.trans h2)
  -- Backward induction from `k = (orderedPairs n).length` down to `0`!
  have hback : ∀ d : ℕ, d ≤ (orderedPairs n).length →
      applySubList ((orderedPairs n).take ((orderedPairs n).length - d)) T₁ =
      applySubList ((orderedPairs n).take ((orderedPairs n).length - d)) T₂ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.take_length]
      change compositeSub T₁ = compositeSub T₂
      rw [compositeSub_eq_revCanon hcss₁, compositeSub_eq_revCanon hcss₂]
      simp [hshape]
    | succ d ih =>
      intro hd
      let k := (orderedPairs n).length - (d + 1)
      have hk : k < (orderedPairs n).length := by omega
      have hsucc : (orderedPairs n).length - d = k + 1 := by omega
      have hnext := ih (by omega)
      rw [hsucc, List.take_succ_eq_append_getElem hk, applySubList, List.foldl_append,
        List.foldl_cons, List.foldl_nil, applySubList, List.foldl_append, List.foldl_cons,
        List.foldl_nil] at hnext
      exact tabSub_injective (mem_orderedPairs.1 (List.getElem_mem hk))
        (hcss_take T₁ hcss₁ k (by omega)) (hcss_take T₂ hcss₂ k (by omega))
        (tabSub_chain_prop k hk T₁) (tabSub_chain_prop k hk T₂)
        hnext (htrace_drop k hk)
  have h0 := hback (orderedPairs n).length le_rfl
  simpa [applySubList] using h0

end SubOperators

end Papers.arxiv_2112_00792
