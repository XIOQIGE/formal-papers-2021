module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2107_09025.DegreeBounds
public import Papers.arxiv_2107_09025.Defs
public import Papers.arxiv_2107_09025.PathsBounds
public import Papers.arxiv_2107_09025.PathsSearch

import Mathlib.Tactic.Tauto

/-!
# Spum and Sum-Diameter Bounds for Path Graphs

Formalization of Section 3 (`\label{section: spum path}`, Theorems 3.1, 3.2, 3.5, Remark 3.3 /
Table 1, Conjecture 3.4) and the path results of Section 9 (Propositions 9.3, 9.4, 9.6 and
Conjecture 9.5) of Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum graphs"*
(`arXiv:2107.09025`).

## Main declarations

- `sumNumber_pathGraph`: $\sigma(P_n) = 1$ for $n \ge 3$.
- `spum_pathGraph_le`: upper bounds on
  $\mathrm{spum}(P_n)$ for all $n \ge 3$ ($2n + 1$ for odd $n$, $2n - 1$ for even $n$).
- `spum_pathGraph_eq_of_le_six`, `spum_pathGraph_table1_and_remarks`,
  `spum_pathGraph_table1_ten_to_fifteen_le`, `spum_pathGraph_remark3_3_strict`: Table 1 values
  and witnesses ($3 \le n \le 15$) and Remark 3.3 strictness observations ($3 \le n \le 7$).
- `ConjectureSpumPathGraph`, `conjectureSpumPathGraph_def`.
- `le_spum_pathGraph`: $\mathrm{spum}(P_n) \ge 2n - 2$
  for all $n \ge 7$.
- `spum_pathGraph_bounds`: combined bounds ($n \ge 3$).
- `sumDiameter_pathGraph_bounds`,
  `sumDiameter_pathGraph_le`,
  `ConjectureSumDiameterPathGraph`,
  `integralSumDiameter_pathGraph_bounds`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2107_09025

/-! ### 1. Path Graph Labeling Builder and Executable Witness Verifier -/

private noncomputable def pathGraphIsoOfLabels {n k : ℕ} {L : Finset ℤ}
    (f : Fin n → ℤ) (iso : Fin k → ℤ)
    (hf_mem : ∀ i, f i ∈ L) (hiso_mem : ∀ r, iso r ∈ L)
    (hf_inj : Function.Injective f) (hiso_inj : Function.Injective iso)
    (hf_iso_disj : ∀ i r, f i ≠ iso r)
    (hsurj : ∀ y ∈ L, (∃ i, f i = y) ∨ (∃ r, iso r = y))
    (hadj_fwd : ∀ (i : Fin n) (hi : i.1 + 1 < n), f i + f ⟨i.1 + 1, hi⟩ ∈ L)
    (hadj_bwd : ∀ i j : Fin n, i.1 + 1 < j.1 → f i + f j ∉ L)
    (hiso_no : ∀ i r, f i + iso r ∉ L)
    (hiso_iso : ∀ r s, r ≠ s → iso r + iso s ∉ L) :
    addIsolated (SimpleGraph.pathGraph n) k ≃g inducedSumGraph L := by
  let e : Fin n ⊕ Fin k ≃ L := Equiv.ofBijective
    (Sum.elim (fun i ↦ ⟨f i, hf_mem i⟩) (fun r ↦ ⟨iso r, hiso_mem r⟩))
    ⟨by rintro (i | r) (j | s) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
        · exact congrArg Sum.inl (hf_inj h)
        · exact absurd h (hf_iso_disj i s)
        · exact absurd h.symm (hf_iso_disj j r)
        · exact congrArg Sum.inr (hiso_inj h),
     by rintro ⟨y, hy⟩; rcases hsurj y hy with ⟨i, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr r, rfl⟩⟩
  have he_inl : ∀ i : Fin n, (e (Sum.inl i)).1 = f i := fun _ ↦ rfl
  have he_inr : ∀ r : Fin k, (e (Sum.inr r)).1 = iso r := fun _ ↦ rfl
  refine
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        rcases x with i | r <;> rcases y with j | s
        · simp only [addIsolated_adj_inl_inl, SimpleGraph.pathGraph_adj, inducedSumGraph_adj,
            he_inl, ne_eq, hf_inj.eq_iff]
          constructor
          · rintro ⟨hne, hmem⟩; by_contra hnot; push Not at hnot
            rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
            · exact hadj_bwd i j (by omega) hmem
            · exact hne (Fin.ext heq)
            · rw [add_comm] at hmem; exact hadj_bwd j i (by omega) hmem
          · rintro (h1 | h2)
            · refine ⟨fun h ↦ by subst h; omega, ?_⟩
              have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
              rw [hj]; exact hadj_fwd i (by omega)
            · refine ⟨fun h ↦ by subst h; omega, ?_⟩
              have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
              rw [hi, add_comm]; exact hadj_fwd j (by omega)
        · simp only [addIsolated_adj_inl_inr, iff_false, inducedSumGraph_adj, he_inl, he_inr]
          intro h; exact hiso_no i s h.2
        · simp only [addIsolated_adj_inr_inl, iff_false, inducedSumGraph_adj, he_inl, he_inr]
          intro h; have h2 := h.2; rw [add_comm] at h2; exact hiso_no j r h2
        · simp only [addIsolated_adj_inr_inr, iff_false, inducedSumGraph_adj, he_inr,
            ne_eq, hiso_inj.eq_iff]
          intro h; exact hiso_iso r s h.1 h.2 }

/-- Helper checking pairwise distinctness of a list of integers. -/
def allNodupBool : List ℤ → Bool
  | [] => true
  | x :: xs => decide (x ∉ xs) && allNodupBool xs

private lemma nodup_of_allNodupBool : ∀ {xs : List ℤ}, allNodupBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [allNodupBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_allNodupBool h.2⟩

private lemma getD_eq_getElem_zero (xs : List ℤ) (i : ℕ) (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Executable checker verifying that `vs` (`n` path vertices) and `isos` (`k` isolated vertices)
form a valid integral sum labeling of `SimpleGraph.pathGraph n` with `k` isolated vertices. -/
def checkWitness (n k : ℕ) (vs isos : List ℤ) : Bool :=
  let all := vs ++ isos
  decide (vs.length = n ∧ isos.length = k) && allNodupBool all &&
  (List.range (n - 1)).all (fun i ↦ decide (vs.getD i 0 + vs.getD (i + 1) 0 ∈ all)) &&
  (List.range n).all (fun i ↦ (List.range n).all (fun j ↦
    !decide (i + 1 < j) || decide (vs.getD i 0 + vs.getD j 0 ∉ all))) &&
  vs.all (fun x ↦ isos.all (fun y ↦ decide (x + y ∉ all))) &&
  (List.range k).all (fun r ↦ (List.range k).all (fun s ↦
    decide (r = s) || decide (isos.getD r 0 + isos.getD s 0 ∉ all)))

private lemma checkWitness_sound {n k : ℕ} {vs isos : List ℤ}
    (hw : checkWitness n k vs isos = true) :
    Nonempty (addIsolated (SimpleGraph.pathGraph n) k ≃g
      inducedSumGraph (vs ++ isos).toFinset) := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hw
  obtain ⟨⟨⟨⟨⟨⟨hvn, hik⟩, hnd⟩, hfwd⟩, hbwd⟩, hiso1⟩, hiso2⟩ := hw
  have hnodup : (vs ++ isos).Nodup := nodup_of_allNodupBool hnd
  have hnd_vs : vs.Nodup := (List.nodup_append.mp hnodup).1
  have hnd_is : isos.Nodup := (List.nodup_append.mp hnodup).2.1
  have hdisj := (List.nodup_append.mp hnodup).2.2
  let f : Fin n → ℤ := fun i ↦ vs.getD i.1 0
  let iso : Fin k → ℤ := fun r ↦ isos.getD r.1 0
  have hf_get : ∀ i : Fin n, f i = vs[i.1]'(hvn ▸ i.2) :=
    fun i ↦ getD_eq_getElem_zero vs i.1 (hvn ▸ i.2)
  have hiso_get : ∀ r : Fin k, iso r = isos[r.1]'(hik ▸ r.2) :=
    fun r ↦ getD_eq_getElem_zero isos r.1 (hik ▸ r.2)
  refine ⟨pathGraphIsoOfLabels f iso
    (fun i ↦ List.mem_toFinset.mpr (List.mem_append_left _ (hf_get i ▸ List.getElem_mem _)))
    (fun r ↦ List.mem_toFinset.mpr (List.mem_append_right _ (hiso_get r ▸ List.getElem_mem _)))
    (fun i j hij ↦ by rw [hf_get, hf_get, hnd_vs.getElem_inj_iff] at hij; exact Fin.ext hij)
    (fun r s hrs ↦ by rw [hiso_get, hiso_get, hnd_is.getElem_inj_iff] at hrs; exact Fin.ext hrs)
    (fun i r heq ↦ hdisj _ (hf_get i ▸ List.getElem_mem _) _
      (heq ▸ hiso_get r ▸ List.getElem_mem _) rfl)
    (fun y hy ↦ by
      rcases List.mem_append.mp (List.mem_toFinset.mp hy) with hm | hm
      · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hm
        exact Or.inl ⟨⟨idx, hvn ▸ hlt⟩, hf_get _⟩
      · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hm
        exact Or.inr ⟨⟨idx, hik ▸ hlt⟩, hiso_get _⟩)
    (fun i hi ↦ List.mem_toFinset.mpr (hfwd i.1 (by omega)))
    (fun i j hij hmem ↦ by
      rcases hbwd i.1 i.2 j.1 j.2 with h1 | h1
      · exact h1 hij
      · exact h1 (List.mem_toFinset.mp hmem))
    (fun i r hmem ↦ hiso1 (f i) (hf_get i ▸ List.getElem_mem _) (iso r)
      (hiso_get r ▸ List.getElem_mem _) (List.mem_toFinset.mp hmem))
    (fun r s hrs hmem ↦ by
      rcases hiso2 r.1 r.2 s.1 s.2 with h1 | h1
      · exact hrs (Fin.ext h1)
      · exact h1 (List.mem_toFinset.mp hmem))⟩

/-! ### 2. Upper Bounds for $\mathrm{spum}(P_n)$ (Theorem 3.2, Table 1, Conjecture 3.4) -/

private lemma int_div_toNat_mul {num d : ℤ} (hd : 0 < d) (h0 : 0 ≤ num) (hm : num % d = 0) :
    ((num / d).toNat : ℤ) * d = num := by
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 hd.le)]
  exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hm)

private lemma spum_pathGraph_le_even {n : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0) :
    ∃ L : Finset ℤ, IsSumLabelingWith (SimpleGraph.pathGraph n) 1 L ∧ labelRange L = 2 * n - 1 := by
  let L : Finset ℤ := (Finset.range (n - 1)).image (fun t : ℕ ↦ 2 * (t : ℤ) + 1) ∪
    {2 * (n : ℤ) - 4, 2 * (n : ℤ)}
  have hmem_L : ∀ x : ℤ, x ∈ L ↔
      x = 2 * (n : ℤ) - 4 ∨ x = 2 * (n : ℤ) ∨ (1 ≤ x ∧ x ≤ 2 * (n : ℤ) - 3 ∧ x % 2 = 1) := by
    intro x; simp only [L, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 2) (by omega : 0 ≤ x - 1) (by omega)
        exact Or.inl ⟨((x - 1) / 2).toNat, by omega, by omega⟩
  let f : Fin n → ℤ := fun i ↦
    if i.1 = 0 then 2 * (n : ℤ) - 4
    else if i.1 % 2 = 1 then 2 * (i.1 : ℤ) - 1
    else 2 * (n : ℤ) - 2 * (i.1 : ℤ) - 1
  have hf_spec : ∀ i : Fin n, (i.1 = 0 ∧ f i = 2 * (n : ℤ) - 4) ∨
      (1 ≤ i.1 ∧ i.1 % 2 = 1 ∧ f i = 2 * (i.1 : ℤ) - 1) ∨
      (2 ≤ i.1 ∧ i.1 % 2 = 0 ∧ f i = 2 * (n : ℤ) - 2 * (i.1 : ℤ) - 1) := fun i ↦ by
    dsimp [f]; split_ifs with h0 h1
    · exact Or.inl ⟨h0, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, h1, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)
  refine ⟨L, ⟨fun x hx ↦ by rcases (hmem_L x).mp hx with rfl | rfl | ⟨h1, _, _⟩ <;> omega,
    ⟨pathGraphIsoOfLabels f (fun _ ↦ 2 * (n : ℤ))
      (fun i ↦ (hmem_L _).mpr (by
        rcases hf_spec i with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he]
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
      (fun _ ↦ (hmem_L _).mpr (Or.inr (Or.inl rfl)))
      (fun i j hij ↦ Fin.ext (by
        rcases hf_spec i with ⟨_, hi⟩ | ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;>
          rcases hf_spec j with ⟨_, hj⟩ | ⟨_, _, hj⟩ | ⟨_, _, hj⟩ <;>
          rw [hi, hj] at hij <;> omega))
      (fun r s _ ↦ Subsingleton.elim r s)
      (fun i _ h ↦ by
        rcases hf_spec i with ⟨_, hi⟩ | ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;> rw [hi] at h <;> omega)
      (fun y hy ↦ by
        rcases (hmem_L y).mp hy with rfl | rfl | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨⟨0, by omega⟩, by simp [f]⟩
        · exact Or.inr ⟨0, rfl⟩
        · by_cases hmod : y % 4 = 1
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 2) (by omega : 0 ≤ y + 1) (by omega)
            refine Or.inl ⟨⟨((y + 1) / 2).toNat, by omega⟩, ?_⟩; dsimp [f]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 2)
              (by omega : 0 ≤ 2 * (n : ℤ) - 1 - y) (by omega)
            refine Or.inl ⟨⟨((2 * (n : ℤ) - 1 - y) / 2).toNat, by omega⟩, ?_⟩
            dsimp [f]; split_ifs <;> omega)
      (fun i hi ↦ (hmem_L _).mpr (by
        have hcast1 : ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 := Nat.cast_succ i.1
        have hmod1 : (i.1 + 1) % 2 = 1 - i.1 % 2 := by omega
        rcases hf_spec i with ⟨_, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          rcases hf_spec ⟨i.1 + 1, hi⟩ with ⟨_, hj'⟩ | ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ <;>
          rw [hi', hj'] <;> simp only [hcast1] at *
        all_goals first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | omega))
      (fun i j hij hmem ↦ by
        rcases (hmem_L _).mp hmem with hsum | hsum | ⟨_, _, hsum⟩ <;>
          rcases hf_spec i with ⟨_, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          rcases hf_spec j with ⟨_, hj'⟩ | ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ <;>
          (rw [hi', hj'] at hsum; omega))
      (fun i _ hmem ↦ by
        rcases (hmem_L _).mp hmem with hsum | hsum | ⟨_, hsum, _⟩ <;>
          rcases hf_spec i with ⟨_, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          (rw [hi'] at hsum; omega))
      (fun _ _ hne _ ↦ hne (Subsingleton.elim _ _))⟩⟩, ?_⟩
  have hrng := labelRange_eq_of_bounds (L := L) ⟨2 * (n : ℤ), (hmem_L _).mpr (Or.inr (Or.inl rfl))⟩
    (a := 1) (b := 2 * (n : ℤ))
    ((hmem_L 1).mpr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
    (fun y hy ↦ by rcases (hmem_L y).mp hy with rfl | rfl | ⟨h1, _, _⟩ <;> omega)
    ((hmem_L (2 * (n : ℤ))).mpr (Or.inr (Or.inl rfl)))
    (fun y hy ↦ by rcases (hmem_L y).mp hy with rfl | rfl | ⟨_, h2, _⟩ <;> omega)
  omega

private def odd3F (m i : ℕ) : ℤ :=
  if i ≤ 2 * m then
    if i % 2 = 0 then 8 * (m : ℤ) + 3 - 4 * (i : ℤ) else 4 * (i : ℤ) + 1
  else if i = 2 * m + 1 then 8 * (m : ℤ)
  else
    let j := i - (2 * m + 2)
    if j % 2 = 0 then 4 * (j : ℤ) + 1 else 8 * (m : ℤ) + 3 - 4 * (j : ℤ)

private lemma odd3F_spec (m i : ℕ) :
    (i ≤ 2 * m ∧ (i : ℤ) % 2 = 0 ∧ odd3F m i = 8 * (m : ℤ) + 3 - 4 * (i : ℤ)) ∨
    (i ≤ 2 * m ∧ (i : ℤ) % 2 = 1 ∧ odd3F m i = 4 * (i : ℤ) + 1) ∨
    (i = 2 * m + 1 ∧ odd3F m i = 8 * (m : ℤ)) ∨
    (2 * m + 2 ≤ i ∧ ((i : ℤ) - (2 * m + 2)) % 2 = 0 ∧
      odd3F m i = 4 * ((i : ℤ) - (2 * m + 2)) + 1) ∨
    (2 * m + 2 ≤ i ∧ ((i : ℤ) - (2 * m + 2)) % 2 = 1 ∧
      odd3F m i = 8 * (m : ℤ) + 3 - 4 * ((i : ℤ) - (2 * m + 2))) := by
  dsimp [odd3F]; split_ifs with h1 h2 h3 h4
  · exact Or.inl ⟨h1, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, by omega, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))

private lemma spum_pathGraph_le_odd3 {m : ℕ} (hm : 2 ≤ m) :
    ∃ L : Finset ℤ, IsSumLabelingWith (SimpleGraph.pathGraph (4 * m + 3)) 1 L ∧
      labelRange L = 2 * (4 * m + 3) + 1 := by
  let n := 4 * m + 3
  let L : Finset ℤ := (Finset.range (n - 1)).image (fun t : ℕ ↦ 2 * (t : ℤ) + 1) ∪
    {8 * (m : ℤ), 8 * (m : ℤ) + 8}
  have hmem_L : ∀ x : ℤ, x ∈ L ↔
      x = 8 * (m : ℤ) ∨ x = 8 * (m : ℤ) + 8 ∨ (1 ≤ x ∧ x ≤ 8 * (m : ℤ) + 3 ∧ x % 2 = 1) := by
    intro x; simp only [L, n, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 2) (by omega : 0 ≤ x - 1) (by omega)
        exact Or.inl ⟨((x - 1) / 2).toNat, by omega, by omega⟩
  let f : Fin n → ℤ := fun i ↦ odd3F m i.1
  refine ⟨L, ⟨fun x hx ↦ by rcases (hmem_L x).mp hx with rfl | rfl | ⟨h1, _, _⟩ <;> omega,
    ⟨pathGraphIsoOfLabels f (fun _ ↦ 8 * (m : ℤ) + 8)
      (fun i ↦ (hmem_L _).mpr (by
        have hi_lt : (i.1 : ℤ) < 4 * m + 3 := by exact_mod_cast i.2
        rcases odd3F_spec m i.1 with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ |
          ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> dsimp [f] <;> rw [he]
        all_goals first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
      (fun _ ↦ (hmem_L _).mpr (Or.inr (Or.inl rfl)))
      (fun i j hij ↦ Fin.ext (by
        dsimp [f] at hij
        rcases odd3F_spec m i.1 with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi⟩ |
          ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;>
          rcases odd3F_spec m j.1 with ⟨_, _, hj⟩ | ⟨_, _, hj⟩ | ⟨_, hj⟩ |
          ⟨_, _, hj⟩ | ⟨_, _, hj⟩ <;>
          rw [hi, hj] at hij <;> omega))
      (fun r s _ ↦ Subsingleton.elim r s)
      (fun i _ h ↦ by
        have hi_lt : (i.1 : ℤ) < 4 * m + 3 := by exact_mod_cast i.2
        dsimp [f] at h
        rcases odd3F_spec m i.1 with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi⟩ |
          ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;> rw [hi] at h <;> omega)
      (fun y hy ↦ by
        rcases (hmem_L y).mp hy with rfl | rfl | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨⟨2 * m + 1, by omega⟩, by simp [f, odd3F]⟩
        · exact Or.inr ⟨0, rfl⟩
        · have hy8 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
          rcases hy8 with hm1 | hm3 | hm5 | hm7
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 4) (by omega : 0 ≤ y - 1) (by omega)
            refine Or.inl ⟨⟨2 * m + 2 + ((y - 1) / 4).toNat, by omega⟩, ?_⟩
            dsimp [f, odd3F]; simp only [Nat.add_sub_cancel_left]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 4)
              (by omega : 0 ≤ 8 * (m : ℤ) + 3 - y) (by omega)
            refine Or.inl ⟨⟨((8 * (m : ℤ) + 3 - y) / 4).toNat, by omega⟩, ?_⟩
            dsimp [f, odd3F]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 4) (by omega : 0 ≤ y - 1) (by omega)
            refine Or.inl ⟨⟨((y - 1) / 4).toNat, by omega⟩, ?_⟩
            dsimp [f, odd3F]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 4)
              (by omega : 0 ≤ 8 * (m : ℤ) + 3 - y) (by omega)
            refine Or.inl ⟨⟨2 * m + 2 + ((8 * (m : ℤ) + 3 - y) / 4).toNat, by omega⟩, ?_⟩
            dsimp [f, odd3F]; simp only [Nat.add_sub_cancel_left]; split_ifs <;> omega)
      (fun i hi ↦ (hmem_L _).mpr (by
        have hi_lt : (i.1 : ℤ) + 1 < 4 * m + 3 := by exact_mod_cast hi
        have hcast1 : ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 := Nat.cast_succ i.1
        dsimp [f]
        rcases odd3F_spec m i.1 with ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, hi'⟩ |
          ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          rcases odd3F_spec m (i.1 + 1) with ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ | ⟨_, hj'⟩ |
          ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ <;>
          rw [hi', hj'] <;> simp only [hcast1] at *
        all_goals first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) | omega))
      (fun i j hij hmem ↦ by
        have hi_lt : (i.1 : ℤ) < 4 * m + 3 := by exact_mod_cast i.2
        have hj_lt : (j.1 : ℤ) < 4 * m + 3 := by exact_mod_cast j.2
        change odd3F m i.1 + odd3F m j.1 ∈ L at hmem
        rcases (hmem_L _).mp hmem with hsum | hsum | ⟨_, _, hsum⟩ <;>
          rcases odd3F_spec m i.1 with ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, hi'⟩ |
          ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          rcases odd3F_spec m j.1 with ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ | ⟨_, hj'⟩ |
          ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ <;>
          (rw [hi', hj'] at hsum; omega))
      (fun i _ hmem ↦ by
        have hi_lt : (i.1 : ℤ) < 4 * m + 3 := by exact_mod_cast i.2
        change odd3F m i.1 + (8 * (m : ℤ) + 8) ∈ L at hmem
        rcases (hmem_L _).mp hmem with hsum | hsum | ⟨_, hsum, _⟩ <;>
          rcases odd3F_spec m i.1 with ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, hi'⟩ |
          ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          (rw [hi'] at hsum; omega))
      (fun _ _ hne _ ↦ hne (Subsingleton.elim _ _))⟩⟩, ?_⟩
  have hrng := labelRange_eq_of_bounds (L := L)
    ⟨8 * (m : ℤ) + 8, (hmem_L _).mpr (Or.inr (Or.inl rfl))⟩
    (a := 1) (b := 8 * (m : ℤ) + 8)
    ((hmem_L 1).mpr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
    (fun y hy ↦ by rcases (hmem_L y).mp hy with rfl | rfl | ⟨h1, _, _⟩ <;> omega)
    ((hmem_L (8 * (m : ℤ) + 8)).mpr (Or.inr (Or.inl rfl)))
    (fun y hy ↦ by rcases (hmem_L y).mp hy with rfl | rfl | ⟨_, h2, _⟩ <;> omega)
  omega

private def odd1F (m i : ℕ) : ℤ :=
  if i ≤ 2 * m - 2 then
    if i % 2 = 0 then 8 * (m : ℤ) - 3 - 4 * (i : ℤ) else 4 * (i : ℤ) + 3
  else if i = 2 * m - 1 then 8 * (m : ℤ) - 4
  else
    let j := i - 2 * m
    if j % 2 = 0 then 4 * (j : ℤ) + 1 else 8 * (m : ℤ) - 1 - 4 * (j : ℤ)

private lemma odd1F_spec (m i : ℕ) :
    (i ≤ 2 * m - 2 ∧ (i : ℤ) % 2 = 0 ∧ odd1F m i = 8 * (m : ℤ) - 3 - 4 * (i : ℤ)) ∨
    (i ≤ 2 * m - 2 ∧ (i : ℤ) % 2 = 1 ∧ odd1F m i = 4 * (i : ℤ) + 3) ∨
    (i = 2 * m - 1 ∧ odd1F m i = 8 * (m : ℤ) - 4) ∨
    (2 * m ≤ i ∧ ((i : ℤ) - 2 * m) % 2 = 0 ∧ odd1F m i = 4 * ((i : ℤ) - 2 * m) + 1) ∨
    (2 * m ≤ i ∧ ((i : ℤ) - 2 * m) % 2 = 1 ∧
      odd1F m i = 8 * (m : ℤ) - 1 - 4 * ((i : ℤ) - 2 * m)) := by
  dsimp [odd1F]; split_ifs with h1 h2 h3 h4
  · exact Or.inl ⟨h1, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, by omega, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))

private lemma spum_pathGraph_le_odd1 {m : ℕ} (hm : 2 ≤ m) :
    ∃ L : Finset ℤ, IsSumLabelingWith (SimpleGraph.pathGraph (4 * m + 1)) 1 L ∧
      labelRange L = 2 * (4 * m + 1) + 1 := by
  let n := 4 * m + 1
  let L : Finset ℤ := (Finset.range (n - 2)).image (fun t : ℕ ↦ 2 * (t : ℤ) + 1) ∪
    {8 * (m : ℤ) - 4, 8 * (m : ℤ) + 1, 8 * (m : ℤ) + 4}
  have hmem_L : ∀ x : ℤ, x ∈ L ↔
      x = 8 * (m : ℤ) - 4 ∨ x = 8 * (m : ℤ) + 4 ∨ x = 8 * (m : ℤ) + 1 ∨
      (1 ≤ x ∧ x ≤ 8 * (m : ℤ) - 3 ∧ x % 2 = 1) := by
    intro x; simp only [L, n, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 2) (by omega : 0 ≤ x - 1) (by omega)
        exact Or.inl ⟨((x - 1) / 2).toNat, by omega, by omega⟩
  let f : Fin n → ℤ := fun i ↦ odd1F m i.1
  refine ⟨L, ⟨fun x hx ↦ by rcases (hmem_L x).mp hx with rfl | rfl | rfl | ⟨h1, _, _⟩ <;> omega,
    ⟨pathGraphIsoOfLabels f (fun _ ↦ 8 * (m : ℤ) + 4)
      (fun i ↦ (hmem_L _).mpr (by
        have hi2 := i.2
        have hi_lt : (i.1 : ℤ) < 4 * m + 1 := by exact_mod_cast i.2
        rcases odd1F_spec m i.1 with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ |
          ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> dsimp [f] <;> rw [he]
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
        · exact Or.inl rfl
        · by_cases h4m : i.1 = 4 * m
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
      (fun _ ↦ (hmem_L _).mpr (Or.inr (Or.inl rfl)))
      (fun i j hij ↦ Fin.ext (by
        dsimp [f] at hij
        rcases odd1F_spec m i.1 with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi⟩ |
          ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;>
          rcases odd1F_spec m j.1 with ⟨_, _, hj⟩ | ⟨_, _, hj⟩ | ⟨_, hj⟩ |
          ⟨_, _, hj⟩ | ⟨_, _, hj⟩ <;>
          rw [hi, hj] at hij <;> omega))
      (fun r s _ ↦ Subsingleton.elim r s)
      (fun i _ h ↦ by
        have hi_lt : (i.1 : ℤ) < 4 * m + 1 := by exact_mod_cast i.2
        dsimp [f] at h
        rcases odd1F_spec m i.1 with ⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi⟩ |
          ⟨_, _, hi⟩ | ⟨_, _, hi⟩ <;> rw [hi] at h <;> omega)
      (fun y hy ↦ by
        rcases (hmem_L y).mp hy with rfl | rfl | rfl | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨⟨2 * m - 1, by omega⟩, by dsimp [f, odd1F]; split_ifs <;> omega⟩
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl ⟨⟨4 * m, by omega⟩, by dsimp [f, odd1F]; split_ifs <;> omega⟩
        · have hy8 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
          rcases hy8 with hm1 | hm3 | hm5 | hm7
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 4) (by omega : 0 ≤ y - 1) (by omega)
            refine Or.inl ⟨⟨2 * m + ((y - 1) / 4).toNat, by omega⟩, ?_⟩
            dsimp [f, odd1F]; simp only [Nat.add_sub_cancel_left]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 4)
              (by omega : 0 ≤ 8 * (m : ℤ) - 1 - y) (by omega)
            refine Or.inl ⟨⟨2 * m + ((8 * (m : ℤ) - 1 - y) / 4).toNat, by omega⟩, ?_⟩
            dsimp [f, odd1F]; simp only [Nat.add_sub_cancel_left]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 4)
              (by omega : 0 ≤ 8 * (m : ℤ) - 3 - y) (by omega)
            refine Or.inl ⟨⟨((8 * (m : ℤ) - 3 - y) / 4).toNat, by omega⟩, ?_⟩
            dsimp [f, odd1F]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 4) (by omega : 0 ≤ y - 3) (by omega)
            refine Or.inl ⟨⟨((y - 3) / 4).toNat, by omega⟩, ?_⟩
            dsimp [f, odd1F]; split_ifs <;> omega)
      (fun i hi ↦ (hmem_L _).mpr (by
        have hi_lt : (i.1 : ℤ) + 1 < 4 * m + 1 := by exact_mod_cast hi
        have hcast1 : ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 := Nat.cast_succ i.1
        dsimp [f]
        rcases odd1F_spec m i.1 with ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, hi'⟩ |
          ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          rcases odd1F_spec m (i.1 + 1) with ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ | ⟨_, hj'⟩ |
          ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ <;>
          rw [hi', hj'] <;> simp only [hcast1] at *
        all_goals first
          | exact Or.inl (by omega)
          | exact Or.inr (Or.inl (by omega))
          | exact Or.inr (Or.inr (Or.inl (by omega)))
          | exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
      (fun i j hij hmem ↦ by
        have hi_lt : (i.1 : ℤ) < 4 * m + 1 := by exact_mod_cast i.2
        have hj_lt : (j.1 : ℤ) < 4 * m + 1 := by exact_mod_cast j.2
        change odd1F m i.1 + odd1F m j.1 ∈ L at hmem
        rcases (hmem_L _).mp hmem with hsum | hsum | hsum | ⟨_, _, hsum⟩ <;>
          rcases odd1F_spec m i.1 with ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, hi'⟩ |
          ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          rcases odd1F_spec m j.1 with ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ | ⟨_, hj'⟩ |
          ⟨_, _, hj'⟩ | ⟨_, _, hj'⟩ <;>
          (rw [hi', hj'] at hsum; omega))
      (fun i _ hmem ↦ by
        have hi_lt : (i.1 : ℤ) < 4 * m + 1 := by exact_mod_cast i.2
        change odd1F m i.1 + (8 * (m : ℤ) + 4) ∈ L at hmem
        rcases (hmem_L _).mp hmem with hsum | hsum | hsum | ⟨_, hsum, _⟩ <;>
          rcases odd1F_spec m i.1 with ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ | ⟨_, hi'⟩ |
          ⟨_, _, hi'⟩ | ⟨_, _, hi'⟩ <;>
          (rw [hi'] at hsum; omega))
      (fun _ _ hne _ ↦ hne (Subsingleton.elim _ _))⟩⟩, ?_⟩
  have hrng := labelRange_eq_of_bounds (L := L)
    ⟨8 * (m : ℤ) + 4, (hmem_L _).mpr (Or.inr (Or.inl rfl))⟩
    (a := 1) (b := 8 * (m : ℤ) + 4)
    ((hmem_L 1).mpr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
    (fun y hy ↦ by rcases (hmem_L y).mp hy with rfl | rfl | rfl | ⟨h1, _, _⟩ <;> omega)
    ((hmem_L (8 * (m : ℤ) + 4)).mpr (Or.inr (Or.inl rfl)))
    (fun y hy ↦ by rcases (hmem_L y).mp hy with rfl | rfl | rfl | ⟨_, h2, _⟩ <;> omega)
  omega

private lemma spum_pathGraph_le_of_witness {n : ℕ} (r : ℕ) (hn : 3 ≤ n) (vs isos : List ℤ)
    (hw : checkWitness n 1 vs isos = true) (hpos : (vs ++ isos).all (fun x ↦ decide (0 < x)) = true)
    (hrng : labelRange (vs ++ isos).toFinset ≤ r) :
    sumNumber (SimpleGraph.pathGraph n) = 1 ∧ spum (SimpleGraph.pathGraph n) ≤ r := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hL : IsSumLabelingWith (SimpleGraph.pathGraph n) 1 (vs ++ isos).toFinset :=
    ⟨fun x hx ↦ by
      rw [List.all_eq_true] at hpos
      exact of_decide_eq_true (hpos x (List.mem_toFinset.mp hx)), checkWitness_sound hw⟩
  have hσ : sumNumber (SimpleGraph.pathGraph n) = 1 := le_antisymm
    (sumNumber_le_of_isSumLabelingWith hL)
    (sumNumber_pos_of_no_isolated (pathGraph_not_isIsolated (by omega : 2 ≤ n)))
  exact ⟨hσ, (spum_le_of_labeling (hσ ▸ hL)).trans hrng⟩

/-- **Theorem 3.2**:
For `n ≥ 3`, `spum (pathGraph n) ≤ if n % 2 = 1 then 2 * n + 1 else 2 * n - 1`. -/
theorem spum_pathGraph_le {n : ℕ} (hn : 3 ≤ n) :
    spum (SimpleGraph.pathGraph n) ≤ if n % 2 = 1 then 2 * n + 1 else 2 * n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h_of_ex : (∃ L : Finset ℤ, IsSumLabelingWith (SimpleGraph.pathGraph n) 1 L ∧
      labelRange L ≤ if n % 2 = 1 then 2 * n + 1 else 2 * n - 1) →
      spum (SimpleGraph.pathGraph n) ≤ if n % 2 = 1 then 2 * n + 1 else 2 * n - 1 := by
    rintro ⟨L, hL, hr⟩
    have hσ : sumNumber (SimpleGraph.pathGraph n) = 1 := le_antisymm
      (sumNumber_le_of_isSumLabelingWith hL)
      (sumNumber_pos_of_no_isolated (pathGraph_not_isIsolated (by omega : 2 ≤ n)))
    exact (spum_le_of_labeling (hσ ▸ hL)).trans hr
  by_cases heven : n % 2 = 0
  · obtain ⟨L, hL, hr⟩ := spum_pathGraph_le_even (by omega) heven
    exact h_of_ex ⟨L, hL, by split_ifs <;> omega⟩
  · by_cases hn3 : n = 3
    · subst hn3; exact (spum_pathGraph_le_of_witness 7 (by omega) [2, 1, 3] [4]
        (by decide) (by decide) (by decide)).2
    by_cases hn5 : n = 5
    · subst hn5; exact (spum_pathGraph_le_of_witness 11 (by omega) [5, 1, 4, 2, 6] [8]
        (by decide) (by decide) (by decide)).2
    by_cases hn7 : n = 7
    · subst hn7; exact (spum_pathGraph_le_of_witness 15 (by omega) [9, 4, 2, 7, 6, 1, 12] [13]
        (by decide) (by decide) (by decide)).2
    have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
      obtain ⟨L, hL, hr⟩ := spum_pathGraph_le_odd1 (m := k) (by omega)
      exact h_of_ex ⟨L, hL, by split_ifs <;> omega⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
      obtain ⟨L, hL, hr⟩ := spum_pathGraph_le_odd3 (m := k) (by omega)
      exact h_of_ex ⟨L, hL, by split_ifs <;> omega⟩

/-- For all `n ≥ 3`, `sumNumber (SimpleGraph.pathGraph n) = 1` (`\cite{harary1990sum}`). -/
theorem sumNumber_pathGraph {n : ℕ} (hn : 3 ≤ n) : sumNumber (SimpleGraph.pathGraph n) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hge := sumNumber_pos_of_no_isolated (pathGraph_not_isIsolated (by omega : 2 ≤ n))
  by_cases heven : n % 2 = 0
  · obtain ⟨L, hL, _⟩ := spum_pathGraph_le_even (by omega) heven
    exact le_antisymm (sumNumber_le_of_isSumLabelingWith hL) hge
  · by_cases hn3 : n = 3
    · subst hn3; exact (spum_pathGraph_le_of_witness 7 (by omega) [2, 1, 3] [4]
        (by decide) (by decide) (by decide)).1
    by_cases hn5 : n = 5
    · subst hn5; exact (spum_pathGraph_le_of_witness 11 (by omega) [5, 1, 4, 2, 6] [8]
        (by decide) (by decide) (by decide)).1
    by_cases hn7 : n = 7
    · subst hn7; exact (spum_pathGraph_le_of_witness 15 (by omega) [9, 4, 2, 7, 6, 1, 12] [13]
        (by decide) (by decide) (by decide)).1
    have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
      obtain ⟨L, hL, _⟩ := spum_pathGraph_le_odd1 (m := k) (by omega)
      exact le_antisymm (sumNumber_le_of_isSumLabelingWith hL) hge
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
      obtain ⟨L, hL, _⟩ := spum_pathGraph_le_odd3 (m := k) (by omega)
      exact le_antisymm (sumNumber_le_of_isSumLabelingWith hL) hge

/-- **Table 1 (`3 ≤ n ≤ 6`)**: `spum (SimpleGraph.pathGraph n) = 2 * n - 3` for `3 ≤ n ≤ 6`. -/
theorem spum_pathGraph_eq_of_le_six {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≤ 6) :
    spum (SimpleGraph.pathGraph n) = 2 * n - 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hge := spum_ge_degree_bound (SimpleGraph.pathGraph n) (pathGraph_not_isIsolated (by omega))
  rw [Fintype.card_fin, pathGraph_maxDegree hn, pathGraph_minDegree (by omega)] at hge
  have hle : spum (SimpleGraph.pathGraph n) ≤ 2 * n - 3 := by
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl | rfl
    · exact (spum_pathGraph_le_of_witness 3 (by omega) [2, 1, 3] [4]
        (by decide) (by decide) (by decide)).2
    · exact (spum_pathGraph_le_of_witness 5 (by omega) [3, 1, 2, 4] [6]
        (by decide) (by decide) (by decide)).2
    · exact (spum_pathGraph_le_of_witness 7 (by omega) [5, 1, 4, 2, 6] [8]
        (by decide) (by decide) (by decide)).2
    · exact (spum_pathGraph_le_of_witness 9 (by omega) [7, 2, 5, 4, 1, 9] [10]
        (by decide) (by decide) (by decide)).2
  omega

/-- **Table 1 (`7 ≤ n ≤ 15`) and Remark 3.3**: upper bounds realized by the Table 1 labelings
for `n = 7, 8, 9` and Theorem 3.2 for `n = 10..15`, plus strictness remarks for `n = 4, 6`. -/
theorem spum_pathGraph_table1_and_remarks :
    spum (SimpleGraph.pathGraph 7) ≤ 12 ∧
    spum (SimpleGraph.pathGraph 8) ≤ 15 ∧
    spum (SimpleGraph.pathGraph 9) ≤ 19 ∧
    (spum (SimpleGraph.pathGraph 4) = 5 ∧ 5 < 2 * 4 - 1) ∧
    (spum (SimpleGraph.pathGraph 6) = 9 ∧ 9 < 2 * 6 - 1) := by
  refine ⟨?_, ?_, ?_, ⟨spum_pathGraph_eq_of_le_six (by omega) (by omega), by omega⟩,
    ⟨spum_pathGraph_eq_of_le_six (by omega) (by omega), by omega⟩⟩
  · exact (spum_pathGraph_le_of_witness 12 (by omega) [9, 4, 2, 7, 6, 1, 12] [13]
      (by decide) (by decide) (by decide)).2
  · exact (spum_pathGraph_le_of_witness 15 (by omega) [12, 4, 2, 7, 9, 6, 1, 15] [16]
      (by decide) (by decide) (by decide)).2
  · exact (spum_pathGraph_le_of_witness 19 (by omega) [17, 1, 4, 8, 12, 5, 15, 2, 18] [20]
      (by decide) (by decide) (by decide)).2

/-- **Table 1 (`10 ≤ n ≤ 15`)**: explicit Table 1 witness labelings (`main.tex:220-225`)
establishing the upper bounds for `P_{10}` through `P_{15}`. -/
theorem spum_pathGraph_table1_ten_to_fifteen_le :
    spum (SimpleGraph.pathGraph 10) ≤ 19 ∧
    spum (SimpleGraph.pathGraph 11) ≤ 23 ∧
    spum (SimpleGraph.pathGraph 12) ≤ 23 ∧
    spum (SimpleGraph.pathGraph 13) ≤ 27 ∧
    spum (SimpleGraph.pathGraph 14) ≤ 27 ∧
    spum (SimpleGraph.pathGraph 15) ≤ 31 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (spum_pathGraph_le_of_witness 19 (by omega)
      [16, 1, 15, 5, 11, 9, 7, 13, 3, 17] [20] (by decide) (by decide) (by decide)).2
  · exact (spum_pathGraph_le_of_witness 23 (by omega)
      [17, 7, 9, 15, 1, 16, 3, 13, 11, 5, 19] [24] (by decide) (by decide) (by decide)).2
  · exact (spum_pathGraph_le_of_witness 23 (by omega)
      [20, 1, 19, 5, 15, 9, 11, 13, 7, 17, 3, 21] [24] (by decide) (by decide) (by decide)).2
  · exact (spum_pathGraph_le_of_witness 27 (by omega)
      [21, 7, 13, 15, 5, 20, 1, 19, 9, 11, 17, 3, 25] [28] (by decide) (by decide) (by decide)).2
  · exact (spum_pathGraph_le_of_witness 27 (by omega)
      [24, 1, 23, 5, 19, 9, 15, 13, 11, 17, 7, 21, 3, 25] [28]
      (by decide) (by decide) (by decide)).2
  · exact (spum_pathGraph_le_of_witness 31 (by omega)
      [25, 7, 17, 15, 9, 23, 1, 24, 3, 21, 11, 13, 19, 5, 27] [32]
      (by decide) (by decide) (by decide)).2

/-- **Conjecture 3.4**:
For `n ≥ 8`, `spum (pathGraph n) = if n % 2 = 1 then 2 * n + 1 else 2 * n - 1`. -/
def ConjectureSpumPathGraph : Prop :=
  ∀ n : ℕ, 8 ≤ n → spum (SimpleGraph.pathGraph n) = if n % 2 = 1 then 2 * n + 1 else 2 * n - 1

/-- Definitional unfolding of `ConjectureSpumPathGraph`. -/
lemma conjectureSpumPathGraph_def :
    ConjectureSpumPathGraph =
      ∀ n : ℕ, 8 ≤ n →
        spum (SimpleGraph.pathGraph n) = if n % 2 = 1 then 2 * n + 1 else 2 * n - 1 :=
  rfl

/-! ### 3. Lower Bound for $\mathrm{spum}(P_n)$ ($n \ge 7$) and Theorem 3.1 -/

/-- **Theorem 3.5**:
For all `n ≥ 7`, `2 * n - 2 ≤ spum (SimpleGraph.pathGraph n)`. -/
theorem le_spum_pathGraph {n : ℕ} (hn : 7 ≤ n) :
    2 * n - 2 ≤ spum (SimpleGraph.pathGraph n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hσ := sumNumber_pathGraph (by omega : 3 ≤ n)
  obtain ⟨L, hL, hr⟩ := exists_spum_labeling (SimpleGraph.pathGraph n)
  rw [hσ] at hL; rw [← hr]; by_contra hlt; push Not at hlt
  obtain ⟨a1, ha1_ge, ha1_ub, hn19, hvalid, e, hIcc, hS_sub, hL_eq, hcardS⟩ :=
    pathGraph_ext_pair_exists hn hL hlt
  have ha1_3 : 3 * a1 ≤ 2 * n - 5 :=
    (by decide : ∀ m : Fin 20, ∀ k : Fin 16,
      validPairNat m.1 k.1 = true → 3 * k.1 ≤ 2 * m.1 - 5)
      ⟨n, by omega⟩ ⟨a1, by omega⟩ hvalid
  exact checkPair_false_of_labeling hn ha1_ge ha1_3
    (checkPair_all_valid hn hn19 ha1_ge ha1_ub hvalid) e hIcc hS_sub hL_eq hcardS

/-- From Table 1 and Theorem 3.5, `spum (SimpleGraph.pathGraph 7) = 12`. -/
theorem spum_pathGraph_seven : spum (SimpleGraph.pathGraph 7) = 12 :=
  le_antisymm spum_pathGraph_table1_and_remarks.1 (le_spum_pathGraph (by omega : 7 ≤ 7))

/-- **Remark 3.3**: the Theorem 3.2 upper
bound is strictly non-sharp for even `n ∈ {4, 6}` and odd `n ∈ {3, 5, 7}`. -/
theorem spum_pathGraph_remark3_3_strict :
    (spum (SimpleGraph.pathGraph 3) = 3 ∧ 3 < 2 * 3 + 1) ∧
    (spum (SimpleGraph.pathGraph 4) = 5 ∧ 5 < 2 * 4 - 1) ∧
    (spum (SimpleGraph.pathGraph 5) = 7 ∧ 7 < 2 * 5 + 1) ∧
    (spum (SimpleGraph.pathGraph 6) = 9 ∧ 9 < 2 * 6 - 1) ∧
    (spum (SimpleGraph.pathGraph 7) = 12 ∧ 12 < 2 * 7 + 1) :=
  ⟨⟨spum_pathGraph_eq_of_le_six (by omega) (by omega), by omega⟩,
   ⟨spum_pathGraph_eq_of_le_six (by omega) (by omega), by omega⟩,
   ⟨spum_pathGraph_eq_of_le_six (by omega) (by omega), by omega⟩,
   ⟨spum_pathGraph_eq_of_le_six (by omega) (by omega), by omega⟩,
   ⟨spum_pathGraph_seven, by omega⟩⟩

/-- **Theorem 3.1**:
For `3 ≤ n ≤ 6`, `spum (pathGraph n) = 2 * n - 3`, and for `n ≥ 7`,
`2 * n - 2 ≤ spum (pathGraph n) ≤ if n % 2 = 1 then 2 * n + 1 else 2 * n - 1`. -/
theorem spum_pathGraph_bounds {n : ℕ} (hn : 3 ≤ n) :
    (n ≤ 6 → spum (SimpleGraph.pathGraph n) = 2 * n - 3) ∧
    (7 ≤ n → 2 * n - 2 ≤ spum (SimpleGraph.pathGraph n) ∧
      spum (SimpleGraph.pathGraph n) ≤ if n % 2 = 1 then 2 * n + 1 else 2 * n - 1) :=
  ⟨fun hn6 ↦ spum_pathGraph_eq_of_le_six hn hn6,
   fun hn7 ↦ ⟨le_spum_pathGraph hn7, spum_pathGraph_le hn⟩⟩

/-! ### 4. Sum-Diameter and Integral Sum-Diameter of Paths -/

/-- **Proposition 9.3**:
For `n ≥ 3`, `2 * n - 3 ≤ sumDiameter (pathGraph n)` and
`sumDiameter (pathGraph n) ≤ if n % 2 = 1 then 2 * n + 1 else 2 * n - 1`. -/
theorem sumDiameter_pathGraph_bounds {n : ℕ} (hn : 3 ≤ n) :
    2 * n - 3 ≤ sumDiameter (SimpleGraph.pathGraph n) ∧
      sumDiameter (SimpleGraph.pathGraph n) ≤ if n % 2 = 1 then 2 * n + 1 else 2 * n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hge := sumDiameter_ge_degree_bound (SimpleGraph.pathGraph n)
    (pathGraph_not_isIsolated (by omega))
  rw [Fintype.card_fin, pathGraph_maxDegree hn, pathGraph_minDegree (by omega)] at hge
  exact ⟨by omega, (sumDiameter_le_spum _).trans (spum_pathGraph_le hn)⟩

/-- **Proposition 9.4**:
For `n ≥ 3`, `2 * n - 3 ≤ sumDiameter (pathGraph n) ∧ sumDiameter (pathGraph n) ≤ 2 * n - 2`,
witnessed by `L = [n - 1, 2n - 2] ∪ {3n - 4, 3n - 3}` with two isolated vertices. -/
theorem sumDiameter_pathGraph_le {n : ℕ} (hn : 3 ≤ n) :
    2 * n - 3 ≤ sumDiameter (SimpleGraph.pathGraph n) ∧
      sumDiameter (SimpleGraph.pathGraph n) ≤ 2 * n - 2 := by
  refine ⟨(sumDiameter_pathGraph_bounds hn).1, ?_⟩
  let L : Finset ℤ := Finset.Icc ((n : ℤ) - 1) (2 * (n : ℤ) - 2) ∪
    {3 * (n : ℤ) - 4, 3 * (n : ℤ) - 3}
  let f : Fin n → ℤ := fun i ↦
    if i.1 % 2 = 0 then 2 * (n : ℤ) - 2 - (i.1 : ℤ) / 2
    else (n : ℤ) - 1 + ((i.1 : ℤ) - 1) / 2
  let iso : Fin 2 → ℤ := fun r ↦ if r.1 = 0 then 3 * (n : ℤ) - 4 else 3 * (n : ℤ) - 3
  have hf_spec : ∀ i : Fin n,
      (i.1 % 2 = 0 ∧ f i = 2 * (n : ℤ) - 2 - (i.1 : ℤ) / 2) ∨
      (i.1 % 2 = 1 ∧ f i = (n : ℤ) - 1 + ((i.1 : ℤ) - 1) / 2) := fun i ↦ by
    dsimp [f]; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨by omega, rfl⟩
  have hmem_L : ∀ x : ℤ, x ∈ L ↔
      x = 3 * (n : ℤ) - 4 ∨ x = 3 * (n : ℤ) - 3 ∨ ((n : ℤ) - 1 ≤ x ∧ x ≤ 2 * (n : ℤ) - 2) := by
    intro x
    simp only [L, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hL_sum : IsSumLabeling (SimpleGraph.pathGraph n) L :=
    ⟨fun x hx ↦ by rcases (hmem_L x).mp hx with rfl | rfl | ⟨h1, _⟩ <;> omega,
     2, ⟨pathGraphIsoOfLabels f iso
      (fun i ↦ (hmem_L _).mpr (Or.inr (Or.inr (by
        have hi_lt : (i.1 : ℤ) < n := by exact_mod_cast i.2
        rcases hf_spec i with ⟨_, hi⟩ | ⟨_, hi⟩ <;> rw [hi] <;> omega))))
      (fun r ↦ (hmem_L _).mpr (by
        dsimp [iso]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)))
      (fun i j hij ↦ Fin.ext (by
        have hi_mZ : (i.1 : ℤ) % 2 = (i.1 % 2 : ℕ) := Int.natCast_emod i.1 2
        have hj_mZ : (j.1 : ℤ) % 2 = (j.1 % 2 : ℕ) := Int.natCast_emod j.1 2
        rcases hf_spec i with ⟨_, hi⟩ | ⟨_, hi⟩ <;> rcases hf_spec j with ⟨_, hj⟩ | ⟨_, hj⟩ <;>
          rw [hi, hj] at hij <;> omega))
      (fun r s hrs ↦ Fin.ext (by dsimp [iso] at hrs; split_ifs at hrs <;> omega))
      (fun i r heq ↦ by
        have hi_lt : (i.1 : ℤ) < n := by exact_mod_cast i.2
        rcases hf_spec i with ⟨_, hi⟩ | ⟨_, hi⟩ <;>
          dsimp [iso] at heq <;> split_ifs at heq <;> omega)
      (fun y hy ↦ by
        rcases (hmem_L y).mp hy with rfl | rfl | ⟨h1, h2⟩
        · exact Or.inr ⟨0, by simp [iso]⟩
        · exact Or.inr ⟨1, by simp [iso]⟩
        · by_cases hmid : 2 * (2 * (n : ℤ) - 2 - y) < n
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 1)
              (by omega : 0 ≤ 2 * (2 * (n : ℤ) - 2 - y)) (by omega)
            refine Or.inl ⟨⟨(2 * (2 * (n : ℤ) - 2 - y)).toNat, by omega⟩, ?_⟩
            dsimp [f]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 1)
              (by omega : 0 ≤ 2 * (y - ((n : ℤ) - 1)) + 1) (by omega)
            refine Or.inl ⟨⟨(2 * (y - ((n : ℤ) - 1)) + 1).toNat, by omega⟩, ?_⟩
            dsimp [f]; split_ifs <;> omega)
      (fun i hi ↦ (hmem_L _).mpr (by
        have hcast1 : ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 := Nat.cast_succ i.1
        have hmod1 : (i.1 + 1) % 2 = 1 - i.1 % 2 := by omega
        have hi_mZ : (i.1 : ℤ) % 2 = (i.1 % 2 : ℕ) := Int.natCast_emod i.1 2
        rcases hf_spec i with ⟨_, hi'⟩ | ⟨_, hi'⟩ <;>
          rcases hf_spec ⟨i.1 + 1, hi⟩ with ⟨_, hj'⟩ | ⟨_, hj'⟩ <;>
          (dsimp only at hj'; rw [hi', hj']; simp only [hcast1] at *)
        all_goals first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega))))
      (fun i j hij hmem ↦ by
        have hi_lt : (i.1 : ℤ) < n := by exact_mod_cast i.2
        have hj_lt : (j.1 : ℤ) < n := by exact_mod_cast j.2
        have hi_mZ : (i.1 : ℤ) % 2 = (i.1 % 2 : ℕ) := Int.natCast_emod i.1 2
        have hj_mZ : (j.1 : ℤ) % 2 = (j.1 % 2 : ℕ) := Int.natCast_emod j.1 2
        change f i + f j ∈ L at hmem
        rcases (hmem_L _).mp hmem with hsum | hsum | ⟨hsum, _⟩ <;>
          rcases hf_spec i with ⟨_, hi'⟩ | ⟨_, hi'⟩ <;>
          rcases hf_spec j with ⟨_, hj'⟩ | ⟨_, hj'⟩ <;>
          (rw [hi', hj'] at hsum; omega))
      (fun i r hmem ↦ by
        have hi_lt : (i.1 : ℤ) < n := by exact_mod_cast i.2
        change f i + iso r ∈ L at hmem
        rcases (hmem_L _).mp hmem with hsum | hsum | ⟨_, hsum⟩ <;>
          rcases hf_spec i with ⟨_, hi'⟩ | ⟨_, hi'⟩ <;>
          (rw [hi'] at hsum; dsimp [iso] at hsum; split_ifs at hsum <;> omega))
      (fun r s hne hmem ↦ by
        change iso r + iso s ∈ L at hmem
        rcases (hmem_L _).mp hmem with hsum | hsum | ⟨_, hsum⟩ <;>
          (dsimp [iso] at hsum; split_ifs at hsum <;> omega))⟩⟩
  have hrng := labelRange_eq_of_bounds (L := L)
    ⟨3 * (n : ℤ) - 3, (hmem_L _).mpr (Or.inr (Or.inl rfl))⟩
    (a := (n : ℤ) - 1) (b := 3 * (n : ℤ) - 3)
    ((hmem_L _).mpr (Or.inr (Or.inr ⟨le_rfl, by omega⟩)))
    (fun y hy ↦ by rcases (hmem_L y).mp hy with rfl | rfl | ⟨h1, _⟩ <;> omega)
    ((hmem_L _).mpr (Or.inr (Or.inl rfl)))
    (fun y hy ↦ by rcases (hmem_L y).mp hy with rfl | rfl | ⟨_, h2⟩ <;> omega)
  exact (sumDiameter_le_of_labeling hL_sum).trans (by omega)

/-- **Conjecture 9.5**:
For `n ≥ 3`, `sumDiameter (pathGraph n) = if n ≤ 6 then 2 * n - 3 else 2 * n - 2`. -/
def ConjectureSumDiameterPathGraph : Prop :=
  ∀ n : ℕ, 3 ≤ n → sumDiameter (SimpleGraph.pathGraph n) = if n ≤ 6 then 2 * n - 3 else 2 * n - 2

/-- Definitional unfolding of `ConjectureSumDiameterPathGraph`. -/
lemma conjectureSumDiameterPathGraph_def :
    ConjectureSumDiameterPathGraph =
      ∀ n : ℕ, 3 ≤ n →
        sumDiameter (SimpleGraph.pathGraph n) = if n ≤ 6 then 2 * n - 3 else 2 * n - 2 :=
  rfl

/-- For `3 ≤ n ≤ 6`, `sumDiameter (SimpleGraph.pathGraph n) = 2 * n - 3`. -/
theorem sumDiameter_pathGraph_eq_of_le_six {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≤ 6) :
    sumDiameter (SimpleGraph.pathGraph n) = 2 * n - 3 :=
  le_antisymm ((sumDiameter_le_spum _).trans_eq (spum_pathGraph_eq_of_le_six hn hn6))
    (sumDiameter_pathGraph_bounds hn).1

private lemma integralSumDiameter_pathGraph_even_le {n : ℕ} (hn : 8 ≤ n) (heven : n % 2 = 0) :
    integralSumDiameter (SimpleGraph.pathGraph n) ≤ 2 * n - 3 := by
  have hevenZ : (n : ℤ) % 2 = 0 := by omega
  let L : Finset ℤ :=
    (Finset.range (n - 5)).image (fun t : ℕ ↦ 2 * (t : ℤ) - (2 * (n : ℤ) - 11)) ∪
    {1, -2 * (n : ℤ) + 4, -2 * (n : ℤ) + 5, -2 * (n : ℤ) + 8, -2 * (n : ℤ) + 9}
  have hmem_L : ∀ x : ℤ, x ∈ L ↔
      x = 1 ∨ x = -2 * (n : ℤ) + 4 ∨ x = -2 * (n : ℤ) + 5 ∨
      x = -2 * (n : ℤ) + 8 ∨ x = -2 * (n : ℤ) + 9 ∨
      (-(2 * (n : ℤ) - 11) ≤ x ∧ x ≤ -1 ∧ (x + 2 * (n : ℤ) - 11) % 2 = 0) := by
    intro x; simp only [L, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rintro (rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 2)
          (by omega : 0 ≤ x + 2 * (n : ℤ) - 11) (by omega)
        exact Or.inl ⟨((x + 2 * (n : ℤ) - 11) / 2).toNat, by omega, by omega⟩
  let f : Fin n → ℤ := fun i ↦
    if i.1 = 0 then -2 * (n : ℤ) + 4
    else if i.1 = 1 then 1
    else if i.1 = 2 then -2 * (n : ℤ) + 8
    else if i.1 = 3 then -3
    else if i.1 = n - 1 then -2 * (n : ℤ) + 5
    else if i.1 % 2 = 0 then -2 * (n : ℤ) + 3 + 2 * (i.1 : ℤ)
    else 3 - 2 * (i.1 : ℤ)
  have hf_spec : ∀ i : Fin n,
      (i.1 = 0 ∧ f i = -2 * (n : ℤ) + 4) ∨
      (i.1 = 1 ∧ f i = 1) ∨
      (i.1 = 2 ∧ f i = -2 * (n : ℤ) + 8) ∨
      (i.1 = 3 ∧ f i = -3) ∨
      (i.1 = n - 1 ∧ f i = -2 * (n : ℤ) + 5) ∨
      (4 ≤ i.1 ∧ i.1 ≤ n - 2 ∧ i.1 % 2 = 0 ∧ f i = -2 * (n : ℤ) + 3 + 2 * (i.1 : ℤ)) ∨
      (5 ≤ i.1 ∧ i.1 ≤ n - 3 ∧ i.1 % 2 = 1 ∧ f i = 3 - 2 * (i.1 : ℤ)) := fun i ↦ by
    have hi2 := i.2
    dsimp [f]; split_ifs with h0 h1 h2 h3 h4 h5
    · exact Or.inl ⟨h0, rfl⟩
    · exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h5, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, rfl⟩)))))
  have hL_int : IsIntegralSumLabeling (SimpleGraph.pathGraph n) L :=
    ⟨0, ⟨pathGraphIsoOfLabels f Fin.elim0
      (fun i ↦ (hmem_L _).mpr (by
        rcases hf_spec i with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ |
          ⟨_, he⟩ | ⟨_, hle2, _, he⟩ | ⟨hge5, hle3, hodd, he⟩ <;> rw [he]
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · have hle2Z : (i.1 : ℤ) ≤ n - 2 := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
        · by_cases hn3 : i.1 = n - 3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
          · have hge5Z : (5 : ℤ) ≤ i.1 := by omega
            have hle5Z : (i.1 : ℤ) ≤ n - 5 := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))))
      (fun r ↦ Fin.elim0 r)
      (fun i j hij ↦ Fin.ext (by
        have hi2 := i.2; have hj2 := j.2
        have hn8Z : (8 : ℤ) ≤ n := by omega
        have heven' : (n : ℤ) % 2 = 0 := hevenZ
        rcases hf_spec i with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ |
          ⟨_, hi⟩ | ⟨_, _, _, hi⟩ | ⟨_, _, _, hi⟩ <;>
          rcases hf_spec j with ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨_, hj⟩ |
          ⟨_, hj⟩ | ⟨_, _, _, hj⟩ | ⟨_, _, _, hj⟩ <;>
          rw [hi, hj] at hij <;> omega))
      (fun r _ _ ↦ Fin.elim0 r)
      (fun _ r _ ↦ Fin.elim0 r)
      (fun y hy ↦ Or.inl (by
        rcases (hmem_L y).mp hy with rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3⟩
        · exact ⟨⟨1, by omega⟩, by simp [f]⟩
        · exact ⟨⟨0, by omega⟩, by simp [f]⟩
        · exact ⟨⟨n - 1, by omega⟩, by dsimp [f]; split_ifs <;> omega⟩
        · exact ⟨⟨2, by omega⟩, by simp [f]⟩
        · exact ⟨⟨n - 3, by omega⟩, by dsimp [f]; split_ifs <;> omega⟩
        · by_cases hm4 : (y + 2 * (n : ℤ) - 11) % 4 = 0
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 2)
              (by omega : 0 ≤ y + 2 * (n : ℤ) - 3) (by omega)
            refine ⟨⟨((y + 2 * (n : ℤ) - 3) / 2).toNat, by omega⟩, ?_⟩
            dsimp [f]; split_ifs <;> omega
          · have hq := int_div_toNat_mul (by decide : (0 : ℤ) < 2) (by omega : 0 ≤ 3 - y) (by omega)
            refine ⟨⟨((3 - y) / 2).toNat, by omega⟩, ?_⟩; dsimp [f]; split_ifs <;> omega))
      (fun i hi ↦ (hmem_L _).mpr (by
        have hi_lt : (i.1 : ℤ) < n := by exact_mod_cast i.2
        have hcast1 : ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 := Nat.cast_succ i.1
        have hmod1 : (i.1 + 1) % 2 = 1 - i.1 % 2 := by omega
        have hi_mZ : (i.1 : ℤ) % 2 = (i.1 % 2 : ℕ) := Int.natCast_emod i.1 2
        rcases hf_spec i with ⟨_, hi'⟩ | ⟨_, hi'⟩ | ⟨_, hi'⟩ | ⟨_, hi'⟩ |
          ⟨_, hi'⟩ | ⟨_, _, _, hi'⟩ | ⟨_, _, _, hi'⟩ <;>
          rcases hf_spec ⟨i.1 + 1, hi⟩ with ⟨_, hj'⟩ | ⟨_, hj'⟩ | ⟨_, hj'⟩ | ⟨_, hj'⟩ |
          ⟨_, hj'⟩ | ⟨_, _, _, hj'⟩ | ⟨_, _, _, hj'⟩ <;>
          (rw [hi', hj']; simp only [hcast1] at *)
        all_goals first
          | exact Or.inr (Or.inl (by omega))
          | exact Or.inr (Or.inr (Or.inl (by omega)))
          | exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
      (fun i j hij hmem ↦ by
        have hi_mZ : (i.1 : ℤ) % 2 = (i.1 % 2 : ℕ) := Int.natCast_emod i.1 2
        have hj_mZ : (j.1 : ℤ) % 2 = (j.1 % 2 : ℕ) := Int.natCast_emod j.1 2
        change f i + f j ∈ L at hmem
        rcases (hmem_L _).mp hmem with hsum | hsum | hsum | hsum | hsum | ⟨hsum, _, _⟩ <;>
          rcases hf_spec i with ⟨_, hi'⟩ | ⟨_, hi'⟩ | ⟨_, hi'⟩ | ⟨_, hi'⟩ |
          ⟨_, hi'⟩ | ⟨_, _, _, hi'⟩ | ⟨_, _, _, hi'⟩ <;>
          rcases hf_spec j with ⟨_, hj'⟩ | ⟨_, hj'⟩ | ⟨_, hj'⟩ | ⟨_, hj'⟩ |
          ⟨_, hj'⟩ | ⟨_, _, _, hj'⟩ | ⟨_, _, _, hj'⟩ <;>
          (rw [hi', hj'] at hsum; omega))
      (fun _ r _ ↦ Fin.elim0 r)
      (fun r _ _ ↦ Fin.elim0 r)⟩⟩
  have hrng := labelRange_eq_of_bounds (L := L) ⟨1, (hmem_L 1).mpr (Or.inl rfl)⟩
    (a := -2 * (n : ℤ) + 4) (b := 1)
    ((hmem_L _).mpr (Or.inr (Or.inl rfl)))
    (fun y hy ↦ by
      rcases (hmem_L y).mp hy with rfl | rfl | rfl | rfl | rfl | ⟨h1, _, _⟩ <;> omega)
    ((hmem_L 1).mpr (Or.inl rfl))
    (fun y hy ↦ by
      rcases (hmem_L y).mp hy with rfl | rfl | rfl | rfl | rfl | ⟨_, h2, _⟩ <;> omega)
  exact (integralSumDiameter_le_of_labeling hL_int).trans (by omega)

/-- **Proposition 9.6**:
For `n ≥ 3`, `2 * n - 5 ≤ integralSumDiameter (pathGraph n)` and
`integralSumDiameter (pathGraph n) ≤ if n % 2 = 1 then 2 * n - 2 else 2 * n - 3`. -/
theorem integralSumDiameter_pathGraph_bounds {n : ℕ} (hn : 3 ≤ n) :
    2 * n - 5 ≤ integralSumDiameter (SimpleGraph.pathGraph n) ∧
      integralSumDiameter (SimpleGraph.pathGraph n) ≤
        if n % 2 = 1 then 2 * n - 2 else 2 * n - 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hge := integralSumDiameter_ge_degree_bound (SimpleGraph.pathGraph n)
    (pathGraph_not_isIsolated (by omega))
  rw [Fintype.card_fin, pathGraph_maxDegree hn] at hge
  refine ⟨by omega, ?_⟩
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    exact (integralSumDiameter_le_sumDiameter _).trans (sumDiameter_pathGraph_le hn).2
  · have heven : n % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte]
    by_cases hn4 : n = 4
    · subst hn4
      have hL : IsIntegralSumLabeling (SimpleGraph.pathGraph 4) ([1, 2, -1, 3] ++ []).toFinset :=
        ⟨0, checkWitness_sound (by decide)⟩
      exact (integralSumDiameter_le_of_labeling hL).trans (by decide)
    by_cases hn6 : n = 6
    · subst hn6
      have hL : IsIntegralSumLabeling (SimpleGraph.pathGraph 6)
          ([6, 1, 3, 4, -1, 7] ++ []).toFinset := ⟨0, checkWitness_sound (by decide)⟩
      exact (integralSumDiameter_le_of_labeling hL).trans (by decide)
    exact integralSumDiameter_pathGraph_even_le (by omega) heven

end Papers.arxiv_2107_09025
