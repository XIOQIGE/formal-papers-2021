module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Jiaxi Nie, Jacques
   Verstraëte, Alexandra Wesolek, "On Asymptotic Packing of Geometric Graphs", arXiv:2111.03933,
   https://arxiv.org/abs/2111.03933. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03933.Caterpillars

/-!
# Theorem 11: Strong Packability of Caterpillars with Leaves at Endpoints

Formalizes Theorem 11 (`thm:CaterpillarWithLegsAtEndpoints`) from Section 4.4 (`sec:Paths`) of
Cranston, Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*,
`arXiv:2111.03933`) under standard Lean axioms: if a plane convex caterpillar `G` has spine
`v_1, …, v_{s+1}` in clockwise order with all leaves incident to `v_1` or `v_{s+1}` and
`s(s + 3) ≤ 2 e(G)`, then `G` is strongly packable (`isStronglyPackable_caterpillar_endpoints`).

## Source correspondence

- Theorem 11 (`thm:CaterpillarWithLegsAtEndpoints`) in Section 4.4 (`sec:Paths`) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Finset Filter Topology

section CaterpillarEndpointTheorem

private lemma list_forall₂_append {α β : Type*} {R : α → β → Prop}
    {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

private def catEndSpineLen {s : ℕ} (x m : ℕ) (i : Fin s) : ℕ :=
  i.val * x + m

private def catEndLeaf1Len (x s t₁ m : ℕ) (t : Fin t₁) : ℕ :=
  s * x + (m - 1) * t₁ + (t.val + 1)

private def catEndLeaf2Len (k x t₂ m : ℕ) (t : Fin t₂) : ℕ :=
  k * x - (m + 1) * t₂ + (t.val + 1)

private def catEndSet (s t₁ t₂ k x m : ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin s)).image (catEndSpineLen x m)) ∪
  (Finset.univ.image (catEndLeaf1Len x s t₁ m)) ∪
  (Finset.univ.image (catEndLeaf2Len k x t₂ m))

private lemma catEnd_bounds {s t₁ t₂ k x m : ℕ} (hk_eq : k = s + t₁ + t₂)
    (hx_ge : 2 ≤ x) (hm1 : 1 ≤ m) (hm2 : m ≤ x - 1) :
    (∀ i : Fin s, catEndSpineLen x m i ≤ s * x) ∧
    (∀ t : Fin t₁, s * x + 1 ≤ catEndLeaf1Len x s t₁ m t ∧
      catEndLeaf1Len x s t₁ m t ≤ (s + t₁) * x) ∧
    (∀ t : Fin t₂, (s + t₁) * x + 1 ≤ catEndLeaf2Len k x t₂ m t) := by
  have hm_lt : m < x := Nat.lt_of_le_of_lt hm2 (Nat.sub_lt (by omega) (by omega))
  refine ⟨fun i ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp [catEndSpineLen]
    calc i.val * x + m ≤ i.val * x + x := by omega
      _ = (i.val + 1) * x := by ring
      _ ≤ s * x := Nat.mul_le_mul_right x i.isLt
  · dsimp [catEndLeaf1Len]; have ht := t.isLt
    have hmt1 : (m - 1) * t₁ + t₁ = m * t₁ := by
      calc (m - 1) * t₁ + t₁ = ((m - 1) + 1) * t₁ := by ring
        _ = m * t₁ := by rw [Nat.sub_add_cancel hm1]
    have h1 : (m - 1) * t₁ + (t.val + 1) ≤ (x - 1) * t₁ := by
      calc (m - 1) * t₁ + (t.val + 1) ≤ (m - 1) * t₁ + t₁ := by omega
        _ = m * t₁ := hmt1
        _ ≤ (x - 1) * t₁ := Nat.mul_le_mul_right t₁ hm2
    have h2 : s * x + (x - 1) * t₁ ≤ (s + t₁) * x := by
      have hx1 : x = (x - 1) + 1 := by omega
      calc s * x + (x - 1) * t₁ ≤ s * x + ((x - 1) + 1) * t₁ :=
            Nat.add_le_add_left (Nat.mul_le_mul_right t₁ (Nat.le_succ _)) _
        _ = (s + t₁) * x := by rw [← hx1]; ring
    exact ⟨by omega, by omega⟩
  · dsimp [catEndLeaf2Len]
    have hmt : (m + 1) * t₂ ≤ x * t₂ := Nat.mul_le_mul_right t₂ (Nat.succ_le_of_lt hm_lt)
    have hkx_eq : k * x = (s + t₁) * x + x * t₂ := by rw [hk_eq]; ring
    omega

private lemma isStronglyPackable_caterpillar_endpoints_of_le {s : ℕ} (hs : 1 ≤ s)
    (a : Fin (s + 1) → ℕ)
    (hmid : ∀ i : Fin (s + 1), i ≠ 0 → i ≠ Fin.last s → a i = 0)
    (ht12 : a 0 ≤ a (Fin.last s))
    (hquad : s * (s + 3) ≤ 2 * caterpillarEdgeCount s a) :
    IsStronglyPackable (caterpillarGraph s a) := by
  classical
  let t₁ := a 0
  let t₂ := a (Fin.last s)
  have hsum_a : ∑ i : Fin (s + 1), a i = t₁ + t₂ := by
    have hsplit : ∑ i : Fin (s + 1), a i = a 0 + ∑ i ∈ Finset.univ.erase 0, a i :=
      (Finset.add_sum_erase Finset.univ a (Finset.mem_univ 0)).symm
    have hmem_last : Fin.last s ∈ Finset.univ.erase (0 : Fin (s + 1)) :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩
    have hsplit2 : ∑ i ∈ Finset.univ.erase (0 : Fin (s + 1)), a i =
        a (Fin.last s) + ∑ i ∈ (Finset.univ.erase 0).erase (Fin.last s), a i :=
      (Finset.add_sum_erase _ a hmem_last).symm
    have hzero : ∑ i ∈ (Finset.univ.erase (0 : Fin (s + 1))).erase (Fin.last s), a i = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      simp only [Finset.mem_erase] at hi
      exact hmid i hi.2.1 hi.1
    rw [hsplit, hsplit2, hzero]; dsimp only [t₁, t₂]; omega
  let k := caterpillarEdgeCount s a
  have hk_eq : k = s + t₁ + t₂ := by
    dsimp only [k]; rw [caterpillarEdgeCount_def]; omega
  have hk_pos : 0 < k := by omega
  refine isStronglyPackable_of_two_families k (2 * k) 1 1
    (cggEdgeCount_caterpillarGraph s a) hk_pos (by omega) (by ring)
    (fun n ↦ Finset.Icc 1 (n / (2 * k) - 1)) (fun n m ↦ catEndSet s t₁ t₂ k (n / (2 * k)) m)
    (fun _ ↦ (∅ : Finset ℕ)) (fun _ _ ↦ ∅)
    ?_ (fun _ _ _ h ↦ by simp at h) ?_ (fun _ _ _ h ↦ by simp at h)
    (fun _ _ _ _ _ h ↦ by simp at h) ?_
  · intro n hn m hm
    rw [Finset.mem_Icc] at hm
    set x := n / (2 * k)
    have hx_ge : 2 ≤ x := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
    have h2kx_le : 2 * k * x ≤ n := Nat.mul_div_le n (2 * k)
    have h2kx : 2 * (k * x) ≤ n := Nat.mul_assoc 2 k x ▸ h2kx_le
    have hkx_le : k * x ≤ n :=
      le_trans (Nat.le_mul_of_pos_left (k * x) (by omega)) h2kx
    let N := caterpillarNumVertices s a
    have hN_eq : N = s + 1 + t₁ + t₂ := by
      dsimp only [N]; rw [caterpillarNumVertices_def]; omega
    let spinePos : Fin (s + 1) → ℕ := fun i ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < i.val), catEndSpineLen x m j
    have hspinePos_succ : ∀ i : Fin s,
        spinePos i.succ = spinePos i.castSucc + catEndSpineLen x m i := by
      intro i
      have hset : Finset.univ.filter (fun j : Fin s ↦ j.val < i.succ.val) =
          Finset.univ.filter (fun j : Fin s ↦ j.val < i.castSucc.val) ∪ {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin s ↦ j.val < i.castSucc.val)) {i} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        simp only [Fin.val_castSucc]; omega
      dsimp only [spinePos]; rw [hset, Finset.sum_union hdisj, Finset.sum_singleton]
    have hspinePos_last : spinePos (Fin.last s) = (s * (s - 1) / 2) * x + s * m := by
      have hset : Finset.univ.filter (fun j : Fin s ↦ j.val < (Fin.last s).val) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.val_last]
        exact j.isLt
      dsimp only [spinePos, catEndSpineLen]
      rw [hset, Finset.sum_add_distrib, ← Finset.sum_mul,
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) s,
        Finset.sum_range_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hsum2 : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
    have hss : s * (s + 3) = s * (s - 1) + 4 * s := by
      cases s with | zero => omega | succ d => simp only [Nat.add_sub_cancel]; ring
    have hsp_last_sx_lt : spinePos (Fin.last s) + s * x < k * x := by
      have h2sp : 2 * spinePos (Fin.last s) = s * (s - 1) * x + 2 * s * m := by
        rw [hspinePos_last]; nlinarith only [hsum2]
      have hquad_x : s * (s + 3) * x ≤ 2 * (k * x) := by
        calc s * (s + 3) * x ≤ 2 * k * x := Nat.mul_le_mul_right x hquad
          _ = 2 * (k * x) := Nat.mul_assoc 2 k x
      have hsm : 2 * s * m < 2 * (s * x) := by
        rw [← Nat.mul_assoc 2 s x]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hss_x : s * (s + 3) * x = s * (s - 1) * x + 4 * (s * x) := by
        rw [hss]; ring
      linarith only [h2sp, hquad_x, hsm, hss_x]
    have hsp_last_lt : spinePos (Fin.last s) < k * x := by omega
    have hlf1_le : ∀ t : Fin t₁, catEndLeaf1Len x s t₁ m t ≤ (s + t₁) * x := fun t ↦ by
      dsimp only [catEndLeaf1Len]
      have ht := t.isLt
      have hmt1 : (m - 1) * t₁ + t₁ = m * t₁ := by
        calc (m - 1) * t₁ + t₁ = ((m - 1) + 1) * t₁ := by ring
          _ = m * t₁ := by rw [Nat.sub_add_cancel hm.1]
      have h1 : (m - 1) * t₁ + (t.val + 1) ≤ (x - 1) * t₁ := by
        calc (m - 1) * t₁ + (t.val + 1) ≤ (m - 1) * t₁ + t₁ := by omega
          _ = m * t₁ := hmt1
          _ ≤ (x - 1) * t₁ := Nat.mul_le_mul_right t₁ (by omega)
      have h2 : s * x + (x - 1) * t₁ ≤ (s + t₁) * x := by
        have hx1 : x = (x - 1) + 1 := by omega
        calc s * x + (x - 1) * t₁ ≤ s * x + ((x - 1) + 1) * t₁ :=
              Nat.add_le_add_left (Nat.mul_le_mul_right t₁ (by omega)) _
          _ = (s + t₁) * x := by rw [← hx1]; ring
      omega
    have hlf2_ge : ∀ t : Fin t₂, (s + t₁) * x + 1 ≤ catEndLeaf2Len k x t₂ m t := fun t ↦ by
      dsimp only [catEndLeaf2Len]
      have hmt : (m + 1) * t₂ ≤ x * t₂ := Nat.mul_le_mul_right t₂ (by omega)
      have hkx_eq : k * x = (s + t₁) * x + x * t₂ := by rw [hk_eq]; ring
      omega
    have hlf2_le : ∀ t : Fin t₂, catEndLeaf2Len k x t₂ m t ≤ k * x - 1 := fun t ↦ by
      dsimp only [catEndLeaf2Len]
      have ht := t.isLt
      have hmt : m * t₂ + t₂ = (m + 1) * t₂ := by ring
      have hm_pos : 1 ≤ m * t₂ := Nat.mul_pos hm.1 (by omega)
      have hle_kx : (m + 1) * t₂ ≤ k * x := by
        rw [Nat.mul_comm k x]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    have hnoncross : ∀ (ht1 : 0 < t₁) (ht2 : 0 < t₂),
        spinePos (Fin.last s) + catEndLeaf1Len x s t₁ m ⟨t₁ - 1, by omega⟩ +
        catEndLeaf2Len k x t₂ m ⟨t₂ - 1, by omega⟩ < n := fun ht1 ht2 ↦ by
      dsimp only [catEndLeaf1Len, catEndLeaf2Len]
      have hsub1 : t₁ - 1 + 1 = t₁ := by omega
      have hsub2 : t₂ - 1 + 1 = t₂ := by omega
      rw [hsub1, hsub2]
      have hm1 : (m - 1) * t₁ + t₁ = m * t₁ := by
        calc (m - 1) * t₁ + t₁ = ((m - 1) + 1) * t₁ := by ring
          _ = m * t₁ := by rw [Nat.sub_add_cancel hm.1]
      have hm2 : (m + 1) * t₂ = m * t₂ + t₂ := by ring
      have hmt : m * t₁ ≤ m * t₂ := Nat.mul_le_mul_left m ht12
      have hle_kx : (m + 1) * t₂ ≤ k * x := by
        rw [Nat.mul_comm k x]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    -- Vertex positions in `Fin n`
    let pos : Fin N → ℕ := fun u ↦
      if hu : u.val < s + 1 then spinePos ⟨u.val, hu⟩
      else if u.val < s + 1 + t₂ then
        spinePos (Fin.last s) + (k * x - (m + 1) * t₂ + (u.val - s))
      else
        n - (s * x + (m - 1) * t₁ + (N - u.val))
    have hpos_spine : ∀ i : Fin (s + 1), pos (spineVertex s a i) = spinePos i := fun i ↦ by
      have hi : (spineVertex s a i).val < s + 1 := by rw [spineVertex_val]; exact i.isLt
      have heq : (⟨(spineVertex s a i).val, hi⟩ : Fin (s + 1)) = i :=
        Fin.ext (spineVertex_val s a i)
      dsimp only [pos]; simp only [hi, ↓reduceDIte, heq]
    have hpos_leaf_last : ∀ t : Fin t₂,
        pos (leafVertex s a (Fin.last s) (Fin.rev t)) =
          spinePos (Fin.last s) + catEndLeaf2Len k x t₂ m t := fun t ↦ by
      have ht := t.isLt
      have hv : (leafVertex s a (Fin.last s) (Fin.rev t)).val = s + 1 + t.val := by
        rw [leafVertex_val, leafPrefix_last, Fin.val_rev]; dsimp only [t₂]; omega
      have h1 : ¬ (leafVertex s a (Fin.last s) (Fin.rev t)).val < s + 1 := by omega
      have h2 : (leafVertex s a (Fin.last s) (Fin.rev t)).val < s + 1 + t₂ := by omega
      dsimp only [pos, catEndLeaf2Len]
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      have hsub : (leafVertex s a (Fin.last s) (Fin.rev t)).val - s = t.val + 1 := by omega
      rw [hsub]
    have hpos_leaf_zero : ∀ t : Fin t₁,
        pos (leafVertex s a 0 t) = n - catEndLeaf1Len x s t₁ m t := fun t ↦ by
      have hv : (leafVertex s a 0 t).val = s + 1 + t₂ + (t₁ - 1 - t.val) := by
        have hp0 := leafPrefix_zero_add a
        rw [leafVertex_val]; dsimp only [t₁, t₂] at *; omega
      have ht := t.isLt
      have h1 : ¬ (leafVertex s a 0 t).val < s + 1 := by omega
      have h2 : ¬ (leafVertex s a 0 t).val < s + 1 + t₂ := by omega
      dsimp only [pos, catEndLeaf1Len]
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      have hsub : N - (leafVertex s a 0 t).val = t.val + 1 := by omega
      rw [hsub]
    have hpos_mono : StrictMono pos := strictMono_fin (fun u hu ↦ by
      by_cases h1 : u + 1 < s + 1
      · let i : Fin s := ⟨u, by omega⟩
        have heq1 : (⟨u, by omega⟩ : Fin N) = spineVertex s a i.castSucc := rfl
        have heq2 : (⟨u + 1, hu⟩ : Fin N) = spineVertex s a i.succ := rfl
        rw [heq1, heq2, hpos_spine, hpos_spine, hspinePos_succ]
        dsimp [catEndSpineLen]; omega
      · by_cases h0 : u < s + 1
        · have hu_eq : u = s := by omega
          have ht2_pos : 0 < t₂ := by omega
          have heq1 : (⟨u, by omega⟩ : Fin N) = spineVertex s a (Fin.last s) :=
            Fin.ext (by dsimp only; rw [spineVertex_val, Fin.val_last, hu_eq])
          have heq2 : (⟨u + 1, hu⟩ : Fin N) =
              leafVertex s a (Fin.last s) (Fin.rev ⟨0, ht2_pos⟩) := by
            ext; dsimp only; rw [leafVertex_val, leafPrefix_last, Fin.val_rev]; dsimp only [t₂]
            omega
          rw [heq1, heq2, hpos_spine, hpos_leaf_last]
          have h2 := hlf2_ge ⟨0, ht2_pos⟩
          omega
        · by_cases h2 : u + 1 < s + 1 + t₂
          · have ha1 : ¬ (⟨u, by omega⟩ : Fin N).val < s + 1 := by dsimp only; omega
            have ha2 : (⟨u, by omega⟩ : Fin N).val < s + 1 + t₂ := by dsimp only; omega
            have hb1 : ¬ (⟨u + 1, hu⟩ : Fin N).val < s + 1 := by dsimp only; omega
            have hb2 : (⟨u + 1, hu⟩ : Fin N).val < s + 1 + t₂ := by dsimp only; omega
            dsimp only [pos]
            simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, ↓reduceIte]
            omega
          · by_cases h3 : u < s + 1 + t₂
            · have hu_eq : u = s + t₂ := by omega
              have ht1_pos : 0 < t₁ := by omega
              have ht2_pos : 0 < t₂ := by omega
              have heq1 : (⟨u, by omega⟩ : Fin N) =
                  leafVertex s a (Fin.last s) (Fin.rev ⟨t₂ - 1, by omega⟩) := by
                ext; dsimp only; rw [leafVertex_val, leafPrefix_last, Fin.val_rev]; dsimp only [t₂]
                omega
              have heq2 : (⟨u + 1, hu⟩ : Fin N) =
                  leafVertex s a 0 ⟨t₁ - 1, by omega⟩ := by
                ext; have hp0 := leafPrefix_zero_add a
                dsimp only; rw [leafVertex_val]; dsimp only [t₁, t₂] at *; omega
              rw [heq1, heq2, hpos_leaf_last, hpos_leaf_zero]
              have hnc := hnoncross ht1_pos ht2_pos
              omega
            · have ha1 : ¬ (⟨u, by omega⟩ : Fin N).val < s + 1 := by dsimp only; omega
              have ha2 : ¬ (⟨u, by omega⟩ : Fin N).val < s + 1 + t₂ := by dsimp only; omega
              have hb1 : ¬ (⟨u + 1, hu⟩ : Fin N).val < s + 1 := by dsimp only; omega
              have hb2 : ¬ (⟨u + 1, hu⟩ : Fin N).val < s + 1 + t₂ := by dsimp only; omega
              dsimp only [pos]
              simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, ↓reduceIte]
              have h1 : s * x + (m - 1) * t₁ + (N - u) ≤ k * x := by
                have hle : s * x + (m - 1) * t₁ + (N - u) ≤
                    catEndLeaf1Len x s t₁ m ⟨t₁ - 1, by omega⟩ := by
                  dsimp [catEndLeaf1Len]; omega
                exact le_trans hle (le_trans (hlf1_le _) (Nat.mul_le_mul_right x (by omega)))
              omega)
    have hpos_lt : ∀ u : Fin N, pos u < n := fun u ↦ by
      by_cases hu : u.val < s + 1
      · have heq : u = spineVertex s a ⟨u.val, hu⟩ := Fin.ext rfl
        rw [heq, hpos_spine]
        have hle : spinePos ⟨u.val, hu⟩ ≤ spinePos (Fin.last s) := by
          refine Finset.sum_le_sum_of_subset ?_
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_last] at hj ⊢; omega
        omega
      · by_cases hu2 : u.val < s + 1 + t₂
        · dsimp only [pos]; simp only [hu, ↓reduceDIte, hu2, ↓reduceIte]
          have ht2_pos : 0 < t₂ := by omega
          have hle_kx : (m + 1) * t₂ ≤ k * x := by
            rw [Nat.mul_comm k x]; exact Nat.mul_le_mul (by omega) (by omega)
          have hm_pos : 1 ≤ m * t₂ := Nat.mul_pos hm.1 ht2_pos
          have hmt2 : (m + 1) * t₂ = m * t₂ + t₂ := by ring
          omega
        · dsimp only [pos]; simp only [hu, ↓reduceDIte, hu2, ↓reduceIte]
          have h1 : s * x + (m - 1) * t₁ + (N - u.val) ≤ k * x := by
            have hle : s * x + (m - 1) * t₁ + (N - u.val) ≤
                catEndLeaf1Len x s t₁ m ⟨t₁ - 1, by omega⟩ := by
              dsimp [catEndLeaf1Len]; omega
            exact le_trans hle (le_trans (hlf1_le _) (Nat.mul_le_mul_right x (by omega)))
          have hsx_pos : 0 < s * x := Nat.mul_pos hs (by omega)
          omega
    let spineList : List (Fin N × Fin N) :=
      (List.finRange s).map (fun i ↦ (spineVertex s a i.castSucc, spineVertex s a i.succ))
    let leaf1List : List (Fin N × Fin N) :=
      (List.finRange t₁).map (fun t ↦ (spineVertex s a 0, leafVertex s a 0 t))
    let leaf2List : List (Fin N × Fin N) :=
      (List.finRange t₂).map (fun t ↦
        (spineVertex s a (Fin.last s), leafVertex s a (Fin.last s) (Fin.rev t)))
    let E : List (Fin N × Fin N) := spineList ++ leaf1List ++ leaf2List
    let L : List ℕ :=
      ((List.finRange s).map (catEndSpineLen x m)) ++
      ((List.finRange t₁).map (catEndLeaf1Len x s t₁ m)) ++
      ((List.finRange t₂).map (catEndLeaf2Len k x t₂ m))
    have hadj_E : ∀ u v : Fin N, (caterpillarGraph s a).Adj u v ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
      intro u v
      simp only [caterpillarGraph_adj_iff, E, spineList, leaf1List, leaf2List, List.mem_append,
        List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
      constructor
      · rintro (⟨i, h | h⟩ | ⟨i, t, h | h⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨i, h.1.symm, h.2.symm⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨i, h.2.symm, h.1.symm⟩))
        · by_cases hi0 : i = 0
          · subst hi0; exact Or.inl (Or.inl (Or.inr ⟨t, h.1.symm, h.2.symm⟩))
          · by_cases his : i = Fin.last s
            · subst his
              exact Or.inl (Or.inr ⟨Fin.rev t, h.1.symm, by rw [Fin.rev_rev]; exact h.2.symm⟩)
            · have := hmid i hi0 his; exact Fin.elim0 (this ▸ t)
        · by_cases hi0 : i = 0
          · subst hi0; exact Or.inr (Or.inl (Or.inr ⟨t, h.2.symm, h.1.symm⟩))
          · by_cases his : i = Fin.last s
            · subst his
              exact Or.inr (Or.inr ⟨Fin.rev t, h.2.symm, by rw [Fin.rev_rev]; exact h.1.symm⟩)
            · have := hmid i hi0 his; exact Fin.elim0 (this ▸ t)
      · rintro (((⟨i, h⟩ | ⟨t, h⟩) | ⟨t, h⟩) | ((⟨i, h⟩ | ⟨t, h⟩) | ⟨t, h⟩))
        · exact Or.inl ⟨i, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inr ⟨0, t, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inr ⟨Fin.last s, Fin.rev t, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inl ⟨i, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
        · exact Or.inr ⟨0, t, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
        · exact Or.inr ⟨Fin.last s, Fin.rev t, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
    have hS_eq : catEndSet s t₁ t₂ k x m = L.toFinset := by
      ext l
      simp only [catEndSet, L, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_append, List.mem_map, List.mem_finRange]
    have hnodup_L : L.Nodup := by
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [List.nodup_map_iff (fun i₁ i₂ heq ↦ by
          dsimp [catEndSpineLen] at heq
          exact Fin.ext (Nat.mul_right_cancel (by omega : 0 < x) (by omega)))]
        exact List.nodup_finRange s
      · rw [List.nodup_map_iff (fun t₁' t₂' heq ↦ by
          dsimp [catEndLeaf1Len] at heq; exact Fin.ext (by omega))]
        exact List.nodup_finRange t₁
      · intro l hl1 l' hl2 hne
        subst hne
        simp only [List.mem_map, List.mem_finRange, true_and] at hl1 hl2
        rcases hl1 with ⟨i, rfl⟩; rcases hl2 with ⟨t, heq⟩
        dsimp [catEndSpineLen, catEndLeaf1Len] at heq
        have hlt_sx : i.val * x + m < s * x := by
          calc i.val * x + m < i.val * x + x := by omega
            _ = (i.val + 1) * x := by ring
            _ ≤ s * x := Nat.mul_le_mul_right x i.isLt
        omega
      · rw [List.nodup_map_iff (fun t₁' t₂' heq ↦ by
          dsimp [catEndLeaf2Len] at heq; exact Fin.ext (by omega))]
        exact List.nodup_finRange t₂
      · intro l hl1 l' hl2 hne
        subst hne
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hl1 hl2
        rcases hl2 with ⟨t₂', rfl⟩
        have h2 := hlf2_ge t₂'
        rcases hl1 with ⟨i, heq⟩ | ⟨t₁', heq⟩
        · dsimp [catEndSpineLen] at heq
          have hlt_st : i.val * x + m < (s + t₁) * x := by
            calc i.val * x + m < i.val * x + x := by omega
              _ = (i.val + 1) * x := by ring
              _ ≤ s * x := Nat.mul_le_mul_right x i.isLt
              _ ≤ (s + t₁) * x := Nat.mul_le_mul_right x (Nat.le_add_right s t₁)
          omega
        · have h1 := hlf1_le t₁'; omega
    have hmatch : List.Forall₂
        (fun p l ↦ cyclicLen (⟨pos p.1, hpos_lt p.1⟩ : Fin n) ⟨pos p.2, hpos_lt p.2⟩ = l) E L := by
      dsimp only [E, L, spineList, leaf1List, leaf2List]
      refine list_forall₂_append (list_forall₂_append ?_ ?_) ?_
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr (fun i _ ↦ ?_)
        dsimp only
        have h1 := hpos_spine i.castSucc; have h2 := hpos_spine i.succ
        have hsp := hspinePos_succ i
        have hb : catEndSpineLen x m i ≤ s * x := by
          dsimp [catEndSpineLen]
          calc i.val * x + m ≤ i.val * x + x := by omega
            _ = (i.val + 1) * x := by ring
            _ ≤ s * x := Nat.mul_le_mul_right x i.isLt
        have hsx_le : 2 * (s * x) ≤ n := by
          calc 2 * (s * x) ≤ 2 * (k * x) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right x (by omega))
            _ ≤ n := h2kx
        rw [cyclicLen_of_sub_le_half (hpos_lt _) (hpos_lt _) ⟨by omega, by omega⟩]
        omega
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr (fun t _ ↦ ?_)
        dsimp only
        have h1 := hpos_spine 0; have h2 := hpos_leaf_zero t
        have hsp0 : spinePos 0 = 0 := by
          dsimp [spinePos]
          exact Finset.sum_eq_zero (fun j hj ↦ by
            have hlt := (Finset.mem_filter.mp hj).2; omega)
        have hb := hlf1_le t
        have ht1_pos : 0 < t₁ := t.pos
        have hkx_gt : (s + t₁) * x < k * x := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have hkx_pos : 1 ≤ k * x := Nat.mul_pos hk_pos (by omega)
        rw [cyclicLen_of_sub_gt_half (hpos_lt _) (hpos_lt _) ⟨by omega, by omega⟩]
        omega
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr (fun t _ ↦ ?_)
        dsimp only
        have h1 := hpos_spine (Fin.last s); have h2 := hpos_leaf_last t
        have hb := hlf2_le t
        rw [cyclicLen_of_sub_le_half (hpos_lt _) (hpos_lt _) ⟨by omega, by omega⟩]
        omega
    have hlen_L : L.length = k := by
      simp only [L, List.length_append, List.length_map, List.length_finRange]; omega
    have hres := exists_cggCopy_of_list (caterpillarGraph s a) hadj_E pos hpos_lt
      (isCyclicCw_of_strictMono hpos_mono hpos_lt) L (catEndSet s t₁ t₂ k x m) hS_eq hnodup_L hmatch
    exact ⟨hres.1, hres.2.trans hlen_L⟩
  · intro n hn m₁ hm₁ m₂ hm₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    set x := n / (2 * k)
    have hx_ge : 2 ≤ x := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl1 hl2
    simp only [catEndSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hl1 hl2
    obtain ⟨hsp_ub1, hlf1_b1, hlf2_lb1⟩ := catEnd_bounds hk_eq hx_ge hm₁.1 hm₁.2
    obtain ⟨hsp_ub2, hlf1_b2, hlf2_lb2⟩ := catEnd_bounds hk_eq hx_ge hm₂.1 hm₂.2
    have hsx_le : s * x ≤ (s + t₁) * x := Nat.mul_le_mul_right x (Nat.le_add_right s t₁)
    rcases hl1 with (⟨i₁, rfl⟩ | ⟨t₁', rfl⟩) | ⟨t₂', rfl⟩ <;>
    rcases hl2 with (⟨i₂, heq⟩ | ⟨t₁'', heq⟩) | ⟨t₂'', heq⟩
    · dsimp [catEndSpineLen] at heq
      have hmod := congrArg (· % x) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega : m₁ < x), Nat.mod_eq_of_lt (by omega : m₂ < x)] at hmod
      exact hne hmod.symm
    · have := hsp_ub1 i₁; have := (hlf1_b2 t₁'').1; omega
    · have := hsp_ub1 i₁; have := hlf2_lb2 t₂''; omega
    · have := hsp_ub2 i₂; have := (hlf1_b1 t₁').1; omega
    · dsimp [catEndLeaf1Len] at heq
      have ht1' := t₁'.isLt; have ht1'' := t₁''.isLt
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (m₁ - 1) * t₁ + t₁ ≤ (m₂ - 1) * t₁ := by
          calc (m₁ - 1) * t₁ + t₁ = ((m₁ - 1) + 1) * t₁ := by ring
            _ ≤ (m₂ - 1) * t₁ := Nat.mul_le_mul_right t₁ (by omega)
        omega
      · have hle : (m₂ - 1) * t₁ + t₁ ≤ (m₁ - 1) * t₁ := by
          calc (m₂ - 1) * t₁ + t₁ = ((m₂ - 1) + 1) * t₁ := by ring
            _ ≤ (m₁ - 1) * t₁ := Nat.mul_le_mul_right t₁ (by omega)
        omega
    · have := (hlf1_b1 t₁').2; have := hlf2_lb2 t₂''; omega
    · have := hsp_ub2 i₂; have := hlf2_lb1 t₂'; omega
    · have := (hlf1_b2 t₁'').2; have := hlf2_lb1 t₂'; omega
    · dsimp [catEndLeaf2Len] at heq
      have ht2' := t₂'.isLt; have ht2'' := t₂''.isLt
      have hle1 : (m₁ + 1) * t₂ ≤ k * x := by
        rw [Nat.mul_comm k x]; exact Nat.mul_le_mul (by omega) (by omega)
      have hle2 : (m₂ + 1) * t₂ ≤ k * x := by
        rw [Nat.mul_comm k x]; exact Nat.mul_le_mul (by omega) (by omega)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (m₁ + 1) * t₂ + t₂ ≤ (m₂ + 1) * t₂ := by
          calc (m₁ + 1) * t₂ + t₂ = (m₁ + 2) * t₂ := by ring
            _ ≤ (m₂ + 1) * t₂ := Nat.mul_le_mul_right t₂ (by omega)
        omega
      · have hle : (m₂ + 1) * t₂ + t₂ ≤ (m₁ + 1) * t₂ := by
          calc (m₂ + 1) * t₂ + t₂ = (m₂ + 2) * t₂ := by ring
            _ ≤ (m₁ + 1) * t₂ := Nat.mul_le_mul_right t₂ (by omega)
        omega
  · intro n hn
    rw [Nat.card_Icc]; omega

/-- **Theorem 11** (`thm:CaterpillarWithLegsAtEndpoints`): Let `s ≥ 1` and let `G` be a plane
convex caterpillar with spine `v_1, …, v_{s+1}` in clockwise order such that `v_2, …, v_s` have no
adjacent leaves (`a i = 0` for `0 < i < s`). If `s(s + 3) ≤ 2 e(G)`, then `G` is strongly
packable. -/
theorem isStronglyPackable_caterpillar_endpoints {s : ℕ} (hs : 1 ≤ s)
    (a : Fin (s + 1) → ℕ)
    (hmid : ∀ i : Fin (s + 1), i ≠ 0 → i ≠ Fin.last s → a i = 0)
    (hquad : s * (s + 3) ≤ 2 * caterpillarEdgeCount s a) :
    IsStronglyPackable (caterpillarGraph s a) := by
  by_cases ht12 : a 0 ≤ a (Fin.last s)
  · exact isStronglyPackable_caterpillar_endpoints_of_le hs a hmid ht12 hquad
  · -- By reflection symmetry (`finReflect` on `Fin N`), `caterpillarGraph s a` is
    -- convex-isomorphic to `caterpillarGraph s (fun i ↦ a (Fin.rev i))`, which swaps `a 0`
    -- and `a (Fin.last s)`.
    let a' : Fin (s + 1) → ℕ := fun i ↦ a (Fin.rev i)
    have hmid' : ∀ i : Fin (s + 1), i ≠ 0 → i ≠ Fin.last s → a' i = 0 := by
      intro i hi0 his
      dsimp only [a']
      apply hmid (Fin.rev i)
      · intro h; apply his; ext
        have := congrArg Fin.val h
        simp only [Fin.val_rev, Fin.val_zero, Fin.val_last] at this ⊢; omega
      · intro h; apply hi0; ext
        have := congrArg Fin.val h
        simp only [Fin.val_rev, Fin.val_last, Fin.val_zero] at this ⊢; omega
    have hsum' : ∑ i : Fin (s + 1), a' i = ∑ i : Fin (s + 1), a i :=
      Equiv.sum_comp (Function.Involutive.toPerm Fin.rev Fin.rev_involutive) a
    have hquad' : s * (s + 3) ≤ 2 * caterpillarEdgeCount s a' := by
      rw [caterpillarEdgeCount_def] at hquad ⊢; rw [hsum']; exact hquad
    have ht12' : a' 0 ≤ a' (Fin.last s) := by
      dsimp [a']; rw [Fin.rev_zero, Fin.rev_last]; omega
    have hsp' := isStronglyPackable_caterpillar_endpoints_of_le hs a' hmid' ht12' hquad'
    -- `caterpillarGraph s a` and `caterpillarGraph s a'` are isomorphic CGGs
    let N := caterpillarNumVertices s a
    let N' := caterpillarNumVertices s a'
    have hN_def : N = (s + 1) + ∑ i : Fin (s + 1), a i := caterpillarNumVertices_def s a
    have hN'_def : N' = (s + 1) + ∑ i : Fin (s + 1), a' i := caterpillarNumVertices_def s a'
    have hNN' : N = N' := by rw [hN_def, hN'_def, hsum']
    -- Map vertices of `caterpillarGraph s a` to `caterpillarGraph s a'` via `spineVertex i ↦
    -- spineVertex (Fin.rev i)` and `leafVertex i t ↦ leafVertex (Fin.rev i) ⟨a i - 1 - t, _⟩`
    have hleaf_rev : ∀ i : Fin (s + 1), leafPrefix a' (Fin.rev i) = leafBefore a i := by
      intro i
      rw [leafPrefix_def, leafBefore_def]; dsimp only [a']
      refine Finset.sum_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_rev] at hj ⊢; omega
      · intro _ _ _ _ h; exact Fin.rev_injective h
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
        refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev]; omega
      · intro j _; rfl
    have huniq_leaf : ∀ (u : Fin N), s + 1 ≤ u.val →
        ∃! p : Σ i : Fin (s + 1), Fin (a i), leafVertex s a p.1 p.2 = u := by
      intro u hu
      have hex : ∃ (i : Fin (s + 1)) (t : Fin (a i)),
          (s + 1) + leafPrefix a i + (a i - 1 - t.val) = u.val := by
        have hlt_sum : u.val - (s + 1) < ∑ j : Fin (s + 1), a j := by
          have := u.isLt; omega
        have hex_i : ∃ i : Fin (s + 1),
            leafPrefix a i ≤ u.val - (s + 1) ∧ u.val - (s + 1) < leafPrefix a i + a i := by
          have hind : ∀ r (hr : r ≤ s),
              u.val - (s + 1) < leafPrefix a ⟨s - r, by omega⟩ + a ⟨s - r, by omega⟩ →
              ∃ i : Fin (s + 1),
                leafPrefix a i ≤ u.val - (s + 1) ∧ u.val - (s + 1) < leafPrefix a i + a i := by
            intro r; induction r with
            | zero =>
              intro _ hlt; refine ⟨⟨s - 0, by omega⟩, ?_, hlt⟩
              have hlast : (⟨s - 0, by omega⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by simp)
              rw [hlast, leafPrefix_last]; omega
            | succ r ih =>
              intro hr hlt
              let idx : Fin s := ⟨s - (r + 1), by omega⟩
              have hcast : idx.castSucc = ⟨s - (r + 1), by omega⟩ := rfl
              have hsucc : idx.succ = ⟨s - r, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
              have hstep := leafPrefix_succ_add a idx
              rw [hcast, hsucc] at hstep
              by_cases hle : leafPrefix a ⟨s - r, by omega⟩ + a ⟨s - r, by omega⟩ ≤ u.val - (s + 1)
              · exact ⟨⟨s - (r + 1), by omega⟩, by omega, hlt⟩
              · exact ih (by omega) (by omega)
          have h0 : (⟨s - s, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext (by simp)
          rcases hind s le_rfl (by rw [h0, leafPrefix_zero_add]; exact hlt_sum) with ⟨i, hlo, hhi⟩
          exact ⟨i, hlo, hhi⟩
        rcases hex_i with ⟨i, hlo, hhi⟩
        let tval := a i - 1 - (u.val - (s + 1) - leafPrefix a i)
        refine ⟨i, ⟨tval, by omega⟩, by dsimp [tval]; omega⟩
      rcases hex with ⟨i, t, hval⟩
      refine ⟨⟨i, t⟩, Fin.ext hval, ?_⟩
      rintro ⟨i', t'⟩ h'
      have hv := congrArg Fin.val h'; rw [leafVertex_val] at hv; dsimp only at hv
      have hi_eq : i' = i := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j) ∪ {i} ⊆
              Finset.univ.filter (fun j : Fin (s + 1) ↦ i' < j) := by
            intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff] at hj ⊢; omega
          have hd : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j)) {i} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
          have hle : leafPrefix a i + a i ≤ leafPrefix a i' := by
            calc leafPrefix a i + a i
                = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j) ∪ {i}, a j := by
                    rw [Finset.sum_union hd, Finset.sum_singleton]; rfl
              _ ≤ leafPrefix a i' := Finset.sum_le_sum_of_subset hsub
          have := t.isLt; have := t'.isLt; omega
        · have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ i' < j) ∪ {i'} ⊆
              Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j) := by
            intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff] at hj ⊢; omega
          have hd : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ i' < j)) {i'} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
          have hle : leafPrefix a i' + a i' ≤ leafPrefix a i := by
            calc leafPrefix a i' + a i'
                = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ i' < j) ∪ {i'}, a j := by
                    rw [Finset.sum_union hd, Finset.sum_singleton]; rfl
              _ ≤ leafPrefix a i := Finset.sum_le_sum_of_subset hsub
          have := t.isLt; have := t'.isLt; omega
      subst hi_eq
      have ht_eq : t' = t := Fin.ext (by have := t.isLt; have := t'.isLt; omega)
      rw [ht_eq]
    let φ_fun : Fin N → Fin N' := fun u ↦
      if hu : u.val < s + 1 then spineVertex s a' (Fin.rev ⟨u.val, hu⟩)
      else
        let p := Classical.choose (huniq_leaf u (not_lt.mp hu))
        leafVertex s a' (Fin.rev p.1) ⟨a p.1 - 1 - p.2.val, by
          have : a' (Fin.rev p.1) = a p.1 := by dsimp [a']; rw [Fin.rev_rev]
          have := p.2.isLt; omega⟩
    have hφ_spine : ∀ i : Fin (s + 1), φ_fun (spineVertex s a i) = spineVertex s a' (Fin.rev i) :=
      fun i ↦ by
        have hi : (spineVertex s a i).val < s + 1 := by rw [spineVertex_val]; exact i.isLt
        have heq : (⟨(spineVertex s a i).val, hi⟩ : Fin (s + 1)) = i :=
          Fin.ext (spineVertex_val s a i)
        dsimp only [φ_fun]; simp only [hi, ↓reduceDIte, heq]
    have hφ_leaf : ∀ (i : Fin (s + 1)) (t : Fin (a i)),
        φ_fun (leafVertex s a i t) =
          leafVertex s a' (Fin.rev i) ⟨a i - 1 - t.val, by
            have : a' (Fin.rev i) = a i := by dsimp [a']; rw [Fin.rev_rev]
            have := t.isLt; omega⟩ := fun i t ↦ by
      have hu : ¬ (leafVertex s a i t).val < s + 1 := by rw [leafVertex_val]; omega
      apply Fin.ext
      dsimp only [φ_fun]; simp only [hu, ↓reduceDIte]
      have hp : ∀ h : s + 1 ≤ (leafVertex s a i t).val,
          Classical.choose (huniq_leaf (leafVertex s a i t) h) = ⟨i, t⟩ := fun h ↦
        ((Classical.choose_spec (huniq_leaf (leafVertex s a i t) h)).2 ⟨i, t⟩ rfl).symm
      have h1 : ∀ h, leafPrefix a' (Classical.choose (huniq_leaf (leafVertex s a i t) h)).1.rev =
          leafPrefix a' i.rev := fun h ↦
        congrArg (fun j ↦ leafPrefix a' j.rev) (congrArg Sigma.fst (hp h))
      have h2 : ∀ h, a' (Classical.choose (huniq_leaf (leafVertex s a i t) h)).1.rev = a' i.rev :=
        fun h ↦ congrArg (fun j ↦ a' j.rev) (congrArg Sigma.fst (hp h))
      have h3 : ∀ h, a (Classical.choose (huniq_leaf (leafVertex s a i t) h)).1 = a i := fun h ↦
        congrArg a (congrArg Sigma.fst (hp h))
      have h4 : ∀ h, (Classical.choose (huniq_leaf (leafVertex s a i t) h)).2.val = t.val :=
        fun h ↦ congrArg (fun x : Σ j : Fin (s + 1), Fin (a j) ↦ x.2.val) (hp h)
      conv_lhs => rw [leafVertex_val]
      conv_rhs => rw [leafVertex_val]
      dsimp only
      rw [h1, h2, h4, h3] <;> exact not_lt.mp hu
    have hφ_val : ∀ u : Fin N, (φ_fun u).val =
        if u.val < s + 1 then s - u.val else (s + 1) + (N - 1 - u.val) := fun u ↦ by
      by_cases hu : u.val < s + 1
      · simp only [hu, ↓reduceIte]
        have heq : u = spineVertex s a ⟨u.val, hu⟩ := Fin.ext rfl
        conv_lhs => rw [heq, hφ_spine, spineVertex_val]
        simp [Fin.val_rev]
      · simp only [hu, ↓reduceIte]
        obtain ⟨⟨i, t⟩, hp, _⟩ := huniq_leaf u (not_lt.mp hu)
        have hu_val : u.val = (s + 1) + leafPrefix a i + (a i - 1 - t.val) := by
          rw [← hp, leafVertex_val]
        have hu_lt : (leafVertex s a i t).val < N := hp ▸ u.isLt
        conv_lhs => rw [← hp, hφ_leaf, leafVertex_val]
        dsimp only
        have hlr := hleaf_rev i
        have hbp := leafBefore_add_leafPrefix a i
        have hai' : a' (Fin.rev i) = a i := by dsimp [a']; rw [Fin.rev_rev]
        have ht := t.isLt
        omega
    have hφ_inj : Function.Injective φ_fun := fun u v huv ↦ by
      have hv := congrArg Fin.val huv
      rw [hφ_val, hφ_val] at hv
      by_cases hu : u.val < s + 1 <;> by_cases hv' : v.val < s + 1 <;>
        simp only [hu, hv', ↓reduceIte] at hv <;> ext <;> omega
    let φ : Fin N ≃ Fin N' :=
      Equiv.ofBijective φ_fun
        ((Fintype.bijective_iff_injective_and_card φ_fun).mpr ⟨hφ_inj, by simp [hNN']⟩)
    have hφ_cyclic : IsCyclicMono φ := by
      right
      have hrefl_eq : ∀ u : Fin N, (φ (finReflect u)).val = (u.val + s) % N' := fun u ↦ by
        change (φ_fun (finReflect u)).val = _
        rw [hφ_val, finReflect_val]
        by_cases hu0 : u.val = 0
        · have h0s : 0 < s + 1 := by omega
          rw [hu0, Nat.sub_zero, Nat.mod_self]
          simp only [h0s, ↓reduceIte, Nat.sub_zero, Nat.zero_add]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        · have hsub_lt : N - u.val < N := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]
          by_cases hu_le : u.val ≤ ∑ j : Fin (s + 1), a j
          · have hnot : ¬ N - u.val < s + 1 := by omega
            simp only [hnot, ↓reduceIte]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          · have hyes : N - u.val < s + 1 := by omega
            simp only [hyes, ↓reduceIte]
            have heq : u.val + s = (u.val - (1 + ∑ j : Fin (s + 1), a j)) + N' := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
      have hshift_eq : (φ ∘ finReflect : Fin N → Fin N') = finShift s ∘ Fin.cast hNN' := by
        funext u; ext; rw [Function.comp_apply, hrefl_eq, Function.comp_apply, finShift_val]; rfl
      rw [hshift_eq]
      exact (StrictMono.isCyclicCw (φ := Fin.cast hNN')
        (fun _ _ h ↦ Fin.lt_def.mpr h)).finShift_comp s
    have hφ_adj : ∀ u v : Fin N, (caterpillarGraph s a).Adj u v ↔
        (caterpillarGraph s a').Adj (φ u) (φ v) := by
      intro u v
      change (caterpillarGraph s a).Adj u v ↔ (caterpillarGraph s a').Adj (φ_fun u) (φ_fun v)
      constructor
      · rintro (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · rw [hφ_spine, hφ_spine]
          let j : Fin s := ⟨s - 1 - i.val, by omega⟩
          have hj1 : Fin.rev i.castSucc = j.succ := Fin.ext (by simp [Fin.val_rev, j]; omega)
          have hj2 : Fin.rev i.succ = j.castSucc := Fin.ext (by simp [Fin.val_rev, j]; omega)
          rw [hj1, hj2]; exact Or.inl ⟨j, Or.inr ⟨rfl, rfl⟩⟩
        · rw [hφ_spine, hφ_spine]
          let j : Fin s := ⟨s - 1 - i.val, by omega⟩
          have hj1 : Fin.rev i.castSucc = j.succ := Fin.ext (by simp [Fin.val_rev, j]; omega)
          have hj2 : Fin.rev i.succ = j.castSucc := Fin.ext (by simp [Fin.val_rev, j]; omega)
          rw [hj1, hj2]; exact Or.inl ⟨j, Or.inl ⟨rfl, rfl⟩⟩
        · rw [hφ_spine, hφ_leaf]; exact Or.inr ⟨Fin.rev i, _, Or.inl ⟨rfl, rfl⟩⟩
        · rw [hφ_spine, hφ_leaf]; exact Or.inr ⟨Fin.rev i, _, Or.inr ⟨rfl, rfl⟩⟩
      · intro hadj'
        rcases hadj' with ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i', t', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · let i : Fin s := ⟨s - 1 - j.val, by omega⟩
          have hj1 : j.castSucc = Fin.rev i.succ := Fin.ext (by simp [Fin.val_rev, i]; omega)
          have hj2 : j.succ = Fin.rev i.castSucc := Fin.ext (by simp [Fin.val_rev, i]; omega)
          rw [hj1, ← hφ_spine] at h1; rw [hj2, ← hφ_spine] at h2
          rw [hφ_inj h1, hφ_inj h2]; exact Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩
        · let i : Fin s := ⟨s - 1 - j.val, by omega⟩
          have hj1 : j.castSucc = Fin.rev i.succ := Fin.ext (by simp [Fin.val_rev, i]; omega)
          have hj2 : j.succ = Fin.rev i.castSucc := Fin.ext (by simp [Fin.val_rev, i]; omega)
          rw [hj1, ← hφ_spine] at h2; rw [hj2, ← hφ_spine] at h1
          rw [hφ_inj h1, hφ_inj h2]; exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        · let i := Fin.rev i'
          let t : Fin (a i) := ⟨a i - 1 - t'.val, by
            have : a' i' = a i := rfl
            have := t'.isLt; omega⟩
          have h1' : φ_fun u = φ_fun (spineVertex s a i) := by
            rw [h1, hφ_spine]; dsimp [i]; rw [Fin.rev_rev]
          have h2' : φ_fun v = φ_fun (leafVertex s a i t) := by
            rw [h2, hφ_leaf]; apply Fin.ext
            rw [leafVertex_val, leafVertex_val]; dsimp only
            have hrev : Fin.rev i = i' := Fin.rev_rev i'
            have hai' : a' i' = a i := rfl
            have ht' := t'.isLt
            rw [hrev]; dsimp only [t]; omega
          rw [hφ_inj h1', hφ_inj h2']; exact Or.inr ⟨i, t, Or.inl ⟨rfl, rfl⟩⟩
        · let i := Fin.rev i'
          let t : Fin (a i) := ⟨a i - 1 - t'.val, by
            have : a' i' = a i := rfl
            have := t'.isLt; omega⟩
          have h1' : φ_fun v = φ_fun (spineVertex s a i) := by
            rw [h2, hφ_spine]; dsimp [i]; rw [Fin.rev_rev]
          have h2' : φ_fun u = φ_fun (leafVertex s a i t) := by
            rw [h1, hφ_leaf]; apply Fin.ext
            rw [leafVertex_val, leafVertex_val]; dsimp only
            have hrev : Fin.rev i = i' := Fin.rev_rev i'
            have hai' : a' i' = a i := rfl
            have ht' := t'.isLt
            rw [hrev]; dsimp only [t]; omega
          rw [hφ_inj h1', hφ_inj h2']; exact Or.inr ⟨i, t, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨he_pos', S', hS'_prop, hS'_lim⟩ := hsp'
    have hcnt_eq : cggEdgeCount (caterpillarGraph s a) = cggEdgeCount (caterpillarGraph s a') := by
      rw [cggEdgeCount_caterpillarGraph, cggEdgeCount_caterpillarGraph,
        caterpillarEdgeCount_def, caterpillarEdgeCount_def]
      omega
    refine ⟨hcnt_eq ▸ he_pos', S', fun n ↦ ⟨fun A hA ↦ (hS'_prop n).1 A hA,
      fun A hA ↦ hcnt_eq ▸ (hS'_prop n).2.1 A hA, (hS'_prop n).2.2.1, fun A hA ↦ ?_⟩,
      by simpa [hcnt_eq] using hS'_lim⟩
    obtain ⟨c', hc'⟩ := (hS'_prop n).2.2.2 A hA
    let emb : Fin N ↪ Fin n :=
      { toFun := fun u ↦ c'.emb (φ u)
        inj' := c'.emb.injective.comp φ.injective }
    have hmono : IsCyclicMono emb := c'.cyclicMono.comp hφ_cyclic
    let c : CGGCopy (caterpillarGraph s a) n := ⟨emb, hmono⟩
    refine ⟨c, ?_⟩
    rw [← hc']
    ext l
    simp only [CGGCopy.mem_lengthSet, CGGCopy.mem_edgeFinset]
    constructor
    · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      exact ⟨s(c'.emb (φ u), c'.emb (φ v)), ⟨φ u, φ v, (hφ_adj u v).mp huv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u', v', huv', rfl⟩, rfl⟩
      refine ⟨s(c'.emb (φ (φ.symm u')), c'.emb (φ (φ.symm v'))),
        ⟨φ.symm u', φ.symm v', (hφ_adj _ _).mpr (by simpa using huv'), rfl⟩, ?_⟩
      simp

private lemma card_le_maxPackableExtremalEdges {N k : ℕ} (hN : N = k + 1)
    (P : SimpleGraph (Fin N)) [DecidableRel P.Adj]
    (hp : IsPlanePath P) (hc : IsConvexPackable P) :
    (extremalEdges P).card ≤ maxPackableExtremalEdges k := by
  subst hN
  exact le_csSup (maxPackableExtremalEdges_bddAbove k) ⟨P, inferInstance, hp, hc, rfl⟩

/-- Asymptotic lower bound `f(k) ≥ (1 - o(1))√(2k)` as `k → ∞` (Section 4.4), obtained from
Theorem 11 (`isStronglyPackable_caterpillar_endpoints`) and reflection into a plane path
(`exists_planePath_of_endpointFan`). -/
theorem maxPackableExtremalEdges_ge_sqrt_two_mul :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (1 - ε) * Real.sqrt (2 * (k : ℝ)) ≤ (maxPackableExtremalEdges k : ℝ) := by
  classical
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (1 / ε ^ 2)
  refine ⟨max K₀ 5, fun k hk ↦ ?_⟩
  have hk5 : 5 ≤ k := le_trans (le_max_right _ _) hk
  have hkK : K₀ ≤ k := le_trans (le_max_left _ _) hk
  set m := Nat.sqrt (2 * k)
  have hm3 : 3 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_sq : m * m ≤ 2 * k := Nat.sqrt_le (2 * k)
  have hm_lt : 2 * k < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (2 * k)
  set s := m - 2
  have hs1 : 1 ≤ s := by omega
  have hm_eq : m = s + 2 := by omega
  have hquad_k : s * (s + 3) ≤ 2 * k := by
    have : s * (s + 3) ≤ m * m := by rw [hm_eq]; nlinarith
    exact le_trans this hm_sq
  set r := k - s - 1
  have hr1 : 1 ≤ r := by
    by_cases hs2 : s = 1
    · omega
    · have : 2 ≤ s := by omega
      have : 2 * s + 4 ≤ s * (s + 3) := by nlinarith only [this]
      omega
  have hsrk : s + 1 + r = k := by omega
  let a : Fin (s + 1) → ℕ := fun i ↦ if i = 0 then 1 else if i = Fin.last s then r else 0
  have hmid : ∀ i : Fin (s + 1), i ≠ 0 → i ≠ Fin.last s → a i = 0 := fun i h0 hs ↦ by
    dsimp only [a]; simp only [h0, hs, ↓reduceIte]
  have h0_ne : (0 : Fin (s + 1)) ≠ Fin.last s := Fin.ext_iff.not.mpr (by simp; omega)
  have ha0 : a 0 = 1 := by dsimp only [a]; simp only [↓reduceIte]
  have has : a (Fin.last s) = r := by dsimp only [a]; simp only [h0_ne.symm, ↓reduceIte]
  have hsum_a : ∑ i : Fin (s + 1), a i = 1 + r := by
    have hsplit : ∑ i : Fin (s + 1), a i = a 0 + ∑ i ∈ Finset.univ.erase 0, a i :=
      (Finset.add_sum_erase Finset.univ a (Finset.mem_univ 0)).symm
    have hmem : Fin.last s ∈ Finset.univ.erase (0 : Fin (s + 1)) :=
      Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩
    have hsplit2 : ∑ i ∈ Finset.univ.erase (0 : Fin (s + 1)), a i =
        a (Fin.last s) + ∑ i ∈ (Finset.univ.erase 0).erase (Fin.last s), a i :=
      (Finset.add_sum_erase _ a hmem).symm
    have hzero : ∑ i ∈ (Finset.univ.erase (0 : Fin (s + 1))).erase (Fin.last s), a i = 0 := by
      apply Finset.sum_eq_zero; intro i hi; simp only [Finset.mem_erase] at hi
      exact hmid i hi.2.1 hi.1
    rw [hsplit, hsplit2, hzero, ha0, has, add_zero]
  let G := caterpillarGraph s a
  let N := caterpillarNumVertices s a
  have hNk1 : N = k + 1 := by dsimp only [N]; rw [caterpillarNumVertices_def, hsum_a]; omega
  have hEdge : caterpillarEdgeCount s a = k := by rw [caterpillarEdgeCount_def, hsum_a]; omega
  have hstrong_G : IsStronglyPackable G :=
    isStronglyPackable_caterpillar_endpoints hs1 a hmid (by rw [hEdge]; exact hquad_k)
  have hplane_G : IsPlaneCGG G := isPlaneCGG_caterpillarGraph s a
  let _instG : DecidableRel G.Adj := Classical.decRel _
  have hlp0 : leafPrefix a 0 = r := by
    have h := leafPrefix_zero_add a; rw [hsum_a, ha0] at h; omega
  have hextr_ge : m ≤ (extremalEdges G).card := by
    let f : Fin (s + 1) → Sym2 (Fin N) :=
      fun i ↦ s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      dsimp only [f] at hij; rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by simpa using congrArg Fin.val h1)
      · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
        dsimp only at h1' h2'; omega
    let e0 : Sym2 (Fin N) := s(⟨0, by omega⟩, ⟨N - 1, by omega⟩)
    have he0_not : e0 ∉ Finset.univ.image f := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      dsimp only [f, e0] at hi; rw [Sym2.eq_iff] at hi
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
        dsimp only at h1' h2'; omega
    let E₀ : Finset (Sym2 (Fin N)) := Finset.univ.image f ∪ {e0}
    have hE₀_card : E₀.card = m := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr he0_not),
        Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]; omega
    have hE₀_sub : E₀ ⊆ extremalEdges G := by
      intro e he
      rw [mem_extremalEdges, SimpleGraph.mem_edgeFinset]
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at he
      rcases he with ⟨i, _, rfl⟩ | rfl
      · refine ⟨?_, ?_⟩
        · by_cases hi : i.val < s
          · let j : Fin s := ⟨i.val, hi⟩
            have h1 : (⟨i.val, by omega⟩ : Fin N) = spineVertex s a j.castSucc := rfl
            have h2 : (⟨i.val + 1, by omega⟩ : Fin N) = spineVertex s a j.succ := rfl
            change G.Adj _ _; rw [h1, h2, caterpillarGraph_adj_iff]
            exact Or.inl ⟨j, Or.inl ⟨rfl, rfl⟩⟩
          · have his : i.val = s := by omega
            let t : Fin (a (Fin.last s)) := ⟨r - 1, by rw [has]; omega⟩
            have h1 : (⟨i.val, by omega⟩ : Fin N) = spineVertex s a (Fin.last s) :=
              Fin.ext (by dsimp only; rw [spineVertex_val, Fin.val_last, his])
            have h2 : (⟨i.val + 1, by omega⟩ : Fin N) = leafVertex s a (Fin.last s) t := by
              have ht_val : t.val = r - 1 := rfl
              ext; dsimp only; rw [leafVertex_val, leafPrefix_last]; omega
            change G.Adj _ _; rw [h1, h2, caterpillarGraph_adj_iff]
            exact Or.inr ⟨Fin.last s, t, Or.inl ⟨rfl, rfl⟩⟩
        · rw [edgeCyclicLen_mk, cyclicLen_def, cwDist_of_le (by dsimp; omega),
            cwDist_of_gt (by dsimp; omega)]
          dsimp only; omega
      · refine ⟨?_, ?_⟩
        · let t : Fin (a 0) := ⟨0, by rw [ha0]; omega⟩
          have h1 : (⟨0, by omega⟩ : Fin N) = spineVertex s a 0 := rfl
          have h2 : (⟨N - 1, by omega⟩ : Fin N) = leafVertex s a 0 t := by
            have ht_val : t.val = 0 := rfl
            ext; dsimp only; rw [leafVertex_val, hlp0]; omega
          change G.Adj _ _; rw [h1, h2, caterpillarGraph_adj_iff]
          exact Or.inr ⟨0, t, Or.inl ⟨rfl, rfl⟩⟩
        · rw [edgeCyclicLen_mk, cyclicLen_def, cwDist_of_le (by dsimp; omega),
            cwDist_of_gt (by dsimp; omega)]
          dsimp only; omega
    exact le_trans (le_of_eq hE₀_card.symm) (Finset.card_le_card hE₀_sub)
  let H₀ := G.comap (finShiftEquiv N s)
  let _instH₀ : DecidableRel H₀.Adj := Classical.decRel _
  have hH₀_plane : IsPlaneCGG H₀ := isPlaneCGG_comap_finShift s hplane_G
  have hH₀_strong : IsStronglyPackable H₀ := isStronglyPackable_comap_finShift s hstrong_G
  have hH₀_ext : (extremalEdges H₀).card = (extremalEdges G).card :=
    extremalEdges_card_comap_finShift s G
  have hG_spine_of_val : ∀ (x : Fin N) (i : Fin (s + 1)),
      x.val = i.val → x = spineVertex s a i := fun x i h ↦ Fin.ext (by rw [spineVertex_val, h])
  have hG_leaf_eq : ∀ {j : Fin (s + 1)} {t : Fin (a j)},
      (j = 0 ∧ t.val = 0) ∨ (j = Fin.last s) := fun {j t} ↦ by
    by_cases hj0 : j = 0
    · have ha_eq : a j = 1 := by rw [hj0, ha0]
      have ht := t.isLt; left; exact ⟨hj0, by omega⟩
    · by_cases hjs : j = Fin.last s
      · exact Or.inr hjs
      · exfalso; have ha_eq : a j = 0 := hmid j hj0 hjs
        have ht := t.isLt; omega
  have hH₀_fan : ∀ u : Fin N, 1 ≤ u.val → u.val ≤ r → ∀ v : Fin N, H₀.Adj u v ↔ v.val = 0 := by
    intro u hu1 hur v
    let t : Fin (a (Fin.last s)) := ⟨r - u.val, by rw [has]; omega⟩
    have hu_sh : finShift s u = leafVertex s a (Fin.last s) t := by
      have ht_val : t.val = r - u.val := rfl
      ext; rw [finShift_val, leafVertex_val, leafPrefix_last]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hsp_last : finShift s (⟨0, by omega⟩ : Fin N) = spineVertex s a (Fin.last s) := by
      ext; rw [finShift_val, spineVertex_val, Fin.val_last, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]
    change G.Adj (finShift s u) (finShift s v) ↔ v.val = 0
    rw [hu_sh]
    constructor
    · intro hadj
      rw [caterpillarGraph_adj_iff] at hadj
      rcases hadj with ⟨i, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨j, t', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have := congrArg Fin.val h1; rw [leafVertex_val, leafPrefix_last, spineVertex_val]
          at this; dsimp only [t] at this; have := i.isLt; omega
      · have := congrArg Fin.val h1; rw [leafVertex_val, leafPrefix_last, spineVertex_val]
          at this; dsimp only [t] at this; have := i.isLt; omega
      · have := congrArg Fin.val h1; rw [leafVertex_val, leafPrefix_last, spineVertex_val]
          at this; dsimp only [t] at this; have := j.isLt; omega
      · have hv_eq : finShift s v = spineVertex s a j := h2
        have hj_eq : j = Fin.last s := by
          rcases hG_leaf_eq (j := j) (t := t') with ⟨rfl, ht'0⟩ | hjs
          · exfalso; have := congrArg Fin.val h1
            rw [leafVertex_val, leafVertex_val, leafPrefix_last, hlp0, ht'0] at this
            dsimp only [t] at this; omega
          · exact hjs
        subst hj_eq
        have heq_v : finShift s v = finShift s ⟨0, by omega⟩ := hv_eq.trans hsp_last.symm
        exact congrArg Fin.val ((finShift_injective s) heq_v)
    · intro hv0
      have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv_eq, hsp_last, caterpillarGraph_adj_iff]
      exact Or.inr ⟨Fin.last s, t, Or.inr ⟨rfl, rfl⟩⟩
  let pRest_toFun : Fin (N - r) → {u : Fin N // u.val = 0 ∨ r < u.val} := fun i ↦
    if hi : i.val = 0 then ⟨⟨0, by omega⟩, Or.inl rfl⟩
    else ⟨⟨N - i.val, by have hi_lt := i.isLt; omega⟩,
      Or.inr (by dsimp only; have hi_lt := i.isLt; omega)⟩
  let pRest : Fin (N - r) ≃ {u : Fin N // u.val = 0 ∨ r < u.val} :=
    { toFun := pRest_toFun
      invFun := fun u ↦ if hu : u.1.val = 0 then ⟨0, by omega⟩ else ⟨N - u.1.val, by omega⟩
      left_inv := fun i ↦ by
        dsimp only [pRest_toFun]
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]; exact Fin.ext hi.symm
        · have hne0 : N - i.val ≠ 0 := by have := i.isLt; omega
          simp only [hi, ↓reduceDIte, hne0]; ext; dsimp only; omega
      right_inv := fun ⟨u, hu⟩ ↦ by
        dsimp only [pRest_toFun]
        by_cases hu0 : u.val = 0
        · simp only [hu0, ↓reduceDIte]; ext; exact hu0.symm
        · have hne0 : N - u.val ≠ 0 := by have := u.isLt; omega
          simp only [hu0, ↓reduceDIte, hne0]; ext; dsimp only; omega }
  have hpRest_apply (i : Fin (N - r)) : pRest i = pRest_toFun i := rfl
  have hpRest0 : (pRest ⟨0, by omega⟩).1.val = 0 := by
    rw [hpRest_apply]; dsimp only [pRest_toFun]; simp only [↓reduceDIte]
  have hpRest_sh_sp : ∀ i : Fin (N - r), i.val ≤ s →
      finShift s (pRest i).1 = spineVertex s a ⟨s - i.val, by omega⟩ := fun i hi ↦ by
    ext; rw [finShift_val, spineVertex_val, hpRest_apply]; dsimp only [pRest_toFun]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [hi0, ↓reduceDIte]
      have heq : N - i.val + s = (s - i.val) + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hpRest_sh_lf : ∀ i : Fin (N - r), ¬ i.val ≤ s →
      finShift s (pRest i).1 = leafVertex s a 0 ⟨0, by rw [ha0]; omega⟩ := fun i hi ↦ by
    have his : i.val = s + 1 := by have := i.isLt; omega
    have hnot0 : i.val ≠ 0 := by omega
    have ht0 : (⟨0, by rw [ha0]; omega⟩ : Fin (a 0)).val = 0 := rfl
    ext; rw [finShift_val, leafVertex_val, hlp0, ht0, hpRest_apply]; dsimp only [pRest_toFun]
    simp only [hnot0, ↓reduceDIte]
    have heq : N - i.val + s = N - 1 := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega)]; omega
  have hpRest_adj : ∀ i j : Fin (N - r),
      H₀.Adj (pRest i).1 (pRest j).1 ↔ (pathGraph (N - r)).Adj i j := by
    intro i j
    change G.Adj (finShift s (pRest i).1) (finShift s (pRest j).1) ↔ _
    rw [pathGraph_adj_iff]
    by_cases hi : i.val ≤ s <;> by_cases hj : j.val ≤ s
    · rw [hpRest_sh_sp i hi, hpRest_sh_sp j hj, caterpillarGraph_adj_iff]
      constructor
      · rintro (⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨l, t', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
          rw [spineVertex_val, spineVertex_val] at e1 e2
          simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2; omega
        · have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
          rw [spineVertex_val, spineVertex_val] at e1 e2
          simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2; omega
        · have e2 := congrArg Fin.val h2; rw [spineVertex_val, leafVertex_val] at e2; omega
        · have e1 := congrArg Fin.val h1; rw [spineVertex_val, leafVertex_val] at e1; omega
      · intro h
        rcases h with h | h
        · let l : Fin s := ⟨s - j.val, by omega⟩
          have h1 : (⟨s - i.val, by omega⟩ : Fin (s + 1)) = l.succ :=
            Fin.ext (by dsimp [l]; omega)
          have h2 : (⟨s - j.val, by omega⟩ : Fin (s + 1)) = l.castSucc := rfl
          rw [h1, h2]; exact Or.inl ⟨l, Or.inr ⟨rfl, rfl⟩⟩
        · let l : Fin s := ⟨s - i.val, by omega⟩
          have h1 : (⟨s - i.val, by omega⟩ : Fin (s + 1)) = l.castSucc := rfl
          have h2 : (⟨s - j.val, by omega⟩ : Fin (s + 1)) = l.succ :=
            Fin.ext (by dsimp [l]; omega)
          rw [h1, h2]; exact Or.inl ⟨l, Or.inl ⟨rfl, rfl⟩⟩
    · rw [hpRest_sh_sp i hi, hpRest_sh_lf j hj, caterpillarGraph_adj_iff]
      constructor
      · rintro (⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨l, t', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · have e2 := congrArg Fin.val h2; rw [spineVertex_val, leafVertex_val] at e2; omega
        · have e2 := congrArg Fin.val h2; rw [spineVertex_val, leafVertex_val] at e2; omega
        · have e1 := congrArg Fin.val h1; rw [spineVertex_val, spineVertex_val] at e1
          rcases hG_leaf_eq (j := l) (t := t') with ⟨rfl, _⟩ | hls
          · simp only [Fin.val_zero] at e1
            have := j.isLt; left; omega
          · exfalso
            have hpref_l : leafPrefix a l = 0 := by rw [hls, leafPrefix_last]
            have hal : a l = r := by rw [hls, has]
            have ht0 : (⟨0, by rw [ha0]; omega⟩ : Fin (a 0)).val = 0 := rfl
            have ht' := t'.isLt
            have e2 := congrArg Fin.val h2
            rw [leafVertex_val, leafVertex_val, hlp0, hpref_l, ht0] at e2; omega
        · have e1 := congrArg Fin.val h1; rw [spineVertex_val, leafVertex_val] at e1; omega
      · intro h
        have hj_val : j.val = s + 1 := by have := j.isLt; omega
        exact Or.inr ⟨0, ⟨0, by rw [ha0]; omega⟩,
          Or.inl ⟨congrArg (spineVertex s a) (Fin.ext (by dsimp; omega)), rfl⟩⟩
    · rw [hpRest_sh_lf i hi, hpRest_sh_sp j hj, caterpillarGraph_adj_iff]
      constructor
      · rintro (⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨l, t', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · have e1 := congrArg Fin.val h1; rw [spineVertex_val, leafVertex_val] at e1; omega
        · have e1 := congrArg Fin.val h1; rw [spineVertex_val, leafVertex_val] at e1; omega
        · have e1 := congrArg Fin.val h1; rw [spineVertex_val, leafVertex_val] at e1; omega
        · have e2 := congrArg Fin.val h2; rw [spineVertex_val, spineVertex_val] at e2
          rcases hG_leaf_eq (j := l) (t := t') with ⟨rfl, _⟩ | hls
          · simp only [Fin.val_zero] at e2
            have := i.isLt; right; omega
          · exfalso
            have hpref_l : leafPrefix a l = 0 := by rw [hls, leafPrefix_last]
            have hal : a l = r := by rw [hls, has]
            have ht0 : (⟨0, by rw [ha0]; omega⟩ : Fin (a 0)).val = 0 := rfl
            have ht' := t'.isLt
            have e1 := congrArg Fin.val h1
            rw [leafVertex_val, leafVertex_val, hlp0, hpref_l, ht0] at e1; omega
      · intro h
        have hi_val : i.val = s + 1 := by have := i.isLt; omega
        exact Or.inr ⟨0, ⟨0, by rw [ha0]; omega⟩,
          Or.inr ⟨rfl, congrArg (spineVertex s a) (Fin.ext (by dsimp; omega))⟩⟩
    · rw [hpRest_sh_lf i hi, hpRest_sh_lf j hj]; simp
      have := i.isLt; have := j.isLt; omega
  obtain ⟨P, _, hP_plane, hP_pack, hP_ext⟩ :=
    exists_planePath_of_endpointFan hr1 (by omega) H₀ hH₀_plane hH₀_strong hH₀_fan
      ⟨pRest, hpRest0, hpRest_adj⟩
  have hm_le : m ≤ maxPackableExtremalEdges k := by
    refine le_trans hextr_ge (le_trans (le_of_eq (hH₀_ext.symm.trans hP_ext.symm)) ?_)
    exact card_le_maxPackableExtremalEdges hNk1 P hP_plane hP_pack
  have hm_le_real : (m : ℝ) ≤ (maxPackableExtremalEdges k : ℝ) := by exact_mod_cast hm_le
  have hsqrt_lt : Real.sqrt (2 * (k : ℝ)) < (m : ℝ) + 1 := by
    have hlt_r : 2 * (k : ℝ) < ((m : ℝ) + 1) ^ 2 := by
      have : ((2 * k : ℕ) : ℝ) < (((m + 1) * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hm_lt
      push_cast at this; linarith only [this]
    exact Real.sqrt_lt' (by positivity) |>.mpr hlt_r
  have hε_sqrt : 1 ≤ ε * Real.sqrt (2 * (k : ℝ)) := by
    have h1 : 1 ≤ ε ^ 2 * (2 * (k : ℝ)) := by
      have hk_ge : (1 / ε ^ 2 : ℝ) ≤ (k : ℝ) := le_trans hK₀ (by exact_mod_cast hkK)
      have hmul := mul_le_mul_of_nonneg_left hk_ge (sq_nonneg ε)
      have hdiv_cancel : ε ^ 2 * (1 / ε ^ 2) = 1 := mul_one_div_cancel (ne_of_gt (sq_pos_of_pos hε))
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_le2k : (k : ℝ) ≤ 2 * (k : ℝ) := by linarith only [hk_nn]
      exact le_trans hdiv_cancel.symm.le
        (le_trans hmul (mul_le_mul_of_nonneg_left hk_le2k (sq_nonneg ε)))
    have hsq : (1 : ℝ) ^ 2 ≤ (ε * Real.sqrt (2 * (k : ℝ))) ^ 2 := by
      rw [one_pow, mul_pow, Real.sq_sqrt (by positivity)]; exact h1
    have hnn : 0 ≤ ε * Real.sqrt (2 * (k : ℝ)) := by positivity
    by_contra hlt; push Not at hlt
    have hlt_sq : (ε * Real.sqrt (2 * (k : ℝ))) * (ε * Real.sqrt (2 * (k : ℝ))) < 1 * 1 :=
      mul_lt_mul'' hlt hlt hnn hnn
    have hsq_eq : (ε * Real.sqrt (2 * (k : ℝ))) ^ 2 =
        (ε * Real.sqrt (2 * (k : ℝ))) * (ε * Real.sqrt (2 * (k : ℝ))) := sq _
    linarith only [hsq, hlt_sq, hsq_eq]
  linarith only [hm_le_real, hsqrt_lt, hε_sqrt]

end CaterpillarEndpointTheorem

end Papers.arxiv_2111_03933
