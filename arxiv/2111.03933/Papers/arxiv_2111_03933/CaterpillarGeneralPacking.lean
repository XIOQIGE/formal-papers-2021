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
# Theorem 12: Strong Packability of General Plane Convex Caterpillars

Formalizes Theorem 12 (`thm:Caterpillar`) from Section 4.4 (`sec:Paths`) of Cranston, Nie,
Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`) under
standard Lean axioms: if a plane convex caterpillar `G` has spine `v_1, …, v_{s+1}` in clockwise
order with `a_i` leaves at `v_i` and there exists a permutation `σ` of `{1, …, s}` with
`σ_i ≤ min {a_i, a_{i+1}}` for all `1 ≤ i ≤ s`, then `G` is strongly packable
(`isStronglyPackable_caterpillar`).

## Source correspondence

- Theorem 12 (`thm:Caterpillar`) in Section 4.4 (`sec:Paths`) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Finset Filter Topology

section CaterpillarTheorems

private lemma list_forall₂_append {α β : Type*} {R : α → β → Prop}
    {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

private def catSpineLen {s : ℕ} (x : ℕ) (σ : Fin s ≃ Fin s) (m : ℕ) (i : Fin s) : ℕ :=
  (σ i).val * x + m

private def catLeafLen (s : ℕ) (a : Fin (s + 1) → ℕ) (k x m : ℕ)
    (i : Fin (s + 1)) (t : Fin (a i)) : ℕ :=
  (s + leafBefore a i) * x + (i.val + 1) * k + m * a i + (t.val + 1)

private def catSet (s : ℕ) (a : Fin (s + 1) → ℕ) (σ : Fin s ≃ Fin s) (k x m : ℕ) : Finset ℕ :=
  (Finset.univ.image (catSpineLen x σ m)) ∪
  ((Finset.univ.sigma (fun i : Fin (s + 1) ↦ (Finset.univ : Finset (Fin (a i))))).image
    (fun p ↦ catLeafLen s a k x m p.1 p.2))

private lemma cat_pos_and_bounds {s : ℕ} (hs : 1 ≤ s) (a : Fin (s + 1) → ℕ)
    (σ : Fin s ≃ Fin s) (hσ : ∀ i : Fin s, (σ i).val + 1 ≤ min (a i.castSucc) (a i.succ))
    {k x m : ℕ} (hk : k = caterpillarEdgeCount s a) (hx : k ^ 2 + 3 ≤ x)
    (hm : 1 ≤ m ∧ m ≤ x - k ^ 2 - 2) :
    (∀ i : Fin s, 1 ≤ catSpineLen x σ m i ∧ catSpineLen x σ m i ≤ s * x) ∧
    (∀ (i : Fin (s + 1)) (t : Fin (a i)),
      (s + leafBefore a i) * x + 1 ≤ catLeafLen s a k x m i t ∧
      catLeafLen s a k x m i t ≤ (s + leafBefore a i + a i) * x ∧
      catLeafLen s a k x m i t ≤ k * x - 1) ∧
    (∀ i : Fin s,
      catLeafLen s a k x m i.castSucc ⟨a i.castSucc - 1, by
        have := hσ i; omega⟩ + catSpineLen x σ m i <
      catLeafLen s a k x m i.succ ⟨0, by
        have := hσ i; omega⟩) := by
  have ha_pos : ∀ i : Fin (s + 1), 1 ≤ a i := by
    intro i
    rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
    · change 1 ≤ a (Fin.castSucc ⟨0, by omega⟩)
      have := hσ ⟨0, by omega⟩; omega
    · have := hσ j; omega
  have hsk : s + 1 ≤ k := by
    have ha0 := ha_pos 0; have ha1 := ha_pos (Fin.last s)
    have hsum_ge : 2 ≤ ∑ i : Fin (s + 1), a i := by
      have h01 : (0 : Fin (s + 1)) ≠ Fin.last s := by simp [Fin.ext_iff]; omega
      calc 2 ≤ a 0 + a (Fin.last s) := by omega
        _ = ∑ i ∈ ({0, Fin.last s} : Finset (Fin (s + 1))), a i := by
            rw [Finset.sum_pair h01]
        _ ≤ ∑ i : Fin (s + 1), a i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [caterpillarEdgeCount_def] at hk; omega
  have ha_le_k : ∀ i : Fin (s + 1), a i ≤ k := fun i ↦ by
    have hle : a i ≤ ∑ j : Fin (s + 1), a j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [caterpillarEdgeCount_def] at hk; omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h1 : (σ i).val + 1 ≤ s := (σ i).isLt
    have hmul : (σ i).val * x + x ≤ s * x := by
      calc (σ i).val * x + x = ((σ i).val + 1) * x := by ring
        _ ≤ s * x := Nat.mul_le_mul_right x h1
    dsimp only [catSpineLen]; omega
  · intro i t
    have hai := ha_pos i
    have haik := ha_le_k i
    have ht := t.isLt
    have hik : (i.val + 1) * k ≤ k ^ 2 := by
      have : i.val + 1 ≤ k := by omega
      calc (i.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k this
        _ = k ^ 2 := by ring
    have hm_ub : m * a i + (t.val + 1) ≤ (x - k ^ 2 - 1) * a i := by
      calc m * a i + (t.val + 1)
          ≤ m * a i + a i := by omega
        _ = (m + 1) * a i := by ring
        _ ≤ (x - k ^ 2 - 1) * a i := Nat.mul_le_mul_right (a i) (by omega)
    have hmul_expand : (x - k ^ 2 - 1) * a i + (k ^ 2 + 1) * a i = x * a i := by
      rw [← Nat.add_mul]; congr 1; omega
    have hk2_le : k ^ 2 + 1 ≤ (k ^ 2 + 1) * a i := by nlinarith
    have hle_sum : s + leafBefore a i + a i ≤ k := by
      have := leafBefore_add_le_sum a i; rw [caterpillarEdgeCount_def] at hk; omega
    have hkx : (s + leafBefore a i + a i) * x ≤ k * x := Nat.mul_le_mul_right x hle_sum
    have hmul_comm : (s + leafBefore a i) * x + a i * x = (s + leafBefore a i + a i) * x := by
      ring
    have hle_kx : catLeafLen s a k x m i t + 1 ≤ k * x := by
      dsimp only [catLeafLen]; nlinarith [Nat.mul_comm x (a i)]
    refine ⟨by dsimp only [catLeafLen]; omega, ?_, by omega⟩
    · dsimp only [catLeafLen]; nlinarith [Nat.mul_comm x (a i)]
  · intro i
    have hσi := hσ i
    have hai := ha_pos i.castSucc
    have haik := ha_le_k i.castSucc
    have hbef := leafBefore_add_eq_succ a i
    dsimp only [catLeafLen, catSpineLen]
    have hsub : a i.castSucc - 1 + 1 = a i.castSucc := by omega
    rw [hsub, ← hbef]
    simp only [Fin.val_succ, Fin.val_castSucc]
    have hm_le : m ≤ x := by omega
    have hsum_le : m * a i.castSucc + m + (σ i).val * x ≤
        m * a i.succ + a i.castSucc * x := by
      by_cases hle : a i.castSucc ≤ a i.succ
      · have h1 : m * a i.castSucc ≤ m * a i.succ := Nat.mul_le_mul_left m hle
        have h2 : (σ i).val + 1 ≤ a i.castSucc := by omega
        have h3 : ((σ i).val + 1) * x ≤ a i.castSucc * x := Nat.mul_le_mul_right x h2
        nlinarith
      · have hgt : a i.succ + 1 ≤ a i.castSucc := by omega
        have h1 : (σ i).val + 1 ≤ a i.succ := by omega
        have hdiff : (a i.castSucc - a i.succ + 1) * m ≤
            (a i.castSucc - a i.succ + 1) * x := Nat.mul_le_mul_left _ hm_le
        have hm_eq : m * a i.castSucc + m =
            m * a i.succ + (a i.castSucc - a i.succ + 1) * m := by
          have : a i.castSucc + 1 = a i.succ + (a i.castSucc - a i.succ + 1) := by omega
          calc m * a i.castSucc + m = m * (a i.castSucc + 1) := by ring
            _ = m * (a i.succ + (a i.castSucc - a i.succ + 1)) := by rw [this]
            _ = m * a i.succ + (a i.castSucc - a i.succ + 1) * m := by ring
        have hx_eq : (σ i).val * x + (a i.castSucc - a i.succ + 1) * x ≤ a i.castSucc * x := by
          have hsum : (σ i).val + (a i.castSucc - a i.succ + 1) ≤ a i.castSucc := by omega
          calc (σ i).val * x + (a i.castSucc - a i.succ + 1) * x
              = ((σ i).val + (a i.castSucc - a i.succ + 1)) * x := by ring
            _ ≤ a i.castSucc * x := Nat.mul_le_mul_right x hsum
        linarith
    have hax : (s + leafBefore a i.castSucc) * x + a i.castSucc * x =
        (s + (leafBefore a i.castSucc + a i.castSucc)) * x := by ring
    have hik' : (i.val + 1 + 1) * k = (i.val + 1) * k + k := by ring
    linarith

private lemma two_mul_sum_range_succ (s : ℕ) :
    2 * ∑ i ∈ Finset.range s, (i + 1) = s * (s + 1) := by
  induction s with
  | zero => simp
  | succ d ih =>
    calc 2 * ∑ i ∈ Finset.range (d + 1), (i + 1)
        = 2 * ∑ i ∈ Finset.range d, (i + 1) + 2 * (d + 1) := by
            rw [Finset.sum_range_succ]; ring
      _ = d * (d + 1) + 2 * (d + 1) := by rw [ih]
      _ = (d + 1) * (d + 1 + 1) := by ring

/-- **Theorem 12** (`thm:Caterpillar`): Let `s ≥ 1` and `a_1, …, a_{s+1}` be positive integers.
Let `G` be a plane convex caterpillar with spine `v_1, …, v_{s+1}` in clockwise order such that
each `v_i` is adjacent to `a_i` leaves. If there exists a permutation `σ` of `{1, …, s}` such that
`σ_i ≤ min {a_i, a_{i+1}}` for all `i ∈ {1, …, s}`, then `G` is strongly packable. -/
theorem isStronglyPackable_caterpillar {s : ℕ} (hs : 1 ≤ s) (a : Fin (s + 1) → ℕ)
    (σ : Fin s ≃ Fin s) (hσ : ∀ i : Fin s, (σ i).val + 1 ≤ min (a i.castSucc) (a i.succ)) :
    IsStronglyPackable (caterpillarGraph s a) := by
  classical
  let k := caterpillarEdgeCount s a
  have hk_pos : 0 < k := by dsimp only [k]; rw [caterpillarEdgeCount_def]; omega
  let C := k ^ 2 + 2
  refine isStronglyPackable_of_two_families k (2 * k) 1 C
    (cggEdgeCount_caterpillarGraph s a) hk_pos (by omega) (by ring)
    (fun n ↦ Finset.Icc 1 (n / (2 * k) - C)) (fun n m ↦ catSet s a σ k (n / (2 * k)) m)
    (fun _ ↦ (∅ : Finset ℕ)) (fun _ _ ↦ ∅)
    ?_ (fun _ _ _ h ↦ by simp at h) ?_ (fun _ _ _ h ↦ by simp at h)
    (fun _ _ _ _ _ h ↦ by simp at h) ?_
  · intro n hn m hm
    rw [Finset.mem_Icc] at hm
    set x := n / (2 * k)
    have hx_ge : k ^ 2 + 3 ≤ x := by
      have hdiv : C + 1 ≤ x := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
      dsimp [C] at hdiv; omega
    have h2kx_le : 2 * k * x ≤ n := Nat.mul_div_le n (2 * k)
    obtain ⟨hsp_b, hlf_b, hnc_b⟩ := cat_pos_and_bounds hs a σ hσ rfl hx_ge hm
    have ha_pos : ∀ i : Fin (s + 1), 1 ≤ a i := fun i ↦ by
      rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
      · change 1 ≤ a (Fin.castSucc ⟨0, by omega⟩)
        have := hσ ⟨0, by omega⟩; omega
      · have := hσ j; omega
    -- Vertex positions in `Fin n`
    let spinePos : Fin (s + 1) → ℕ := fun i ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < i.val), catSpineLen x σ m j
    have hspinePos_succ : ∀ i : Fin s,
        spinePos i.succ = spinePos i.castSucc + catSpineLen x σ m i := by
      intro i
      have hset : Finset.univ.filter (fun j : Fin s ↦ j.val < i.succ.val) =
          Finset.univ.filter (fun j : Fin s ↦ j.val < i.castSucc.val) ∪ {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin s ↦ j.val < i.castSucc.val)) {i} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]
        simp only [Fin.val_castSucc]; omega
      dsimp only [spinePos]; rw [hset, Finset.sum_union hdisj, Finset.sum_singleton]
    have hspinePos_last_lt : spinePos (Fin.last s) < k * x := by
      have hsp_last_eq : spinePos (Fin.last s) = (s * (s - 1) / 2) * x + s * m := by
        have hset :
            Finset.univ.filter (fun j : Fin s ↦ j.val < (Fin.last s).val) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.val_last]
          exact j.isLt
        dsimp only [spinePos, catSpineLen]
        rw [hset, Finset.sum_add_distrib, ← Finset.sum_mul,
          Equiv.sum_comp σ (fun j : Fin s ↦ j.val),
          Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) s,
          Finset.sum_range_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hsum_a : s * (s + 1) ≤ 2 * ∑ i : Fin (s + 1), a i := by
        have hσ_le : ∀ j : Fin s, (σ j).val + 1 ≤ a j.succ :=
          fun j ↦ (hσ j).trans (min_le_right _ _)
        have h1 : ∑ j : Fin s, ((σ j).val + 1) ≤ ∑ j : Fin s, a j.succ :=
          Finset.sum_le_sum (fun j _ ↦ hσ_le j)
        have h2 : ∑ j : Fin s, ((σ j).val + 1) = ∑ j : Fin s, (j.val + 1) :=
          Equiv.sum_comp σ (fun j : Fin s ↦ j.val + 1)
        have h3 : 2 * ∑ j : Fin s, (j.val + 1) = s * (s + 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j + 1) s, two_mul_sum_range_succ]
        have h4 : ∑ j : Fin s, a j.succ ≤ ∑ i : Fin (s + 1), a i := by
          have hinj : Function.Injective (Fin.succ : Fin s → Fin (s + 1)) := Fin.succ_injective s
          calc ∑ j : Fin s, a j.succ
              = ∑ i ∈ Finset.univ.image (Fin.succ : Fin s → Fin (s + 1)), a i := by
                  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
            _ ≤ ∑ i : Fin (s + 1), a i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      have hsum2 : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
      have h2sp : 2 * spinePos (Fin.last s) = s * (s - 1) * x + 2 * s * m := by
        rw [hsp_last_eq]; nlinarith only [hsum2]
      have hsm_lt : 2 * s * m < 2 * s * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hss_eq : s * (s - 1) + 2 * s = s * (s + 1) := by
        cases s with | zero => omega | succ d => simp only [Nat.add_sub_cancel]; ring
      have hss_x : s * (s - 1) * x + 2 * s * x = s * (s + 1) * x := by
        rw [← Nat.add_mul, hss_eq]
      have hk_def : k = s + ∑ i : Fin (s + 1), a i := caterpillarEdgeCount_def s a
      have hle_sum_x : s * (s + 1) * x ≤ 2 * (∑ i : Fin (s + 1), a i) * x :=
        Nat.mul_le_mul_right x hsum_a
      have h2kx : 2 * (k * x) = 2 * s * x + 2 * (∑ i : Fin (s + 1), a i) * x := by
        rw [hk_def]; ring
      have hsx_pos : 0 < 2 * s * x := by nlinarith only [hs, show 1 ≤ x by omega]
      linarith only [h2sp, hsm_lt, hss_x, hle_sum_x, h2kx, hsx_pos]
    have hspinePos_lt_leaf : ∀ (i : Fin (s + 1)) (t : Fin (a i)),
        spinePos i < catLeafLen s a k x m i t := fun i t ↦ by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < i.val),
          catSpineLen x σ m j ≤ a j.castSucc * x := fun j _ ↦ by
        have h1 : (σ j).val + 1 ≤ a j.castSucc := (hσ j).trans (min_le_left _ _)
        dsimp only [catSpineLen]
        calc (σ j).val * x + m ≤ (σ j).val * x + x := by omega
          _ = ((σ j).val + 1) * x := by ring
          _ ≤ a j.castSucc * x := Nat.mul_le_mul_right x h1
      have hsub : (Finset.univ.filter (fun j : Fin s ↦ j.val < i.val)).image
          (Fin.castSucc : Fin s → Fin (s + 1)) ⊆
          Finset.univ.filter (fun u : Fin (s + 1) ↦ u < i) := by
        intro u hu
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rcases hu with ⟨j, hj, rfl⟩
        exact Fin.lt_def.mpr hj
      have hsum_le : spinePos i ≤ leafBefore a i * x := by
        calc spinePos i
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < i.val), a j.castSucc * x :=
              Finset.sum_le_sum hterm
          _ = (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.val < i.val), a j.castSucc) * x :=
              (Finset.sum_mul _ _ _).symm
          _ = (∑ u ∈ (Finset.univ.filter (fun j : Fin s ↦ j.val < i.val)).image Fin.castSucc,
                a u) * x := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))]
          _ ≤ (∑ u ∈ Finset.univ.filter (fun u : Fin (s + 1) ↦ u < i), a u) * x :=
              Nat.mul_le_mul_right x (Finset.sum_le_sum_of_subset hsub)
          _ = leafBefore a i * x := by rw [leafBefore_def]
      have hlf := (hlf_b i t).1
      change (s + leafBefore a i) * x + 1 ≤ catLeafLen s a k x m i t at hlf
      have hsx_pos : 0 < s * x := Nat.mul_pos hs (by omega)
      have hmul_add : (s + leafBefore a i) * x = s * x + leafBefore a i * x := by ring
      omega
    -- Define `pos : Fin N → ℕ` by matching whether `u < s + 1` (spine) or `u ≥ s + 1` (leaf)
    let N := caterpillarNumVertices s a
    have huniq_leaf : ∀ (u : Fin N), s + 1 ≤ u.val →
        ∃! p : Σ i : Fin (s + 1), Fin (a i), leafVertex s a p.1 p.2 = u := by
      intro u hu
      have hex : ∃ (i : Fin (s + 1)) (t : Fin (a i)),
          (s + 1) + leafPrefix a i + (a i - 1 - t.val) = u.val := by
        have hlt_sum : u.val - (s + 1) < ∑ j : Fin (s + 1), a j := by
          have hlt := u.isLt; change u.val < caterpillarNumVertices s a at hlt
          rw [caterpillarNumVertices_def] at hlt; omega
        have hex_i : ∃ i : Fin (s + 1),
            leafPrefix a i ≤ u.val - (s + 1) ∧ u.val - (s + 1) < leafPrefix a i + a i := by
          -- Induction from `Fin.last s` downward to `0`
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
          apply hind s le_rfl
          rw [h0, leafPrefix_zero_add]; exact hlt_sum
        rcases hex_i with ⟨i, hlo, hhi⟩
        let tval := a i - 1 - (u.val - (s + 1) - leafPrefix a i)
        refine ⟨i, ⟨tval, by omega⟩, by dsimp [tval]; omega⟩
      rcases hex with ⟨i, t, hval⟩
      refine ⟨⟨i, t⟩, Fin.ext hval, ?_⟩
      rintro ⟨i', t'⟩ h'
      have hv := congrArg Fin.val h'
      rw [leafVertex_val] at hv
      dsimp only at hv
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
    let pos : Fin N → ℕ := fun u ↦
      if hu : u.val < s + 1 then spinePos ⟨u.val, hu⟩
      else
        let p := Classical.choose (huniq_leaf u (not_lt.mp hu))
        spinePos p.1 + n - catLeafLen s a k x m p.1 p.2
    have hpos_spine : ∀ i : Fin (s + 1), pos (spineVertex s a i) = spinePos i := fun i ↦ by
      have hi : (spineVertex s a i).val < s + 1 := by rw [spineVertex_val]; exact i.isLt
      have heq : (⟨(spineVertex s a i).val, hi⟩ : Fin (s + 1)) = i :=
        Fin.ext (spineVertex_val s a i)
      dsimp only [pos]; simp only [hi, ↓reduceDIte, heq]
    have hpos_leaf : ∀ (i : Fin (s + 1)) (t : Fin (a i)),
        pos (leafVertex s a i t) = spinePos i + n - catLeafLen s a k x m i t := fun i t ↦ by
      have hu : ¬ (leafVertex s a i t).val < s + 1 := by rw [leafVertex_val]; omega
      dsimp only [pos]; simp only [hu, ↓reduceDIte]
      have hp : Classical.choose (huniq_leaf (leafVertex s a i t) (not_lt.mp hu)) = ⟨i, t⟩ :=
        ((Classical.choose_spec (huniq_leaf (leafVertex s a i t) (not_lt.mp hu))).2 ⟨i, t⟩ rfl).symm
      rw [hp]
    have hkx_le : k * x ≤ n :=
      le_trans (Nat.le_mul_of_pos_left (k * x) (by omega)) (Nat.mul_assoc 2 k x ▸ h2kx_le)
    have hpos_mono : StrictMono pos := strictMono_fin (fun u hu ↦ by
      by_cases h1 : u + 1 < s + 1
      · let i : Fin s := ⟨u, by omega⟩
        have heq1 : (⟨u, by omega⟩ : Fin N) = spineVertex s a i.castSucc := rfl
        have heq2 : (⟨u + 1, hu⟩ : Fin N) = spineVertex s a i.succ := rfl
        rw [heq1, heq2, hpos_spine, hpos_spine, hspinePos_succ]
        have := (hsp_b i).1; omega
      · by_cases h0 : u < s + 1
        · have hu_eq : u = s := by omega
          have heq1 : (⟨u, by omega⟩ : Fin N) = spineVertex s a (Fin.last s) :=
            Fin.ext (by dsimp only; rw [spineVertex_val, Fin.val_last, hu_eq])
          have hval : (⟨a (Fin.last s) - 1, by have := ha_pos (Fin.last s); omega⟩ :
              Fin (a (Fin.last s))).val = a (Fin.last s) - 1 := rfl
          have heq2 : (⟨u + 1, hu⟩ : Fin N) =
              leafVertex s a (Fin.last s)
                ⟨a (Fin.last s) - 1, by have := ha_pos (Fin.last s); omega⟩ := by
            ext; dsimp only; rw [leafVertex_val, leafPrefix_last, hval]
            have := ha_pos (Fin.last s); omega
          rw [heq1, heq2, hpos_spine, hpos_leaf]
          have hlf_le := (hlf_b (Fin.last s)
            ⟨a (Fin.last s) - 1, by have := ha_pos (Fin.last s); omega⟩).2.2
          change catLeafLen s a k x m _ _ ≤ k * x - 1 at hlf_le
          omega
        · -- Both `u` and `u + 1` are leaf vertices
          obtain ⟨⟨i₁, t₁⟩, hp1, _⟩ := huniq_leaf ⟨u, by omega⟩ (not_lt.mp h0)
          obtain ⟨⟨i₂, t₂⟩, hp2, _⟩ := huniq_leaf ⟨u + 1, hu⟩
            (show s + 1 ≤ (⟨u + 1, hu⟩ : Fin N).val from not_lt.mp h1)
          rw [← hp1, ← hp2, hpos_leaf, hpos_leaf]
          dsimp only
          have hstep_val : (leafVertex s a i₁ t₁).val + 1 = (leafVertex s a i₂ t₂).val := by
            have hv1 := congrArg Fin.val hp1
            have hv2 := congrArg Fin.val hp2
            dsimp only at hv1 hv2; omega
          rw [leafVertex_val, leafVertex_val] at hstep_val
          by_cases hi_eq : i₁ = i₂
          · subst hi_eq
            have ht_rel : t₁.val = t₂.val + 1 := by have := t₁.isLt; have := t₂.isLt; omega
            dsimp only [catLeafLen]
            have h1 := (hlf_b i₁ t₁).2.2; have h2 := (hlf_b i₁ t₂).2.2
            change catLeafLen s a k x m i₁ t₁ ≤ k * x - 1 at h1
            change catLeafLen s a k x m i₁ t₂ ≤ k * x - 1 at h2
            dsimp only [catLeafLen] at h1 h2; omega
          · -- `i₂.val + 1 = i₁.val`, `t₁ = 0`, `t₂ = a i₂ - 1`
            have hilt : i₂ < i₁ := by
              by_contra hnot
              have hgt : i₁ < i₂ := lt_of_le_of_ne (not_lt.mp hnot) hi_eq
              have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ i₂ < j) ∪ {i₂} ⊆
                  Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j) := by
                intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff] at hj ⊢; omega
              have hd : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ i₂ < j)) {i₂} := by
                rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
              have hle : leafPrefix a i₂ + a i₂ ≤ leafPrefix a i₁ := by
                calc leafPrefix a i₂ + a i₂
                    = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ i₂ < j) ∪ {i₂}, a j := by
                        rw [Finset.sum_union hd, Finset.sum_singleton]; rfl
                  _ ≤ leafPrefix a i₁ := Finset.sum_le_sum_of_subset hsub
              have := t₁.isLt; have := t₂.isLt; omega
            have hisucc : ∃ j : Fin s, i₂ = j.castSucc ∧ i₁ = j.succ := by
              by_cases hgap : i₂.val + 1 = i₁.val
              · refine ⟨⟨i₂.val, by omega⟩, rfl, Fin.ext (by dsimp; omega)⟩
              · exfalso
                let mid : Fin (s + 1) := ⟨i₂.val + 1, by omega⟩
                have hsub : (Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j) ∪ {i₁}) ∪ {mid} ⊆
                    Finset.univ.filter (fun j : Fin (s + 1) ↦ i₂ < j) := by
                  intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                    true_and, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, mid] at hj ⊢; omega
                have hd1 : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j)) {i₁} := by
                  rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
                have hd2 : Disjoint
                    (Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j) ∪ {i₁}) {mid} := by
                  rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_filter,
                    Finset.mem_singleton, Fin.lt_def, Fin.ext_iff]; dsimp [mid]; omega
                have hle : leafPrefix a i₁ + a i₁ + a mid ≤ leafPrefix a i₂ := by
                  calc leafPrefix a i₁ + a i₁ + a mid
                      = ∑ j ∈ (Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j) ∪ {i₁}) ∪
                          {mid}, a j := by
                          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
                            Finset.sum_singleton]; rfl
                    _ ≤ leafPrefix a i₂ := Finset.sum_le_sum_of_subset hsub
                have := ha_pos mid; have := t₁.isLt; have := t₂.isLt; omega
            rcases hisucc with ⟨j, rfl, rfl⟩
            have hpref := leafPrefix_succ_add a j
            have ht1_val : t₁.val = 0 := by have := t₁.isLt; have := t₂.isLt; omega
            have ht2_val : t₂.val = a j.castSucc - 1 := by
              have := t₁.isLt; have := t₂.isLt; omega
            have ht1_eq : (⟨0, ha_pos j.succ⟩ : Fin (a j.succ)) = t₁ :=
              Fin.ext (by dsimp only; exact ht1_val.symm)
            have ht2_eq : (⟨a j.castSucc - 1, by have := ha_pos j.castSucc; omega⟩ :
                Fin (a j.castSucc)) = t₂ := Fin.ext (by dsimp only; exact ht2_val.symm)
            have hnc := hnc_b j
            rw [ht1_eq, ht2_eq] at hnc
            have hsp := hspinePos_succ j
            have hlf1 := (hlf_b j.succ t₁).2.2
            have hlf2 := (hlf_b j.castSucc t₂).2.2
            change catLeafLen s a k x m j.succ t₁ ≤ k * x - 1 at hlf1
            change catLeafLen s a k x m j.castSucc t₂ ≤ k * x - 1 at hlf2
            change catLeafLen s a k x m j.castSucc t₂ + catSpineLen x σ m j <
              catLeafLen s a k x m j.succ t₁ at hnc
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
      · obtain ⟨⟨i, t⟩, hp, _⟩ := huniq_leaf u (not_lt.mp hu)
        rw [← hp, hpos_leaf]
        dsimp only
        have hsp_lt_lf := hspinePos_lt_leaf i t
        have hlf_le := (hlf_b i t).2.2
        change catLeafLen s a k x m i t ≤ k * x - 1 at hlf_le
        omega
    -- Build the `CGGCopy (caterpillarGraph s a) n` via `exists_cggCopy_of_list`
    let spineList : List (Fin N × Fin N) :=
      (List.finRange s).map (fun i ↦ (spineVertex s a i.castSucc, spineVertex s a i.succ))
    let leafList : List (Fin N × Fin N) :=
      (List.finRange (s + 1)).flatMap (fun i ↦
        (List.finRange (a i)).map (fun t ↦ (spineVertex s a i, leafVertex s a i t)))
    let E : List (Fin N × Fin N) := spineList ++ leafList
    let L : List ℕ :=
      ((List.finRange s).map (catSpineLen x σ m)) ++
      ((List.finRange (s + 1)).flatMap (fun i ↦
        (List.finRange (a i)).map (catLeafLen s a k x m i)))
    have hadj_E : ∀ u v : Fin N, (caterpillarGraph s a).Adj u v ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
      intro u v
      simp only [caterpillarGraph_adj_iff, E, spineList, leafList, List.mem_append, List.mem_map,
        List.mem_finRange, true_and, List.mem_flatMap, Prod.mk.injEq]
      constructor
      · rintro (⟨i, h | h⟩ | ⟨i, t, h | h⟩)
        · exact Or.inl (Or.inl ⟨i, h.1.symm, h.2.symm⟩)
        · exact Or.inr (Or.inl ⟨i, h.2.symm, h.1.symm⟩)
        · exact Or.inl (Or.inr ⟨i, t, h.1.symm, h.2.symm⟩)
        · exact Or.inr (Or.inr ⟨i, t, h.2.symm, h.1.symm⟩)
      · rintro ((⟨i, h⟩ | ⟨i, t, h⟩) | (⟨i, h⟩ | ⟨i, t, h⟩))
        · exact Or.inl ⟨i, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inr ⟨i, t, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inl ⟨i, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
        · exact Or.inr ⟨i, t, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
    have hS_eq : catSet s a σ k x m = L.toFinset := by
      ext l
      simp only [catSet, L, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_sigma, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_finRange,
        List.mem_flatMap]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨⟨i, t⟩, rfl⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, t, rfl⟩
      · rintro (⟨i, rfl⟩ | ⟨i, t, rfl⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨⟨i, t⟩, rfl⟩
    have hnodup_L : L.Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_map_iff (fun i₁ i₂ heq ↦ by
          dsimp [catSpineLen] at heq
          have hmod : ((σ i₁).val * x + m) % x = ((σ i₂).val * x + m) % x := congrArg (· % x) heq
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at hmod
          have hdiv : ((σ i₁).val * x + m) / x = ((σ i₂).val * x + m) / x := congrArg (· / x) heq
          rw [Nat.mul_comm _ x, Nat.mul_comm _ x, Nat.mul_add_div (by omega),
            Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : m < x)] at hdiv
          exact σ.injective (Fin.ext (by omega)))]
        exact List.nodup_finRange s
      · rw [List.nodup_flatMap]
        refine ⟨fun i _ ↦ ?_, ?_⟩
        · rw [List.nodup_map_iff (fun t₁ t₂ heq ↦ by
            dsimp [catLeafLen] at heq; exact Fin.ext (by omega))]
          exact List.nodup_finRange (a i)
        · rw [List.pairwise_iff_get]
          intro p₁ p₂ hlt
          dsimp only [Function.onFun]
          rw [List.disjoint_left]
          intro l hl1 hl2
          have hp1 : p₁.val < s + 1 := by simpa using p₁.isLt
          have hp2 : p₂.val < s + 1 := by simpa using p₂.isLt
          have hp1_eq : (List.finRange (s + 1)).get p₁ = ⟨p₁.val, hp1⟩ := Fin.ext (by simp)
          have hp2_eq : (List.finRange (s + 1)).get p₂ = ⟨p₂.val, hp2⟩ := Fin.ext (by simp)
          rw [hp1_eq] at hl1; rw [hp2_eq] at hl2
          simp only [List.mem_map, List.mem_finRange, true_and] at hl1 hl2
          rcases hl1 with ⟨t₁, rfl⟩; rcases hl2 with ⟨t₂, heq⟩
          have hb1 := (hlf_b ⟨p₁.val, hp1⟩ t₁).2.1
          have hb2 := (hlf_b ⟨p₂.val, hp2⟩ t₂).1
          have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ j < ⟨p₁.val, hp1⟩) ∪
              {⟨p₁.val, hp1⟩} ⊆
              Finset.univ.filter (fun j : Fin (s + 1) ↦ j < ⟨p₂.val, hp2⟩) := by
            intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff] at hj ⊢; omega
          have hd : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ j < ⟨p₁.val, hp1⟩))
              {⟨p₁.val, hp1⟩} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
          have hle : leafBefore a ⟨p₁.val, hp1⟩ + a ⟨p₁.val, hp1⟩ ≤
              leafBefore a ⟨p₂.val, hp2⟩ := by
            calc leafBefore a ⟨p₁.val, hp1⟩ + a ⟨p₁.val, hp1⟩
                = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ j < ⟨p₁.val, hp1⟩) ∪
                    {⟨p₁.val, hp1⟩}, a j := by
                    rw [leafBefore_def, Finset.sum_union hd, Finset.sum_singleton, add_comm]
              _ ≤ leafBefore a ⟨p₂.val, hp2⟩ := Finset.sum_le_sum_of_subset hsub
          have hmul_le : (s + leafBefore a ⟨p₁.val, hp1⟩ + a ⟨p₁.val, hp1⟩) * x ≤
              (s + leafBefore a ⟨p₂.val, hp2⟩) * x :=
            Nat.mul_le_mul_right x (by omega)
          change catLeafLen s a (caterpillarEdgeCount s a) x m ⟨p₂.val, hp2⟩ t₂ =
            catLeafLen s a (caterpillarEdgeCount s a) x m ⟨p₁.val, hp1⟩ t₁ at heq
          omega
      · intro l hl1 l' hl2 hne
        subst hne
        rw [List.mem_map] at hl1
        rw [List.mem_flatMap] at hl2
        rcases hl1 with ⟨i, _, rfl⟩
        rcases hl2 with ⟨j, _, hj⟩
        rw [List.mem_map] at hj
        rcases hj with ⟨t, _, heq⟩
        have hb1 := (hsp_b i).2; have hb2 := (hlf_b j t).1
        have hle_x : s * x ≤ (s + leafBefore a j) * x :=
          Nat.mul_le_mul_right x (Nat.le_add_right s (leafBefore a j))
        change (s + leafBefore a j) * x + 1 ≤ catLeafLen s a k x m j t at hb2
        omega
    have hmatch : List.Forall₂
        (fun p l ↦ cyclicLen (⟨pos p.1, hpos_lt p.1⟩ : Fin n) ⟨pos p.2, hpos_lt p.2⟩ = l) E L := by
      dsimp only [E, L, spineList, leafList]
      refine list_forall₂_append ?_ ?_
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_same.mpr (fun i _ ↦ ?_)
        dsimp only
        have h1 := hpos_spine i.castSucc; have h2 := hpos_spine i.succ
        have hsp := hspinePos_succ i
        have hb := hsp_b i
        have hsk : s ≤ k := by dsimp only [k]; rw [caterpillarEdgeCount_def]; omega
        have hsx_le : 2 * (s * x) ≤ n := by
          calc 2 * (s * x) ≤ 2 * (k * x) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right x hsk)
            _ = 2 * k * x := by ring
            _ ≤ n := h2kx_le
        rw [cyclicLen_of_sub_le_half (hpos_lt _) (hpos_lt _) ⟨by omega, by omega⟩]
        omega
      · have hrow : ∀ i : Fin (s + 1), List.Forall₂
            (fun p l ↦ cyclicLen (⟨pos p.1, hpos_lt p.1⟩ : Fin n) ⟨pos p.2, hpos_lt p.2⟩ = l)
            ((List.finRange (a i)).map (fun t ↦ (spineVertex s a i, leafVertex s a i t)))
            ((List.finRange (a i)).map (catLeafLen s a k x m i)) := fun i ↦ by
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          refine List.forall₂_same.mpr (fun t _ ↦ ?_)
          dsimp only
          have h1 := hpos_spine i; have h2 := hpos_leaf i t
          have hb := hlf_b i t
          have hsp_lt_lf := hspinePos_lt_leaf i t
          have hkx_le2 : 2 * (k * x) ≤ n := Nat.mul_assoc 2 k x ▸ h2kx_le
          have hkx_pos : 1 ≤ k * x := Nat.mul_pos hk_pos (by omega)
          change (s + leafBefore a i) * x + 1 ≤ catLeafLen s a k x m i t ∧
            catLeafLen s a k x m i t ≤ (s + leafBefore a i + a i) * x ∧
            catLeafLen s a k x m i t ≤ k * x - 1 at hb
          rw [cyclicLen_of_sub_gt_half (hpos_lt _) (hpos_lt _) ⟨by omega, by omega⟩]
          omega
        induction List.finRange (s + 1) with
        | nil => exact List.Forall₂.nil
        | cons i l ih => exact list_forall₂_append (hrow i) ih
    have hlen_L : L.length = k := by
      have hsum_finRange : ∀ (n : ℕ) (f : Fin n → ℕ),
          ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
        intro n; induction n with
        | zero => intro _; simp
        | succ d ih =>
          intro f
          have huniv : (Finset.univ : Finset (Fin (d + 1))).erase 0 =
              Finset.univ.image Fin.succ := by
            ext u
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_image]
            constructor
            · intro hu
              have hu0 : u.val ≠ 0 := fun h ↦ hu (Fin.ext h)
              exact ⟨⟨u.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨j, rfl⟩ h
              exact Nat.succ_ne_zero j.val (congrArg Fin.val h)
          rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1))), huniv,
            Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective d h)]
          exact congrArg (f 0 + ·) (ih (fun j ↦ f j.succ))
      simp only [L, List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
      rw [hsum_finRange (s + 1) a]
      dsimp only [k]; rw [caterpillarEdgeCount_def]
    have hres := exists_cggCopy_of_list (caterpillarGraph s a) hadj_E pos hpos_lt
      (isCyclicCw_of_strictMono hpos_mono hpos_lt) L (catSet s a σ k x m) hS_eq hnodup_L hmatch
    exact ⟨hres.1, hres.2.trans hlen_L⟩
  · intro n hn m₁ hm₁ m₂ hm₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    set x := n / (2 * k)
    have hx_ge : k ^ 2 + 3 ≤ x := by
      have hdiv : C + 1 ≤ x := Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
      dsimp [C] at hdiv; omega
    obtain ⟨hsp_b1, hlf_b1, _⟩ := cat_pos_and_bounds hs a σ hσ rfl hx_ge hm₁
    obtain ⟨hsp_b2, hlf_b2, _⟩ := cat_pos_and_bounds hs a σ hσ rfl hx_ge hm₂
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl1 hl2
    simp only [catSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_sigma] at hl1 hl2
    rcases hl1 with ⟨i₁, rfl⟩ | ⟨⟨i₁, t₁⟩, rfl⟩ <;>
    rcases hl2 with ⟨i₂, heq⟩ | ⟨⟨i₂, t₂⟩, heq⟩
    · dsimp [catSpineLen] at heq
      have hmod : ((σ i₁).val * x + m₁) % x = ((σ i₂).val * x + m₂) % x :=
        congrArg (· % x) heq.symm
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega : m₁ < x), Nat.mod_eq_of_lt (by omega : m₂ < x)] at hmod
      exact hne hmod
    · have := (hsp_b1 i₁).2; have := (hlf_b2 i₂ t₂).1; nlinarith [show 1 ≤ x by omega]
    · have := (hsp_b2 i₂).2; have := (hlf_b1 i₁ t₁).1; nlinarith [show 1 ≤ x by omega]
    · by_cases hi : i₁ = i₂
      · subst hi; dsimp [catLeafLen] at heq
        have ht1 := t₁.isLt; have ht2 := t₂.isLt
        have hai : 1 ≤ a i₁ := by
          rcases i₁.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
          · change 1 ≤ a (Fin.castSucc ⟨0, by omega⟩)
            have := hσ ⟨0, by omega⟩; omega
          · have := hσ j; omega
        rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hilt | hilt
        · have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i₁) ∪ {i₁} ⊆
              Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i₂) := by
            intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff] at hj ⊢; omega
          have hd : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i₁)) {i₁} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
          have hle : leafBefore a i₁ + a i₁ ≤ leafBefore a i₂ := by
            calc leafBefore a i₁ + a i₁
                = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i₁) ∪ {i₁}, a j := by
                    rw [Finset.sum_union hd, Finset.sum_singleton]; rfl
              _ ≤ leafBefore a i₂ := Finset.sum_le_sum_of_subset hsub
          have := (hlf_b1 i₁ t₁).2.1; have := (hlf_b2 i₂ t₂).1; nlinarith [show 1 ≤ x by omega]
        · have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i₂) ∪ {i₂} ⊆
              Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i₁) := by
            intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff] at hj ⊢; omega
          have hd : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i₂)) {i₂} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
          have hle : leafBefore a i₂ + a i₂ ≤ leafBefore a i₁ := by
            calc leafBefore a i₂ + a i₂
                = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i₂) ∪ {i₂}, a j := by
                    rw [Finset.sum_union hd, Finset.sum_singleton]; rfl
              _ ≤ leafBefore a i₁ := Finset.sum_le_sum_of_subset hsub
          have := (hlf_b2 i₂ t₂).2.1; have := (hlf_b1 i₁ t₁).1; nlinarith [show 1 ≤ x by omega]
  · intro n hn
    rw [Nat.card_Icc]; omega

end CaterpillarTheorems

end Papers.arxiv_2111_03933
