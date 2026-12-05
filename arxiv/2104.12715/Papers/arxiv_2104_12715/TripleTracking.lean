module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12715.SmallCases

/-!
# Three-Strand Subbraid Tracking on Signed Braid Words (`arXiv:2104.12715`, Sec. 3 & 5.1)

This module constructs the three-strand subbraid tracking homomorphism from `BraidGroup n` into
the wreath/semidirect product `(Equiv.Perm (Fin n) → BraidGroup 3) ⋊ Equiv.Perm (Fin n)`, proves
that it agrees with `TauCeti.BraidGroup.forgetStrandsHom (tripleOrderEmb i j k hij hjk)` on the
pure braid group `pureSubgroup n`, and evaluates `milnorThree` on any triple `i < j < k` of an
algebraic sorting braid `A(S, σ)`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section TrackThreeStrands

/-- Semidirect-product carrier `(Equiv.Perm (Fin n) → BraidGroup 3) ⋊ Equiv.Perm (Fin n)` tracking
the three-strand subbraid induced by a braid word on a chosen ordered triple `i < j < k`. -/
structure TrackThreeGroup (n : ℕ) where
  /-- Three-strand braid cocycle evaluated at each incoming strand permutation. -/
  val : Equiv.Perm (Fin n) → BraidGroup 3
  /-- Underlying strand permutation in `S_n`. -/
  perm : Equiv.Perm (Fin n)

@[ext]
lemma TrackThreeGroup.ext {n : ℕ} {a b : TrackThreeGroup n}
    (h1 : ∀ x, a.val x = b.val x) (h2 : a.perm = b.perm) : a = b := by
  cases a; cases b
  simp only [TrackThreeGroup.mk.injEq]
  exact ⟨funext h1, h2⟩

instance (n : ℕ) : Group (TrackThreeGroup n) where
  one := ⟨fun _ ↦ 1, 1⟩
  mul a b := ⟨fun x ↦ a.val x * b.val (x * a.perm), a.perm * b.perm⟩
  inv a := ⟨fun x ↦ (a.val (x * a.perm⁻¹))⁻¹, a.perm⁻¹⟩
  mul_assoc a b c := by
    apply TrackThreeGroup.ext
    · intro x
      change (a.val x * b.val (x * a.perm)) * c.val (x * (a.perm * b.perm)) =
        a.val x * (b.val (x * a.perm) * c.val ((x * a.perm) * b.perm))
      rw [mul_assoc, mul_assoc]
    · change (a.perm * b.perm) * c.perm = a.perm * (b.perm * c.perm)
      rw [mul_assoc]
  one_mul a := by
    apply TrackThreeGroup.ext
    · intro x
      change (1 : BraidGroup 3) * a.val (x * 1) = a.val x
      rw [one_mul, mul_one]
    · change (1 : Equiv.Perm (Fin n)) * a.perm = a.perm
      rw [one_mul]
  mul_one a := by
    apply TrackThreeGroup.ext
    · intro x
      change a.val x * (1 : BraidGroup 3) = a.val x
      rw [mul_one]
    · change a.perm * (1 : Equiv.Perm (Fin n)) = a.perm
      rw [mul_one]
  inv_mul_cancel a := by
    apply TrackThreeGroup.ext
    · intro x
      change (a.val (x * a.perm⁻¹))⁻¹ * a.val (x * a.perm⁻¹) = 1
      rw [inv_mul_cancel]
    · change a.perm⁻¹ * a.perm = 1
      rw [inv_mul_cancel]

/-- Generator evaluation in `BraidGroup 3` when tracking strands `i, j, k` at permutation state `x`
and crossing `r`. -/
noncomputable def stepVal3 {n : ℕ} (i j k : Fin n) (x : Equiv.Perm (Fin n))
    (r : Fin (n - 1)) : BraidGroup 3 :=
  by
    classical
    let u := x (strand r)
    let v := x (strandSucc r)
    exact
      if u = i ∧ v = j ∨ u = j ∧ v = i then
        if x⁻¹ k < strand r then sigma (1 : Fin 2) else sigma (0 : Fin 2)
      else if u = i ∧ v = k ∨ u = k ∧ v = i then
        if x⁻¹ j < strand r then sigma (1 : Fin 2) else sigma (0 : Fin 2)
      else if u = j ∧ v = k ∨ u = k ∧ v = j then
        if x⁻¹ i < strand r then sigma (1 : Fin 2) else sigma (0 : Fin 2)
      else
        1

theorem stepVal3_def {n : ℕ} (i j k : Fin n) (x : Equiv.Perm (Fin n))
    (r : Fin (n - 1)) :
    stepVal3 i j k x r =
      by
        classical
        let u := x (strand r)
        let v := x (strandSucc r)
        exact
          if u = i ∧ v = j ∨ u = j ∧ v = i then
            if x⁻¹ k < strand r then sigma (1 : Fin 2) else sigma (0 : Fin 2)
          else if u = i ∧ v = k ∨ u = k ∧ v = i then
            if x⁻¹ j < strand r then sigma (1 : Fin 2) else sigma (0 : Fin 2)
          else if u = j ∧ v = k ∨ u = k ∧ v = j then
            if x⁻¹ i < strand r then sigma (1 : Fin 2) else sigma (0 : Fin 2)
          else
            1 := rfl

/-- Generator image of `sigma r` in `TrackThreeGroup n`. -/
noncomputable def trackThreeGen {n : ℕ} (i j k : Fin n) (r : Fin (n - 1)) :
    TrackThreeGroup n where
  val x := stepVal3 i j k x r
  perm := transposition r

@[simp]
theorem trackThreeGen_val_eq {n : ℕ} (i j k : Fin n) (r : Fin (n - 1))
    (x : Equiv.Perm (Fin n)) :
    (trackThreeGen i j k r).val x = stepVal3 i j k x r :=
  rfl

private lemma nodup_strand_strandSucc_strand_strandSucc' {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    [strand i, strandSucc i, strand j, strandSucc j].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, Fin.ext_iff, val_strand, val_strandSucc]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> omega

private lemma stepVal3_congr {n : ℕ} {i j k : Fin n} (x y : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (hr1 : y (strand r) = x (strand r)) (hr2 : y (strandSucc r) = x (strandSucc r))
    (hlt : ∀ z : Fin n, y⁻¹ z < strand r ↔ x⁻¹ z < strand r) :
    stepVal3 i j k y r = stepVal3 i j k x r := by
  dsimp only [stepVal3]
  simp only [hr1, hr2, hlt]

private lemma stepVal3_eq_one_of_not_mem {n : ℕ} (i j k : Fin n) (x : Equiv.Perm (Fin n))
    (r : Fin (n - 1))
    (h : x (strand r) ∉ ({i, j, k} : Set (Fin n)) ∨
      x (strandSucc r) ∉ ({i, j, k} : Set (Fin n))) :
    stepVal3 i j k x r = 1 := by
  dsimp only [stepVal3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  rcases h with ⟨hu1, hu2, hu3⟩ | ⟨hv1, hv2, hv3⟩
  · simp [hu1, hu2, hu3]
  · simp [hv1, hv2, hv3]

lemma trackThreeGen_comm {n : ℕ} {i j k : Fin n} (_hij : i ≠ j) (_hik : i ≠ k) (_hjk : j ≠ k)
    {a b : Fin (n - 1)} (h : (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a) :
    trackThreeGen i j k a * trackThreeGen i j k b =
      trackThreeGen i j k b * trackThreeGen i j k a := by
  have hdisj := nodup_strand_strandSucc_strand_strandSucc' h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdisj
  rcases hdisj with ⟨⟨_, hab1, hab2⟩, ⟨hab3, hab4⟩, _, _⟩
  have ha_b1 : transposition a (strand b) = strand b := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hab1) (Ne.symm hab3)
  have ha_b2 : transposition a (strandSucc b) = strandSucc b := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hab2) (Ne.symm hab4)
  have hb_a1 : transposition b (strand a) = strand a := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne hab1 hab2
  have hb_a2 : transposition b (strandSucc a) = strandSucc a := by
    rw [transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne hab3 hab4
  have hlt_ab : ∀ u : Fin n, transposition a u < strand b ↔ u < strand b := by
    intro u
    have hsa : (strand a).1 = a.1 := val_strand a
    have hssa : (strandSucc a).1 = a.1 + 1 := val_strandSucc a
    have hsb : (strand b).1 = b.1 := val_strand b
    simp only [transposition_eq_swap, Equiv.swap_apply_def, Fin.lt_def]
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · rfl
  have hlt_ba : ∀ u : Fin n, transposition b u < strand a ↔ u < strand a := by
    intro u
    have hsb : (strand b).1 = b.1 := val_strand b
    have hssb : (strandSucc b).1 = b.1 + 1 := val_strandSucc b
    have hsa : (strand a).1 = a.1 := val_strand a
    simp only [transposition_eq_swap, Equiv.swap_apply_def, Fin.lt_def]
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · rfl
  apply TrackThreeGroup.ext
  · intro x
    change stepVal3 i j k x a * stepVal3 i j k (x * transposition a) b =
      stepVal3 i j k x b * stepVal3 i j k (x * transposition b) a
    have hstep_b : stepVal3 i j k (x * transposition a) b = stepVal3 i j k x b := by
      refine stepVal3_congr x (x * transposition a) b
        (by simp [Equiv.Perm.mul_apply, ha_b1])
        (by simp [Equiv.Perm.mul_apply, ha_b2]) ?_
      intro z
      simp only [mul_inv_rev, Equiv.Perm.mul_apply, transposition_inv, hlt_ab]
    have hstep_a : stepVal3 i j k (x * transposition b) a = stepVal3 i j k x a := by
      refine stepVal3_congr x (x * transposition b) a
        (by simp [Equiv.Perm.mul_apply, hb_a1])
        (by simp [Equiv.Perm.mul_apply, hb_a2]) ?_
      intro z
      simp only [mul_inv_rev, Equiv.Perm.mul_apply, transposition_inv, hlt_ba]
    rw [hstep_b, hstep_a]
    by_cases ha_sub : x (strand a) ∈ ({i, j, k} : Set (Fin n)) ∧
        x (strandSucc a) ∈ ({i, j, k} : Set (Fin n))
    · have hb_not_sub : ¬ (x (strand b) ∈ ({i, j, k} : Set (Fin n)) ∧
          x (strandSucc b) ∈ ({i, j, k} : Set (Fin n))) := by
        rintro ⟨hb1, hb2⟩
        classical
        have hdisj_x : ∀ p ∈ ({x (strand a), x (strandSucc a)} : Set (Fin n)),
            ∀ q ∈ ({x (strand b), x (strandSucc b)} : Set (Fin n)), p ≠ q := by
          intro p hp q hq hpq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact hab1 (x.injective hpq)
          · exact hab2 (x.injective hpq)
          · exact hab3 (x.injective hpq)
          · exact hab4 (x.injective hpq)
        have hne_a : x (strand a) ≠ x (strandSucc a) := by
          intro h1; have h2 := congrArg Fin.val (x.injective h1)
          rw [val_strand, val_strandSucc] at h2; omega
        have hne_b : x (strand b) ≠ x (strandSucc b) := by
          intro h1; have h2 := congrArg Fin.val (x.injective h1)
          rw [val_strand, val_strandSucc] at h2; omega
        have h4 : ({x (strand a), x (strandSucc a), x (strand b), x (strandSucc b)} :
            Finset (Fin n)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne_b]
          · simp [hdisj_x (x (strandSucc a)) (by simp) (x (strand b)) (by simp),
              hdisj_x (x (strandSucc a)) (by simp) (x (strandSucc b)) (by simp)]
          · simp [hne_a, hdisj_x (x (strand a)) (by simp) (x (strand b)) (by simp),
              hdisj_x (x (strand a)) (by simp) (x (strandSucc b)) (by simp)]
        have hsub4 : ({x (strand a), x (strandSucc a), x (strand b), x (strandSucc b)} :
            Finset (Fin n)) ⊆ {i, j, k} := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl | rfl | rfl
          · simpa using ha_sub.1
          · simpa using ha_sub.2
          · simpa using hb1
          · simpa using hb2
        have hcard3 : ({i, j, k} : Finset (Fin n)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
        have := (Finset.card_le_card hsub4).trans hcard3
        omega
      rw [not_and_or] at hb_not_sub
      rw [stepVal3_eq_one_of_not_mem i j k x b hb_not_sub, mul_one, one_mul]
    · rw [not_and_or] at ha_sub
      rw [stepVal3_eq_one_of_not_mem i j k x a ha_sub, one_mul, mul_one]
  · change transposition a * transposition b = transposition b * transposition a
    ext y
    simp only [Equiv.Perm.mul_apply]
    by_cases hy1 : y = strand a
    · rw [hy1, hb_a1, transposition_apply_strand, hb_a2]
    · by_cases hy2 : y = strandSucc a
      · rw [hy2, hb_a2, transposition_apply_strandSucc, hb_a1]
      · by_cases hy3 : y = strand b
        · rw [hy3, ha_b1, transposition_apply_strand, ha_b2]
        · by_cases hy4 : y = strandSucc b
          · rw [hy4, ha_b2, transposition_apply_strandSucc, ha_b1]
          · have htiy : transposition a y = y := by
              rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hy1 hy2
            have htj_y : transposition b y = y := by
              rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hy3 hy4
            rw [htj_y, htiy, htj_y]

private lemma stepVal3_outside_lt {n : ℕ} {i j k : Fin n} (_hij : i ≠ j) (_hik : i ≠ k)
    (_hjk : j ≠ k) (x : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    {u v z : Fin n} (hu : u = x (strand r)) (hv : v = x (strandSucc r))
    (hset : ({u, v} : Set (Fin n)) ∪ {z} = {i, j, k}) (hz_lt : x⁻¹ z < strand r) :
    stepVal3 i j k x r = sigma (1 : Fin 2) := by
  have huz : u ≠ z := by
    intro h; subst h; rw [hu] at hz_lt; simp at hz_lt
  have hvz : v ≠ z := by
    intro h; subst h
    have hlt : strandSucc r < strand r := by simpa [hv] using hz_lt
    rw [Fin.lt_def, val_strandSucc, val_strand] at hlt
    omega
  have huv : u ≠ v := by
    intro h
    have h1 := x.injective (hu.symm.trans (h.trans hv))
    have hval := congrArg Fin.val h1
    rw [val_strand, val_strandSucc] at hval
    omega
  have hmem_u : u ∈ ({i, j, k} : Set (Fin n)) := by rw [← hset]; simp
  have hmem_v : v ∈ ({i, j, k} : Set (Fin n)) := by rw [← hset]; simp
  have hmem_z : z ∈ ({i, j, k} : Set (Fin n)) := by rw [← hset]; simp
  dsimp only [stepVal3]
  rw [← hu, ← hv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_u hmem_v hmem_z
  rcases hmem_u with rfl | rfl | rfl <;> rcases hmem_v with rfl | rfl | rfl <;>
    rcases hmem_z with rfl | rfl | rfl <;>
    simp_all

private lemma stepVal3_outside_gt {n : ℕ} {i j k : Fin n} (_hij : i ≠ j) (_hik : i ≠ k)
    (_hjk : j ≠ k) (x : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    {u v z : Fin n} (hu : u = x (strand r)) (hv : v = x (strandSucc r))
    (hset : ({u, v} : Set (Fin n)) ∪ {z} = {i, j, k}) (hz_gt : strandSucc r < x⁻¹ z) :
    stepVal3 i j k x r = sigma (0 : Fin 2) := by
  have huz : u ≠ z := by
    intro h; subst h
    have hlt : strandSucc r < strand r := by simpa [hu] using hz_gt
    rw [Fin.lt_def, val_strandSucc, val_strand] at hlt
    omega
  have hvz : v ≠ z := by
    intro h; subst h; rw [hv] at hz_gt; simp at hz_gt
  have huv : u ≠ v := by
    intro h
    have h1 := x.injective (hu.symm.trans (h.trans hv))
    have hval := congrArg Fin.val h1
    rw [val_strand, val_strandSucc] at hval
    omega
  have hnot_lt : ¬ (x⁻¹ z < strand r) := by
    intro hlt
    have h1 : strandSucc r < strand r := hz_gt.trans hlt
    rw [Fin.lt_def, val_strandSucc, val_strand] at h1
    omega
  have hmem_u : u ∈ ({i, j, k} : Set (Fin n)) := by rw [← hset]; simp
  have hmem_v : v ∈ ({i, j, k} : Set (Fin n)) := by rw [← hset]; simp
  have hmem_z : z ∈ ({i, j, k} : Set (Fin n)) := by rw [← hset]; simp
  dsimp only [stepVal3]
  rw [← hu, ← hv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_u hmem_v hmem_z
  rcases hmem_u with rfl | rfl | rfl <;> rcases hmem_v with rfl | rfl | rfl <;>
    rcases hmem_z with rfl | rfl | rfl <;>
    simp_all

private lemma set_triple_eq_of_mem {α : Type*} {i j k u v z : α}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : u ∈ ({i, j, k} : Set α)) (hv : v ∈ ({i, j, k} : Set α)) (hz : z ∈ ({i, j, k} : Set α))
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    ({u, v} : Set α) ∪ {z} = {i, j, k} := by
  classical
  have hfin : ({u, v, z} : Finset α) = {i, j, k} := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl | rfl | rfl
      · simpa using hu
      · simpa using hv
      · simpa using hz
    · have hc1 : ({u, v, z} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvz]
        · simp [huv, huz]
      have hc2 : ({i, j, k} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hjk]
        · simp [hij, hik]
      omega
  ext y
  have := Finset.ext_iff.mp hfin y
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma trackThreeGen_braid_aux {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {a b : Fin (n - 1)} (hadj : (a : ℕ) + 1 = b) :
    trackThreeGen i j k a * trackThreeGen i j k b * trackThreeGen i j k a =
      trackThreeGen i j k b * trackThreeGen i j k a * trackThreeGen i j k b := by
  have hsi_succ : strandSucc a = strand b :=
    Fin.ext ((val_strandSucc a).trans (hadj.trans (val_strand b).symm))
  apply TrackThreeGroup.ext
  · intro x
    change (stepVal3 i j k x a * stepVal3 i j k (x * transposition a) b) *
        stepVal3 i j k ((x * transposition a) * transposition b) a =
      (stepVal3 i j k x b * stepVal3 i j k (x * transposition b) a) *
        stepVal3 i j k ((x * transposition b) * transposition a) b
    let u := x (strand a)
    let v := x (strand b)
    let w := x (strandSucc b)
    have hxa : x (strand a) = u := rfl
    have hxa' : x (strandSucc a) = v := by rw [hsi_succ]
    have hxb : x (strand b) = v := rfl
    have hxb' : x (strandSucc b) = w := rfl
    have hxab : (x * transposition a) (strand b) = u := by
      simp [Equiv.Perm.mul_apply, ← hsi_succ, transposition_apply_strandSucc, hxa]
    have hxab' : (x * transposition a) (strandSucc b) = w := by
      have hne1 : strandSucc b ≠ strand a := by
        intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strand] at this; omega
      have hne2 : strandSucc b ≠ strandSucc a := by
        intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at this; omega
      simp [Equiv.Perm.mul_apply, transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2, hxb']
    have hxaba : ((x * transposition a) * transposition b) (strand a) = v := by
      have hne1 : strand a ≠ strand b := by
        intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this; omega
      have hne2 : strand a ≠ strandSucc b := by
        intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
      have htb : transposition b (strand a) = strand a := by
        rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      simp [Equiv.Perm.mul_apply, htb, transposition_apply_strand, hsi_succ, hxb]
    have hxaba' : ((x * transposition a) * transposition b) (strandSucc a) = w := by
      have hne1 : strandSucc b ≠ strand a := by
        intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strand] at this; omega
      have hne2 : strandSucc b ≠ strandSucc a := by
        intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at this; omega
      have hta : transposition a (strandSucc b) = strandSucc b := by
        rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      simp [Equiv.Perm.mul_apply, hsi_succ, transposition_apply_strand, hta, hxb']
    have hxba : (x * transposition b) (strand a) = u := by
      have hne1 : strand a ≠ strand b := by
        intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this; omega
      have hne2 : strand a ≠ strandSucc b := by
        intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
      simp [Equiv.Perm.mul_apply, transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2, hxa]
    have hxba' : (x * transposition b) (strandSucc a) = w := by
      simp [Equiv.Perm.mul_apply, hsi_succ, transposition_apply_strand, hxb']
    have hxbab : ((x * transposition b) * transposition a) (strand b) = u := by
      have hne1 : strand a ≠ strand b := by
        intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this; omega
      have hne2 : strand a ≠ strandSucc b := by
        intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
      have htb : transposition b (strand a) = strand a := by
        rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      simp [Equiv.Perm.mul_apply, ← hsi_succ, transposition_apply_strandSucc, htb, hxa]
    have hxbab' : ((x * transposition b) * transposition a) (strandSucc b) = v := by
      have hne1 : strandSucc b ≠ strand a := by
        intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strand] at this; omega
      have hne2 : strandSucc b ≠ strandSucc a := by
        intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at this; omega
      simp [Equiv.Perm.mul_apply, transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2, hxb]
    have huv : u ≠ v := fun h ↦ by
      have := congrArg Fin.val (x.injective h); rw [val_strand, val_strand] at this; omega
    have huw : u ≠ w := fun h ↦ by
      have := congrArg Fin.val (x.injective h); rw [val_strand, val_strandSucc] at this; omega
    have hvw : v ≠ w := fun h ↦ by
      have := congrArg Fin.val (x.injective h); rw [val_strand, val_strandSucc] at this; omega
    let S₃ : Set (Fin n) := {i, j, k}
    classical
    by_cases hu : u ∈ S₃ <;> by_cases hv : v ∈ S₃ <;> by_cases hw : w ∈ S₃
    · have hset_uvw : ({u, v} : Set (Fin n)) ∪ {w} = {i, j, k} :=
        set_triple_eq_of_mem hij hik hjk hu hv hw huv huw hvw
      have hset_uwv : ({u, w} : Set (Fin n)) ∪ {v} = {i, j, k} :=
        set_triple_eq_of_mem hij hik hjk hu hw hv huw huv hvw.symm
      have hset_vwu : ({v, w} : Set (Fin n)) ∪ {u} = {i, j, k} :=
        set_triple_eq_of_mem hij hik hjk hv hw hu hvw huv.symm huw.symm
      have hs1 : stepVal3 i j k x a = sigma (0 : Fin 2) := by
        refine stepVal3_outside_gt hij hik hjk x a hxa.symm hxa'.symm hset_uvw ?_
        have hw_inv : x⁻¹ w = strandSucc b := Equiv.symm_apply_apply x _
        rw [hw_inv, hsi_succ, Fin.lt_def, val_strand, val_strandSucc]
        omega
      have hs2 : stepVal3 i j k (x * transposition a) b = sigma (1 : Fin 2) := by
        refine stepVal3_outside_lt hij hik hjk (x * transposition a) b
          hxab.symm hxab'.symm hset_uwv ?_
        have hx_v : x⁻¹ v = strand b := Equiv.symm_apply_apply x _
        have hsb : (strand b).1 = b.1 := val_strand b
        rw [mul_inv_rev, Equiv.Perm.mul_apply, hx_v, transposition_inv,
          ← hsi_succ, transposition_apply_strandSucc, hsi_succ, Fin.lt_def, val_strand]
        omega
      have hs3 : stepVal3 i j k ((x * transposition a) * transposition b) a =
          sigma (0 : Fin 2) := by
        refine stepVal3_outside_gt hij hik hjk ((x * transposition a) * transposition b) a
          hxaba.symm hxaba'.symm hset_vwu ?_
        have hx_u : x⁻¹ u = strand a := Equiv.symm_apply_apply x _
        have hsb : (strand b).1 = b.1 := val_strand b
        rw [mul_inv_rev, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hx_u, transposition_inv, transposition_inv,
          transposition_apply_strand, hsi_succ, transposition_apply_strand,
          Fin.lt_def, val_strandSucc]
        omega
      have ht1 : stepVal3 i j k x b = sigma (1 : Fin 2) := by
        refine stepVal3_outside_lt hij hik hjk x b hxb.symm hxb'.symm hset_vwu ?_
        have hu_inv : x⁻¹ u = strand a := Equiv.symm_apply_apply x _
        rw [hu_inv, Fin.lt_def, val_strand, val_strand]
        omega
      have ht2 : stepVal3 i j k (x * transposition b) a = sigma (0 : Fin 2) := by
        refine stepVal3_outside_gt hij hik hjk (x * transposition b) a
          hxba.symm hxba'.symm hset_uwv ?_
        have hx_v : x⁻¹ v = strand b := Equiv.symm_apply_apply x _
        have hsb : (strand b).1 = b.1 := val_strand b
        rw [mul_inv_rev, Equiv.Perm.mul_apply, hx_v, transposition_inv,
          transposition_apply_strand, hsi_succ, Fin.lt_def, val_strandSucc]
        omega
      have ht3 : stepVal3 i j k ((x * transposition b) * transposition a) b =
          sigma (1 : Fin 2) := by
        refine stepVal3_outside_lt hij hik hjk ((x * transposition b) * transposition a) b
          hxbab.symm hxbab'.symm hset_uvw ?_
        have hx_w : x⁻¹ w = strandSucc b := Equiv.symm_apply_apply x _
        have hsb : (strand b).1 = b.1 := val_strand b
        rw [mul_inv_rev, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hx_w, transposition_inv, transposition_inv,
          transposition_apply_strandSucc, ← hsi_succ, transposition_apply_strandSucc,
          hsi_succ, Fin.lt_def, val_strand]
        omega
      rw [hs1, hs2, hs3, ht1, ht2, ht3]
      exact sigma_braid (Or.inl rfl)
    · obtain ⟨z, hz_mem, hzu, hzv⟩ : ∃ z ∈ S₃, z ≠ u ∧ z ≠ v := by
        have hsub : ({u, v} : Finset (Fin n)) ⊂ {i, j, k} := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
            rcases hy with rfl | rfl <;> simpa [S₃] using ‹_›
          · intro heq
            have hcard1 : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
            have hcard2 : ({i, j, k} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hjk]
              · simp [hij, hik]
            rw [heq] at hcard1; omega
        obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hsub
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1 hz2
        exact ⟨z, hz1, hz2.1, hz2.2⟩
      have hset_uvz : ({u, v} : Set (Fin n)) ∪ {z} = {i, j, k} :=
        set_triple_eq_of_mem hij hik hjk hu hv hz_mem huv hzu.symm hzv.symm
      have hzw : z ≠ w := fun h ↦ hw (h ▸ hz_mem)
      have hs2 : stepVal3 i j k (x * transposition a) b = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inr (by rw [hxab']; exact hw))
      have hs3 : stepVal3 i j k ((x * transposition a) * transposition b) a = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inr (by rw [hxaba']; exact hw))
      have ht1 : stepVal3 i j k x b = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inr (by rw [hxb']; exact hw))
      have ht2 : stepVal3 i j k (x * transposition b) a = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inr (by rw [hxba']; exact hw))
      have hz_ne_ab : x⁻¹ z ≠ strand a ∧ x⁻¹ z ≠ strand b ∧ x⁻¹ z ≠ strandSucc b :=
        ⟨fun h ↦ hzu (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm),
         fun h ↦ hzv (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm),
         fun h ↦ hzw (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm)⟩
      have hz_inv1 : ((x * transposition b) * transposition a)⁻¹ z = x⁻¹ z := by
        have hne_sa : x⁻¹ z ≠ strandSucc a := by rw [hsi_succ]; exact hz_ne_ab.2.1
        simp only [mul_inv_rev, Equiv.Perm.mul_apply, transposition_eq_swap, ← hsi_succ,
          Equiv.swap_inv]
        rw [Equiv.swap_apply_of_ne_of_ne hne_sa hz_ne_ab.2.2,
          Equiv.swap_apply_of_ne_of_ne hz_ne_ab.1 hne_sa]
      by_cases hz_lt : x⁻¹ z < strand a
      · have hz_lt_b : ((x * transposition b) * transposition a)⁻¹ z < strand b := by
          rw [hz_inv1]
          exact hz_lt.trans (by rw [Fin.lt_def, val_strand, val_strand]; omega)
        rw [stepVal3_outside_lt hij hik hjk x a hxa.symm hxa'.symm hset_uvz hz_lt,
          hs2, hs3, ht1, ht2,
          stepVal3_outside_lt hij hik hjk ((x * transposition b) * transposition a) b
            hxbab.symm hxbab'.symm hset_uvz hz_lt_b,
          mul_one, mul_one, one_mul, one_mul]
      · have ha_val : (strand a).1 = a.1 := val_strand a
        have hb_val : (strand b).1 = b.1 := val_strand b
        have hsb_val : (strandSucc b).1 = b.1 + 1 := val_strandSucc b
        have h1 : (x⁻¹ z).1 ≠ a.1 := fun h ↦ hz_ne_ab.1 (Fin.ext (h.trans ha_val.symm))
        have h2 : (x⁻¹ z).1 ≠ b.1 := fun h ↦ hz_ne_ab.2.1 (Fin.ext (h.trans hb_val.symm))
        have h3 : (x⁻¹ z).1 ≠ b.1 + 1 := fun h ↦ hz_ne_ab.2.2 (Fin.ext (h.trans hsb_val.symm))
        have hlt_val : ¬ (x⁻¹ z).1 < a.1 := by simpa [Fin.lt_def, ha_val] using hz_lt
        have hz_gt_a : strandSucc a < x⁻¹ z := by
          rw [hsi_succ, Fin.lt_def, hb_val]
          omega
        have hz_gt_b : strandSucc b < ((x * transposition b) * transposition a)⁻¹ z := by
          rw [hz_inv1, Fin.lt_def, hsb_val]
          omega
        rw [stepVal3_outside_gt hij hik hjk x a hxa.symm hxa'.symm hset_uvz hz_gt_a,
          hs2, hs3, ht1, ht2,
          stepVal3_outside_gt hij hik hjk ((x * transposition b) * transposition a) b
            hxbab.symm hxbab'.symm hset_uvz hz_gt_b,
          mul_one, mul_one, one_mul, one_mul]
    · obtain ⟨z, hz_mem, hzu, hzw⟩ : ∃ z ∈ S₃, z ≠ u ∧ z ≠ w := by
        have hsub : ({u, w} : Finset (Fin n)) ⊂ {i, j, k} := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
            rcases hy with rfl | rfl <;> simpa [S₃] using ‹_›
          · intro heq
            have hcard1 : ({u, w} : Finset (Fin n)).card = 2 := Finset.card_pair huw
            have hcard2 : ({i, j, k} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hjk]
              · simp [hij, hik]
            rw [heq] at hcard1; omega
        obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hsub
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1 hz2
        exact ⟨z, hz1, hz2.1, hz2.2⟩
      have hset_uwz : ({u, w} : Set (Fin n)) ∪ {z} = {i, j, k} :=
        set_triple_eq_of_mem hij hik hjk hu hw hz_mem huw hzu.symm hzw.symm
      have hzv : z ≠ v := fun h ↦ hv (h ▸ hz_mem)
      have hs1 : stepVal3 i j k x a = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inr (by rw [hxa']; exact hv))
      have hs3 : stepVal3 i j k ((x * transposition a) * transposition b) a = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxaba]; exact hv))
      have ht1 : stepVal3 i j k x b = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxb]; exact hv))
      have ht3 : stepVal3 i j k ((x * transposition b) * transposition a) b = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inr (by rw [hxbab']; exact hv))
      have hz_ne_ab : x⁻¹ z ≠ strand a ∧ x⁻¹ z ≠ strand b ∧ x⁻¹ z ≠ strandSucc b :=
        ⟨fun h ↦ hzu (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm),
         fun h ↦ hzv (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm),
         fun h ↦ hzw (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm)⟩
      have hz_inva : (x * transposition a)⁻¹ z = x⁻¹ z := by
        simp only [mul_inv_rev, Equiv.Perm.mul_apply, transposition_eq_swap, hsi_succ]
        exact Equiv.swap_apply_of_ne_of_ne hz_ne_ab.1 hz_ne_ab.2.1
      have hz_invb : (x * transposition b)⁻¹ z = x⁻¹ z := by
        simp only [mul_inv_rev, Equiv.Perm.mul_apply, transposition_eq_swap]
        exact Equiv.swap_apply_of_ne_of_ne hz_ne_ab.2.1 hz_ne_ab.2.2
      by_cases hz_lt : x⁻¹ z < strand a
      · have hz_lt_b : (x * transposition a)⁻¹ z < strand b := by
          rw [hz_inva]
          exact hz_lt.trans (by rw [Fin.lt_def, val_strand, val_strand]; omega)
        have hz_lt_a : (x * transposition b)⁻¹ z < strand a := by
          rw [hz_invb]; exact hz_lt
        rw [hs1,
          stepVal3_outside_lt hij hik hjk (x * transposition a) b
            hxab.symm hxab'.symm hset_uwz hz_lt_b,
          hs3, ht1,
          stepVal3_outside_lt hij hik hjk (x * transposition b) a
            hxba.symm hxba'.symm hset_uwz hz_lt_a,
          ht3, one_mul, mul_one]
      · have ha_val : (strand a).1 = a.1 := val_strand a
        have hb_val : (strand b).1 = b.1 := val_strand b
        have hsb_val : (strandSucc b).1 = b.1 + 1 := val_strandSucc b
        have h1 : (x⁻¹ z).1 ≠ a.1 := fun h ↦ hz_ne_ab.1 (Fin.ext (h.trans ha_val.symm))
        have h2 : (x⁻¹ z).1 ≠ b.1 := fun h ↦ hz_ne_ab.2.1 (Fin.ext (h.trans hb_val.symm))
        have h3 : (x⁻¹ z).1 ≠ b.1 + 1 := fun h ↦ hz_ne_ab.2.2 (Fin.ext (h.trans hsb_val.symm))
        have hlt_val : ¬ (x⁻¹ z).1 < a.1 := by simpa [Fin.lt_def, ha_val] using hz_lt
        have hz_gt_a : strandSucc a < (x * transposition b)⁻¹ z := by
          rw [hz_invb, hsi_succ, Fin.lt_def, hb_val]
          omega
        have hz_gt_b : strandSucc b < (x * transposition a)⁻¹ z := by
          rw [hz_inva, Fin.lt_def, hsb_val]
          omega
        rw [hs1,
          stepVal3_outside_gt hij hik hjk (x * transposition a) b
            hxab.symm hxab'.symm hset_uwz hz_gt_b,
          hs3, ht1,
          stepVal3_outside_gt hij hik hjk (x * transposition b) a
            hxba.symm hxba'.symm hset_uwz hz_gt_a,
          ht3, one_mul, mul_one]
    · rw [stepVal3_eq_one_of_not_mem i j k _ a (Or.inr (by rw [hxa']; exact hv)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inr (by rw [hxab']; exact hw)),
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxaba]; exact hv)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxb]; exact hv)),
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inr (by rw [hxba']; exact hw)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inr (by rw [hxbab']; exact hv))]
    · obtain ⟨z, hz_mem, hzv, hzw⟩ : ∃ z ∈ S₃, z ≠ v ∧ z ≠ w := by
        have hsub : ({v, w} : Finset (Fin n)) ⊂ {i, j, k} := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
            rcases hy with rfl | rfl <;> simpa [S₃] using ‹_›
          · intro heq
            have hcard1 : ({v, w} : Finset (Fin n)).card = 2 := Finset.card_pair hvw
            have hcard2 : ({i, j, k} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hjk]
              · simp [hij, hik]
            rw [heq] at hcard1; omega
        obtain ⟨z, hz1, hz2⟩ := Finset.exists_of_ssubset hsub
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1 hz2
        exact ⟨z, hz1, hz2.1, hz2.2⟩
      have hset_vwz : ({v, w} : Set (Fin n)) ∪ {z} = {i, j, k} :=
        set_triple_eq_of_mem hij hik hjk hv hw hz_mem hvw hzv.symm hzw.symm
      have hzu : z ≠ u := fun h ↦ hu (h ▸ hz_mem)
      have hs1 : stepVal3 i j k x a = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxa]; exact hu))
      have hs2 : stepVal3 i j k (x * transposition a) b = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxab]; exact hu))
      have ht2 : stepVal3 i j k (x * transposition b) a = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxba]; exact hu))
      have ht3 : stepVal3 i j k ((x * transposition b) * transposition a) b = 1 :=
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxbab]; exact hu))
      have hz_ne_ab : x⁻¹ z ≠ strand a ∧ x⁻¹ z ≠ strand b ∧ x⁻¹ z ≠ strandSucc b :=
        ⟨fun h ↦ hzu (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm),
         fun h ↦ hzv (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm),
         fun h ↦ hzw (by simpa using ((Equiv.eq_symm_apply x).mp h.symm).symm)⟩
      have hz_inv1 : ((x * transposition a) * transposition b)⁻¹ z = x⁻¹ z := by
        have hne_sa : x⁻¹ z ≠ strandSucc a := by rw [hsi_succ]; exact hz_ne_ab.2.1
        simp only [mul_inv_rev, Equiv.Perm.mul_apply, transposition_eq_swap, ← hsi_succ,
          Equiv.swap_inv]
        rw [Equiv.swap_apply_of_ne_of_ne hz_ne_ab.1 hne_sa,
          Equiv.swap_apply_of_ne_of_ne hne_sa hz_ne_ab.2.2]
      by_cases hz_lt : x⁻¹ z < strand a
      · have hz_lt_a : ((x * transposition a) * transposition b)⁻¹ z < strand a := by
          rw [hz_inv1]; exact hz_lt
        have hz_lt_b : x⁻¹ z < strand b :=
          hz_lt.trans (by rw [Fin.lt_def, val_strand, val_strand]; omega)
        rw [hs1, hs2,
          stepVal3_outside_lt hij hik hjk ((x * transposition a) * transposition b) a
            hxaba.symm hxaba'.symm hset_vwz hz_lt_a,
          stepVal3_outside_lt hij hik hjk x b hxb.symm hxb'.symm hset_vwz hz_lt_b,
          ht2, ht3, one_mul, one_mul, mul_one, mul_one]
      · have ha_val : (strand a).1 = a.1 := val_strand a
        have hb_val : (strand b).1 = b.1 := val_strand b
        have hsb_val : (strandSucc b).1 = b.1 + 1 := val_strandSucc b
        have h1 : (x⁻¹ z).1 ≠ a.1 := fun h ↦ hz_ne_ab.1 (Fin.ext (h.trans ha_val.symm))
        have h2 : (x⁻¹ z).1 ≠ b.1 := fun h ↦ hz_ne_ab.2.1 (Fin.ext (h.trans hb_val.symm))
        have h3 : (x⁻¹ z).1 ≠ b.1 + 1 := fun h ↦ hz_ne_ab.2.2 (Fin.ext (h.trans hsb_val.symm))
        have hlt_val : ¬ (x⁻¹ z).1 < a.1 := by simpa [Fin.lt_def, ha_val] using hz_lt
        have hz_gt_a : strandSucc a < ((x * transposition a) * transposition b)⁻¹ z := by
          rw [hz_inv1, hsi_succ, Fin.lt_def, hb_val]
          omega
        have hz_gt_b : strandSucc b < x⁻¹ z := by
          rw [Fin.lt_def, hsb_val]
          omega
        rw [hs1, hs2,
          stepVal3_outside_gt hij hik hjk ((x * transposition a) * transposition b) a
            hxaba.symm hxaba'.symm hset_vwz hz_gt_a,
          stepVal3_outside_gt hij hik hjk x b hxb.symm hxb'.symm hset_vwz hz_gt_b,
          ht2, ht3, one_mul, one_mul, mul_one, mul_one]
    · rw [stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxa]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxab]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inr (by rw [hxaba']; exact hw)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inr (by rw [hxb']; exact hw)),
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxba]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxbab]; exact hu))]
    · rw [stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxa]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxab]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxaba]; exact hv)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxb]; exact hv)),
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxba]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxbab]; exact hu))]
    · rw [stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxa]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxab]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxaba]; exact hv)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxb]; exact hv)),
        stepVal3_eq_one_of_not_mem i j k _ a (Or.inl (by rw [hxba]; exact hu)),
        stepVal3_eq_one_of_not_mem i j k _ b (Or.inl (by rw [hxbab]; exact hu))]
  · change (transposition a * transposition b) * transposition a =
      (transposition b * transposition a) * transposition b
    have ht2 : transposition b (strandSucc a) = strandSucc b := by
      rw [hsi_succ]; exact transposition_apply_strand b
    have hti : transposition a (strand b) = strand a := by
      rw [← hsi_succ]; exact transposition_apply_strandSucc a
    have hta_sb : transposition a (strandSucc b) = strandSucc b := by
      rw [transposition_eq_swap]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strand] at this; omega
      · intro h; have := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at this; omega
    have htb_sa : transposition b (strand a) = strand a := by
      rw [transposition_eq_swap]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val h; rw [val_strand, val_strand] at this; omega
      · intro h; have := congrArg Fin.val h; rw [val_strand, val_strandSucc] at this; omega
    ext y
    simp only [Equiv.Perm.mul_apply]
    by_cases hy1 : y = strand a
    · rw [hy1, transposition_apply_strand, ht2, hta_sb, htb_sa, transposition_apply_strand, ht2]
    · by_cases hy2 : y = strand b
      · rw [hy2, hti, htb_sa, transposition_apply_strand, hsi_succ, transposition_apply_strand,
          hta_sb, transposition_apply_strandSucc]
      · by_cases hy3 : y = strandSucc b
        · rw [hy3, hta_sb, transposition_apply_strandSucc, hti, htb_sa]
        · have hy2' : y ≠ strandSucc a := by rwa [hsi_succ]
          have htiy : transposition a y = y := by
            rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hy1 hy2'
          have htj_y : transposition b y = y := by
            rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hy2 hy3
          rw [htiy, htj_y, htiy, htj_y]

/-- Three-strand tracking homomorphism `BraidGroup n →* TrackThreeGroup n`. -/
noncomputable def trackThreeHom {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : BraidGroup n →* TrackThreeGroup n :=
  BraidGroup.lift (trackThreeGen i j k)
    (fun h ↦ trackThreeGen_comm hij hik hjk h)
    (fun {a b} hadj ↦ by
      rcases hadj with h1 | h2
      · exact trackThreeGen_braid_aux hij hik hjk h1
      · exact (trackThreeGen_braid_aux hij hik hjk h2).symm)

@[simp]
theorem trackThreeHom_sigma {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (r : Fin (n - 1)) :
    trackThreeHom hij hik hjk (sigma r) = trackThreeGen i j k r := by
  simp [trackThreeHom]

@[simp]
theorem trackThreeHom_perm {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (b : BraidGroup n) :
    (trackThreeHom hij hik hjk b).perm = permHom n b := by
  have h : ∀ g : BraidGroup n, g ∈ Subgroup.closure (Set.range (sigma (n := n))) →
      (trackThreeHom hij hik hjk g).perm = permHom n g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem _ hr =>
      rcases hr with ⟨r, rfl⟩
      simp [trackThreeHom, trackThreeGen]
    | one =>
      rw [map_one, map_one]; rfl
    | mul x y _ _ ih1 ih2 =>
      rw [map_mul, map_mul]
      change (trackThreeHom hij hik hjk x).perm * (trackThreeHom hij hik hjk y).perm =
        permHom n x * permHom n y
      rw [ih1, ih2]
    | inv x _ ih =>
      rw [map_inv, map_inv]
      change ((trackThreeHom hij hik hjk x).perm)⁻¹ = (permHom n x)⁻¹
      rw [ih]
  exact h b (by rw [BraidGroup.closure_range_sigma]; exact Subgroup.mem_top _)

/-- Shifting the initial permutation `τ` on `trackThreeHom` corresponds to conjugating the
tracked triple `(i, j, k)` by `τ⁻¹`. -/
theorem trackThreeHom_val_shift {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (g : BraidGroup n) (τ : Equiv.Perm (Fin n)) :
    (trackThreeHom hij hik hjk g).val τ =
      (trackThreeHom (τ⁻¹.injective.ne hij) (τ⁻¹.injective.ne hik)
        (τ⁻¹.injective.ne hjk) g).val 1 := by
  have hg : g ∈ Subgroup.closure (Set.range (sigma (n := n))) := by
    rw [BraidGroup.closure_range_sigma]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction generalizing i j k τ with
  | mem _ hr =>
    rcases hr with ⟨r, rfl⟩
    simp only [trackThreeHom, lift_sigma, trackThreeGen_val_eq, stepVal3, Equiv.Perm.coe_one,
      id_eq, ← Equiv.eq_symm_apply]
    rfl
  | one =>
    rw [map_one, map_one]; rfl
  | mul x y _ _ ih1 ih2 =>
    rw [map_mul, map_mul]
    change (trackThreeHom hij hik hjk x).val τ *
        (trackThreeHom hij hik hjk y).val (τ * (trackThreeHom hij hik hjk x).perm) =
      (trackThreeHom (τ⁻¹.injective.ne hij) (τ⁻¹.injective.ne hik) (τ⁻¹.injective.ne hjk) x).val 1 *
        (trackThreeHom (τ⁻¹.injective.ne hij) (τ⁻¹.injective.ne hik) (τ⁻¹.injective.ne hjk) y).val
          (1 * (trackThreeHom (τ⁻¹.injective.ne hij) (τ⁻¹.injective.ne hik)
            (τ⁻¹.injective.ne hjk) x).perm)
    rw [ih1 hij hik hjk τ, one_mul, trackThreeHom_perm, trackThreeHom_perm]
    rw [ih2 hij hik hjk (τ * permHom n x),
      ih2 (τ⁻¹.injective.ne hij) (τ⁻¹.injective.ne hik) (τ⁻¹.injective.ne hjk) (permHom n x)]
    simp [mul_inv_rev]
  | inv x _ ih =>
    rw [map_inv, map_inv]
    change ((trackThreeHom hij hik hjk x).val
        (τ * ((trackThreeHom hij hik hjk x).perm)⁻¹))⁻¹ =
      ((trackThreeHom (τ⁻¹.injective.ne hij) (τ⁻¹.injective.ne hik) (τ⁻¹.injective.ne hjk) x).val
        (1 * ((trackThreeHom (τ⁻¹.injective.ne hij) (τ⁻¹.injective.ne hik)
          (τ⁻¹.injective.ne hjk) x).perm)⁻¹))⁻¹
    rw [one_mul, trackThreeHom_perm, trackThreeHom_perm]
    rw [ih hij hik hjk (τ * (permHom n x)⁻¹),
      ih (τ⁻¹.injective.ne hij) (τ⁻¹.injective.ne hik) (τ⁻¹.injective.ne hjk) (permHom n x)⁻¹]
    simp [mul_inv_rev]

private lemma stepVal3_swap_left {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (x : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    stepVal3 j i k x r = stepVal3 i j k x r := by
  have hor : (x (strand r) = j ∧ x (strandSucc r) = i ∨ x (strand r) = i ∧ x (strandSucc r) = j) ↔
      (x (strand r) = i ∧ x (strandSucc r) = j ∨ x (strand r) = j ∧ x (strandSucc r) = i) :=
    or_comm
  dsimp only [stepVal3]
  simp only [hor]
  by_cases h1 : x (strand r) = i ∧ x (strandSucc r) = j ∨ x (strand r) = j ∧ x (strandSucc r) = i
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x (strand r) = i ∧ x (strandSucc r) = k ∨ x (strand r) = k ∧ x (strandSucc r) = i
    · have h2' : ¬ (x (strand r) = j ∧ x (strandSucc r) = k ∨
          x (strand r) = k ∧ x (strandSucc r) = j) := by
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hij, hik]
      simp only [h2, h2', ↓reduceIte]
    · simp only [h2, ↓reduceIte]

private lemma trackThreeHom_swap_left {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (g : BraidGroup n) :
    trackThreeHom hij.symm hjk hik g = trackThreeHom hij hik hjk g := by
  have hg : g ∈ Subgroup.closure (Set.range (sigma (n := n))) := by
    rw [BraidGroup.closure_range_sigma]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem _ hr =>
    rcases hr with ⟨r, rfl⟩
    simp only [trackThreeHom, lift_sigma]
    apply TrackThreeGroup.ext
    · intro x; exact stepVal3_swap_left hij hik x r
    · rfl
  | one => rw [map_one, map_one]
  | mul x y _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
  | inv x _ ih => rw [map_inv, map_inv, ih]

private lemma stepVal3_swap_right {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    stepVal3 i k j x r = stepVal3 i j k x r := by
  have hor : (x (strand r) = k ∧ x (strandSucc r) = j ∨ x (strand r) = j ∧ x (strandSucc r) = k) ↔
      (x (strand r) = j ∧ x (strandSucc r) = k ∨ x (strand r) = k ∧ x (strandSucc r) = j) :=
    or_comm
  dsimp only [stepVal3]
  simp only [hor]
  by_cases h1 : x (strand r) = i ∧ x (strandSucc r) = j ∨ x (strand r) = j ∧ x (strandSucc r) = i
  · have h1' : ¬ (x (strand r) = i ∧ x (strandSucc r) = k ∨
        x (strand r) = k ∧ x (strandSucc r) = i) := by
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · rintro (⟨_, h2b⟩ | ⟨h2a, _⟩)
        · exact hjk (h1b.symm.trans h2b)
        · exact hik (h1a.symm.trans h2a)
      · rintro (⟨h2a, _⟩ | ⟨h2a, _⟩)
        · exact hij (h2a.symm.trans h1a)
        · exact hjk (h1a.symm.trans h2a)
    simp only [h1, h1', ↓reduceIte]
  · by_cases h2 : x (strand r) = i ∧ x (strandSucc r) = k ∨ x (strand r) = k ∧ x (strandSucc r) = i
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]

private lemma trackThreeHom_swap_right {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (g : BraidGroup n) :
    trackThreeHom hik hij hjk.symm g = trackThreeHom hij hik hjk g := by
  have hg : g ∈ Subgroup.closure (Set.range (sigma (n := n))) := by
    rw [BraidGroup.closure_range_sigma]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem _ hr =>
    rcases hr with ⟨r, rfl⟩
    simp only [trackThreeHom, lift_sigma]
    apply TrackThreeGroup.ext
    · intro x; exact stepVal3_swap_right hij hik hjk x r
    · rfl
  | one => rw [map_one, map_one]
  | mul x y _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
  | inv x _ ih => rw [map_inv, map_inv, ih]

private lemma trackThreeHom_pureBraidGen {n : ℕ} {i j k : Fin n} (hij : i < j) (hjk : j < k)
    {a b : Fin n} (hab : a < b) :
    (trackThreeHom (ne_of_lt hij) (ne_of_lt (hij.trans hjk)) (ne_of_lt hjk)
      (pureBraidGen a b hab)).val 1 =
      (forgetStrandsHom (tripleOrderEmb i j k hij hjk)
        ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ : BraidGroup 3) := by
  have hik : i < k := hij.trans hjk
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 - a.1 = d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
  induction d generalizing a b i j k with
  | zero =>
    have hb_succ : a.1 + 1 = b.1 := by omega
    have hr_lt : a.1 < n - 1 := by omega
    conv_lhs => rw [pureBraidGen_of_succ hab hb_succ, sq, map_mul]
    change (trackThreeHom _ _ _ (sigma ⟨a.1, hr_lt⟩)).val 1 *
      (trackThreeHom _ _ _ (sigma ⟨a.1, hr_lt⟩)).val
        (1 * (trackThreeHom _ _ _ (sigma ⟨a.1, hr_lt⟩)).perm) = _
    rw [trackThreeHom_perm, permHom_sigma, one_mul]
    have ha_eq : strand ⟨a.1, hr_lt⟩ = a := Fin.ext (val_strand _)
    have hb_eq : strandSucc ⟨a.1, hr_lt⟩ = b := Fin.ext ((val_strandSucc _).trans hb_succ)
    simp only [trackThreeHom, lift_sigma, trackThreeGen_val_eq, stepVal3, Equiv.Perm.coe_one,
      id_eq, inv_one, transposition_inv, transposition_apply_strand, transposition_apply_strandSucc]
    rw [ha_eq, hb_eq]
    by_cases h_ij : a = i ∧ b = j
    · rcases h_ij with ⟨rfl, rfl⟩
      have htk : transposition ⟨a.1, hr_lt⟩ k = k := by
        rw [transposition_eq_swap]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h1; have := congrArg Fin.val h1; rw [ha_eq] at this; omega
        · intro h1; have := congrArg Fin.val h1; rw [hb_eq] at this; omega
      have hnot_lt : ¬ (k < a) := by omega
      simp only [htk, hnot_lt, ↓reduceIte, true_and, and_true]
      have hfg := (forgetStrandsHom_pureBraidGen (tripleOrderEmb a b k hab hjk) hab).1
        (0 : Fin 3) (1 : Fin 3) (by decide) rfl rfl
      rw [hfg, Subgroup.coe_mk, pureBraidGen_of_succ (by decide : (0 : Fin 3) < 1) rfl, sq]
      simp
    · by_cases h_jk : a = j ∧ b = k
      · rcases h_jk with ⟨rfl, rfl⟩
        have hti : transposition ⟨a.1, hr_lt⟩ i = i := by
          rw [transposition_eq_swap]
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h1; have := congrArg Fin.val h1; rw [ha_eq] at this; omega
          · intro h1; have := congrArg Fin.val h1; rw [hb_eq] at this; omega
        have hlt_ia : i < a := hij
        have hne_ai : a ≠ i := ne_of_gt hij
        have hne_bi : b ≠ i := ne_of_gt hik
        simp only [hti, hne_ai, hne_bi, false_and, and_false, or_self, ↓reduceIte, hlt_ia, and_true]
        have hfg := (forgetStrandsHom_pureBraidGen (tripleOrderEmb i a b hij hab) hab).1
          (1 : Fin 3) (2 : Fin 3) (by decide) rfl rfl
        rw [hfg, Subgroup.coe_mk, pureBraidGen_of_succ (by decide : (1 : Fin 3) < 2) rfl, sq]
        simp
      · have hnot_ik : ¬ (a = i ∧ b = k) := by
          rintro ⟨rfl, rfl⟩; have : a.1 < j.1 := hij; have : j.1 < b.1 := hjk; omega
        have hnot_ji : ¬ (a = j ∧ b = i) := by
          rintro ⟨rfl, rfl⟩; have : b.1 < a.1 := hij; omega
        have hnot_ki : ¬ (a = k ∧ b = i) := by
          rintro ⟨rfl, rfl⟩; have : b.1 < a.1 := hik; omega
        have hnot_kj : ¬ (a = k ∧ b = j) := by
          rintro ⟨rfl, rfl⟩; have : b.1 < a.1 := hjk; omega
        have hnot_ba_ij : ¬ (b = i ∧ a = j) := by
          rintro ⟨rfl, rfl⟩; exact lt_asymm hab hij
        have hnot_ba_ik : ¬ (b = i ∧ a = k) := by
          rintro ⟨rfl, rfl⟩; exact lt_asymm hab hik
        have hnot_ba_jk : ¬ (b = j ∧ a = k) := by
          rintro ⟨rfl, rfl⟩; exact lt_asymm hab hjk
        have hnot_ba_ji : ¬ (b = j ∧ a = i) := fun ⟨h1, h2⟩ ↦ h_ij ⟨h2, h1⟩
        have hnot_ba_ki : ¬ (b = k ∧ a = i) := fun ⟨h1, h2⟩ ↦ hnot_ik ⟨h2, h1⟩
        have hnot_ba_kj : ¬ (b = k ∧ a = j) := fun ⟨h1, h2⟩ ↦ h_jk ⟨h2, h1⟩
        simp only [h_ij, h_jk, hnot_ik, hnot_ji, hnot_ki, hnot_kj,
          hnot_ba_ij, hnot_ba_ik, hnot_ba_jk, hnot_ba_ji, hnot_ba_ki, hnot_ba_kj,
          or_self, ↓reduceIte]
        have hfg_one : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
            ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ = 1 := by
          refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk) hab).2 ?_
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨ha, hb⟩
          have hmem_range :
              ∀ z ∈ Set.range (tripleOrderEmb i j k hij hjk), z = i ∨ z = j ∨ z = k := by
            rintro z ⟨⟨x, hxlt⟩, rfl⟩
            rcases x with _ | _ | _ | x'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · omega
          rcases hmem_range a ha with rfl | rfl | rfl <;>
            rcases hmem_range b hb with rfl | rfl | rfl <;>
            omega
        rw [hfg_one, Subgroup.coe_one, one_mul]
  | succ d ih =>
    have hr_lt : a.1 < n - 1 := by omega
    have ha1_lt : a.1 + 1 < b.1 := by omega
    set a₁ : Fin n := ⟨a.1 + 1, by omega⟩
    have ha1_b : a₁ < b := ha1_lt
    have hrec : pureBraidGen a b hab =
        sigma ⟨a.1, hr_lt⟩ * pureBraidGen a₁ b ha1_b * (sigma ⟨a.1, hr_lt⟩)⁻¹ := by
      rw [pureBraidGen_def, pureBraidGen_def]
      have hl : b.1 - 1 - a.1 = (b.1 - 1 - a₁.1) + 1 := by dsimp [a₁]; omega
      rw [hl]
      have hasc : ∀ (m : ℕ) (hm : a.1 + m < n - 1),
          ascSweep n a.1 (m + 1) = sigma ⟨a.1, hr_lt⟩ * ascSweep n (a.1 + 1) m := by
        intro m
        induction m with
        | zero =>
          intro _
          rw [ascSweep_one, sigmaNat_eq_sigma hr_lt, ascSweep_zero, mul_one]
        | succ m ihm =>
          intro hm
          rw [ascSweep_succ, ihm (by omega), ascSweep_succ, mul_assoc]
          congr 3
          omega
      rw [hasc (b.1 - 1 - a₁.1) (by dsimp [a₁]; omega)]
      dsimp [a₁]
      group
    have ha_eq : strand ⟨a.1, hr_lt⟩ = a := Fin.ext (val_strand _)
    have ha1_eq : strandSucc ⟨a.1, hr_lt⟩ = a₁ := Fin.ext (val_strandSucc _)
    set τ := transposition (n := n) ⟨a.1, hr_lt⟩
    have hτ_a : τ⁻¹ a = a₁ := by
      rw [transposition_inv]
      calc
        transposition ⟨a.1, hr_lt⟩ a = transposition ⟨a.1, hr_lt⟩ (strand ⟨a.1, hr_lt⟩) := by
          rw [ha_eq]
        _ = strandSucc ⟨a.1, hr_lt⟩ := transposition_apply_strand _
        _ = a₁ := ha1_eq
    have hτ_a1 : τ⁻¹ a₁ = a := by
      rw [transposition_inv]
      calc
        transposition ⟨a.1, hr_lt⟩ a₁ = transposition ⟨a.1, hr_lt⟩ (strandSucc ⟨a.1, hr_lt⟩) := by
          rw [ha1_eq]
        _ = strand ⟨a.1, hr_lt⟩ := transposition_apply_strandSucc _
        _ = a := ha_eq
    have hτ_other : ∀ z : Fin n, z ≠ a → z ≠ a₁ → τ⁻¹ z = z := by
      intro z hza hza1
      rw [transposition_inv, transposition_eq_swap]
      apply Equiv.swap_apply_of_ne_of_ne
      · rwa [ha_eq]
      · rwa [ha1_eq]
    let hom := trackThreeHom (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
    conv_lhs => rw [hrec, mul_assoc, map_mul]
    change (hom (sigma ⟨a.1, hr_lt⟩)).val 1 *
      (hom (pureBraidGen a₁ b ha1_b * (sigma ⟨a.1, hr_lt⟩)⁻¹)).val
        (1 * (hom (sigma ⟨a.1, hr_lt⟩)).perm) = _
    rw [map_mul, map_inv, trackThreeHom_perm, permHom_sigma, one_mul]
    have hmul_inv :
        (hom (pureBraidGen a₁ b ha1_b) * (hom (sigma ⟨a.1, hr_lt⟩))⁻¹).val τ =
        (hom (pureBraidGen a₁ b ha1_b)).val τ *
          ((hom (sigma ⟨a.1, hr_lt⟩)).val
            (τ * (hom (pureBraidGen a₁ b ha1_b)).perm *
              ((hom (sigma ⟨a.1, hr_lt⟩)).perm)⁻¹))⁻¹ := rfl
    rw [hmul_inv]
    have hpure_perm : (hom (pureBraidGen a₁ b ha1_b)).perm = 1 := by
      rw [trackThreeHom_perm, ← mem_pureSubgroup]
      exact pureBraidGen_mem_pureSubgroup a₁ b ha1_b
    rw [hpure_perm, trackThreeHom_perm, permHom_sigma, mul_one, mul_inv_cancel]
    rw [trackThreeHom_val_shift (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
      (pureBraidGen a₁ b ha1_b) τ]
    by_cases h_ij : i = a ∧ j = a₁
    · rcases h_ij with ⟨hi_eq, hj_eq⟩
      have h1 : (hom (sigma ⟨a.1, hr_lt⟩)).val 1 = sigma (0 : Fin 2) := by
        have hnot_lt : ¬ (k < a) := by
          have : a.1 < a₁.1 := by rw [← hi_eq, ← hj_eq]; exact hij
          have : a₁.1 < k.1 := by rw [← hj_eq]; exact hjk
          omega
        simp [hom, trackThreeHom, lift_sigma, trackThreeGen_val_eq, stepVal3, ha_eq, ha1_eq,
          hnot_lt, hi_eq, hj_eq]
      rw [h1]
      have hτ_k : τ⁻¹ k = k := hτ_other k (by omega) (by omega)
      have ha_a1 : a < a₁ := by rw [← hi_eq, ← hj_eq]; exact hij
      have ha_k : a < k := by rw [← hi_eq]; exact hik
      have ha1_k : a₁ < k := by rw [← hj_eq]; exact hjk
      have hshift_eq :
          (trackThreeHom (τ⁻¹.injective.ne (ne_of_lt hij)) (τ⁻¹.injective.ne (ne_of_lt hik))
            (τ⁻¹.injective.ne (ne_of_lt hjk)) (pureBraidGen a₁ b ha1_b)).val 1 =
          (trackThreeHom (ne_of_lt ha_a1) (ne_of_lt ha_k)
            (ne_of_lt ha1_k) (pureBraidGen a₁ b ha1_b)).val 1 := by
        have h1' : τ⁻¹ i = a₁ := by rw [hi_eq]; exact hτ_a
        have h2' : τ⁻¹ j = a := by rw [hj_eq]; exact hτ_a1
        simp only [h1', h2', hτ_k]
        rw [trackThreeHom_swap_left (ne_of_lt ha_a1) (ne_of_lt ha_k) (ne_of_lt ha1_k)]
      rw [hshift_eq, ih ha_a1 ha1_k ha1_b ha_k (by dsimp [a₁]; omega)]
      have hemb_eq : tripleOrderEmb i j k hij hjk = tripleOrderEmb a a₁ k ha_a1 ha1_k := by
        ext x; fin_cases x <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two]
        · exact congrArg Fin.val hi_eq
        · exact congrArg Fin.val hj_eq
      rw [hemb_eq]
      by_cases hkb : k = b
      · subst hkb
        have hfg_inner := (forgetStrandsHom_pureBraidGen (tripleOrderEmb a a₁ k ha_a1 ha1_k)
          ha1_b).1 (1 : Fin 3) (2 : Fin 3) (by decide) rfl rfl
        have hfg_outer := (forgetStrandsHom_pureBraidGen (tripleOrderEmb a a₁ k ha_a1 ha1_k)
          hab).1 (0 : Fin 3) (2 : Fin 3) (by decide) rfl rfl
        have h12_val : ((⟨pureBraidGen (1 : Fin 3) 2 (by decide),
            pureBraidGen_mem_pureSubgroup 1 2 (by decide)⟩ : pureSubgroup 3) : BraidGroup 3) =
            pureBraidGen (1 : Fin 3) 2 (by decide) := rfl
        have h02_val : ((⟨pureBraidGen (0 : Fin 3) 2 (by decide),
            pureBraidGen_mem_pureSubgroup 0 2 (by decide)⟩ : pureSubgroup 3) : BraidGroup 3) =
            pureBraidGen (0 : Fin 3) 2 (by decide) := rfl
        rw [congrArg Subtype.val hfg_inner, congrArg Subtype.val hfg_outer, h12_val, h02_val]
        rw [pureBraidGen_of_succ (by decide : (1 : Fin 3) < 2) rfl, pureBraidGen_def]
        have hidx : (⟨(2 : Fin 3).1 - 1, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
        have hasc : ascSweep 3 (0 : Fin 3).1 ((2 : Fin 3).1 - 1 - (0 : Fin 3).1) =
            sigma (0 : Fin 2) := by simp
        rw [hidx, hasc]
        simp only [Fin.val_one, mul_assoc]
      · have hfg_inner : forgetStrandsHom (tripleOrderEmb a a₁ k ha_a1 ha1_k)
            ⟨pureBraidGen a₁ b ha1_b, pureBraidGen_mem_pureSubgroup a₁ b ha1_b⟩ = 1 := by
          refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb a a₁ k ha_a1 ha1_k)
            ha1_b).2 ?_
          by_contra hnot; push Not at hnot
          rcases hnot with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
          fin_cases x <;> fin_cases y <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two,
               Fin.ext_iff] at hx hy
             omega)
        have hfg_outer : forgetStrandsHom (tripleOrderEmb a a₁ k ha_a1 ha1_k)
            ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ = 1 := by
          refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb a a₁ k ha_a1 ha1_k)
            hab).2 ?_
          by_contra hnot; push Not at hnot
          rcases hnot with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
          fin_cases x <;> fin_cases y <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two,
               Fin.ext_iff] at hx hy
             omega)
        rw [hfg_inner, hfg_outer, Subgroup.coe_one, one_mul, mul_inv_cancel]
    · have ha1_val : a₁.1 = a.1 + 1 := rfl
      have hd_sub : b.1 - a₁.1 = d + 1 := by omega
      by_cases h_jk : j = a ∧ k = a₁
      · rcases h_jk with ⟨hj_a, hk_a1⟩
        have hi_ne_a : i ≠ a := fun hi ↦ by rw [hi, hj_a] at hij; exact lt_irrefl a hij
        have hi_ne_a1 : i ≠ a₁ := fun hi ↦ by
          have : i.1 = a.1 + 1 := (congrArg Fin.val hi : i.1 = a₁.1)
          have : j.1 = a.1 := congrArg Fin.val hj_a
          have : i.1 < j.1 := hij
          omega
        have h1 : (hom (sigma ⟨a.1, hr_lt⟩)).val 1 = sigma (1 : Fin 2) := by
          have hi_lt_a : i < a := by rw [← hj_a]; exact hij
          simp [hom, trackThreeHom, lift_sigma, trackThreeGen_val_eq, stepVal3, ha_eq, ha1_eq,
            hj_a, hk_a1, hi_ne_a.symm, hi_ne_a1.symm, hi_lt_a]
        rw [h1]
        have hτ_i' : τ⁻¹ i = i := hτ_other i hi_ne_a hi_ne_a1
        have hτ_j' : τ⁻¹ j = a₁ := by rw [hj_a]; exact hτ_a
        have hτ_k' : τ⁻¹ k = a := by rw [hk_a1]; exact hτ_a1
        have hshift_eq :
            (trackThreeHom (τ⁻¹.injective.ne (ne_of_lt hij)) (τ⁻¹.injective.ne (ne_of_lt hik))
              (τ⁻¹.injective.ne (ne_of_lt hjk)) (pureBraidGen a₁ b ha1_b)).val 1 =
            (trackThreeHom (ne_of_lt hij) (ne_of_lt hik)
              (ne_of_lt hjk) (pureBraidGen a₁ b ha1_b)).val 1 := by
          simp only [hτ_i', hτ_j', hτ_k']
          rw [trackThreeHom_swap_right (ne_of_lt (by rw [← hj_a]; exact hij))
            (ne_of_lt (by rw [← hk_a1]; exact hik)) (ne_of_lt (by rw [← hj_a, ← hk_a1]; exact hjk))]
          congr 3
          · exact hj_a.symm
          · exact hk_a1.symm
        rw [hshift_eq, ih hij hjk ha1_b hik hd_sub]
        have hfg1 : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
            ⟨pureBraidGen a₁ b ha1_b, pureBraidGen_mem_pureSubgroup a₁ b ha1_b⟩ = 1 := by
          refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk) ha1_b).2 ?_
          right; rintro ⟨y, hy⟩
          fin_cases y <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two,
               Fin.ext_iff] at hy
             have : a₁.1 < b.1 := ha1_b
             omega)
        have hfg2 : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
            ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ = 1 := by
          refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk) hab).2 ?_
          right; rintro ⟨y, hy⟩
          fin_cases y <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two,
               Fin.ext_iff] at hy
             have : a.1 < b.1 := hab
             omega)
        rw [hfg1, hfg2, Subgroup.coe_one, one_mul, mul_inv_cancel]
      · have h1 : (hom (sigma ⟨a.1, hr_lt⟩)).val 1 = 1 := by
          simp only [hom, trackThreeHom, lift_sigma, trackThreeGen_val_eq, stepVal3,
            Equiv.Perm.coe_one, id_eq, ha_eq, ha1_eq]
          have hnot1 : ¬ (a = i ∧ a₁ = j ∨ a = j ∧ a₁ = i) := by
            rintro (⟨ha, ha1⟩ | ⟨ha, ha1⟩)
            · exact h_ij ⟨ha.symm, ha1.symm⟩
            · have h1 : a.1 = j.1 := congrArg Fin.val ha
              have h2 : a.1 + 1 = i.1 := (congrArg Fin.val ha1 : a₁.1 = i.1)
              have h3 : i.1 < j.1 := Fin.lt_def.mp hij
              omega
          have hnot2 : ¬ (a = i ∧ a₁ = k ∨ a = k ∧ a₁ = i) := by
            rintro (⟨ha, ha1⟩ | ⟨ha, ha1⟩)
            · have h1 : a.1 = i.1 := congrArg Fin.val ha
              have h2 : a.1 + 1 = k.1 := (congrArg Fin.val ha1 : a₁.1 = k.1)
              have h3 : i.1 < j.1 := Fin.lt_def.mp hij
              have h4 : j.1 < k.1 := Fin.lt_def.mp hjk
              omega
            · have h1 : a.1 = k.1 := congrArg Fin.val ha
              have h2 : a.1 + 1 = i.1 := (congrArg Fin.val ha1 : a₁.1 = i.1)
              have h3 : i.1 < k.1 := Fin.lt_def.mp hik
              omega
          have hnot3 : ¬ (a = j ∧ a₁ = k ∨ a = k ∧ a₁ = j) := by
            rintro (⟨ha, ha1⟩ | ⟨ha, ha1⟩)
            · exact h_jk ⟨ha.symm, ha1.symm⟩
            · have h1 : a.1 = k.1 := congrArg Fin.val ha
              have h2 : a.1 + 1 = j.1 := (congrArg Fin.val ha1 : a₁.1 = j.1)
              have h3 : j.1 < k.1 := Fin.lt_def.mp hjk
              omega
          simp [hnot1, hnot2, hnot3]
        rw [h1, one_mul, inv_one, mul_one]
        have hτ_lt_of_lt : ∀ {u v : Fin n}, u < v → ¬ (u = a ∧ v = a₁) → τ⁻¹ u < τ⁻¹ v := by
          intro u v huv hne_pair
          rw [Fin.lt_def] at huv ⊢
          by_cases hu1 : u = a
          · have hv_ne_a1 : v.1 ≠ a.1 + 1 := fun hv1 ↦
              hne_pair ⟨hu1, Fin.ext (hv1.trans ha1_val.symm)⟩
            have hv_ne_a : v ≠ a := fun hv ↦ by
              rw [hu1, hv] at huv; exact Nat.lt_irrefl _ huv
            have hv_ne_a1' : v ≠ a₁ := fun hv ↦ hv_ne_a1 ((congrArg Fin.val hv).trans ha1_val)
            rw [hu1, hτ_a, hτ_other v hv_ne_a hv_ne_a1', ha1_val]
            have hu_val : u.1 = a.1 := congrArg Fin.val hu1
            omega
          · by_cases hu2 : u = a₁
            · have hv_ne_a : v ≠ a := fun hv ↦ by
                have : u.1 = a.1 + 1 := (congrArg Fin.val hu2).trans ha1_val
                have : v.1 = a.1 := congrArg Fin.val hv
                omega
              have hv_ne_a1 : v ≠ a₁ := fun hv ↦ by
                have : u.1 = a.1 + 1 := (congrArg Fin.val hu2).trans ha1_val
                have : v.1 = a.1 + 1 := (congrArg Fin.val hv).trans ha1_val
                omega
              rw [hu2, hτ_a1, hτ_other v hv_ne_a hv_ne_a1]
              have : u.1 = a.1 + 1 := (congrArg Fin.val hu2).trans ha1_val
              omega
            · rw [hτ_other u hu1 hu2]
              by_cases hv1 : v = a
              · rw [hv1, hτ_a, ha1_val]
                have : v.1 = a.1 := congrArg Fin.val hv1
                omega
              · by_cases hv2 : v = a₁
                · have hu_ne_a : u.1 ≠ a.1 := fun hu_a ↦ hu1 (Fin.ext hu_a)
                  rw [hv2, hτ_a1]
                  have : v.1 = a.1 + 1 := (congrArg Fin.val hv2).trans ha1_val
                  omega
                · rw [hτ_other v hv1 hv2]; exact huv
        have hτ_ij : τ⁻¹ i < τ⁻¹ j := hτ_lt_of_lt hij h_ij
        have hτ_jk : τ⁻¹ j < τ⁻¹ k := hτ_lt_of_lt hjk h_jk
        rw [ih hτ_ij hτ_jk ha1_b (hτ_ij.trans hτ_jk) hd_sub]
        congr 1
        by_cases hi_a : i = a
        · have hj_ne_a1 : j ≠ a₁ := fun hj ↦ h_ij ⟨hi_a, hj⟩
          have hj_ne_a : j ≠ a := fun hj ↦ by rw [hi_a, hj] at hij; exact lt_irrefl a hij
          have hk_ne_a : k ≠ a := fun hk ↦ by rw [hi_a, hk] at hik; exact lt_irrefl a hik
          have hk_ne_a1 : k ≠ a₁ := fun hk ↦ by
            have : i.1 = a.1 := congrArg Fin.val hi_a
            have : k.1 = a.1 + 1 := by dsimp [a₁] at hk; exact congrArg Fin.val hk
            have : i.1 < j.1 := hij
            have : j.1 < k.1 := hjk
            omega
          have hτ_i' : τ⁻¹ i = a₁ := by rw [hi_a]; exact hτ_a
          have hτ_j' : τ⁻¹ j = j := hτ_other j hj_ne_a hj_ne_a1
          have hτ_k' : τ⁻¹ k = k := hτ_other k hk_ne_a hk_ne_a1
          by_cases hjb : j = b
          · subst hjb
            have hfg1 := (forgetStrandsHom_pureBraidGen (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k)
              hτ_ij hτ_jk) ha1_b).1 (0 : Fin 3) (1 : Fin 3) (by decide) hτ_i' hτ_j'
            have hfg2 := (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk)
              hab).1 (0 : Fin 3) (1 : Fin 3) (by decide) hi_a rfl
            rw [hfg1, hfg2]
          · by_cases hkb : k = b
            · subst hkb
              have hfg1 := (forgetStrandsHom_pureBraidGen (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k)
                hτ_ij hτ_jk) ha1_b).1 (0 : Fin 3) (2 : Fin 3) (by decide) hτ_i' hτ_k'
              have hfg2 := (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk)
                hab).1 (0 : Fin 3) (2 : Fin 3) (by decide) hi_a rfl
              rw [hfg1, hfg2]
            · have hfg1 : forgetStrandsHom (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) hτ_ij hτ_jk)
                  ⟨pureBraidGen a₁ b ha1_b, pureBraidGen_mem_pureSubgroup a₁ b ha1_b⟩ = 1 := by
                refine (forgetStrandsHom_pureBraidGen
                  (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) hτ_ij hτ_jk) ha1_b).2 ?_
                right; rintro ⟨y, hy⟩
                fin_cases y <;>
                  (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                     hτ_i', hτ_j', hτ_k', tripleOrderEmb_zero, tripleOrderEmb_one,
                     tripleOrderEmb_two, Fin.ext_iff] at hy
                   have : a₁.1 < b.1 := ha1_b
                   omega)
              have hfg2 : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
                  ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ = 1 := by
                refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk) hab).2 ?_
                right; rintro ⟨y, hy⟩
                fin_cases y <;>
                  (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                     tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two,
                     Fin.ext_iff] at hy
                   have : a.1 < b.1 := hab
                   omega)
              rw [hfg1, hfg2]
        · by_cases hj_a : j = a
          · have hi_ne_a1 : i ≠ a₁ := fun hi ↦ by
              have : i.1 = a.1 + 1 := by dsimp [a₁] at hi; exact congrArg Fin.val hi
              have : j.1 = a.1 := congrArg Fin.val hj_a
              have : i.1 < j.1 := hij
              omega
            have hk_ne_a : k ≠ a := fun hk ↦ by rw [hj_a, hk] at hjk; exact lt_irrefl a hjk
            have hk_ne_a1 : k ≠ a₁ := fun hk ↦ h_jk ⟨hj_a, hk⟩
            have hτ_i' : τ⁻¹ i = i := hτ_other i hi_a hi_ne_a1
            have hτ_j' : τ⁻¹ j = a₁ := by rw [hj_a]; exact hτ_a
            have hτ_k' : τ⁻¹ k = k := hτ_other k hk_ne_a hk_ne_a1
            by_cases hkb : k = b
            · subst hkb
              have hfg1 := (forgetStrandsHom_pureBraidGen (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k)
                hτ_ij hτ_jk) ha1_b).1 (1 : Fin 3) (2 : Fin 3) (by decide) hτ_j' hτ_k'
              have hfg2 := (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk)
                hab).1 (1 : Fin 3) (2 : Fin 3) (by decide) hj_a rfl
              rw [hfg1, hfg2]
            · have hfg1 : forgetStrandsHom (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) hτ_ij hτ_jk)
                  ⟨pureBraidGen a₁ b ha1_b, pureBraidGen_mem_pureSubgroup a₁ b ha1_b⟩ = 1 := by
                refine (forgetStrandsHom_pureBraidGen
                  (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) hτ_ij hτ_jk) ha1_b).2 ?_
                right; rintro ⟨y, hy⟩
                fin_cases y <;>
                  (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                     hτ_i', hτ_j', hτ_k', tripleOrderEmb_zero, tripleOrderEmb_one,
                     tripleOrderEmb_two, Fin.ext_iff] at hy
                   have : a₁.1 < b.1 := ha1_b
                   omega)
              have hfg2 : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
                  ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ = 1 := by
                refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk) hab).2 ?_
                right; rintro ⟨y, hy⟩
                fin_cases y <;>
                  (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                     tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two,
                     Fin.ext_iff] at hy
                   have : a.1 < b.1 := hab
                   omega)
              rw [hfg1, hfg2]
          · by_cases hk_a : k = a
            · have hi_ne_a1 : i ≠ a₁ := fun hi ↦ by
                have : i.1 = a.1 + 1 := by dsimp [a₁] at hi; exact congrArg Fin.val hi
                have : k.1 = a.1 := congrArg Fin.val hk_a
                have : i.1 < k.1 := hik
                omega
              have hj_ne_a1 : j ≠ a₁ := fun hj ↦ by
                have : j.1 = a.1 + 1 := by dsimp [a₁] at hj; exact congrArg Fin.val hj
                have : k.1 = a.1 := congrArg Fin.val hk_a
                have : j.1 < k.1 := hjk
                omega
              have hτ_i' : τ⁻¹ i = i := hτ_other i hi_a hi_ne_a1
              have hτ_j' : τ⁻¹ j = j := hτ_other j hj_a hj_ne_a1
              have hτ_k' : τ⁻¹ k = a₁ := by rw [hk_a]; exact hτ_a
              have hfg1 : forgetStrandsHom (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) hτ_ij hτ_jk)
                  ⟨pureBraidGen a₁ b ha1_b, pureBraidGen_mem_pureSubgroup a₁ b ha1_b⟩ = 1 := by
                refine (forgetStrandsHom_pureBraidGen
                  (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) hτ_ij hτ_jk) ha1_b).2 ?_
                right; rintro ⟨y, hy⟩
                fin_cases y <;>
                  (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                     hτ_i', hτ_j', hτ_k', tripleOrderEmb_zero, tripleOrderEmb_one,
                     tripleOrderEmb_two, Fin.ext_iff] at hy
                   have : a₁.1 < b.1 := ha1_b
                   omega)
              have hfg2 : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
                  ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ = 1 := by
                refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk) hab).2 ?_
                right; rintro ⟨y, hy⟩
                fin_cases y <;>
                  (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                     tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two,
                     Fin.ext_iff] at hy
                   have : a.1 < b.1 := hab
                   omega)
              rw [hfg1, hfg2]
            · have hfg1 : forgetStrandsHom (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) hτ_ij hτ_jk)
                  ⟨pureBraidGen a₁ b ha1_b, pureBraidGen_mem_pureSubgroup a₁ b ha1_b⟩ = 1 := by
                refine (forgetStrandsHom_pureBraidGen
                  (tripleOrderEmb (τ⁻¹ i) (τ⁻¹ j) (τ⁻¹ k) hτ_ij hτ_jk) ha1_b).2 ?_
                left; rintro ⟨x, hx⟩
                fin_cases x <;>
                  (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                     tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two] at hx
                   rw [← hτ_a] at hx)
                · exact hi_a (τ⁻¹.injective hx)
                · exact hj_a (τ⁻¹.injective hx)
                · exact hk_a (τ⁻¹.injective hx)
              have hfg2 : forgetStrandsHom (tripleOrderEmb i j k hij hjk)
                  ⟨pureBraidGen a b hab, pureBraidGen_mem_pureSubgroup a b hab⟩ = 1 := by
                refine (forgetStrandsHom_pureBraidGen (tripleOrderEmb i j k hij hjk) hab).2 ?_
                left; rintro ⟨x, hx⟩
                fin_cases x <;>
                  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                    tripleOrderEmb_zero, tripleOrderEmb_one, tripleOrderEmb_two] at hx
                · exact hi_a hx
                · exact hj_a hx
                · exact hk_a hx
              rw [hfg1, hfg2]

/-- The 3-strand tracking homomorphism agrees with `forgetStrandsHom (tripleOrderEmb i j k hij hjk)`
on every pure braid `g : pureSubgroup n`. -/
theorem forgetStrandsHom_tripleOrderEmb_eq_trackThreeHom {n : ℕ} (i j k : Fin n)
    (hij : i < j) (hjk : j < k) (g : pureSubgroup n) :
    (forgetStrandsHom (tripleOrderEmb i j k hij hjk) g : BraidGroup 3) =
      (trackThreeHom (ne_of_lt hij) (ne_of_lt (hij.trans hjk)) (ne_of_lt hjk) g.1).val 1 := by
  have hg1 : g.1 ∈ Subgroup.closure
      {b : BraidGroup n | ∃ (a b' : Fin n) (hab : a < b'), b = pureBraidGen a b' hab} := by
    rw [← pureSubgroup_eq_closure]
    exact g.2
  suffices hmain : ∀ b ∈ Subgroup.closure
      {b : BraidGroup n | ∃ (a b' : Fin n) (hab : a < b'), b = pureBraidGen a b' hab},
      ∀ (hb : b ∈ pureSubgroup n),
        (forgetStrandsHom (tripleOrderEmb i j k hij hjk) ⟨b, hb⟩ : BraidGroup 3) =
          (trackThreeHom (ne_of_lt hij) (ne_of_lt (hij.trans hjk)) (ne_of_lt hjk) b).val 1 from
    hmain g.1 hg1 g.2
  intro b hb_cl
  induction hb_cl using Subgroup.closure_induction with
  | mem b hx =>
    rcases hx with ⟨a, b', hab, rfl⟩
    intro hb
    exact (trackThreeHom_pureBraidGen hij hjk hab).symm
  | one =>
    intro hb
    rw [show (⟨1, hb⟩ : pureSubgroup n) = 1 from rfl, map_one, Subgroup.coe_one, map_one]
    rfl
  | mul x y hx hy ih1 ih2 =>
    intro hxy
    have hx' : x ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hx
    have hy' : y ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hy
    rw [show (⟨x * y, hxy⟩ : pureSubgroup n) = ⟨x, hx'⟩ * ⟨y, hy'⟩ from rfl,
      map_mul, Subgroup.coe_mul, map_mul]
    change (forgetStrandsHom (tripleOrderEmb i j k hij hjk) ⟨x, hx'⟩ : BraidGroup 3) *
        (forgetStrandsHom (tripleOrderEmb i j k hij hjk) ⟨y, hy'⟩ : BraidGroup 3) =
      (trackThreeHom _ _ _ x).val 1 *
        (trackThreeHom _ _ _ y).val (1 * (trackThreeHom _ _ _ x).perm)
    have hperm :
        (trackThreeHom (ne_of_lt hij) (ne_of_lt (hij.trans hjk)) (ne_of_lt hjk) x).perm = 1 := by
      rw [trackThreeHom_perm, ← mem_pureSubgroup]
      exact hx'
    rw [hperm, mul_one, ih1 hx', ih2 hy']
  | inv x hx ih =>
    intro hxinv
    have hx' : x ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hx
    rw [show (⟨x⁻¹, hxinv⟩ : pureSubgroup n) = ⟨x, hx'⟩⁻¹ from rfl,
      map_inv, Subgroup.coe_inv, map_inv]
    change ((forgetStrandsHom (tripleOrderEmb i j k hij hjk) ⟨x, hx'⟩ : BraidGroup 3))⁻¹ =
      ((trackThreeHom _ _ _ x).val (1 * ((trackThreeHom _ _ _ x).perm)⁻¹))⁻¹
    have hperm :
        (trackThreeHom (ne_of_lt hij) (ne_of_lt (hij.trans hjk)) (ne_of_lt hjk) x).perm = 1 := by
      rw [trackThreeHom_perm, ← mem_pureSubgroup]
      exact hx'
    rw [hperm, inv_one, mul_one, ih hx']

end TrackThreeStrands

end Papers.arxiv_2104_12715
