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

public import Papers.arxiv_2104_12715.Defs

/-!
# Linking Number Formula, Asymptotics (Section 4.1), and Conjugate Cancellation (Section 4.2)

This module formalizes Sections 4.1 and 4.2 of Arnold and Kondor
(*Topological invariants of sorting networks*, `arXiv:2104.12715`):

- `two_mul_linkingNumber_sortingLoopBraid`: for any sorting loop `S ++ T` and signature `σ`,
  `2 * lk(p, q) = σ_{f(p, q)} + σ_{ℓ(p, q)}`, where `f(p, q)` is the crossing of `(p, q)` in `S`
  and `ℓ(p, q) = S.length + firstCrossing hT (Fin.rev q) (Fin.rev p) _` is its crossing in `T`.
- `linkingWeight`: the number of pairs `p < q` with `lk(p, q) ≠ 0` (equivalently `∑ |lk(p, q)|`
  since `lk(p, q) ∈ {-1, 0, 1}`).
- **Theorem 1 (`card_signatures_linkingWeight_eq`)**: out of all `2^(2N)` signatures on `S ++ T`,
  there are `Nat.choose N k * 2^N` signatures with `linkingWeight = k`.
- **Partition and expectation (`sum_card_signatures_linkingWeight`, `expected_linkingWeight`)**:
  `∑ k ∈ Finset.range (N + 1), Nat.choose N k * 2^N = 2^(2N)` and `𝔼(|lk|) = N / 2`.
- **Lemma 1 (`lm:conjugate`, `signedBraidWord_mul_conjugate_eq_one`)**: for any signed sorting
  network `S(σ)`, `S(σ) S(σ)* = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section TrackTwoStrands

private structure TrackGroup (n : ℕ) where
  val : Equiv.Perm (Fin n) → BraidGroup 2
  perm : Equiv.Perm (Fin n)

@[ext]
private lemma TrackGroup.ext {n : ℕ} {a b : TrackGroup n}
    (h1 : ∀ x, a.val x = b.val x) (h2 : a.perm = b.perm) : a = b := by
  cases a; cases b
  simp only [TrackGroup.mk.injEq]
  exact ⟨funext h1, h2⟩

private instance (n : ℕ) : Group (TrackGroup n) where
  one := ⟨fun _ ↦ 1, 1⟩
  mul a b := ⟨fun x ↦ a.val x * b.val (x * a.perm), a.perm * b.perm⟩
  inv a := ⟨fun x ↦ (a.val (x * a.perm⁻¹))⁻¹, a.perm⁻¹⟩
  mul_assoc a b c := by
    apply TrackGroup.ext
    · intro x
      change (a.val x * b.val (x * a.perm)) * c.val (x * (a.perm * b.perm)) =
        a.val x * (b.val (x * a.perm) * c.val ((x * a.perm) * b.perm))
      rw [mul_assoc, mul_assoc]
    · change (a.perm * b.perm) * c.perm = a.perm * (b.perm * c.perm)
      rw [mul_assoc]
  one_mul a := by
    apply TrackGroup.ext
    · intro x
      change (1 : BraidGroup 2) * a.val (x * 1) = a.val x
      rw [one_mul, mul_one]
    · change (1 : Equiv.Perm (Fin n)) * a.perm = a.perm
      rw [one_mul]
  mul_one a := by
    apply TrackGroup.ext
    · intro x
      change a.val x * (1 : BraidGroup 2) = a.val x
      rw [mul_one]
    · change a.perm * (1 : Equiv.Perm (Fin n)) = a.perm
      rw [mul_one]
  inv_mul_cancel a := by
    apply TrackGroup.ext
    · intro x
      change (a.val (x * a.perm⁻¹))⁻¹ * a.val (x * a.perm⁻¹) = 1
      rw [inv_mul_cancel]
    · change a.perm⁻¹ * a.perm = 1
      rw [inv_mul_cancel]

private noncomputable def trackGen {n : ℕ} (p q : Fin n) (r : Fin (n - 1)) : TrackGroup n where
  val x :=
    by
      classical
      exact if ({x (strand r), x (strandSucc r)} : Set (Fin n)) = {p, q} then sigma 0 else 1
  perm := transposition r

private lemma trackGen_val_eq {n : ℕ} (p q : Fin n) (r : Fin (n - 1)) (x : Equiv.Perm (Fin n)) :
    (trackGen p q r).val x =
      by
        classical
        exact if ({x (strand r), x (strandSucc r)} : Set (Fin n)) = {p, q} then sigma 0 else 1 :=
  rfl

private lemma trackGen_comm {n : ℕ} (p q : Fin n) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    trackGen p q i * trackGen p q j = trackGen p q j * trackGen p q i := by
  apply TrackGroup.ext
  · intro x
    change (trackGen p q i).val x * (trackGen p q j).val (x * transposition i) =
      (trackGen p q j).val x * (trackGen p q i).val (x * transposition j)
    have hdisj := nodup_strand_strandSucc_strand_strandSucc h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hdisj
    rcases hdisj with ⟨⟨hsi, hij1, hij2⟩, ⟨hij3, hij4⟩, hsj, _⟩
    have hi_j1 : transposition i (strand j) = strand j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hij1) (Ne.symm hij3)
    have hi_j2 : transposition i (strandSucc j) = strandSucc j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hij2) (Ne.symm hij4)
    have hj_i1 : transposition j (strand i) = strand i := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hij1 hij2
    have hj_i2 : transposition j (strandSucc i) = strandSucc i := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hij3 hij4
    simp only [trackGen_val_eq, Equiv.Perm.mul_apply, hi_j1, hi_j2, hj_i1, hj_i2]
    split_ifs <;> simp
  · change transposition i * transposition j = transposition j * transposition i
    have hdisj := nodup_strand_strandSucc_strand_strandSucc h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hdisj
    rcases hdisj with ⟨⟨hsi, hij1, hij2⟩, ⟨hij3, hij4⟩, hsj, _⟩
    have hi_j1 : transposition i (strand j) = strand j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hij1) (Ne.symm hij3)
    have hi_j2 : transposition i (strandSucc j) = strandSucc j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hij2) (Ne.symm hij4)
    have hj_i1 : transposition j (strand i) = strand i := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hij1 hij2
    have hj_i2 : transposition j (strandSucc i) = strandSucc i := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hij3 hij4
    ext y
    simp only [Equiv.Perm.mul_apply]
    by_cases hy1 : y = strand i
    · rw [hy1, hj_i1, transposition_apply_strand, hj_i2]
    · by_cases hy2 : y = strandSucc i
      · rw [hy2, hj_i2, transposition_apply_strandSucc, hj_i1]
      · by_cases hy3 : y = strand j
        · rw [hy3, hi_j1, transposition_apply_strand, hi_j2]
        · by_cases hy4 : y = strandSucc j
          · rw [hy4, hi_j2, transposition_apply_strandSucc, hi_j1]
          · have htiy : transposition i y = y := by
              rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hy1 hy2
            have htj_y : transposition j y = y := by
              rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hy3 hy4
            rw [htj_y, htiy, htj_y]

private lemma trackGen_braid_aux {n : ℕ} (p q : Fin n) {i j : Fin (n - 1)}
    (hadj : (i : ℕ) + 1 = j) :
    trackGen p q i * trackGen p q j * trackGen p q i =
      trackGen p q j * trackGen p q i * trackGen p q j := by
  apply TrackGroup.ext
  · intro x
    change ((trackGen p q i).val x * (trackGen p q j).val (x * transposition i)) *
      (trackGen p q i).val (x * transposition i * transposition j) =
      ((trackGen p q j).val x * (trackGen p q i).val (x * transposition j)) *
      (trackGen p q j).val (x * transposition j * transposition i)
    have hsi_succ : strandSucc i = strand j := by
      ext; rw [val_strandSucc, val_strand, hadj]
    have hne_ij : strand i ≠ strandSucc j := by
      intro h; have hv := congrArg Fin.val h; rw [val_strand, val_strandSucc] at hv; omega
    have hti : transposition j (strand i) = strand i := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne (by
        intro h; have hv := congrArg Fin.val h; rw [val_strand, val_strand] at hv; omega) hne_ij
    have ht2 : transposition i (strandSucc j) = strandSucc j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hne_ij.symm (by
        intro h; have hv := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at hv; omega)
    have h1 : (x * transposition i) (strand j) = x (strand i) := by
      simp only [Equiv.Perm.mul_apply, ← hsi_succ, transposition_apply_strandSucc]
    have h2 : (x * transposition i) (strandSucc j) = x (strandSucc j) := by
      simp only [Equiv.Perm.mul_apply, ht2]
    have h3 : (x * transposition i * transposition j) (strand i) = x (strand j) := by
      simp only [Equiv.Perm.mul_apply, hti, transposition_apply_strand, hsi_succ]
    have h4 : (x * transposition i * transposition j) (strand j) = x (strandSucc j) := by
      simp only [Equiv.Perm.mul_apply, transposition_apply_strand, ht2]
    have h5 : (x * transposition j) (strand i) = x (strand i) := by
      simp only [Equiv.Perm.mul_apply, hti]
    have h6 : (x * transposition j) (strand j) = x (strandSucc j) := by
      simp only [Equiv.Perm.mul_apply, transposition_apply_strand]
    have h7 : (x * transposition j * transposition i) (strand j) = x (strand i) := by
      simp only [Equiv.Perm.mul_apply, ← hsi_succ, transposition_apply_strandSucc, hti]
    have h8 : (x * transposition j * transposition i) (strandSucc j) = x (strand j) := by
      simp only [Equiv.Perm.mul_apply, ht2, transposition_apply_strandSucc]
    simp only [trackGen_val_eq, h1, h2, h3, h4, h5, h6, h7, h8, hsi_succ]
    set A := x (strand i)
    set B := x (strand j)
    set C := x (strandSucc j)
    have hAB : A ≠ B := fun h ↦ absurd (x.injective h) (by
      intro h'; have hv := congrArg Fin.val h'; rw [val_strand, val_strand] at hv; omega)
    have hBC : B ≠ C := fun h ↦ absurd (x.injective h) (by
      intro h'; have hv := congrArg Fin.val h'; rw [val_strand, val_strandSucc] at hv; omega)
    have hAC : A ≠ C := fun h ↦ absurd (x.injective h) hne_ij
    by_cases h1ab : ({A, B} : Set (Fin n)) = {p, q}
    · have h1ac : ¬ (({A, C} : Set (Fin n)) = {p, q}) := by
        intro h
        have hC : C ∈ ({A, B} : Set (Fin n)) := by rw [h1ab, ← h]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC
        rcases hC with hCA | hCB'
        · exact hAC hCA.symm
        · exact hBC hCB'.symm
      have h1bc : ¬ (({B, C} : Set (Fin n)) = {p, q}) := by
        intro h
        have hC : C ∈ ({A, B} : Set (Fin n)) := by rw [h1ab, ← h]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC
        rcases hC with hCA | hCB'
        · exact hAC hCA.symm
        · exact hBC hCB'.symm
      simp [h1ab, h1ac, h1bc]
    · by_cases h1ac : ({A, C} : Set (Fin n)) = {p, q}
      · have h1bc : ¬ (({B, C} : Set (Fin n)) = {p, q}) := by
          intro h
          have hB : B ∈ ({A, C} : Set (Fin n)) := by rw [h1ac, ← h]; simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
          rcases hB with hBA' | hBC'
          · exact hAB hBA'.symm
          · exact hBC hBC'
        simp [h1ab, h1ac, h1bc]
      · by_cases h1bc : ({B, C} : Set (Fin n)) = {p, q}
        · simp [h1ab, h1ac, h1bc]
        · simp [h1ab, h1ac, h1bc]
  · change transposition i * transposition j * transposition i =
      transposition j * transposition i * transposition j
    have hsi_succ : strandSucc i = strand j := by
      ext; rw [val_strandSucc, val_strand, hadj]
    have hne_ij : strand i ≠ strandSucc j := by
      intro h; have hv := congrArg Fin.val h; rw [val_strand, val_strandSucc] at hv; omega
    have hti : transposition j (strand i) = strand i := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne (by
        intro h; have hv := congrArg Fin.val h; rw [val_strand, val_strand] at hv; omega) hne_ij
    have ht2 : transposition i (strandSucc j) = strandSucc j := by
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hne_ij.symm (by
        intro h; have hv := congrArg Fin.val h; rw [val_strandSucc, val_strandSucc] at hv; omega)
    ext y
    simp only [Equiv.Perm.mul_apply]
    by_cases hy1 : y = strand i
    · rw [hy1, transposition_apply_strand, hsi_succ, transposition_apply_strand, ht2, hti,
        transposition_apply_strand, hsi_succ, transposition_apply_strand]
    · by_cases hy2 : y = strand j
      · rw [hy2, ← hsi_succ, transposition_apply_strandSucc, hti, transposition_apply_strand,
          hsi_succ, transposition_apply_strand, ht2, transposition_apply_strandSucc]
      · by_cases hy3 : y = strandSucc j
        · rw [hy3, ht2, transposition_apply_strandSucc, ← hsi_succ,
            transposition_apply_strandSucc, hti]
        · have hy2' : y ≠ strandSucc i := by rwa [hsi_succ]
          have htiy : transposition i y = y := by
            rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hy1 hy2'
          have htj_y : transposition j y = y := by
            rw [transposition_eq_swap]; exact Equiv.swap_apply_of_ne_of_ne hy2 hy3
          rw [htiy, htj_y, htiy, htj_y]

private noncomputable def trackHom {n : ℕ} (p q : Fin n) : BraidGroup n →* TrackGroup n :=
  BraidGroup.lift (trackGen p q)
    (fun h ↦ trackGen_comm p q h)
    (fun {i j} hadj ↦ by
      rcases hadj with h1 | h2
      · exact trackGen_braid_aux p q h1
      · exact (trackGen_braid_aux p q h2).symm)

@[simp]
private lemma trackHom_perm {n : ℕ} (p q : Fin n) (b : BraidGroup n) :
    (trackHom p q b).perm = permHom n b := by
  have h : ∀ g : BraidGroup n, g ∈ Subgroup.closure (Set.range (sigma (n := n))) →
      (trackHom p q g).perm = permHom n g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem _ hr =>
      rcases hr with ⟨r, rfl⟩
      simp [trackHom, trackGen]
    | one =>
      rw [map_one, map_one]
      rfl
    | mul x y _ _ ih1 ih2 =>
      rw [map_mul, map_mul]
      change (trackHom p q x).perm * (trackHom p q y).perm = permHom n x * permHom n y
      rw [ih1, ih2]
    | inv x _ ih =>
      rw [map_inv, map_inv]
      change ((trackHom p q x).perm)⁻¹ = (permHom n x)⁻¹
      rw [ih]
  exact h b (by rw [BraidGroup.closure_range_sigma]; exact Subgroup.mem_top _)

private lemma pair_image_perm_eq_iff {α : Type*} (τ : Equiv.Perm α) (u v p q : α) :
    ({τ u, τ v} : Set α) = {p, q} ↔ ({u, v} : Set α) = {τ⁻¹ p, τ⁻¹ q} := by
  simp only [Set.ext_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h y
    have hy := h (τ y)
    simp only [EmbeddingLike.apply_eq_iff_eq] at hy
    rw [hy]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro (rfl | rfl) <;> simp
  · intro h y
    have hy := h (τ⁻¹ y)
    constructor
    · rintro (rfl | rfl)
      · rcases hy.mp (by simp) with h1 | h1
        · exact Or.inl (Equiv.injective τ⁻¹ h1)
        · exact Or.inr (Equiv.injective τ⁻¹ h1)
      · rcases hy.mp (by simp) with h1 | h1
        · exact Or.inl (Equiv.injective τ⁻¹ h1)
        · exact Or.inr (Equiv.injective τ⁻¹ h1)
    · rintro (rfl | rfl)
      · rcases hy.mpr (by simp) with h1 | h1
        · exact Or.inl ((Equiv.apply_symm_apply τ y).symm.trans (congrArg τ h1))
        · exact Or.inr ((Equiv.apply_symm_apply τ y).symm.trans (congrArg τ h1))
      · rcases hy.mpr (by simp) with h1 | h1
        · exact Or.inl ((Equiv.apply_symm_apply τ y).symm.trans (congrArg τ h1))
        · exact Or.inr ((Equiv.apply_symm_apply τ y).symm.trans (congrArg τ h1))

private lemma trackHom_val_shift {n : ℕ} (p q : Fin n) (g : BraidGroup n)
    (τ : Equiv.Perm (Fin n)) :
    (trackHom p q g).val τ = (trackHom (τ⁻¹ p) (τ⁻¹ q) g).val 1 := by
  have hg : g ∈ Subgroup.closure (Set.range (sigma (n := n))) := by
    rw [BraidGroup.closure_range_sigma]; exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction generalizing p q τ with
  | mem _ hr =>
    rcases hr with ⟨r, rfl⟩
    simp only [trackHom, lift_sigma, trackGen_val_eq, Equiv.Perm.coe_one, id_eq]
    have hset_iff := pair_image_perm_eq_iff τ (strand r) (strandSucc r) p q
    by_cases h1 : ({τ (strand r), τ (strandSucc r)} : Set (Fin n)) = {p, q}
    · have h2 : ({strand r, strandSucc r} : Set (Fin n)) = {τ⁻¹ p, τ⁻¹ q} := hset_iff.mp h1
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ (({strand r, strandSucc r} : Set (Fin n)) = {τ⁻¹ p, τ⁻¹ q}) :=
        fun h ↦ h1 (hset_iff.mpr h)
      simp only [h1, h2, ↓reduceIte]
  | one =>
    rw [map_one, map_one]
    rfl
  | mul x y _ _ ih1 ih2 =>
    rw [map_mul, map_mul]
    change (trackHom p q x).val τ * (trackHom p q y).val (τ * (trackHom p q x).perm) =
      (trackHom (τ⁻¹ p) (τ⁻¹ q) x).val 1 *
        (trackHom (τ⁻¹ p) (τ⁻¹ q) y).val (1 * (trackHom (τ⁻¹ p) (τ⁻¹ q) x).perm)
    rw [ih1 p q τ, one_mul, trackHom_perm, trackHom_perm]
    rw [ih2 p q (τ * permHom n x), ih2 (τ⁻¹ p) (τ⁻¹ q) (permHom n x)]
    simp [mul_inv_rev]
  | inv x _ ih =>
    rw [map_inv, map_inv]
    change ((trackHom p q x).val (τ * ((trackHom p q x).perm)⁻¹))⁻¹ =
      ((trackHom (τ⁻¹ p) (τ⁻¹ q) x).val (1 * ((trackHom (τ⁻¹ p) (τ⁻¹ q) x).perm)⁻¹))⁻¹
    rw [one_mul, trackHom_perm, trackHom_perm]
    rw [ih p q (τ * (permHom n x)⁻¹), ih (τ⁻¹ p) (τ⁻¹ q) (permHom n x)⁻¹]
    simp [mul_inv_rev]

private lemma trackHom_pureBraidGen {n : ℕ} (p q : Fin n) {a b : Fin n} (hab : a < b) :
    (trackHom p q (pureBraidGen a b hab)).val 1 =
      if ({a, b} : Set (Fin n)) = {p, q} then (sigma (0 : Fin (2 - 1))) ^ 2 else 1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 - a.1 = d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
  induction d generalizing a b p q with
  | zero =>
    have hb_succ : a.1 + 1 = b.1 := by omega
    have hr_lt : a.1 < n - 1 := by omega
    rw [pureBraidGen_of_succ hab hb_succ, sq, map_mul]
    change (trackHom p q (sigma ⟨a.1, hr_lt⟩)).val 1 *
      (trackHom p q (sigma ⟨a.1, hr_lt⟩)).val
        (1 * (trackHom p q (sigma ⟨a.1, hr_lt⟩)).perm) = _
    rw [trackHom_perm, permHom_sigma, one_mul]
    simp only [trackHom, lift_sigma, trackGen_val_eq, Equiv.Perm.coe_one, id_eq,
      transposition_apply_strand, transposition_apply_strandSucc, Set.pair_comm]
    have ha_eq : strand ⟨a.1, hr_lt⟩ = a := Fin.ext (val_strand _)
    have hb_eq : strandSucc ⟨a.1, hr_lt⟩ = b := Fin.ext ((val_strandSucc _).trans hb_succ)
    rw [ha_eq, hb_eq]
    split_ifs <;> simp [sq]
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
    rw [hrec, mul_assoc, map_mul]
    change (trackHom p q (sigma ⟨a.1, hr_lt⟩)).val 1 *
      (trackHom p q (pureBraidGen a₁ b ha1_b * (sigma ⟨a.1, hr_lt⟩)⁻¹)).val
        (1 * (trackHom p q (sigma ⟨a.1, hr_lt⟩)).perm) = _
    rw [map_mul, map_inv, trackHom_perm, permHom_sigma, one_mul]
    have hmul_inv :
        (trackHom p q (pureBraidGen a₁ b ha1_b) * (trackHom p q (sigma ⟨a.1, hr_lt⟩))⁻¹).val
          (transposition ⟨a.1, hr_lt⟩) =
        (trackHom p q (pureBraidGen a₁ b ha1_b)).val (transposition ⟨a.1, hr_lt⟩) *
          ((trackHom p q (sigma ⟨a.1, hr_lt⟩)).val
            (transposition ⟨a.1, hr_lt⟩ * (trackHom p q (pureBraidGen a₁ b ha1_b)).perm *
              ((trackHom p q (sigma ⟨a.1, hr_lt⟩)).perm)⁻¹))⁻¹ := rfl
    rw [hmul_inv]
    have hpure_perm : (trackHom p q (pureBraidGen a₁ b ha1_b)).perm = 1 := by
      rw [trackHom_perm, ← mem_pureSubgroup]
      exact pureBraidGen_mem_pureSubgroup a₁ b ha1_b
    rw [hpure_perm, trackHom_perm, permHom_sigma, mul_one, mul_inv_cancel]
    rw [trackHom_val_shift p q (pureBraidGen a₁ b ha1_b), ih _ _ ha1_b (by dsimp [a₁]; omega)]
    have ha_eq : strand ⟨a.1, hr_lt⟩ = a := Fin.ext (val_strand _)
    have ha1_eq : strandSucc ⟨a.1, hr_lt⟩ = a₁ := Fin.ext (val_strandSucc _)
    have htau_a : (transposition ⟨a.1, hr_lt⟩)⁻¹ a = a₁ := by
      rw [transposition_inv]
      calc (transposition ⟨a.1, hr_lt⟩) a =
              (transposition ⟨a.1, hr_lt⟩) (strand ⟨a.1, hr_lt⟩) := congrArg _ ha_eq.symm
        _ = strandSucc ⟨a.1, hr_lt⟩ := transposition_apply_strand _
        _ = a₁ := ha1_eq
    have htau_b : (transposition ⟨a.1, hr_lt⟩)⁻¹ b = b := by
      rw [transposition_inv, transposition_eq_swap]
      apply Equiv.swap_apply_of_ne_of_ne
      · rw [ha_eq]; intro h; have := congrArg Fin.val h; omega
      · rw [ha1_eq]; intro h; have := congrArg Fin.val h; dsimp [a₁] at this; omega
    have hset_ab : ({a₁, b} : Set (Fin n)) =
        {(transposition ⟨a.1, hr_lt⟩)⁻¹ p, (transposition ⟨a.1, hr_lt⟩)⁻¹ q} ↔
        ({a, b} : Set (Fin n)) = {p, q} := by
      have htau_a1 : (transposition ⟨a.1, hr_lt⟩) a₁ = a := by
        rw [← htau_a, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have htau_b' : (transposition ⟨a.1, hr_lt⟩) b = b := by
        rw [← transposition_inv]; exact htau_b
      have h := pair_image_perm_eq_iff (transposition ⟨a.1, hr_lt⟩) a₁ b p q
      rw [htau_a1, htau_b'] at h
      exact h.symm
    simp only [trackHom, lift_sigma, trackGen_val_eq, Equiv.Perm.coe_one, id_eq,
      ha_eq, ha1_eq]
    by_cases h1 : ({a, a₁} : Set (Fin n)) = {p, q}
    · have h2 : ¬ (({a₁, b} : Set (Fin n)) =
          {(transposition ⟨a.1, hr_lt⟩)⁻¹ p, (transposition ⟨a.1, hr_lt⟩)⁻¹ q}) := by
        rw [hset_ab]
        intro h3
        have ha : a ∈ ({p, q} : Set (Fin n)) := by rw [← h1]; simp
        have ha1 : a₁ ∈ ({p, q} : Set (Fin n)) := by rw [← h1]; simp
        have hb : b ∈ ({p, q} : Set (Fin n)) := by rw [← h3]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ha1 hb
        have hav : a.1 = p.1 ∨ a.1 = q.1 := ha.imp (congrArg Fin.val) (congrArg Fin.val)
        have ha1v : a.1 + 1 = p.1 ∨ a.1 + 1 = q.1 := ha1.imp (congrArg Fin.val) (congrArg Fin.val)
        have hbv : b.1 = p.1 ∨ b.1 = q.1 := hb.imp (congrArg Fin.val) (congrArg Fin.val)
        rcases hav with hav | hav <;> rcases ha1v with ha1v | ha1v <;>
          rcases hbv with hbv | hbv <;> omega
      have h3 : ¬ (({a, b} : Set (Fin n)) = {p, q}) := by rwa [← hset_ab]
      simp only [h1, h2, h3, ↓reduceIte]
      group
    · by_cases h2 : ({a, b} : Set (Fin n)) = {p, q}
      · have h3 : ({a₁, b} : Set (Fin n)) =
            {(transposition ⟨a.1, hr_lt⟩)⁻¹ p, (transposition ⟨a.1, hr_lt⟩)⁻¹ q} :=
          hset_ab.mpr h2
        simp only [h1, h2, h3, ↓reduceIte]
        group
      · have h3 : ¬ (({a₁, b} : Set (Fin n)) =
            {(transposition ⟨a.1, hr_lt⟩)⁻¹ p, (transposition ⟨a.1, hr_lt⟩)⁻¹ q}) :=
          mt hset_ab.mp h2
        simp only [h1, h2, h3, ↓reduceIte]
        group

private lemma forgetStrandsHom_pairOrderEmb_eq_trackHom {n : ℕ} (p q : Fin n) (hpq : p < q)
    (g : pureSubgroup n) :
    (forgetStrandsHom (pairOrderEmb p q hpq) g : BraidGroup 2) =
      (trackHom p q g.1).val 1 := by
  rcases g with ⟨b, hb⟩
  rw [pureSubgroup_eq_closure] at hb
  induction hb using Subgroup.closure_induction with
  | mem _ hgen =>
    rcases hgen with ⟨a, c, hac, rfl⟩
    rw [trackHom_pureBraidGen]
    by_cases hpair : a = p ∧ c = q
    · rcases hpair with ⟨rfl, rfl⟩
      have himg := congrArg Subtype.val
        ((forgetStrandsHom_pureBraidGen (pairOrderEmb a c hac) hac).1 0 1 (by decide)
          (pairOrderEmb_zero a c hac) (pairOrderEmb_one a c hac))
      rw [himg, Subgroup.coe_mk, pureBraidGen_of_succ (by decide : (0 : Fin 2) < 1) rfl]
      simp
    · have hor : a ∉ Set.range (pairOrderEmb p q hpq) ∨
          c ∉ Set.range (pairOrderEmb p q hpq) := by
        by_cases ha : a ∈ Set.range (pairOrderEmb p q hpq)
        · right
          rintro ⟨y, hy⟩
          rcases ha with ⟨x, hx⟩
          have hx' : x = 0 ∨ x = 1 := by fin_cases x <;> simp
          have hy' : y = 0 ∨ y = 1 := by fin_cases y <;> simp
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · simp only [pairOrderEmb_zero] at hx hy
            exact absurd (hx ▸ hy ▸ hac) (lt_irrefl _)
          · simp only [pairOrderEmb_zero, pairOrderEmb_one] at hx hy
            exact hpair ⟨hx.symm, hy.symm⟩
          · simp only [pairOrderEmb_zero, pairOrderEmb_one] at hx hy
            exact absurd (lt_trans hpq (hx ▸ hy ▸ hac)) (lt_irrefl _)
          · simp only [pairOrderEmb_one] at hx hy
            exact absurd (hx ▸ hy ▸ hac) (lt_irrefl _)
        · exact Or.inl ha
      have hset : ¬ (({a, c} : Set (Fin n)) = {p, q}) := by
        intro h
        have ha_mem : a ∈ ({p, q} : Set (Fin n)) := by rw [← h]; simp
        have hc_mem : c ∈ ({p, q} : Set (Fin n)) := by rw [← h]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hc_mem
        rcases ha_mem with rfl | rfl <;> rcases hc_mem with rfl | rfl <;> omega
      rw [(forgetStrandsHom_pureBraidGen (pairOrderEmb p q hpq) hac).2 hor]
      simp [hset]
  | one =>
    have hone : (⟨1, hb⟩ : pureSubgroup n) = 1 := rfl
    rw [hone, Subgroup.coe_one, map_one, map_one]
    rfl
  | mul x y hx hy ih1 ih2 =>
    have hx' : x ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hx
    have hy' : y ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hy
    have hmul : (⟨x * y, Subgroup.mul_mem _ hx' hy'⟩ : pureSubgroup n) =
        ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [hmul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, map_mul]
    change (forgetStrandsHom (pairOrderEmb p q hpq) ⟨x, hx'⟩ : BraidGroup 2) *
      (forgetStrandsHom (pairOrderEmb p q hpq) ⟨y, hy'⟩ : BraidGroup 2) =
      (trackHom p q x).val 1 * (trackHom p q y).val (1 * (trackHom p q x).perm)
    rw [ih1 hx', ih2 hy', trackHom_perm, (mem_pureSubgroup.mp hx'), mul_one]
  | inv x hx ih =>
    have hx' : x ∈ pureSubgroup n := by rw [pureSubgroup_eq_closure]; exact hx
    have hinv : (⟨x⁻¹, Subgroup.inv_mem _ hx'⟩ : pureSubgroup n) = ⟨x, hx'⟩⁻¹ := rfl
    rw [hinv, map_inv, Subgroup.coe_inv, Subgroup.coe_inv, map_inv]
    change ((forgetStrandsHom (pairOrderEmb p q hpq) ⟨x, hx'⟩ : BraidGroup 2))⁻¹ =
      ((trackHom p q x).val (1 * ((trackHom p q x).perm)⁻¹))⁻¹
    rw [ih hx', trackHom_perm, (mem_pureSubgroup.mp hx'), inv_one, mul_one]

private lemma signedBraidWord_singleton {n : ℕ} (r : Fin (n - 1)) (τ : Fin [r].length → Sign) :
    signedBraidWord [r] τ = (sigma r) ^ (τ 0).toInt := by
  simp [signedBraidWord_def, List.finRange_succ]

private lemma trackHom_signedBraidWord {n : ℕ} (p q : Fin n) (hpq : p < q)
    (w : List (Fin (n - 1))) (σ : Fin w.length → Sign) :
    (trackHom p q (signedBraidWord w σ)).val 1 =
      ((List.finRange w.length).map fun k : Fin w.length ↦
        by
          classical
          exact if crossingPair w k = (p, q) then
            (sigma (0 : Fin (2 - 1))) ^ (σ k).toInt
          else 1).prod := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [signedBraidWord_def]
    simp [map_one]
    rfl
  | append_singleton u r ih =>
    have hsplit : signedBraidWord (u ++ [r]) σ =
        signedBraidWord u (fun k ↦ σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩) *
          (sigma r) ^ (σ ⟨u.length, by simp⟩).toInt := by
      rw [signedBraidWord_append, signedBraidWord_singleton]
      simp
    rw [hsplit, map_mul]
    change (trackHom p q (signedBraidWord u _)).val 1 *
      (trackHom p q ((sigma r) ^ (σ ⟨u.length, by simp⟩).toInt)).val
        (1 * (trackHom p q (signedBraidWord u _)).perm) = _
    rw [ih, trackHom_perm, permHom_signedBraidWord, one_mul]
    have hgen_zpow : ∀ (s : Sign),
        (trackHom p q ((sigma r) ^ s.toInt)).val (wordPerm u) =
          by
            classical
            exact if ({wordPerm u (strand r), wordPerm u (strandSucc r)} : Set (Fin n)) = {p, q}
              then (sigma (0 : Fin (2 - 1))) ^ s.toInt else 1 := by
      intro s
      cases s
      · simp only [Sign.toInt_pos, zpow_one, trackHom, lift_sigma, trackGen_val_eq]
      · simp only [Sign.toInt_neg, zpow_neg_one, map_inv]
        have hinv_val : ((trackHom p q (sigma r))⁻¹).val (wordPerm u) =
            ((trackHom p q (sigma r)).val (wordPerm u * ((trackHom p q (sigma r)).perm)⁻¹))⁻¹ :=
          rfl
        rw [hinv_val, trackHom_perm, permHom_sigma, transposition_inv, trackHom, lift_sigma,
          trackGen_val_eq]
        have hset : ({(wordPerm u * transposition r) (strand r),
            (wordPerm u * transposition r) (strandSucc r)} : Set (Fin n)) =
            {wordPerm u (strand r), wordPerm u (strandSucc r)} := by
          simp only [Equiv.Perm.mul_apply, transposition_apply_strand,
            transposition_apply_strandSucc, Set.pair_comm]
        simp only [hset]
        split_ifs <;> simp
    rw [hgen_zpow]
    have hfin : List.finRange (u ++ [r]).length =
        (List.finRange u.length).map (fun k : Fin u.length ↦
          (⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩ : Fin (u ++ [r]).length)) ++
          [⟨u.length, by simp⟩] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_finRange, List.length_append, List.length_map,
          List.length_singleton] at hi1 hi2
        by_cases h : i < u.length
        · simp [List.getElem_append_left, h]
        · have heq : i = u.length := by omega
          subst heq
          simp
    rw [hfin, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    congr 1
    · congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_finRange] at hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange]
        have hget : (u ++ [r])[i]'(Nat.lt_of_lt_of_le hi1 (by simp)) = u[i]'hi1 :=
          List.getElem_append_left hi1
        have hcp : crossingPair (u ++ [r]) ⟨i, Nat.lt_of_lt_of_le hi1 (by simp)⟩ =
            crossingPair u ⟨i, hi1⟩ := by
          simp only [crossingPair_def, config_def,
            List.take_append_of_le_length (Nat.le_of_lt hi1), Fin.getElem_fin, hget]
          rfl
        exact congrArg (fun x ↦ if x = (p, q) then
          (sigma (0 : Fin (2 - 1))) ^ (σ ⟨i, Nat.lt_of_lt_of_le hi1 (by simp)⟩).toInt else 1)
          hcp.symm
    · have hcp_last : crossingPair (u ++ [r]) ⟨u.length, by simp⟩ = (p, q) ↔
          ({wordPerm u (strand r), wordPerm u (strandSucc r)} : Set (Fin n)) = {p, q} := by
        rw [crossingPair_eq_iff _ _ hpq]
        simp [config_def]
      by_cases hset : ({wordPerm u (strand r), wordPerm u (strandSucc r)} : Set (Fin n)) = {p, q}
      · have hcp : crossingPair (u ++ [r]) ⟨u.length, by simp⟩ = (p, q) := hcp_last.mpr hset
        simp [hset, hcp]
      · have hcp : crossingPair (u ++ [r]) ⟨u.length, by simp⟩ ≠ (p, q) := by
          rwa [ne_eq, hcp_last]
        simp [hset, hcp]

private lemma finRange_map_prod_eq_single {M : Type*} [Monoid M] {m : ℕ}
    (f : Fin m → M) (k₀ : Fin m) (h_other : ∀ k : Fin m, k ≠ k₀ → f k = 1) :
    ((List.finRange m).map f).prod = f k₀ := by
  have haux : ∀ (l : List (Fin m)), l.Nodup → (∀ k ∈ l, k ≠ k₀ → f k = 1) →
      (l.map f).prod = if k₀ ∈ l then f k₀ else 1 := by
    intro l hnodup hother
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnodup
      simp only [List.map_cons, List.prod_cons, List.mem_cons]
      rw [ih hnodup.2 (fun k hk hne ↦ hother k (List.mem_cons_of_mem _ hk) hne)]
      by_cases ha : a = k₀
      · subst ha
        simp [hnodup.1]
      · rw [hother a List.mem_cons_self ha, one_mul]
        simp [Ne.symm ha]
  have h := haux (List.finRange m) (List.nodup_finRange m) (fun k _ hne ↦ h_other k hne)
  simpa [List.mem_finRange] using h

/-- Master linking-number formula for sorting loops (Sections 3 and 4.1): for any two sorting
networks `S, T` and signature `σ` on `S ++ T`,
`2 * lk(p, q) = σ_{f_S(p, q)} + σ_{S.length + f_T(n - 1 - q, n - 1 - p)}`. -/
theorem two_mul_linkingNumber_sortingLoopBraid {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign) (p q : Fin n) (hpq : p < q) :
    2 * linkingNumber (sortingLoopBraid S hS T hT σ) p q hpq =
      (σ ⟨(firstCrossing hS p q hpq).1,
          Nat.lt_of_lt_of_le (firstCrossing hS p q hpq).2 (by simp)⟩).toInt +
        (σ ⟨S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p)
          (Fin.rev_lt_rev.mpr hpq)).1, by simp⟩).toInt := by
  rw [two_mul_linkingNumber_eq_exponentSum, forgetStrandsHom_pairOrderEmb_eq_trackHom]
  change (ArtinGroup.exponentSum (CoxeterMatrix.A 1)
    ((trackHom p q (signedBraidWord (S ++ T) σ)).val 1)).toAdd = _
  rw [trackHom_signedBraidWord p q hpq]
  have hfin : List.finRange (S ++ T).length =
      (List.finRange S.length).map (fun k : Fin S.length ↦
        (⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩ : Fin (S ++ T).length)) ++
      (List.finRange T.length).map (fun k : Fin T.length ↦
        (⟨S.length + k.1, by simp⟩ : Fin (S ++ T).length)) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_finRange, List.length_append, List.length_map] at hi1 hi2
      by_cases h : i < S.length
      · simp [List.getElem_append_left, h]
      · have hge : S.length ≤ i := Nat.le_of_not_gt h
        have hge' : (List.map (fun k : Fin S.length ↦
            (⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩ : Fin (S ++ T).length))
            (List.finRange S.length)).length ≤ i := by simpa using hge
        rw [List.getElem_append_right hge']
        simp only [List.getElem_map, List.getElem_finRange, Fin.ext_iff, List.length_map,
          List.length_finRange, Fin.val_cast]
        omega
  rw [hfin, List.map_append, List.prod_append, List.map_map, List.map_map]
  dsimp only [Function.comp_def]
  have hS_prod : ((List.finRange S.length).map fun k : Fin S.length ↦
      if crossingPair (S ++ T) ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩ = (p, q) then
        (sigma (0 : Fin (2 - 1))) ^ (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩).toInt
      else 1).prod =
      (sigma (0 : Fin (2 - 1))) ^
        (σ ⟨(firstCrossing hS p q hpq).1,
          Nat.lt_of_lt_of_le (firstCrossing hS p q hpq).2 (by simp)⟩).toInt := by
    have hcpS : ∀ k : Fin S.length,
        crossingPair (S ++ T) ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩ = crossingPair S k := by
      intro k
      have hget : (S ++ T)[k.1]'(Nat.lt_of_lt_of_le k.2 (by simp)) = S[k.1]'k.2 :=
        List.getElem_append_left k.2
      simp only [crossingPair_def, config_def, List.take_append_of_le_length (Nat.le_of_lt k.2),
        Fin.getElem_fin, hget]
      rfl
    rw [finRange_map_prod_eq_single _ (firstCrossing hS p q hpq)]
    · simp [hcpS]
    · intro k hne
      have hcp_ne : crossingPair S k ≠ (p, q) := by
        rwa [ne_eq, ← firstCrossing_eq_iff hS p q hpq k, eq_comm]
      rw [hcpS k]
      simp [hcp_ne]
  have hrpq : Fin.rev q < Fin.rev p := Fin.rev_lt_rev.mpr hpq
  have hT_prod : ((List.finRange T.length).map fun k : Fin T.length ↦
      if crossingPair (S ++ T) ⟨S.length + k.1, by simp⟩ = (p, q) then
        (sigma (0 : Fin (2 - 1))) ^ (σ ⟨S.length + k.1, by simp⟩).toInt
      else 1).prod =
      (sigma (0 : Fin (2 - 1))) ^
        (σ ⟨S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p) hrpq).1,
          by simp⟩).toInt := by
    have hcpT : ∀ k : Fin T.length,
        crossingPair (S ++ T) ⟨S.length + k.1, by simp⟩ = (p, q) ↔
          crossingPair T k = (Fin.rev q, Fin.rev p) := by
      intro k
      rw [crossingPair_eq_iff _ _ hpq, crossingPair_eq_iff _ _ hrpq]
      have hcfg : config (S ++ T) (S.length + k.1) = Fin.revPerm * config T k.1 := by
        rw [config_def, config_def, List.take_append, List.take_of_length_le (by omega),
          Nat.add_sub_cancel_left, wordPerm_append, hS.2]
      have hget : (S ++ T)[S.length + k.1]'(by simp) = T[k] := by
        simp [List.getElem_append_right]
      simp only [hcfg, Fin.getElem_fin, hget, Equiv.Perm.mul_apply, Fin.revPerm_apply]
      constructor
      · intro h
        have h1 : Fin.rev '' {config T k.1 (strand T[k.1]),
            config T k.1 (strandSucc T[k.1])} = {p, q} := by simpa using h
        have h2 := congrArg (fun M : Set (Fin n) ↦ Fin.rev '' M) h1
        simp only [Fin.rev_rev, Set.image_insert_eq, Set.image_singleton] at h2
        rw [h2, Set.pair_comm]
      · intro h
        have h1 : Fin.rev '' {config T k.1 (strand T[k.1]),
            config T k.1 (strandSucc T[k.1])} =
            Fin.rev '' {Fin.rev q, Fin.rev p} := by rw [h]
        simp only [Set.image_insert_eq, Set.image_singleton, Fin.rev_rev] at h1
        rw [h1, Set.pair_comm]
    rw [finRange_map_prod_eq_single _ (firstCrossing hT (Fin.rev q) (Fin.rev p) hrpq)]
    · have hpos : crossingPair (S ++ T)
          ⟨S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p) hrpq).1, by simp⟩ = (p, q) :=
        (hcpT _).mpr (crossingPair_firstCrossing hT _ _ hrpq)
      simp [hpos]
    · intro k hne
      have hcp_ne : crossingPair (S ++ T) ⟨S.length + k.1, by simp⟩ ≠ (p, q) := by
        rw [ne_eq, hcpT k, ← firstCrossing_eq_iff hT _ _ hrpq k]
        exact hne.symm
      simp [hcp_ne]
  rw [hS_prod, hT_prod, ← zpow_add, map_zpow, exponentSum_sigma (n := 2) (0 : Fin (2 - 1)),
    toAdd_zpow, toAdd_ofAdd]
  ring

theorem linkingNumber_sortingLoopBraid_eq_zero_iff {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign) (p q : Fin n) (hpq : p < q) :
    linkingNumber (sortingLoopBraid S hS T hT σ) p q hpq = 0 ↔
      σ ⟨S.length + (firstCrossing hT (Fin.rev q) (Fin.rev p)
        (Fin.rev_lt_rev.mpr hpq)).1, by simp⟩ =
        -(σ ⟨(firstCrossing hS p q hpq).1,
          Nat.lt_of_lt_of_le (firstCrossing hS p q hpq).2 (by simp)⟩) := by
  have h2 := two_mul_linkingNumber_sortingLoopBraid S hS T hT σ p q hpq
  rw [← Sign.toInt_add_eq_zero_iff]
  omega

end TrackTwoStrands

section AsymptoticsSection4_1

/-- Number of pairs `p < q` with nonzero linking number `lk(p, q) ≠ 0` (the L1 norm `|lk|`
of the linking vector, since `lk(p, q) ∈ {-1, 0, 1}` on sorting loops). -/
noncomputable def linkingWeight {n : ℕ} (g : pureSubgroup n) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun pq : {pq : Fin n × Fin n // pq.1 < pq.2} ↦
      linkingNumber g pq.1.1 pq.1.2 pq.2 ≠ 0).card

/-- **Theorem 1** (Section 4.1): out of all `2^(2N)` signatures on a sorting loop `S ++ T`,
there are `Nat.choose N k * 2^N` signatures for which `linkingWeight = k`. -/
theorem card_signatures_linkingWeight_eq {n : ℕ}
    (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T) (k : ℕ) :
    by
      classical
      exact (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
        linkingWeight (sortingLoopBraid S hS T hT σ) = k).card =
        (n.choose 2).choose k * 2 ^ (n.choose 2) := by
  classical
  set N := n.choose 2
  let Pair := {pq : Fin n × Fin n // pq.1 < pq.2}
  have hcardPair : Fintype.card Pair = N := by
    rw [Fintype.card_subtype]
    have hrev : (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 < pq.2) =
        invPairs (Fin.revPerm : Equiv.Perm (Fin n)) := by
      ext ⟨p, q⟩
      simp only [invPairs_def, Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
        Fin.rev_lt_rev]
      tauto
    rw [hrev, card_invPairs_revPerm]
  let eS : Pair ≃ Fin S.length := Equiv.ofBijective _ (crossingPair_bijective hS) |>.symm
  let eT : Pair ≃ Fin T.length :=
    (Equiv.subtypeEquiv (Equiv.prodComm (Fin n) (Fin n) |>.trans
      (Equiv.prodCongr Fin.revPerm Fin.revPerm))
      (fun ⟨p, q⟩ ↦ by simp [Fin.revPerm_apply, Fin.rev_lt_rev])).trans
      (Equiv.ofBijective _ (crossingPair_bijective hT)).symm
  let Φ : (Fin (S ++ T).length → Sign) ≃ (Fin S.length → Sign) × Finset Pair :=
    { toFun σ :=
        (fun i ↦ σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩,
         Finset.univ.filter fun pq : Pair ↦
           σ ⟨S.length + (eT pq).1, by simp⟩ =
             σ ⟨(eS pq).1, Nat.lt_of_lt_of_le (eS pq).2 (by simp)⟩)
      invFun pair idx :=
        if h : idx.1 < S.length then
          pair.1 ⟨idx.1, h⟩
        else
          let j : Fin T.length := ⟨idx.1 - S.length, by have := idx.2; simp at this; omega⟩
          let pq : Pair := eT.symm j
          if pq ∈ pair.2 then
            pair.1 (eS pq)
          else
            -(pair.1 (eS pq))
      left_inv σ := by
        ext idx
        dsimp only
        split_ifs with h hmem
        · rfl
        · have hj_lt : idx.1 - S.length < T.length := by
            have := idx.2; simp [List.length_append] at *; omega
          have hj_eq' : (⟨S.length + (idx.1 - S.length),
              by have := idx.2; simp only [List.length_append] at *; omega⟩ :
              Fin (S ++ T).length) = idx := Fin.ext (by dsimp only; omega)
          have heq : σ idx = σ ⟨(eS (eT.symm ⟨idx.1 - S.length, hj_lt⟩)).1,
              Nat.lt_of_lt_of_le (eS _).2 (by simp)⟩ := by
            simpa [hj_eq'] using hmem
          exact heq.symm
        · have hj_lt : idx.1 - S.length < T.length := by
            have := idx.2; simp [List.length_append] at *; omega
          have hj_eq' : (⟨S.length + (idx.1 - S.length),
              by have := idx.2; simp only [List.length_append] at *; omega⟩ :
              Fin (S ++ T).length) = idx := Fin.ext (by dsimp only; omega)
          have hne_sign : ∀ a b : Sign, a ≠ b → -b = a := by
            intro a b; cases a <;> cases b <;> decide
          have hnot : ¬ (σ idx = σ ⟨(eS (eT.symm ⟨idx.1 - S.length, hj_lt⟩)).1,
              Nat.lt_of_lt_of_le (eS _).2 (by simp)⟩) := by
            simpa [hj_eq'] using hmem
          exact hne_sign _ _ hnot
      right_inv pair := by
        rcases pair with ⟨σ₁, A⟩
        ext
        · simp
        · rename_i x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hnot : ¬ (S.length + (eT x).1 < S.length) := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : (⟨S.length + (eT x).1 - S.length, by simp⟩ : Fin T.length) = eT x := by
            ext; dsimp only; omega
          simp only [hsub, Equiv.symm_apply_apply]
          by_cases hx : x ∈ A
          · simp [hx]
          · have hne : -(σ₁ (eS x)) ≠ σ₁ (eS x) := by cases σ₁ (eS x) <;> decide
            simp [hx, hne] }
  have hweight_iff : ∀ σ : Fin (S ++ T).length → Sign,
      linkingWeight (sortingLoopBraid S hS T hT σ) = k ↔ (Φ σ).2.card = k := by
    intro σ
    suffices hset : (Finset.univ.filter fun pq : Pair ↦
        linkingNumber (sortingLoopBraid S hS T hT σ) pq.1.1 pq.1.2 pq.2 ≠ 0) = (Φ σ).2 by
      rw [linkingWeight, hset]
    ext pq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      linkingNumber_sortingLoopBraid_eq_zero_iff, Φ]
    have heS : firstCrossing hS pq.1.1 pq.1.2 pq.2 = eS pq := rfl
    have hfinT : ∀ hproof,
        (⟨S.length + (firstCrossing hT pq.1.2.rev pq.1.1.rev
          (by simp [Fin.rev_lt_rev, pq.2])).1, hproof⟩ : Fin (S ++ T).length) =
        ⟨S.length + (eT pq).1, by simp⟩ := fun _ ↦ Fin.ext rfl
    rw [heS, hfinT]
    have hnot_neg : ∀ a b : Sign, ¬ (a = -b) ↔ a = b := by
      intro a b; cases a <;> cases b <;> decide
    have hmem : pq ∈ (Φ σ).2 ↔
        σ ⟨S.length + (eT pq).1, by simp⟩ =
          σ ⟨(eS pq).1, Nat.lt_of_lt_of_le (eS pq).2 (by simp)⟩ := by
      simp [Φ]
    exact (hnot_neg _ _).trans hmem.symm
  have hcard_eq : (Finset.univ.filter fun σ : Fin (S ++ T).length → Sign ↦
      linkingWeight (sortingLoopBraid S hS T hT σ) = k).card =
      (Finset.univ.filter fun pair : (Fin S.length → Sign) × Finset Pair ↦
        pair.2.card = k).card := by
    refine Finset.card_bij (fun σ _ ↦ Φ σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact (hweight_iff σ).mp hσ
    · intro σ₁ _ σ₂ _ heq
      exact Φ.injective heq
    · intro pair hpair
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpair
      exact ⟨Φ.symm pair, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hweight_iff,
          Equiv.apply_symm_apply, hpair],
        Equiv.apply_symm_apply Φ pair⟩
  rw [hcard_eq]
  have hprod_filter : (Finset.univ.filter fun pair : (Fin S.length → Sign) × Finset Pair ↦
      pair.2.card = k) =
      Finset.univ ×ˢ (Finset.univ.filter fun A : Finset Pair ↦ A.card = k) := by
    ext ⟨σ₁, A⟩
    simp
  have hpow : (Finset.univ.filter fun A : Finset Pair ↦ A.card = k) =
      Finset.powersetCard k Finset.univ := by
    ext A
    simp
  rw [hprod_filter, hpow, Finset.card_product, Finset.card_univ, Fintype.card_fun, Sign.card_eq_two,
    Fintype.card_fin, hS.1, Finset.card_powersetCard, Finset.card_univ, hcardPair, mul_comm]

/-- Partition of all `2^(2N)` signatures by linking weight (Section 4.1):
`∑ k = 0..N, Nat.choose N k * 2^N = 2^(2N)`. -/
theorem sum_card_signatures_linkingWeight (n : ℕ) :
    ∑ k ∈ Finset.range (n.choose 2 + 1), (n.choose 2).choose k * 2 ^ (n.choose 2) =
      2 ^ (2 * n.choose 2) := by
  rw [← Finset.sum_mul, Nat.sum_range_choose, two_mul, pow_add]

/-- Average linking weight over all `2^(2N)` signatures on a sorting loop equals `N / 2`
(Section 4.1). -/
theorem expected_linkingWeight (n : ℕ) :
    (∑ k ∈ Finset.range (n.choose 2 + 1),
        (k : ℚ) * ((n.choose 2).choose k * 2 ^ (n.choose 2))) /
      (2 ^ (2 * n.choose 2) : ℚ) = (n.choose 2 : ℚ) / 2 := by
  set N := n.choose 2
  have hsum_nat : ∑ k ∈ Finset.range (N + 1), k * N.choose k = N * 2 ^ (N - 1) :=
    Nat.sum_range_mul_choose N
  have hsum_q : (∑ k ∈ Finset.range (N + 1), (k : ℚ) * (N.choose k * 2 ^ N)) =
      (N : ℚ) * (2 : ℚ) ^ (2 * N - 1) := by
    have h1 : (∑ k ∈ Finset.range (N + 1), (k : ℚ) * (N.choose k * 2 ^ N)) =
        (∑ k ∈ Finset.range (N + 1), (k : ℚ) * N.choose k) * (2 : ℚ) ^ N := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1]
    have hcast : (∑ k ∈ Finset.range (N + 1), (k : ℚ) * N.choose k) =
        ((∑ k ∈ Finset.range (N + 1), k * N.choose k : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hcast, hsum_nat]
    push_cast
    cases N with
    | zero => simp
    | succ m =>
      have hexp : 2 * (m + 1) - 1 = m + (m + 1) := by omega
      rw [Nat.add_sub_cancel, hexp, pow_add]
      ring
  rw [hsum_q]
  cases N with
  | zero => simp
  | succ m =>
    have hexp1 : 2 * (m + 1) - 1 = (2 * m + 1) := by omega
    have hexp2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hexp1, hexp2, pow_succ]
    field_simp
    ring

end AsymptoticsSection4_1

section ConjugateLemma1

private lemma signedBraidWord_congr_list {n : ℕ} {l₁ l₂ : List (Fin (n - 1))} (hl : l₁ = l₂)
    (τ : Fin l₁.length → Sign) :
    signedBraidWord l₁ τ = signedBraidWord l₂ (fun k ↦ τ ⟨k.1, hl ▸ k.2⟩) := by
  subst hl
  rfl

/-- **Lemma 1 (`lm:conjugate`, Section 4.2)**: for any signed word `w(σ)`,
`w(σ) * w(σ)* = 1` in `BraidGroup n`. -/
theorem signedBraidWord_mul_conjugate_eq_one {n : ℕ} (w : List (Fin (n - 1)))
    (σ : Fin w.length → Sign) :
    signedBraidWord w σ * conjugateSignedWord w σ = 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [signedBraidWord_def, conjugateSignedWord_def]
  | append_singleton u r ih =>
    have h1 : signedBraidWord (u ++ [r]) σ =
        signedBraidWord u (fun k ↦ σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩) *
          (sigma r) ^ (σ ⟨u.length, by simp⟩).toInt := by
      rw [signedBraidWord_append, signedBraidWord_singleton]
      simp
    have h2 : conjugateSignedWord (u ++ [r]) σ =
        (sigma r) ^ (-(σ ⟨u.length, by simp⟩)).toInt *
          conjugateSignedWord u (fun k ↦ σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩) := by
      rw [conjugateSignedWord_def]
      have hrev : (u ++ [r]).reverse = [r] ++ u.reverse := by simp
      rw [signedBraidWord_congr_list hrev, signedBraidWord_append]
      congr 1
      · rw [signedBraidWord_singleton]
        simp
      · congr 1
        ext k
        simp only [List.length_append, List.length_singleton]
        congr 2
        ext
        have hk : k.1 < u.length := by simpa using k.2
        dsimp only
        omega
    rw [h1, h2, mul_assoc, ← mul_assoc ((sigma r) ^ _), ← zpow_add, Sign.toInt_neg_sign,
      add_neg_cancel, zpow_zero, one_mul]
    exact ih (fun k ↦ σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩)

/-- **Lemma 1 (`lm:conjugate`)** in `pureSubgroup n`: for any signed sorting network `S(σ)`,
the sorting loop braid `S(σ) S(σ)*` is the identity pure braid `1`. -/
theorem sortingLoopBraid_conjugate_eq_one {n : ℕ} (S : List (Fin (n - 1)))
    (hS : IsSortingNetwork n S) (σ : Fin S.length → Sign) :
    sortingLoopBraid S hS (conjugateNetwork S) (isSortingNetwork_conjugateNetwork hS)
      (fun k ↦ if h : k.1 < S.length then σ ⟨k.1, h⟩
        else -(σ ⟨S.length - 1 - (k.1 - S.length), by
          have hk := k.2; simp at hk; omega⟩)) = 1 := by
  ext
  change signedBraidWord (S ++ conjugateNetwork S) _ = 1
  rw [signedBraidWord_append]
  have hleft : signedBraidWord S
      (fun k : Fin S.length ↦ if h : k.1 < S.length then σ ⟨k.1, h⟩
        else -(σ ⟨S.length - 1 - (k.1 - S.length), by
          have hk := k.2; simp at hk; omega⟩)) =
      signedBraidWord S σ := by
    congr 1
    ext k
    simp [k.2]
  have hright : signedBraidWord (conjugateNetwork S)
      (fun k : Fin (conjugateNetwork S).length ↦
        if h : S.length + k.1 < S.length then σ ⟨S.length + k.1, h⟩
        else -(σ ⟨S.length - 1 - (S.length + k.1 - S.length), by
          have hk := k.2; simp at hk; omega⟩)) =
      conjugateSignedWord S σ := by
    rw [conjugateSignedWord_def]
    rw [signedBraidWord_congr_list (rfl : conjugateNetwork S = S.reverse)]
    congr 1
    ext k
    have hnot : ¬ (S.length + k.1 < S.length) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 2
    ext
    dsimp only
    omega
  rw [hleft, hright]
  exact signedBraidWord_mul_conjugate_eq_one S σ

end ConjugateLemma1

end Papers.arxiv_2104_12715
