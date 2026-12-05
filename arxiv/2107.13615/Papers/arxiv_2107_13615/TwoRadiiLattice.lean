module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13615.TwoRadiiCode

/-!
# Lattice Structure and Theorems `t3` and `t4` for `twoRadiiS n`

Proof of the lattice structure (`twoRadiiLattice`), periodicity, component width and
non-isomorphism bounds, and Theorems `t4` ($n \ge 3$) and `t3` ($n = 3$) from Subsection 2 of
Dejter, Fuentes, and Araujo / Martinez (`arXiv:2107.13615`, `dm051022.tex`) in Lean under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13615.twoRadiiLattice`
- `Papers.arxiv_2107_13615.t4`, `Papers.arxiv_2107_13615.t3`
- `Papers.arxiv_2107_13615.twoRadiiS_comp_translate_and_width`,
  `Papers.arxiv_2107_13615.not_nonempty_iso_twoRadiiH0_twoRadiiH1`
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

section TheoremsT3T4

/-- The finite-index lattice subgroup $L_S \le \mathbb{Z}^n$ of `twoRadiiS n`, consisting of
vectors divisible by $3$ in every coordinate whose first $n - 1$ reduced coordinates sum to an even
integer. -/
def twoRadiiLattice (n : ℕ) : AddSubgroup (Fin n → ℤ) where
  carrier := { z | (∀ i : Fin n, (3 : ℤ) ∣ z i) ∧
    (2 : ℤ) ∣ ∑ j : Fin (n - 1), if h : j.1 < n then z ⟨j.1, h⟩ / 3 else 0 }
  zero_mem' := ⟨fun _ ↦ dvd_zero _, by simp⟩
  add_mem' {x y} hx hy := ⟨fun i ↦ dvd_add (hx.1 i) (hy.1 i), by
    have hsum : (∑ j : Fin (n - 1), if h : j.1 < n then (x + y) ⟨j.1, h⟩ / 3 else 0) =
        (∑ j : Fin (n - 1), if h : j.1 < n then x ⟨j.1, h⟩ / 3 else 0) +
        (∑ j : Fin (n - 1), if h : j.1 < n then y ⟨j.1, h⟩ / 3 else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · obtain ⟨ax, hax⟩ := hx.1 ⟨j.1, hj⟩; obtain ⟨ay, hay⟩ := hy.1 ⟨j.1, hj⟩
        simp only [Pi.add_apply, hax, hay]; omega
      · simp
    rw [hsum]; exact dvd_add hx.2 hy.2⟩
  neg_mem' {x} hx := ⟨fun i ↦ dvd_neg.mpr (hx.1 i), by
    have hsum : (∑ j : Fin (n - 1), if h : j.1 < n then (-x) ⟨j.1, h⟩ / 3 else 0) =
        -(∑ j : Fin (n - 1), if h : j.1 < n then x ⟨j.1, h⟩ / 3 else 0) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · obtain ⟨ax, hax⟩ := hx.1 ⟨j.1, hj⟩; simp only [Pi.neg_apply, hax]; omega
      · simp
    rw [hsum]; exact dvd_neg.mpr hx.2⟩

private lemma twoRadiiLattice_finiteIndex (n : ℕ) : (twoRadiiLattice n).FiniteIndex := by
  let f : (Fin n → ℤ) → (Fin n → Fin 3) × Fin 2 := fun z ↦
    (fun i ↦ ⟨(z i % 3).toNat, by omega⟩,
     ⟨((∑ j : Fin (n - 1), if h : j.1 < n then z ⟨j.1, h⟩ / 3 else 0) % 2).toNat, by omega⟩)
  have hinj : Function.Injective (fun q : (Fin n → ℤ) ⧸ twoRadiiLattice n ↦ f q.out) :=
    fun q₁ q₂ hEq ↦ by
      have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
      have hmod : ∀ i : Fin n, q₁.out i % 3 = q₂.out i % 3 := fun i ↦ by
        have hi := congrArg Fin.val (congr_fun h1 i)
        have := Int.emod_nonneg (q₁.out i) (by decide : (3 : ℤ) ≠ 0)
        have := Int.emod_nonneg (q₂.out i) (by decide : (3 : ℤ) ≠ 0)
        simp only [f] at hi; omega
      have hdiff : q₁.out - q₂.out ∈ twoRadiiLattice n := by
        refine ⟨fun i ↦ by have := hmod i; simp only [Pi.sub_apply]; omega, ?_⟩
        have h2v := congrArg Fin.val h2; simp only [f] at h2v
        have hsum : (∑ j : Fin (n - 1), if h : j.1 < n then (q₁.out - q₂.out) ⟨j.1, h⟩ / 3 else 0) =
            (∑ j : Fin (n - 1), if h : j.1 < n then q₁.out ⟨j.1, h⟩ / 3 else 0) -
            (∑ j : Fin (n - 1), if h : j.1 < n then q₂.out ⟨j.1, h⟩ / 3 else 0) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · have := hmod ⟨j.1, hj⟩; simp only [Pi.sub_apply]; omega
          · simp
        have hsum_mod : (∑ j : Fin (n - 1), if h : j.1 < n then q₁.out ⟨j.1, h⟩ / 3 else 0) % 2 =
            (∑ j : Fin (n - 1), if h : j.1 < n then q₂.out ⟨j.1, h⟩ / 3 else 0) % 2 := by
          have := Int.emod_nonneg (∑ j : Fin (n - 1),
            if h : j.1 < n then q₁.out ⟨j.1, h⟩ / 3 else 0) (by decide : (2 : ℤ) ≠ 0)
          have := Int.emod_nonneg (∑ j : Fin (n - 1),
            if h : j.1 < n then q₂.out ⟨j.1, h⟩ / 3 else 0) (by decide : (2 : ℤ) ≠ 0)
          omega
        rw [hsum]; omega
      have hq : (QuotientAddGroup.mk q₁.out : (Fin n → ℤ) ⧸ twoRadiiLattice n) =
          QuotientAddGroup.mk q₂.out := by
        rw [QuotientAddGroup.eq, neg_add_eq_sub]; simpa using (twoRadiiLattice n).neg_mem hdiff
      simpa only [Quotient.out_eq'] using hq
  have : Finite ((Fin n → ℤ) ⧸ twoRadiiLattice n) := Finite.of_injective _ hinj
  exact ⟨by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos.ne'⟩

private lemma twoRadiiLattice_shift {n : ℕ} (hn : 3 ≤ n) {z : Fin n → ℤ}
    (hz : z ∈ twoRadiiLattice n) (a : Fin (n - 1) → ℤ) (k : ℤ) :
    let a' : Fin (n - 1) → ℤ := fun j ↦ a j + z ⟨j.1, by omega⟩ / 3
    let k' : ℤ := k + z ⟨n - 1, by omega⟩ / 3
    (· + z) '' twoRadiiType0Set n a k = twoRadiiType0Set n a' k' ∧
    (· + z) '' ({twoRadiiType1Vert n a k} : Set (Fin n → ℤ)) = {twoRadiiType1Vert n a' k'} := by
  intro a' k'
  have hdvd2 : (2 : ℤ) ∣ ∑ j : Fin (n - 1), z ⟨j.1, by omega⟩ / 3 := by
    convert hz.2 using 2; simp [show ∀ j : Fin (n - 1), j.1 < n from fun j ↦ by omega]
  have hpar : twoRadiiLastParity a' = twoRadiiLastParity a := by
    rw [twoRadiiLastParity_def, twoRadiiLastParity_def]
    simp only [a']; rw [Finset.sum_add_distrib]
    obtain ⟨m, hm⟩ := hdvd2; rw [hm]; omega
  refine ⟨?_, ?_⟩
  · ext v; simp only [Set.mem_image]; constructor
    · rintro ⟨w, hw, rfl⟩; rw [mem_twoRadiiType0Set_iff (by omega)] at hw ⊢
      intro i; have hwi := hw i; by_cases hi : i.1 < n - 1
      · rw [twoRadiiBoxLo_lt hi, twoRadiiBoxHi_lt hi] at hwi ⊢
        obtain ⟨dz, hdz⟩ := hz.1 i
        have hz_eq : z ⟨i.1, by omega⟩ = z i := rfl
        simp only [Pi.add_apply, a', hz_eq, hdz] at hwi ⊢; omega
      · rw [twoRadiiBoxLo_last hi, twoRadiiBoxHi_last hi] at hwi ⊢; rw [hpar]
        obtain ⟨dz, hdz⟩ := hz.1 ⟨n - 1, by omega⟩
        have hzi : z i = z ⟨n - 1, by omega⟩ :=
          congrArg z (Fin.ext (show i.1 = n - 1 from by have := i.isLt; omega))
        simp only [Pi.add_apply, k', hzi, hdz] at hwi ⊢; omega
    · intro hv; refine ⟨v - z, ?_, sub_add_cancel v z⟩
      rw [mem_twoRadiiType0Set_iff (by omega)] at hv ⊢
      intro i; have hvi := hv i; by_cases hi : i.1 < n - 1
      · rw [twoRadiiBoxLo_lt hi, twoRadiiBoxHi_lt hi] at hvi ⊢
        obtain ⟨dz, hdz⟩ := hz.1 i
        have hz_eq : z ⟨i.1, by omega⟩ = z i := rfl
        simp only [Pi.sub_apply, a', hz_eq, hdz] at hvi ⊢; omega
      · rw [twoRadiiBoxLo_last hi, twoRadiiBoxHi_last hi] at hvi ⊢; rw [hpar] at hvi
        obtain ⟨dz, hdz⟩ := hz.1 ⟨n - 1, by omega⟩
        have hzi : z i = z ⟨n - 1, by omega⟩ :=
          congrArg z (Fin.ext (show i.1 = n - 1 from by have := i.isLt; omega))
        simp only [Pi.sub_apply, k', hzi, hdz] at hvi ⊢; omega
  · ext v; simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
    have hpt : ∀ i : Fin n, twoRadiiType1Vert n a k i + z i = twoRadiiType1Vert n a' k' i := by
      intro i; by_cases hi : i.1 < n - 1
      · rw [twoRadiiType1Vert_lt hi, twoRadiiType1Vert_lt hi]
        obtain ⟨dz, hdz⟩ := hz.1 i
        have hz_eq : z ⟨i.1, by omega⟩ = z i := rfl
        simp only [a', hz_eq, hdz]; omega
      · rw [twoRadiiType1Vert_last hi, twoRadiiType1Vert_last hi]
        obtain ⟨dz, hdz⟩ := hz.1 ⟨n - 1, by omega⟩
        have hzi : z i = z ⟨n - 1, by omega⟩ :=
          congrArg z (Fin.ext (show i.1 = n - 1 from by have := i.isLt; omega))
        simp only [k', hzi, hdz]; omega
    constructor <;> rintro rfl <;> funext i <;> exact hpt i

private lemma twoRadii_base_bit_eq {n : ℕ} (hn : 3 ≤ n) {δ₀ : Fin (n - 1) → ℤ}
    (hδ₀ : δ₀ = fun j ↦ if j.1 = 0 then 1 else 0) {z' : Fin n → ℤ}
    (hz' : z' ∈ twoRadiiLattice n) (j' : Fin 2) (a : Fin (n - 1) → ℤ)
    (ha : (fun r : Fin (n - 1) ↦ (if j' = 0 then 0 else δ₀) r + z' ⟨r.1, by omega⟩ / 3) = a) :
    j' = if (∑ r : Fin (n - 1), a r) % 2 = 0 then 0 else 1 := by
  have hdvd2 : (2 : ℤ) ∣ ∑ r : Fin (n - 1), z' ⟨r.1, by omega⟩ / 3 := by
    convert hz'.2 using 2; simp [show ∀ r : Fin (n - 1), r.1 < n from fun r ↦ by omega]
  have hsum_b : (∑ r : Fin (n - 1), (if j' = 0 then (0 : ℤ) else δ₀ r)) =
      if j' = 0 then 0 else 1 := by
    split_ifs
    · simp
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [hδ₀]
      · intro r _ hr; simp [hδ₀, Fin.ext_iff.ne.mp hr]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsum_a : (∑ r : Fin (n - 1), a r) =
      (∑ r : Fin (n - 1), (if j' = 0 then 0 else δ₀ r)) +
        ∑ r : Fin (n - 1), z' ⟨r.1, by omega⟩ / 3 := by
    rw [← ha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
  obtain ⟨m, hm⟩ := hdvd2
  have hmod : (∑ r : Fin (n - 1), a r) % 2 = if j' = 0 then 0 else 1 := by
    rw [hsum_a, hsum_b, hm]; split_ifs <;> omega
  rw [hmod]; rcases (by omega : j' = 0 ∨ j' = 1) with rfl | rfl <;> decide

private lemma twoRadiiS_isLatticeTwoRadiiPTMC {n : ℕ} (hn : 3 ≤ n) :
    IsLatticeTwoRadiiPTMC n 1 (n - 2) 2 2 (twoRadiiH0 n) (twoRadiiH1 n) (twoRadiiS n) := by
  have h2R := twoRadiiS_isTwoRadiiPTMC hn
  let S := twoRadiiS n
  let C := pieceComp S (twoRadiiPieceVerts n) (twoRadiiS_eq_iUnion n)
    (twoRadiiPieceVerts_nonempty n)
  have hconn := twoRadiiPieceVerts_connected (by omega : 1 ≤ n)
  have hdist := twoRadiiPieceVerts_dist_ge_three hn
  have hcomp : ∀ idx, inducedCompVerts S (C idx) = twoRadiiPieceVerts n idx :=
    inducedCompVerts_pieceComp (twoRadiiS_eq_iUnion n) hconn (twoRadiiPieceVerts_nonempty n) hdist
  have hsurj := pieceComp_surjective (twoRadiiS_eq_iUnion n) hconn (twoRadiiPieceVerts_nonempty n)
    hdist
  have hinj := pieceComp_injective (twoRadiiS_eq_iUnion n) hconn
    (twoRadiiPieceVerts_nonempty n) hdist
  let L := twoRadiiLattice n
  have hS_inv : ∀ v ∈ S, ∀ z ∈ L, v + z ∈ S := fun v hv z hz ↦ by
    change v ∈ twoRadiiS n at hv; change v + z ∈ twoRadiiS n
    rw [twoRadiiS_eq_iUnion] at hv ⊢
    obtain ⟨idx, hvP⟩ := Set.mem_iUnion.mp hv
    rcases idx with ⟨a, k⟩ | ⟨a, k⟩
    · refine Set.mem_iUnion.mpr
        ⟨.inl (fun j ↦ a j + z ⟨j.1, by omega⟩ / 3, k + z ⟨n - 1, by omega⟩ / 3), ?_⟩
      rw [twoRadiiPieceVerts_inl, ← (twoRadiiLattice_shift hn hz a k).1]; exact ⟨v, hvP, rfl⟩
    · refine Set.mem_iUnion.mpr
        ⟨.inr (fun j ↦ a j + z ⟨j.1, by omega⟩ / 3, k + z ⟨n - 1, by omega⟩ / 3), ?_⟩
      rw [twoRadiiPieceVerts_inr, ← (twoRadiiLattice_shift hn hz a k).2]; exact ⟨v, hvP, rfl⟩
  let δ₀ : Fin (n - 1) → ℤ := fun j ↦ if j.1 = 0 then 1 else 0
  have hδ₀_ne : δ₀ ≠ 0 := fun h ↦ by have := congr_fun h ⟨0, by omega⟩; simp [δ₀] at this
  let f₀ : Fin 2 ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent :=
    ⟨fun j ↦ if j = 0 then C (.inl (0, 0)) else C (.inl (δ₀, 0)), fun i j hEq ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False from by decide,
          ite_false] at hEq
        exact False.elim (hδ₀_ne (congrArg (fun x ↦
          match x with | .inl (a, _) => a | .inr (a, _) => a) (hinj hEq)).symm)
      · simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False from by decide,
          ite_false] at hEq
        exact False.elim (hδ₀_ne (congrArg (fun x ↦
          match x with | .inl (a, _) => a | .inr (a, _) => a) (hinj hEq)))
      · rfl⟩
  let f₁ : Fin 2 ↪ ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent :=
    ⟨fun j ↦ if j = 0 then C (.inr (0, 0)) else C (.inr (δ₀, 0)), fun i j hEq ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False from by decide,
          ite_false] at hEq
        exact False.elim (hδ₀_ne (congrArg (fun x ↦
          match x with | .inl (a, _) => a | .inr (a, _) => a) (hinj hEq)).symm)
      · simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False from by decide,
          ite_false] at hEq
        exact False.elim (hδ₀_ne (congrArg (fun x ↦
          match x with | .inl (a, _) => a | .inr (a, _) => a) (hinj hEq)))
      · rfl⟩
  have hdisj : Disjoint (Set.range f₀) (Set.range f₁) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> cases hinj hj
  have hf0_eq : ∀ j : Fin 2, inducedCompVerts S (f₀ j) =
      twoRadiiType0Set n (if j = 0 then 0 else δ₀) 0 := fun j ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · change inducedCompVerts S (C (.inl (0, 0))) = twoRadiiType0Set n 0 0; rw [hcomp]; rfl
    · change inducedCompVerts S (C (.inl (δ₀, 0))) = twoRadiiType0Set n δ₀ 0; rw [hcomp]; rfl
  have hf1_eq : ∀ j : Fin 2, inducedCompVerts S (f₁ j) =
      {twoRadiiType1Vert n (if j = 0 then 0 else δ₀) 0} := fun j ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · change inducedCompVerts S (C (.inr (0, 0))) = {twoRadiiType1Vert n 0 0}; rw [hcomp]; rfl
    · change inducedCompVerts S (C (.inr (δ₀, 0))) = {twoRadiiType1Vert n δ₀ 0}; rw [hcomp]; rfl
  refine ⟨by decide, by decide, h2R, L, twoRadiiLattice_finiteIndex n, hS_inv, f₀, f₁,
    fun j ↦ ?_, fun j ↦ ?_, hdisj, fun v ↦ ?_⟩
  · exact ⟨twoRadiiType0Shift n (if j = 0 then 0 else δ₀) 0, hf0_eq j⟩
  · exact ⟨twoRadiiType1Vert n (if j = 0 then 0 else δ₀) 0,
      by rw [hf1_eq j, twoRadiiH1_def]; simp⟩
  · let T := (⋃ j : Fin 2, truncSphere (inducedCompVerts S (f₀ j)) 1) ∪
        (⋃ j : Fin 2, truncSphere (inducedCompVerts S (f₁ j)) (n - 2))
    obtain ⟨p, ⟨⟨zp, hzp⟩, hvp⟩, hpuniq⟩ := (h2R.2.2.2.2.2 v).1
    obtain ⟨idx, hidx⟩ := hsurj p.2
    let a : Fin (n - 1) → ℤ := Sum.elim Prod.fst Prod.fst idx
    let k : ℤ := Sum.elim Prod.snd Prod.snd idx
    let jbit : Fin 2 := if (∑ r : Fin (n - 1), a r) % 2 = 0 then 0 else 1
    let base : Fin (n - 1) → ℤ := if jbit = 0 then 0 else δ₀
    let z : Fin n → ℤ := fun i ↦ if h : i.1 < n - 1 then 3 * (a ⟨i.1, h⟩ - base ⟨i.1, h⟩) else 3 * k
    have hzL : z ∈ L := ⟨fun i ↦ by dsimp only [z]; split_ifs <;> exact dvd_mul_right 3 _, by
      have hsum_z : (∑ j : Fin (n - 1), if h : j.1 < n then z ⟨j.1, h⟩ / 3 else 0) =
          (∑ j : Fin (n - 1), a j) - (∑ j : Fin (n - 1), base j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [z]; split_ifs <;>
          first | exact False.elim (by omega) | (simp only [Fin.eta]; omega)
      have hsum_base : (∑ j : Fin (n - 1), base j) = if jbit = 0 then 0 else 1 := by
        dsimp only [base]; split_ifs
        · simp
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [δ₀]
          · intro j _ hj; simp [δ₀, Fin.ext_iff.ne.mp hj]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hsum_z, hsum_base]; dsimp only [jbit]; split_ifs <;> omega⟩
    have ha_eq : (fun j : Fin (n - 1) ↦ base j + z ⟨j.1, by omega⟩ / 3) = a := funext fun j ↦ by
      dsimp only [z]; split_ifs <;>
        first | exact False.elim (by omega) | (simp only [Fin.eta]; omega)
    have hk_eq : 0 + z ⟨n - 1, by omega⟩ / 3 = k := by
      dsimp only [z]; split_ifs <;> omega
    have hshift0 : (· + z) '' inducedCompVerts S (f₀ jbit) =
        inducedCompVerts S (C (.inl (a, k))) := by
      rw [hf0_eq jbit, hcomp, twoRadiiPieceVerts_inl, ← ha_eq, ← hk_eq]
      exact (twoRadiiLattice_shift hn hzL base 0).1
    have hshift1 : (· + z) '' inducedCompVerts S (f₁ jbit) =
        inducedCompVerts S (C (.inr (a, k))) := by
      rw [hf1_eq jbit, hcomp, twoRadiiPieceVerts_inr, ← ha_eq, ← hk_eq]
      exact (twoRadiiLattice_shift hn hzL base 0).2
    have hvt : v - z ∈ T := by
      rw [hidx] at hzp hvp
      rcases (by omega : p.1 = 0 ∨ p.1 = 1) with hp0 | hp1 <;> rcases idx with ⟨a', k'⟩ | ⟨a', k'⟩
      · have hsh0 : (· + z) '' inducedCompVerts S (f₀ jbit) =
            inducedCompVerts S (C (.inl (a', k'))) := hshift0
        have hv_mem : v ∈ truncSphere ((· + z) '' inducedCompVerts S (f₀ jbit)) 1 := by
          rw [hsh0]; rw [hp0] at hvp; exact hvp
        rw [truncSphere_add] at hv_mem; obtain ⟨w, hw, hEq⟩ := hv_mem
        exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨jbit,
          by rw [show v - z = w from by rw [← hEq]; simp]; exact hw⟩)
      · exfalso; rw [hp0] at hzp; simp only [ite_true] at hzp
        rw [hcomp, twoRadiiPieceVerts_inr] at hzp
        exact (twoRadiiType0_ne_type1 (by omega) a' k' (twoRadiiType1Vert n a' k') zp).2 hzp
      · exfalso; rw [hp1] at hzp
        simp only [show ((1 : Fin 2) = 0) = False from by decide, ite_false] at hzp
        rw [hcomp, twoRadiiPieceVerts_inl] at hzp
        exact (twoRadiiType0_ne_type1 (by omega) a' k' zp (twoRadiiType0Shift n a' k')).1
          (by rw [hzp, twoRadiiH1_def]; ext x; simp)
      · have hsh1 : (· + z) '' inducedCompVerts S (f₁ jbit) =
            inducedCompVerts S (C (.inr (a', k'))) := hshift1
        have hv_mem : v ∈ truncSphere ((· + z) '' inducedCompVerts S (f₁ jbit)) (n - 2) := by
          rw [hsh1]; rw [hp1] at hvp
          simpa only [show ((1 : Fin 2) = 0) = False from by decide, ite_false] using hvp
        rw [truncSphere_add] at hv_mem; obtain ⟨w, hw, hEq⟩ := hv_mem
        exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨jbit,
          by rw [show v - z = w from by rw [← hEq]; simp]; exact hw⟩)
    refine ⟨v - z, ⟨hvt, by simpa using hzL⟩, fun t' ⟨ht', hvt'⟩ ↦ ?_⟩
    let z' := v - t'; have hz'_eq : z' = z := by
      rcases ht' with ht0 | ht1
      · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp ht0
        let a' : Fin (n - 1) → ℤ := fun r ↦ (if j' = 0 then 0 else δ₀) r + z' ⟨r.1, by omega⟩ / 3
        let k' : ℤ := 0 + z' ⟨n - 1, by omega⟩ / 3
        have hsh' : (· + z') '' inducedCompVerts S (f₀ j') =
            inducedCompVerts S (C (.inl (a', k'))) := by
          rw [hf0_eq j', hcomp, twoRadiiPieceVerts_inl]
          exact (twoRadiiLattice_shift hn hvt' (if j' = 0 then 0 else δ₀) 0).1
        have hv' : v ∈ truncSphere (inducedCompVerts S (C (.inl (a', k')))) 1 := by
          rw [← hsh', truncSphere_add]; exact ⟨t', hj', by simp [z']⟩
        have hidx_eq : Sum.inl (a', k') = idx := hinj
          ((congrArg Prod.snd (hpuniq ⟨0, C (.inl (a', k'))⟩
            ⟨⟨twoRadiiType0Shift n a' k', by rw [hcomp]; rfl⟩, hv'⟩)).trans hidx)
        have ha'_eq : (fun r : Fin (n - 1) ↦
            (if j' = 0 then 0 else δ₀) r + z' ⟨r.1, by omega⟩ / 3) = a := by
          dsimp only [a]; rw [← hidx_eq]; rfl
        have hj'_eq : j' = jbit := twoRadii_base_bit_eq hn rfl hvt' j' a ha'_eq
        have hpair : (a', k') = (a, k) := by
          dsimp only [a, k]; rw [← hidx_eq]; rfl
        have hsh0' : (· + z') '' inducedCompVerts S (f₀ jbit) =
            (· + z) '' inducedCompVerts S (f₀ jbit) := by
          rw [← hj'_eq]; exact (hsh'.trans (by rw [hpair, ← hshift0])).trans (by rw [hj'_eq])
        exact eq_of_add_image_eq (by rw [hf0_eq jbit]; exact (twoRadiiH0_finite n).image _)
          (inducedCompVerts_nonempty (G := SimpleGraph.intLatticeGraph n) S (f₀ jbit)) hsh0'
      · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp ht1
        let a' : Fin (n - 1) → ℤ := fun r ↦ (if j' = 0 then 0 else δ₀) r + z' ⟨r.1, by omega⟩ / 3
        let k' : ℤ := 0 + z' ⟨n - 1, by omega⟩ / 3
        have hsh' : (· + z') '' inducedCompVerts S (f₁ j') =
            inducedCompVerts S (C (.inr (a', k'))) := by
          rw [hf1_eq j', hcomp, twoRadiiPieceVerts_inr]
          exact (twoRadiiLattice_shift hn hvt' (if j' = 0 then 0 else δ₀) 0).2
        have hv' : v ∈ truncSphere (inducedCompVerts S (C (.inr (a', k')))) (n - 2) := by
          rw [← hsh', truncSphere_add]; exact ⟨t', hj', by simp [z']⟩
        have hidx_eq : Sum.inr (a', k') = idx := hinj
          ((congrArg Prod.snd (hpuniq ⟨1, C (.inr (a', k'))⟩
            ⟨⟨twoRadiiType1Vert n a' k', by
              rw [hcomp, twoRadiiPieceVerts_inr, twoRadiiH1_def]; simp⟩,
              hv'⟩)).trans hidx)
        have ha'_eq : (fun r : Fin (n - 1) ↦
            (if j' = 0 then 0 else δ₀) r + z' ⟨r.1, by omega⟩ / 3) = a := by
          dsimp only [a]; rw [← hidx_eq]; rfl
        have hj'_eq : j' = jbit := twoRadii_base_bit_eq hn rfl hvt' j' a ha'_eq
        have hpair : (a', k') = (a, k) := by
          dsimp only [a, k]; rw [← hidx_eq]; rfl
        have hsh1' : (· + z') '' inducedCompVerts S (f₁ jbit) =
            (· + z) '' inducedCompVerts S (f₁ jbit) := by
          rw [← hj'_eq]; exact (hsh'.trans (by rw [hpair, ← hshift1])).trans (by rw [hj'_eq])
        exact eq_of_add_image_eq (by rw [hf1_eq jbit]; exact Set.finite_singleton _)
          (by rw [hf1_eq jbit]; exact Set.singleton_nonempty _) hsh1'
    exact (show v - z = t' from by dsimp only [z'] at hz'_eq; rw [← hz'_eq, sub_sub_cancel]).symm

private lemma twoRadiiS_isPeriodic {n : ℕ} (hn : 3 ≤ n) :
    IsPeriodic n (fun i : Fin n ↦ if i.1 < n - 1 then 6 else 3) (twoRadiiS n) ∧
    IsPeriodic n (fun _ ↦ 6) (twoRadiiS n) := by
  have hL_inv : ∀ v ∈ twoRadiiS n, ∀ z ∈ twoRadiiLattice n, v + z ∈ twoRadiiS n := by
    intro v hv z hz; rw [twoRadiiS_eq_iUnion] at hv ⊢
    obtain ⟨idx, hvP⟩ := Set.mem_iUnion.mp hv
    rcases idx with ⟨a, k⟩ | ⟨a, k⟩
    · refine Set.mem_iUnion.mpr
        ⟨.inl (fun j ↦ a j + z ⟨j.1, by omega⟩ / 3, k + z ⟨n - 1, by omega⟩ / 3), ?_⟩
      rw [twoRadiiPieceVerts_inl, ← (twoRadiiLattice_shift hn hz a k).1]; exact ⟨v, hvP, rfl⟩
    · refine Set.mem_iUnion.mpr
        ⟨.inr (fun j ↦ a j + z ⟨j.1, by omega⟩ / 3, k + z ⟨n - 1, by omega⟩ / 3), ?_⟩
      rw [twoRadiiPieceVerts_inr, ← (twoRadiiLattice_shift hn hz a k).2]; exact ⟨v, hvP, rfl⟩
  have hax : ∀ (i : Fin n) (c : ℤ), (3 : ℤ) ∣ c → (i.1 < n - 1 → (2 : ℤ) ∣ c / 3) →
      Combinatorics.Grid.intAxisPoint n i c ∈ twoRadiiLattice n := fun i c hc3 hc2 ↦ by
    refine ⟨fun r ↦ ?_, ?_⟩
    · by_cases hr : r = i
      · subst hr; simpa only [Combinatorics.Grid.intAxisPoint_apply_self] using hc3
      · simp [hr]
    · by_cases hi : i.1 < n - 1
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · split_ifs with hjn
          · have hi_eq : (⟨(⟨i.1, hi⟩ : Fin (n - 1)).1, hjn⟩ : Fin n) = i := Fin.ext rfl
            rw [hi_eq, Combinatorics.Grid.intAxisPoint_apply_self]; exact hc2 hi
          · exfalso; exact hjn (by dsimp only; omega)
        · intro j _ hj; split_ifs with hjn
          · have hne : (⟨j.1, hjn⟩ : Fin n) ≠ i := fun h ↦
              hj (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
            simp [hne]
          · rfl
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero fun j _ ↦ by
          split_ifs with hjn
          · have hne : (⟨j.1, hjn⟩ : Fin n) ≠ i := fun h ↦
              hi (by have := congrArg Fin.val h; dsimp at this; omega)
            simp [hne]
          · rfl]
        exact dvd_zero 2
  refine ⟨⟨fun i ↦ by dsimp only; split_ifs <;> decide, fun v hv i ↦ ?_⟩,
    ⟨fun _ ↦ by dsimp only; decide, fun v hv i ↦ ?_⟩⟩
  · have hmem : Combinatorics.Grid.intAxisPoint n i
        ((if i.1 < n - 1 then 6 else 3 : ℕ) : ℤ) ∈ twoRadiiLattice n :=
      hax i _ (by split_ifs <;> decide) (fun h ↦ by simp [h])
    exact ⟨hL_inv v hv _ hmem,
      by simpa [sub_eq_add_neg] using hL_inv v hv _ ((twoRadiiLattice n).neg_mem hmem)⟩
  · have hmem : Combinatorics.Grid.intAxisPoint n i (6 : ℤ) ∈ twoRadiiLattice n :=
      hax i 6 (by decide) (fun _ ↦ by decide)
    exact ⟨hL_inv v hv _ hmem,
      by simpa [sub_eq_add_neg] using hL_inv v hv _ ((twoRadiiLattice n).neg_mem hmem)⟩

/-- For every $n \ge 3$, `twoRadiiS n` is a lattice $(1, n - 2)$-PTMC$[Q_{n-1}^2, Q_0^2; 2, 2]$ in
$\Lambda_n$, periodic with coordinate periods $(6, \dots, 6, 3)$ (and $6$ in all directions), with
minimum $\ell_1$-distance $3$ between distinct connected components of $[S]$. -/
theorem t4 {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (SimpleGraph.hypercubeGraph (n - 1) ≃g
      (SimpleGraph.intLatticeGraph n).induce (twoRadiiH0 n)) ∧
    Nonempty (SimpleGraph.hypercubeGraph 0 ≃g
      (SimpleGraph.intLatticeGraph n).induce (twoRadiiH1 n)) ∧
    IsLatticeTwoRadiiPTMC n 1 (n - 2) 2 2 (twoRadiiH0 n) (twoRadiiH1 n) (twoRadiiS n) ∧
    IsPeriodic n (fun i : Fin n ↦ if i.1 < n - 1 then 6 else 3) (twoRadiiS n) ∧
    IsPeriodic n (fun _ ↦ 6) (twoRadiiS n) ∧
    (∀ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce (twoRadiiS n)).ConnectedComponent,
      C₁ ≠ C₂ → ∀ u ∈ inducedCompVerts (twoRadiiS n) C₁,
      ∀ v ∈ inducedCompVerts (twoRadiiS n) C₂, 3 ≤ Combinatorics.Grid.intL1Dist u v) := by
  refine ⟨hypercubeIsoTwoRadiiH0 (by omega), hypercubeZeroIsoTwoRadiiH1 n,
    twoRadiiS_isLatticeTwoRadiiPTMC hn, (twoRadiiS_isPeriodic hn).1, (twoRadiiS_isPeriodic hn).2,
    fun C₁ C₂ hne u hu v hv ↦ ?_⟩
  have hconn := twoRadiiPieceVerts_connected (by omega : 1 ≤ n)
  have hdist := twoRadiiPieceVerts_dist_ge_three hn
  have hsurj := pieceComp_surjective (twoRadiiS_eq_iUnion n) hconn (twoRadiiPieceVerts_nonempty n)
    hdist
  have hcomp := inducedCompVerts_pieceComp (twoRadiiS_eq_iUnion n) hconn
    (twoRadiiPieceVerts_nonempty n) hdist
  obtain ⟨idx₁, rfl⟩ := hsurj C₁; obtain ⟨idx₂, rfl⟩ := hsurj C₂
  rw [hcomp] at hu hv; exact hdist (fun hEq ↦ hne (congrArg _ hEq)) u hu v hv

/-- In dimension $n = 3$, `twoRadiiS 3` is a $(6, 6, 3)$-periodic lattice
$1$-PTMC$[Q_2^2, Q_0^2; 2, 2]$ (and in particular a PDS of $\Lambda_3$) with minimum
$\ell_1$-distance $3$ between distinct components and an explicit distance-$3$ witness pair. -/
theorem t3 :
    Nonempty (SimpleGraph.hypercubeGraph 2 ≃g
      (SimpleGraph.intLatticeGraph 3).induce (twoRadiiH0 3)) ∧
    Nonempty (SimpleGraph.hypercubeGraph 0 ≃g
      (SimpleGraph.intLatticeGraph 3).induce (twoRadiiH1 3)) ∧
    IsLatticeTwoRadiiPTMC 3 1 1 2 2 (twoRadiiH0 3) (twoRadiiH1 3) (twoRadiiS 3) ∧
    IsPDS (SimpleGraph.intLatticeGraph 3) (twoRadiiS 3) ∧
    IsPeriodic 3 (fun i : Fin 3 ↦ if i.1 < 2 then 6 else 3) (twoRadiiS 3) ∧
    (∀ C₁ C₂ : ((SimpleGraph.intLatticeGraph 3).induce (twoRadiiS 3)).ConnectedComponent,
      C₁ ≠ C₂ → ∀ u ∈ inducedCompVerts (twoRadiiS 3) C₁,
      ∀ v ∈ inducedCompVerts (twoRadiiS 3) C₂, 3 ≤ Combinatorics.Grid.intL1Dist u v) ∧
    (∃ C₁ C₂ : ((SimpleGraph.intLatticeGraph 3).induce (twoRadiiS 3)).ConnectedComponent,
      ∃ u ∈ inducedCompVerts (twoRadiiS 3) C₁, ∃ v ∈ inducedCompVerts (twoRadiiS 3) C₂,
      C₁ ≠ C₂ ∧ Combinatorics.Grid.intL1Dist u v = 3) := by
  obtain ⟨e0, e1, hlat, hper63, -, hge⟩ := t4 (by decide : 3 ≤ 3)
  have hPDS := isTwoRadiiPTMC_one_one_imp_isPDS hlat.isTwoRadiiPTMC
  let C := pieceComp (twoRadiiS 3) (twoRadiiPieceVerts 3) (twoRadiiS_eq_iUnion 3)
    (twoRadiiPieceVerts_nonempty 3)
  have hconn := twoRadiiPieceVerts_connected (by decide : 1 ≤ 3)
  have hdist := twoRadiiPieceVerts_dist_ge_three (by decide : 3 ≤ 3)
  have hcomp := inducedCompVerts_pieceComp (twoRadiiS_eq_iUnion 3) hconn
    (twoRadiiPieceVerts_nonempty 3) hdist
  have hinj := pieceComp_injective (twoRadiiS_eq_iUnion 3) hconn
    (twoRadiiPieceVerts_nonempty 3) hdist
  let u : Fin 3 → ℤ := ![1, 1, 1]; let v : Fin 3 → ℤ := 0
  have hu : u ∈ inducedCompVerts (twoRadiiS 3) (C (.inl (0, 0))) := by
    rw [hcomp, twoRadiiPieceVerts_inl, mem_twoRadiiType0Set_iff (by decide)]
    intro i; fin_cases i <;>
      simp [u, twoRadiiBoxLo_lt, twoRadiiBoxLo_last, twoRadiiBoxHi_lt, twoRadiiBoxHi_last,
        twoRadiiLastParity_def]
  have hv : v ∈ inducedCompVerts (twoRadiiS 3) (C (.inr (0, 0))) := by
    rw [hcomp, twoRadiiPieceVerts_inr, Set.mem_singleton_iff]
    ext i; fin_cases i <;> simp [v, twoRadiiType1Vert_lt, twoRadiiType1Vert_last]
  have hne : C (.inl (0, 0)) ≠ C (.inr (0, 0)) := fun hEq ↦ by cases hinj hEq
  have hd3 : Combinatorics.Grid.intL1Dist u v = 3 := by
    rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Fin.sum_univ_three]
    simp [u, v]
  exact ⟨e0, e1, hlat, hPDS, hper63, hge, C (.inl (0, 0)), C (.inr (0, 0)), u, hu, v, hv, hne, hd3⟩

/-- Every component of `[twoRadiiS n]` ($n \ge 3$) is a translate of `twoRadiiH0 n` or
`twoRadiiH1 n`, and has coordinate width at most `1` (and `0` in the last coordinate). -/
lemma twoRadiiS_comp_translate_and_width {n : ℕ} (hn : 3 ≤ n)
    (C : ((SimpleGraph.intLatticeGraph n).induce (twoRadiiS n)).ConnectedComponent) :
    (∃ (i : Fin 2) (z : Fin n → ℤ),
      inducedCompVerts (twoRadiiS n) C =
        (· + z) '' (if i = 0 then twoRadiiH0 n else twoRadiiH1 n)) ∧
    (∀ u ∈ inducedCompVerts (twoRadiiS n) C, ∀ v ∈ inducedCompVerts (twoRadiiS n) C,
      ∀ j : Fin n, (u j - v j).natAbs ≤ if j.1 < n - 1 then 1 else 0) := by
  have hconn := twoRadiiPieceVerts_connected (by omega : 1 ≤ n)
  have hdist := twoRadiiPieceVerts_dist_ge_three hn
  obtain ⟨idx, rfl⟩ := pieceComp_surjective (twoRadiiS_eq_iUnion n) hconn
    (twoRadiiPieceVerts_nonempty n) hdist C
  rw [inducedCompVerts_pieceComp (twoRadiiS_eq_iUnion n) hconn
    (twoRadiiPieceVerts_nonempty n) hdist]
  rcases idx with ⟨a, k⟩ | ⟨a, k⟩
  · refine ⟨⟨0, twoRadiiType0Shift n a k, rfl⟩, fun u hu v hv j ↦ ?_⟩
    rw [twoRadiiPieceVerts_inl, mem_twoRadiiType0Set_iff (by omega)] at hu hv
    have huj := hu j; have hvj := hv j
    by_cases hj : j.1 < n - 1
    · rw [twoRadiiBoxLo_lt hj, twoRadiiBoxHi_lt hj] at huj hvj; simp [hj]; omega
    · rw [twoRadiiBoxLo_last hj, twoRadiiBoxHi_last hj] at huj hvj; simp [hj]; omega
  · refine ⟨⟨1, twoRadiiType1Vert n a k, by simp [twoRadiiH1_def]⟩, fun u hu v hv j ↦ ?_⟩
    rw [twoRadiiPieceVerts_inr, Set.mem_singleton_iff] at hu hv; subst hu; subst hv; simp

/-- For `n ≥ 3`, the induced graphs on `twoRadiiH0 n` and `twoRadiiH1 n` are non-isomorphic. -/
lemma not_nonempty_iso_twoRadiiH0_twoRadiiH1 {n : ℕ} (hn : 3 ≤ n) :
    ¬ Nonempty ((SimpleGraph.intLatticeGraph n).induce (twoRadiiH0 n) ≃g
      (SimpleGraph.intLatticeGraph n).induce (twoRadiiH1 n)) := by
  rintro ⟨e⟩
  have hnontriv : (twoRadiiH0 n).Nontrivial := by
    simpa using twoRadiiH0_nontriv (by omega : 2 ≤ n) 0
  obtain ⟨x, hx, y, hy, hxy⟩ := hnontriv
  have hsub : Subsingleton ↑(twoRadiiH1 n) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((Set.mem_singleton_iff.mp ha).trans
      (Set.mem_singleton_iff.mp hb).symm)⟩
  have heq : (⟨x, hx⟩ : twoRadiiH0 n) = ⟨y, hy⟩ :=
    e.injective (@Subsingleton.elim _ hsub (e ⟨x, hx⟩) (e ⟨y, hy⟩))
  exact hxy (congrArg Subtype.val heq)

end TheoremsT3T4

end Papers.arxiv_2107_13615
