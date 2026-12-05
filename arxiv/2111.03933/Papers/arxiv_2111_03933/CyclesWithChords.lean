module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.StrongPacking

import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence

/-!
# Strong Packability of Cycles with Chords and Theorem 4

Formalizes Section 4.2 (`Θ₁`, `Θ₂`, `Θ₃`, `Θ₄`) and Section 4.3 (Theorem 4, `thm:CyclesWithChords`)
of Cranston, Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*,
`arXiv:2111.03933`) under standard Lean axioms:
- Strong packability of `Θ₁`, `Θ₂`, `Θ₃`, and `Θ₄`: `isStronglyPackable_theta1`,
  `isStronglyPackable_theta2`, `isStronglyPackable_theta3`, `isStronglyPackable_theta4`.
- Convex packability of `C_3`: `isConvexPackable_convexCycle_three` via Bose's Steiner triple
  systems (`SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three`).
- **Theorem 4 (`thm:CyclesWithChords`)**: `cycles_with_chords_convex_packable_iff`.
-/

public section

namespace Papers.arxiv_2111_03933

open Filter Topology

/-! ### Section 4.2 (part 2): Strong Packability of `Θ₁`, `Θ₂`, `Θ₃`, and `Θ₄` -/

section ThetaStrongPacking

private lemma adj_theta1_iff (u v : Fin 4) :
    theta1.Adj u v ↔ AdjOfList [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] u v := by
  change (convexCycle 4 ⊔ SimpleGraph.fromEdgeSet (theta1Chords : Set (Sym2 (Fin 4)))).Adj u v ↔ _
  simp only [adjOfList_iff, SimpleGraph.sup_adj, convexCycle_adj_iff, isExtremalPair_iff,
    SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; revert u v; decide

private lemma adj_theta2_iff (u v : Fin 5) :
    theta2.Adj u v ↔ AdjOfList [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2), (0, 3)] u v := by
  change (convexCycle 5 ⊔ SimpleGraph.fromEdgeSet (theta2Chords : Set (Sym2 (Fin 5)))).Adj u v ↔ _
  simp only [adjOfList_iff, SimpleGraph.sup_adj, convexCycle_adj_iff, isExtremalPair_iff,
    SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; revert u v; decide

private lemma adj_theta3_iff (u v : Fin 6) :
    theta3.Adj u v ↔
      AdjOfList [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 2), (2, 5), (3, 5)] u v := by
  change (convexCycle 6 ⊔ SimpleGraph.fromEdgeSet (theta3Chords : Set (Sym2 (Fin 6)))).Adj u v ↔ _
  simp only [adjOfList_iff, SimpleGraph.sup_adj, convexCycle_adj_iff, isExtremalPair_iff,
    SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; revert u v; decide

private lemma adj_theta4_iff (u v : Fin 6) :
    theta4.Adj u v ↔
      AdjOfList [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 2), (0, 3), (0, 4)] u v := by
  change (convexCycle 6 ⊔ SimpleGraph.fromEdgeSet (theta4Chords : Set (Sym2 (Fin 6)))).Adj u v ↔ _
  simp only [adjOfList_iff, SimpleGraph.sup_adj, convexCycle_adj_iff, isExtremalPair_iff,
    SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]; revert u v; decide

private def theta1Elem (n : ℕ) (k : Fin 2) (i : ℕ) (p : Fin 5) : ℕ :=
  let z := n / 20; let r := n % 20
  match k, p with
  | 0, 0 => 2 * i
  | 0, 1 => 3 * z - i
  | 0, 2 => 3 * z + i
  | 0, 3 => 7 * z + i + r
  | 0, 4 => 10 * z - 2 * i
  | 1, 0 => 2 * i + 1
  | 1, 1 => 6 * z - i
  | 1, 2 => 6 * z + i + 1
  | 1, 3 => 4 * z + i + r
  | 1, 4 => 10 * z - 2 * i - 1

private def theta1Set (n : ℕ) (idx : Fin 2 × ℕ) : Finset ℕ :=
  Finset.univ.image (theta1Elem n idx.1 idx.2)

private def theta1Band : Fin 2 → Fin 5 → Fin 8
  | 0, 0 => 0
  | 1, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 3 => 3
  | 1, 1 => 4
  | 1, 2 => 5
  | 0, 3 => 6
  | 0, 4 => 7
  | 1, 4 => 7

private def theta1BandLo (z : ℕ) : Fin 8 → ℕ
  | 0 => 50
  | 1 => 2 * z + 25
  | 2 => 3 * z + 25
  | 3 => 4 * z + 25
  | 4 => 5 * z + 25
  | 5 => 6 * z + 26
  | 6 => 7 * z + 25
  | 7 => 8 * z + 49

private def theta1BandHi (z : ℕ) : Fin 8 → ℕ
  | 0 => 2 * z - 49
  | 1 => 3 * z - 25
  | 2 => 4 * z - 25
  | 3 => 5 * z - 6
  | 4 => 6 * z - 25
  | 5 => 7 * z - 24
  | 6 => 8 * z - 6
  | 7 => 10 * z - 50

private lemma theta1Elem_in_band {n i : ℕ} (hz : 61 ≤ n / 20) (hi : 25 ≤ i ∧ i ≤ n / 20 - 25)
    (k : Fin 2) (p : Fin 5) :
    theta1BandLo (n / 20) (theta1Band k p) ≤ theta1Elem n k i p ∧
    theta1Elem n k i p ≤ theta1BandHi (n / 20) (theta1Band k p) := by
  have hr := Nat.mod_lt n (by decide : 0 < 20)
  dsimp only [theta1Elem]
  fin_cases k <;> fin_cases p <;> dsimp [theta1Band, theta1BandLo, theta1BandHi] <;> omega

private lemma theta1Band_strict {z : ℕ} (hz : 61 ≤ z) {b₁ b₂ : Fin 8} (hlt : b₁ < b₂) :
    theta1BandHi z b₁ < theta1BandLo z b₂ := by
  have hle : ∀ b : Fin 8, theta1BandLo z b ≤ theta1BandHi z b := fun b ↦ by
    fin_cases b <;> dsimp [theta1BandLo, theta1BandHi] <;> omega
  have hstep : ∀ b : Fin 7, theta1BandHi z b.castSucc < theta1BandLo z b.succ := fun b ↦ by
    fin_cases b <;> dsimp [theta1BandLo, theta1BandHi] <;> omega
  have hchain : ∀ d a (ha : a + d < 8), 0 < d →
      theta1BandHi z ⟨a, by omega⟩ < theta1BandLo z ⟨a + d, ha⟩ := by
    intro d; induction d with
    | zero => intro _ _ h0; omega
    | succ d ih =>
      intro a ha _
      by_cases hd0 : d = 0
      · subst hd0; exact hstep ⟨a, by omega⟩
      · exact lt_of_le_of_lt (le_of_lt (ih a (by omega) (by omega)))
          (lt_of_le_of_lt (hle ⟨a + d, by omega⟩) (hstep ⟨a + d, by omega⟩))
  have hd : b₁.val + (b₂.val - b₁.val) < 8 := by omega
  have hb2 : (⟨b₁.val + (b₂.val - b₁.val), hd⟩ : Fin 8) = b₂ := Fin.ext (by dsimp only; omega)
  simpa [hb2] using hchain (b₂.val - b₁.val) b₁.val hd (by omega)

private lemma theta1Elem_inj {n i₁ i₂ : ℕ} (hz : 61 ≤ n / 20)
    (hi₁ : 25 ≤ i₁ ∧ i₁ ≤ n / 20 - 25) (hi₂ : 25 ≤ i₂ ∧ i₂ ≤ n / 20 - 25)
    {k₁ k₂ : Fin 2} {p₁ p₂ : Fin 5}
    (heq : theta1Elem n k₁ i₁ p₁ = theta1Elem n k₂ i₂ p₂) :
    k₁ = k₂ ∧ i₁ = i₂ ∧ p₁ = p₂ := by
  have hband : theta1Band k₁ p₁ = theta1Band k₂ p₂ := by
    by_contra hne
    have h1 := theta1Elem_in_band hz hi₁ k₁ p₁
    have h2 := theta1Elem_in_band hz hi₂ k₂ p₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := theta1Band_strict hz hlt; omega
    · have := theta1Band_strict hz hgt; omega
  have hp : p₁ = p₂ := by
    have haux : ∀ a₁ a₂ : Fin 2, ∀ b₁ b₂ : Fin 5,
        theta1Band a₁ b₁ = theta1Band a₂ b₂ → b₁ = b₂ := by decide
    exact haux k₁ k₂ p₁ p₂ hband
  subst hp
  have hk : k₁ = k₂ := by
    by_contra hkne
    have hpar : ∀ a₁ a₂ : Fin 2, ∀ b : Fin 5,
        a₁ ≠ a₂ → theta1Band a₁ b = theta1Band a₂ b → (b = 0 ∨ b = 4) := by decide
    have h04 := hpar k₁ k₂ p₁ hkne hband
    have hmod : theta1Elem n k₁ i₁ p₁ % 2 = theta1Elem n k₂ i₂ p₁ % 2 := by rw [heq]
    rcases h04 with rfl | rfl <;> fin_cases k₁ <;> fin_cases k₂ <;>
      first | exact absurd rfl hkne | (dsimp [theta1Elem] at hmod; omega)
  subst hk
  refine ⟨rfl, ?_, rfl⟩
  fin_cases k₁ <;> fin_cases p₁ <;> dsimp [theta1Elem] at heq <;> omega

private lemma exists_theta1_copy {n a1 a2 a3 a4 : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hsum : a1 + a2 + a3 + a4 = n)
    (h12 : a1 + a2 ≤ n / 2) (ha3_half : a3 ≤ n / 2) (ha4_half : a4 ≤ n / 2)
    (hnd : ([a1, a2, a3, a4, a1 + a2] : List ℕ).Nodup) :
    (∃ c : CGGCopy theta1 n, c.lengthSet = {a1, a2, a3, a4, a1 + a2}) ∧
      ({a1, a2, a3, a4, a1 + a2} : Finset ℕ).card = 5 := by
  let v : Fin 4 → ℕ
    | 0 => 0 | 1 => a1 | 2 => a1 + a2 | 3 => a1 + a2 + a3
  have hv_mono : StrictMono v := strictMono_fin
    (fun i hi ↦ by rcases i with _ | _ | _ | _ <;> first | omega | (dsimp [v]; omega))
  have hv_lt : ∀ j, v j < n := fun j ↦ by fin_cases j <;> simp only [v] <;> omega
  let L : List ℕ := [a1, a2, a3, a4, a1 + a2]
  refine exists_cggCopy_of_list _ adj_theta1_iff v hv_lt
    (isCyclicCw_of_strictMono hv_mono hv_lt) L _
    (by dsimp only [L]; ext u; simp) hnd ?_
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  all_goals simp only [v]; first
    | rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega
    | rw [cyclicLen_comm, cyclicLen_of_sub_gt_half _ _ ⟨by omega, by omega⟩]; omega

private lemma theta1Set_realizable {n : ℕ} (hn : 20 * (60 + 1) ≤ n) {idx : Fin 2 × ℕ}
    (hidx : idx ∈ (Finset.univ : Finset (Fin 2)) ×ˢ Finset.Icc 25 (n / 20 - 25)) :
    (∃ c : CGGCopy theta1 n, c.lengthSet = theta1Set n idx) ∧ (theta1Set n idx).card = 5 := by
  rcases idx with ⟨k, i⟩
  rw [Finset.mem_product, Finset.mem_Icc] at hidx
  have hi := hidx.2
  have hz : 61 ≤ n / 20 := by omega
  have h20 := Nat.div_add_mod n 20; have hr := Nat.mod_lt n (by decide : 0 < 20)
  set a1 := theta1Elem n k i 0; set a2 := theta1Elem n k i 1; set c := theta1Elem n k i 2
  set a4 := theta1Elem n k i 3; set a3 := theta1Elem n k i 4
  have hc_eq : a1 + a2 = c := by
    fin_cases k <;> dsimp only [a1, a2, c, theta1Elem] <;> omega
  have hset : theta1Set n (k, i) = {a1, a2, a3, a4, a1 + a2} := by
    rw [hc_eq]
    have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    dsimp only [theta1Set]; rw [huniv]; simp only [Finset.image_insert, Finset.image_singleton]
    change {a1, a2, c, a4, a3} = {a1, a2, a3, a4, c}
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hnd_fn : ([0, 1, 4, 3, 2] : List (Fin 5)).Nodup := by decide
  have hnd : ([a1, a2, a3, a4, a1 + a2] : List ℕ).Nodup := by
    rw [hc_eq]
    change (([0, 1, 4, 3, 2] : List (Fin 5)).map (theta1Elem n k i)).Nodup
    exact (List.nodup_map_iff_inj_on hnd_fn).mpr
      (fun p₁ _ p₂ _ hp ↦ (theta1Elem_inj hz hi hi hp).2.2)
  rw [hset]
  fin_cases k <;> dsimp only [a1, a2, a3, a4, theta1Elem] at * <;>
    exact exists_theta1_copy (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hnd

/-- `Θ₁` (`theta1`) is strongly packable. -/
theorem isStronglyPackable_theta1 : IsStronglyPackable theta1 := by
  let D1 : ℕ → Finset (Fin 2 × ℕ) :=
    fun n ↦ (Finset.univ : Finset (Fin 2)) ×ˢ Finset.Icc 25 (n / 20 - 25)
  refine isStronglyPackable_of_two_families 5 20 2 60 cggEdgeCount_theta1
    (by omega) (by decide) (by decide) D1 theta1Set
    (fun _ ↦ (∅ : Finset Unit)) (fun _ _ ↦ ∅)
    (fun _ hn _ hidx ↦ theta1Set_realizable hn hidx)
    (fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun n hn idx₁ h1 idx₂ h2 hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases idx₁ with ⟨k₁, i₁⟩; rcases idx₂ with ⟨k₂, i₂⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at h1 h2
      dsimp only at h1 h2
      dsimp only [theta1Set] at hu₁ hu₂; rw [Finset.mem_image] at hu₁ hu₂
      rcases hu₁ with ⟨p₁, _, rfl⟩; rcases hu₂ with ⟨p₂, _, heq⟩
      have hz : 61 ≤ n / 20 := by omega
      obtain ⟨rfl, rfl, _⟩ := theta1Elem_inj hz h1.2 h2.2 heq.symm
      exact hne rfl)
    (fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun _ _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun n hn ↦ by
      dsimp only [D1]
      rw [Finset.card_empty, add_zero, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        Nat.card_Icc]
      omega)

private def theta2Row (rem : Fin 14) (k : Fin 4) : ℕ × ℕ × ℕ × ℕ :=
  match rem.val, k.val with
  | 0, 0 => (15, 20, 33, 30)   | 0, 1 => (8, 13, 40, 37)
  | 0, 2 => (16, 12, 55, 29)   | 0, _ => (5, 9, 36, 34)
  | 1, 0 => (3, 26, 47, 41)    | 1, 1 => (6, 9, 36, 38)
  | 1, 2 => (5, 27, 51, 34)    | 1, _ => (8, 10, 40, 31)
  | 2, 0 => (3, 27, 47, 38)    | 2, 1 => (4, 12, 34, 37)
  | 2, 2 => (5, 24, 54, 32)    | 2, _ => (6, 9, 41, 31)
  | 3, 0 => (15, 11, 55, 32)   | 3, 1 => (2, 10, 37, 36)
  | 3, 2 => (18, 13, 52, 30)   | 3, _ => (8, 9, 39, 29)
  | 4, 0 => (17, 20, 52, 36)   | 4, 1 => (11, 12, 41, 33)
  | 4, 2 => (19, 13, 34, 31)   | 4, _ => (8, 10, 40, 39)
  | 5, 0 => (1, 18, 53, 37)    | 5, 1 => (2, 3, 40, 36)
  | 5, 2 => (8, 26, 43, 32)    | 5, _ => (9, 11, 30, 31)
  | 6, 0 => (1, 2, 50, 40)     | 6, 1 => (4, 13, 39, 37)
  | 6, 2 => (8, 26, 41, 32)    | 6, _ => (9, 11, 29, 30)
  | 7, 0 => (15, 20, 33, 30)   | 7, 1 => (8, 13, 40, 37)
  | 7, 2 => (16, 12, 55, 29)   | 7, _ => (5, 9, 36, 34)
  | 8, 0 => (15, 24, 47, 31)   | 8, 1 => (12, 13, 30, 34)
  | 8, 2 => (16, 6, 38, 29)    | 8, _ => (3, 5, 40, 41)
  | 9, 0 => (2, 20, 52, 41)    | 9, 1 => (3, 5, 39, 40)
  | 9, 2 => (10, 27, 47, 31)   | 9, _ => (11, 12, 34, 30)
  | 10, 0 => (1, 23, 39, 36)   | 10, 1 => (4, 6, 31, 30)
  | 10, 2 => (16, 17, 51, 29)  | 10, _ => (8, 11, 34, 32)
  | 11, 0 => (15, 10, 54, 32)  | 11, 1 => (5, 6, 41, 31)
  | 11, 2 => (17, 13, 52, 29)  | 11, _ => (4, 12, 34, 33)
  | 12, 0 => (1, 25, 46, 37)   | 12, 1 => (2, 10, 33, 36)
  | 12, 2 => (4, 23, 52, 30)   | 12, _ => (5, 8, 39, 29)
  | _, 0 => (1, 23, 50, 33)    | _, 1 => (4, 6, 39, 30)
  | _, 2 => (2, 25, 43, 37)    | _, _ => (5, 8, 32, 34)

private lemma theta2Row_bounds (rem : Fin 14) (k : Fin 4) :
    let q := theta2Row rem k
    q.1 ≤ 27 ∧ q.2.1 ≤ 27 ∧ 28 ≤ q.2.2.1 ∧ q.2.2.1 ≤ 55 ∧ 28 ≤ q.2.2.2 ∧ q.2.2.2 ≤ 55 := by
  fin_cases rem <;> fin_cases k <;> decide

private def theta2Elem (n : ℕ) (k : Fin 4) (i : ℕ) (p : Fin 7) : ℕ :=
  let z := n / 56; let r := n % 56
  let q := theta2Row ⟨n % 14, Nat.mod_lt n (by decide)⟩ k
  match p with
  | 0 => 14 * i + q.1
  | 1 => 14 * i + q.2.1
  | 2 => 28 * z - 14 * i + q.2.2.1
  | 3 => 28 * z - 14 * i + q.2.2.2
  | 4 => 28 * z - 28 * i + (q.2.2.1 - q.1)
  | 5 => 28 * z - 28 * i + (q.2.2.2 - q.2.1)
  | 6 => 28 * i + r - (q.2.2.1 + q.2.2.2)

private def theta2Set (n : ℕ) (idx : Fin 4 × ℕ) : Finset ℕ :=
  Finset.univ.image (theta2Elem n idx.1 idx.2)

private def theta2Mod14Rem (rem : Fin 14) (k : Fin 4) (p : Fin 7) : ℕ :=
  let q := theta2Row rem k
  match p with
  | 0 => q.1 % 14
  | 1 => q.2.1 % 14
  | 2 => q.2.2.1 % 14
  | 3 => q.2.2.2 % 14
  | 4 => (q.2.2.1 - q.1) % 14
  | 5 => (q.2.2.2 - q.2.1) % 14
  | 6 => (112 + rem.val - (q.2.2.1 + q.2.2.2)) % 14

private def theta2Mod28 (r28 : Fin 28) (k : Fin 4) (p : Fin 7) : ℕ :=
  let q := theta2Row ⟨r28.val % 14, Nat.mod_lt _ (by decide)⟩ k
  match p with
  | 0 => q.1 % 28
  | 1 => q.2.1 % 28
  | 2 => q.2.2.1 % 28
  | 3 => q.2.2.2 % 28
  | 4 => (q.2.2.1 - q.1) % 28
  | 5 => (q.2.2.2 - q.2.1) % 28
  | 6 => (112 + r28.val - (q.2.2.1 + q.2.2.2)) % 28

private def theta2LoMidPairs : List (Fin 4 × Fin 7) :=
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
   (0, 4), (0, 5), (0, 6), (2, 4), (2, 5), (2, 6)]

private def theta2HiMidPairs : List (Fin 4 × Fin 7) :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3),
   (0, 4), (0, 5), (0, 6), (2, 4), (2, 5), (2, 6)]

private def theta2Mid28Pairs01 : List (Fin 4 × Fin 7) :=
  [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6)]

private def theta2Mid28Pairs23 : List (Fin 4 × Fin 7) :=
  [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)]

private lemma theta2LoMid_injOn (rem : Fin 14) :
    ∀ a ∈ theta2LoMidPairs, ∀ b ∈ theta2LoMidPairs,
      theta2Mod14Rem rem a.1 a.2 = theta2Mod14Rem rem b.1 b.2 → a = b := by
  have hnd : (theta2LoMidPairs.map fun x ↦ theta2Mod14Rem rem x.1 x.2).Nodup := by
    fin_cases rem <;> decide
  exact (List.nodup_map_iff_inj_on (by decide : theta2LoMidPairs.Nodup)).mp hnd

private lemma theta2HiMid_injOn (rem : Fin 14) :
    ∀ a ∈ theta2HiMidPairs, ∀ b ∈ theta2HiMidPairs,
      theta2Mod14Rem rem a.1 a.2 = theta2Mod14Rem rem b.1 b.2 → a = b := by
  have hnd : (theta2HiMidPairs.map fun x ↦ theta2Mod14Rem rem x.1 x.2).Nodup := by
    fin_cases rem <;> decide
  exact (List.nodup_map_iff_inj_on (by decide : theta2HiMidPairs.Nodup)).mp hnd

private lemma theta2Mid14_k1 (rem : Fin 14) :
    ∀ p ∈ ([4, 5, 6] : List (Fin 7)),
      theta2Mod14Rem rem 1 p ∈ ([4, 5, 6] : List (Fin 7)).map (theta2Mod14Rem rem 0) := by
  fin_cases rem <;> decide

private lemma theta2Mid14_k3 (rem : Fin 14) :
    ∀ p ∈ ([4, 5, 6] : List (Fin 7)),
      theta2Mod14Rem rem 3 p ∈ ([4, 5, 6] : List (Fin 7)).map (theta2Mod14Rem rem 2) := by
  fin_cases rem <;> decide

private lemma theta2Mid28_01_injOn (r28 : Fin 28) :
    ∀ a ∈ theta2Mid28Pairs01, ∀ b ∈ theta2Mid28Pairs01,
      theta2Mod28 r28 a.1 a.2 = theta2Mod28 r28 b.1 b.2 → a = b := by
  have hnd : (theta2Mid28Pairs01.map fun x ↦ theta2Mod28 r28 x.1 x.2).Nodup := by
    fin_cases r28 <;> decide
  exact (List.nodup_map_iff_inj_on (by decide : theta2Mid28Pairs01.Nodup)).mp hnd

private lemma theta2Mid28_23_injOn (r28 : Fin 28) :
    ∀ a ∈ theta2Mid28Pairs23, ∀ b ∈ theta2Mid28Pairs23,
      theta2Mod28 r28 a.1 a.2 = theta2Mod28 r28 b.1 b.2 → a = b := by
  have hnd : (theta2Mid28Pairs23.map fun x ↦ theta2Mod28 r28 x.1 x.2).Nodup := by
    fin_cases r28 <;> decide
  exact (List.nodup_map_iff_inj_on (by decide : theta2Mid28Pairs23.Nodup)).mp hnd

private lemma theta2Mid14_norm (rem : Fin 14) (k : Fin 4) {p : Fin 7} (hp : 4 ≤ p.val) :
    ∃ k' : Fin 4, ∃ p' : Fin 7,
      (k' = 0 ∨ k' = 2) ∧ (k = 0 ∨ k = 1 ↔ k' = 0) ∧ 4 ≤ p'.val ∧
      theta2Mod14Rem rem k p = theta2Mod14Rem rem k' p' := by
  have hp_mem : p ∈ ([4, 5, 6] : List (Fin 7)) := by revert p hp; decide
  have hp4_of_mem : ∀ q : Fin 7, q ∈ ([4, 5, 6] : List (Fin 7)) → 4 ≤ q.val := by decide
  fin_cases k
  · exact ⟨0, p, Or.inl rfl, by simp, hp, rfl⟩
  · obtain ⟨p', hp', heq⟩ := List.mem_map.mp (theta2Mid14_k1 rem p hp_mem)
    exact ⟨0, p', Or.inl rfl, by simp, hp4_of_mem p' hp', heq.symm⟩
  · exact ⟨2, p, Or.inr rfl, by simp, hp, rfl⟩
  · obtain ⟨p', hp', heq⟩ := List.mem_map.mp (theta2Mid14_k3 rem p hp_mem)
    exact ⟨2, p', Or.inr rfl, by simp, hp4_of_mem p' hp', heq.symm⟩

private lemma theta2Mod_inj (r28 : Fin 28) (k₁ k₂ : Fin 4) (p₁ p₂ : Fin 7) :
    theta2Mod14Rem ⟨r28.val % 14, Nat.mod_lt _ (by decide)⟩ k₁ p₁ =
      theta2Mod14Rem ⟨r28.val % 14, Nat.mod_lt _ (by decide)⟩ k₂ p₂ →
    ¬ (p₁.val < 2 ∧ 2 ≤ p₂.val ∧ p₂.val < 4) →
    ¬ (p₂.val < 2 ∧ 2 ≤ p₁.val ∧ p₁.val < 4) →
    (4 ≤ p₁.val → 4 ≤ p₂.val → theta2Mod28 r28 k₁ p₁ = theta2Mod28 r28 k₂ p₂) →
    k₁ = k₂ ∧ p₁ = p₂ := by
  intro hm14 h12 h21 hm28
  set rem : Fin 14 := ⟨r28.val % 14, Nat.mod_lt _ (by decide)⟩
  have mem_lo : ∀ (k : Fin 4) {p : Fin 7}, p.val < 2 → (k, p) ∈ theta2LoMidPairs := by decide
  have mem_hi : ∀ (k : Fin 4) {p : Fin 7},
      2 ≤ p.val → p.val < 4 → (k, p) ∈ theta2HiMidPairs := by decide
  have mem_midLo : ∀ {k : Fin 4} {p : Fin 7},
      (k = 0 ∨ k = 2) → 4 ≤ p.val → (k, p) ∈ theta2LoMidPairs := by decide
  have mem_midHi : ∀ {k : Fin 4} {p : Fin 7},
      (k = 0 ∨ k = 2) → 4 ≤ p.val → (k, p) ∈ theta2HiMidPairs := by decide
  have mem_01 : ∀ {k : Fin 4} {p : Fin 7},
      (k = 0 ∨ k = 1) → 4 ≤ p.val → (k, p) ∈ theta2Mid28Pairs01 := by decide
  have mem_23 : ∀ {k : Fin 4} {p : Fin 7},
      (k = 2 ∨ k = 3) → 4 ≤ p.val → (k, p) ∈ theta2Mid28Pairs23 := by decide
  by_cases hp1_lo : p₁.val < 2
  · by_cases hp2_lo : p₂.val < 2
    · exact Prod.ext_iff.mp (theta2LoMid_injOn rem _ (mem_lo k₁ hp1_lo) _ (mem_lo k₂ hp2_lo) hm14)
    · have hp2_4 : 4 ≤ p₂.val := by omega
      obtain ⟨k₂', p₂', hk2', _, hp2'4, heq2⟩ := theta2Mid14_norm rem k₂ hp2_4
      have hpair := theta2LoMid_injOn rem _ (mem_lo k₁ hp1_lo) _ (mem_midLo hk2' hp2'4)
        (hm14.trans heq2)
      have hpeq : p₁.val = p₂'.val := congrArg (fun x ↦ x.2.val) hpair
      omega
  · by_cases hp2_lo : p₂.val < 2
    · have hp1_4 : 4 ≤ p₁.val := by omega
      obtain ⟨k₁', p₁', hk1', _, hp1'4, heq1⟩ := theta2Mid14_norm rem k₁ hp1_4
      have hpair := theta2LoMid_injOn rem _ (mem_midLo hk1' hp1'4) _ (mem_lo k₂ hp2_lo)
        (heq1.symm.trans hm14)
      have hpeq : p₁'.val = p₂.val := congrArg (fun x ↦ x.2.val) hpair
      omega
    · by_cases hp1_hi : p₁.val < 4
      · by_cases hp2_hi : p₂.val < 4
        · exact Prod.ext_iff.mp (theta2HiMid_injOn rem _ (mem_hi k₁ (by omega) hp1_hi) _
            (mem_hi k₂ (by omega) hp2_hi) hm14)
        · have hp2_4 : 4 ≤ p₂.val := by omega
          obtain ⟨k₂', p₂', hk2', _, hp2'4, heq2⟩ := theta2Mid14_norm rem k₂ hp2_4
          have hpair := theta2HiMid_injOn rem _ (mem_hi k₁ (by omega) hp1_hi) _
            (mem_midHi hk2' hp2'4) (hm14.trans heq2)
          have hpeq : p₁.val = p₂'.val := congrArg (fun x ↦ x.2.val) hpair
          omega
      · have hp1_4 : 4 ≤ p₁.val := by omega
        by_cases hp2_hi : p₂.val < 4
        · obtain ⟨k₁', p₁', hk1', _, hp1'4, heq1⟩ := theta2Mid14_norm rem k₁ hp1_4
          have hpair := theta2HiMid_injOn rem _ (mem_midHi hk1' hp1'4) _
            (mem_hi k₂ (by omega) hp2_hi) (heq1.symm.trans hm14)
          have hpeq : p₁'.val = p₂.val := congrArg (fun x ↦ x.2.val) hpair
          omega
        · have hp2_4 : 4 ≤ p₂.val := by omega
          obtain ⟨k₁', p₁', hk1', hiff1, hp1'4, heq1⟩ := theta2Mid14_norm rem k₁ hp1_4
          obtain ⟨k₂', p₂', hk2', hiff2, hp2'4, heq2⟩ := theta2Mid14_norm rem k₂ hp2_4
          have hpair := theta2LoMid_injOn rem _ (mem_midLo hk1' hp1'4) _
            (mem_midLo hk2' hp2'4) (heq1.symm.trans (hm14.trans heq2))
          have hk_eq : k₁' = k₂' := congrArg Prod.fst hpair
          rcases hk1' with rfl | rfl
          · have hk1_01 : k₁ = 0 ∨ k₁ = 1 := hiff1.mpr rfl
            have hk2_01 : k₂ = 0 ∨ k₂ = 1 := hiff2.mpr hk_eq.symm
            exact Prod.ext_iff.mp (theta2Mid28_01_injOn r28 _ (mem_01 hk1_01 hp1_4) _
              (mem_01 hk2_01 hp2_4) (hm28 hp1_4 hp2_4))
          · have hk1_23 : k₁ = 2 ∨ k₁ = 3 := by fin_cases k₁ <;> simp_all
            have hk2_23 : k₂ = 2 ∨ k₂ = 3 := by fin_cases k₂ <;> simp_all
            exact Prod.ext_iff.mp (theta2Mid28_23_injOn r28 _ (mem_23 hk1_23 hp1_4) _
              (mem_23 hk2_23 hp2_4) (hm28 hp1_4 hp2_4))

private lemma theta2Elem_mod14 {n i : ℕ} (hi : 5 ≤ i ∧ i ≤ n / 56 - 3)
    (k : Fin 4) (p : Fin 7) :
    theta2Elem n k i p % 14 =
      theta2Mod14Rem ⟨n % 14, Nat.mod_lt n (by decide)⟩ k p := by
  have hb := theta2Row_bounds ⟨n % 14, Nat.mod_lt n (by decide)⟩ k
  have h56 := Nat.div_add_mod n 56
  have h14 := Nat.div_add_mod n 14
  have hm56 := Nat.mod_lt n (by decide : 0 < 56)
  have hm14 := Nat.mod_lt n (by decide : 0 < 14)
  dsimp only [theta2Elem, theta2Mod14Rem] at hb ⊢
  fin_cases p <;> dsimp only <;> omega

private lemma theta2Elem_mod28 {n i : ℕ} (hi : 5 ≤ i ∧ i ≤ n / 56 - 3)
    (k : Fin 4) {p : Fin 7} (hp : 4 ≤ p.val) :
    theta2Elem n k i p % 28 = theta2Mod28 ⟨n % 28, Nat.mod_lt n (by decide)⟩ k p := by
  have hb := theta2Row_bounds ⟨n % 14, Nat.mod_lt n (by decide)⟩ k
  have h56 := Nat.div_add_mod n 56
  have h28 := Nat.div_add_mod n 28
  have hm56 := Nat.mod_lt n (by decide : 0 < 56)
  have hm28 := Nat.mod_lt n (by decide : 0 < 28)
  have hrem_eq : (⟨(n % 28) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) =
      ⟨n % 14, Nat.mod_lt n (by decide)⟩ :=
    Fin.ext (Nat.mod_mod_of_dvd n (by decide : 14 ∣ 28))
  dsimp only [theta2Elem, theta2Mod28] at hb ⊢
  rw [hrem_eq]
  fin_cases p <;> simp at hp <;> dsimp only <;> omega

private lemma theta2Elem_half {n i : ℕ} (hn : 56 * 8 ≤ n) (hi : 5 ≤ i ∧ i ≤ n / 56 - 3)
    (k : Fin 4) {p : Fin 7} :
    (p.val < 2 → theta2Elem n k i p < 14 * (n / 56)) ∧
    (2 ≤ p.val ∧ p.val < 4 → 14 * (n / 56) ≤ theta2Elem n k i p) := by
  have hb := theta2Row_bounds ⟨n % 14, Nat.mod_lt n (by decide)⟩ k
  dsimp only [theta2Elem] at hb ⊢
  fin_cases p <;> simp <;> omega

private lemma theta2Elem_inj {n i₁ i₂ : ℕ} (hn : 56 * 8 ≤ n)
    (hi₁ : 5 ≤ i₁ ∧ i₁ ≤ n / 56 - 3) (hi₂ : 5 ≤ i₂ ∧ i₂ ≤ n / 56 - 3)
    {k₁ k₂ : Fin 4} {p₁ p₂ : Fin 7}
    (heq : theta2Elem n k₁ i₁ p₁ = theta2Elem n k₂ i₂ p₂) :
    k₁ = k₂ ∧ i₁ = i₂ ∧ p₁ = p₂ := by
  have hrem_eq : (⟨(n % 28) % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) =
      ⟨n % 14, Nat.mod_lt n (by decide)⟩ :=
    Fin.ext (Nat.mod_mod_of_dvd n (by decide : 14 ∣ 28))
  have hm14 : theta2Mod14Rem ⟨(n % 28) % 14, Nat.mod_lt _ (by decide)⟩ k₁ p₁ =
      theta2Mod14Rem ⟨(n % 28) % 14, Nat.mod_lt _ (by decide)⟩ k₂ p₂ := by
    rw [hrem_eq, ← theta2Elem_mod14 hi₁ k₁ p₁, ← theta2Elem_mod14 hi₂ k₂ p₂, heq]
  have hh₁ := theta2Elem_half hn hi₁ k₁ (p := p₁)
  have hh₂ := theta2Elem_half hn hi₂ k₂ (p := p₂)
  have h12 : ¬ (p₁.val < 2 ∧ 2 ≤ p₂.val ∧ p₂.val < 4) := fun h ↦ by
    have := hh₁.1 h.1; have := hh₂.2 h.2; omega
  have h21 : ¬ (p₂.val < 2 ∧ 2 ≤ p₁.val ∧ p₁.val < 4) := fun h ↦ by
    have := hh₂.1 h.1; have := hh₁.2 h.2; omega
  have hm28 : 4 ≤ p₁.val → 4 ≤ p₂.val →
      theta2Mod28 ⟨n % 28, Nat.mod_lt n (by decide)⟩ k₁ p₁ =
      theta2Mod28 ⟨n % 28, Nat.mod_lt n (by decide)⟩ k₂ p₂ := fun hp1 hp2 ↦ by
    rw [← theta2Elem_mod28 hi₁ k₁ hp1, ← theta2Elem_mod28 hi₂ k₂ hp2, heq]
  obtain ⟨hk, hp⟩ := theta2Mod_inj ⟨n % 28, Nat.mod_lt n (by decide)⟩ k₁ k₂ p₁ p₂
    hm14 h12 h21 hm28
  subst hk; subst hp
  refine ⟨rfl, ?_, rfl⟩
  have hb := theta2Row_bounds ⟨n % 14, Nat.mod_lt n (by decide)⟩ k₁
  dsimp only [theta2Elem] at hb heq
  fin_cases p₁ <;> dsimp only at heq <;> omega

private lemma exists_theta2_copy {n d1 d2 d3 d4 d5 : ℕ}
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3) (hd4 : 1 ≤ d4) (hd5 : 1 ≤ d5)
    (hsum : d1 + d2 + d3 + d4 + d5 = n)
    (h12 : d1 + d2 ≤ n / 2) (hd3_half : d3 ≤ n / 2) (h45 : d4 + d5 ≤ n / 2)
    (hnd : ([d1, d2, d3, d4, d5, d1 + d2, d4 + d5] : List ℕ).Nodup) :
    (∃ c : CGGCopy theta2 n, c.lengthSet = {d1, d2, d3, d4, d5, d1 + d2, d4 + d5}) ∧
      ({d1, d2, d3, d4, d5, d1 + d2, d4 + d5} : Finset ℕ).card = 7 := by
  let v : Fin 5 → ℕ
    | 0 => 0 | 1 => d1 | 2 => d1 + d2 | 3 => d1 + d2 + d3 | 4 => d1 + d2 + d3 + d4
  have hv_mono : StrictMono v := strictMono_fin
    (fun i hi ↦ by rcases i with _ | _ | _ | _ | _ <;> first | omega | (dsimp [v]; omega))
  have hv_lt : ∀ j, v j < n := fun j ↦ by fin_cases j <;> simp only [v] <;> omega
  let L : List ℕ := [d1, d2, d3, d4, d5, d1 + d2, d4 + d5]
  refine exists_cggCopy_of_list _ adj_theta2_iff v hv_lt
    (isCyclicCw_of_strictMono hv_mono hv_lt) L _ (by dsimp only [L]; ext u; simp) hnd ?_
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))
  · simp only [v]; rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega
  · simp only [v]; rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega
  · simp only [v]; rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega
  · simp only [v]; rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega
  · simp only [v]; rw [cyclicLen_comm, cyclicLen_of_sub_gt_half _ _ ⟨by omega, by omega⟩]; omega
  · simp only [v]; rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega
  · simp only [v]; rw [cyclicLen_of_sub_gt_half _ _ ⟨by omega, by omega⟩]; omega

private lemma theta2Set_realizable {n : ℕ} (hn : 56 * 8 ≤ n) {idx : Fin 4 × ℕ}
    (hidx : idx ∈ (Finset.univ : Finset (Fin 4)) ×ˢ Finset.Icc 5 (n / 56 - 3)) :
    (∃ c : CGGCopy theta2 n, c.lengthSet = theta2Set n idx) ∧ (theta2Set n idx).card = 7 := by
  rcases idx with ⟨k, i⟩
  rw [Finset.mem_product, Finset.mem_Icc] at hidx
  have hi := hidx.2
  have hb := theta2Row_bounds ⟨n % 14, Nat.mod_lt n (by decide)⟩ k
  dsimp only at hb
  have h56 := Nat.div_add_mod n 56
  have hm56 := Nat.mod_lt n (by decide : 0 < 56)
  set d1 := theta2Elem n k i 0; set d4 := theta2Elem n k i 1
  set c1 := theta2Elem n k i 2; set c2 := theta2Elem n k i 3
  set d2 := theta2Elem n k i 4; set d5 := theta2Elem n k i 5
  set d3 := theta2Elem n k i 6
  have hc1_eq : d1 + d2 = c1 := by dsimp only [d1, d2, c1, theta2Elem]; omega
  have hc2_eq : d4 + d5 = c2 := by dsimp only [d4, d5, c2, theta2Elem]; omega
  have hset : theta2Set n (k, i) = {d1, d2, d3, d4, d5, d1 + d2, d4 + d5} := by
    rw [hc1_eq, hc2_eq]
    have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    dsimp only [theta2Set]
    rw [huniv]
    simp only [Finset.image_insert, Finset.image_singleton]
    change {d1, d4, c1, c2, d2, d5, d3} = {d1, d2, d3, d4, d5, c1, c2}
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hnd_fn : ([0, 4, 6, 1, 5, 2, 3] : List (Fin 7)).Nodup := by decide
  have hnd : ([d1, d2, d3, d4, d5, d1 + d2, d4 + d5] : List ℕ).Nodup := by
    rw [hc1_eq, hc2_eq]
    change (([0, 4, 6, 1, 5, 2, 3] : List (Fin 7)).map (theta2Elem n k i)).Nodup
    exact (List.nodup_map_iff_inj_on hnd_fn).mpr
      (fun p₁ _ p₂ _ hp ↦ (theta2Elem_inj hn hi hi hp).2.2)
  rw [hset]
  dsimp only [d1, d2, d3, d4, d5, c1, c2, theta2Elem] at hc1_eq hc2_eq ⊢
  exact exists_theta2_copy (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hnd

/-- `Θ₂` (`theta2`) is strongly packable. -/
theorem isStronglyPackable_theta2 : IsStronglyPackable theta2 := by
  let D1 : ℕ → Finset (Fin 4 × ℕ) :=
    fun n ↦ (Finset.univ : Finset (Fin 4)) ×ˢ Finset.Icc 5 (n / 56 - 3)
  refine isStronglyPackable_of_two_families 7 56 4 7 cggEdgeCount_theta2
    (by omega) (by decide) (by decide) D1 theta2Set
    (fun _ ↦ (∅ : Finset Unit)) (fun _ _ ↦ ∅)
    (fun _ hn _ hidx ↦ theta2Set_realizable hn hidx)
    (fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun n hn idx₁ h1 idx₂ h2 hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases idx₁ with ⟨k₁, i₁⟩; rcases idx₂ with ⟨k₂, i₂⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at h1 h2
      dsimp only at h1 h2
      dsimp only [theta2Set] at hu₁ hu₂
      rw [Finset.mem_image] at hu₁ hu₂
      rcases hu₁ with ⟨p₁, _, rfl⟩; rcases hu₂ with ⟨p₂, _, heq⟩
      obtain ⟨rfl, rfl, _⟩ := theta2Elem_inj hn h1.2 h2.2 heq.symm
      exact hne rfl)
    (fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun _ _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun n hn ↦ by
      dsimp only [D1]
      rw [Finset.card_empty, add_zero, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        Nat.card_Icc]
      omega)

private def theta34Elem (n i : ℕ) (p : Fin 9) : ℕ :=
  let x := n / 18; let r := n % 18
  match p with
  | 0 => 2 * x - 2 * i
  | 1 => 2 * x - 2 * i - 1
  | 2 => 2 * x + 2 * i
  | 3 => 2 * x + 2 * i + 1
  | 4 => 5 * x - i + r
  | 5 => 5 * x + i
  | 6 => 7 * x - i
  | 7 => 7 * x + i + 1 + r
  | 8 => 9 * x - i + r

private def theta34Set (n i : ℕ) : Finset ℕ :=
  Finset.univ.image (theta34Elem n i)

private def theta34Band : Fin 9 → Fin 7
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 5 | 8 => 6

private def theta34BandLo (x r : ℕ) : Fin 7 → ℕ
  | 0 => 19
  | 1 => 2 * x + 20
  | 2 => 4 * x + 10 + r
  | 3 => 5 * x + 10
  | 4 => 6 * x + 10
  | 5 => 7 * x + 11 + r
  | 6 => 8 * x + 10 + r

private def theta34BandHi (x r : ℕ) : Fin 7 → ℕ
  | 0 => 2 * x - 20
  | 1 => 4 * x - 19
  | 2 => 5 * x - 10 + r
  | 3 => 6 * x - 10
  | 4 => 7 * x - 10
  | 5 => 8 * x - 9 + r
  | 6 => 9 * x - 10 + r

private lemma theta34Elem_in_band {n i : ℕ} (hx : 30 ≤ n / 18) (hi : 10 ≤ i ∧ i ≤ n / 18 - 10)
    (p : Fin 9) :
    theta34BandLo (n / 18) (n % 18) (theta34Band p) ≤ theta34Elem n i p ∧
    theta34Elem n i p ≤ theta34BandHi (n / 18) (n % 18) (theta34Band p) := by
  have hr := Nat.mod_lt n (by decide : 0 < 18)
  dsimp only [theta34Elem]
  fin_cases p <;> dsimp only [theta34Band, theta34BandLo, theta34BandHi] <;> omega

private lemma theta34Band_strict {x r : ℕ} (hx : 30 ≤ x) (hr : r < 18) {b₁ b₂ : Fin 7}
    (hlt : b₁ < b₂) : theta34BandHi x r b₁ < theta34BandLo x r b₂ := by
  have hle : ∀ b : Fin 7, theta34BandLo x r b ≤ theta34BandHi x r b := fun b ↦ by
    fin_cases b <;> dsimp [theta34BandLo, theta34BandHi] <;> omega
  have hstep : ∀ b : Fin 6, theta34BandHi x r b.castSucc < theta34BandLo x r b.succ := fun b ↦ by
    fin_cases b <;> dsimp [theta34BandLo, theta34BandHi] <;> omega
  have hchain : ∀ d a (ha : a + d < 7), 0 < d →
      theta34BandHi x r ⟨a, by omega⟩ < theta34BandLo x r ⟨a + d, ha⟩ := by
    intro d; induction d with
    | zero => intro _ _ h0; omega
    | succ d ih =>
      intro a ha _
      by_cases hd0 : d = 0
      · subst hd0; exact hstep ⟨a, by omega⟩
      · exact lt_of_le_of_lt (le_of_lt (ih a (by omega) (by omega)))
          (lt_of_le_of_lt (hle ⟨a + d, by omega⟩) (hstep ⟨a + d, by omega⟩))
  have hd : b₁.val + (b₂.val - b₁.val) < 7 := by omega
  have hb2 : (⟨b₁.val + (b₂.val - b₁.val), hd⟩ : Fin 7) = b₂ := Fin.ext (by dsimp only; omega)
  simpa [hb2] using hchain (b₂.val - b₁.val) b₁.val hd (by omega)

private lemma theta34Elem_inj {n i₁ i₂ : ℕ} (hx : 30 ≤ n / 18)
    (hi₁ : 10 ≤ i₁ ∧ i₁ ≤ n / 18 - 10) (hi₂ : 10 ≤ i₂ ∧ i₂ ≤ n / 18 - 10)
    {p₁ p₂ : Fin 9} (heq : theta34Elem n i₁ p₁ = theta34Elem n i₂ p₂) :
    i₁ = i₂ ∧ p₁ = p₂ := by
  have hr := Nat.mod_lt n (by decide : 0 < 18)
  have hband : theta34Band p₁ = theta34Band p₂ := by
    by_contra hne
    have h1 := theta34Elem_in_band hx hi₁ p₁
    have h2 := theta34Elem_in_band hx hi₂ p₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := theta34Band_strict hx hr hlt; omega
    · have := theta34Band_strict hx hr hgt; omega
  have hp : p₁ = p₂ := by
    by_contra hp_ne
    have hcases : ∀ a b : Fin 9, theta34Band a = theta34Band b → a ≠ b →
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by decide
    have hmod : theta34Elem n i₁ p₁ % 2 = theta34Elem n i₂ p₂ % 2 := by rw [heq]
    rcases hcases p₁ p₂ hband hp_ne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · dsimp [theta34Elem] at hmod; omega
  subst hp
  refine ⟨?_, rfl⟩
  dsimp only [theta34Elem] at heq
  fin_cases p₁ <;> dsimp only at heq <;> omega

private lemma isStronglyPackable_of_theta34 {G : SimpleGraph (Fin 6)} (hG : cggEdgeCount G = 9)
    (h : ∀ n, 18 * 30 ≤ n → ∀ i ∈ Finset.Icc 10 (n / 18 - 10),
      (∃ c : CGGCopy G n, c.lengthSet = theta34Set n i) ∧ (theta34Set n i).card = 9) :
    IsStronglyPackable G := by
  refine isStronglyPackable_of_two_families 9 18 1 29 hG (by omega) (by decide) (by decide)
    (fun n ↦ Finset.Icc 10 (n / 18 - 10)) theta34Set
    (fun _ ↦ (∅ : Finset Unit)) (fun _ _ ↦ ∅)
    h (fun _ _ _ h' ↦ False.elim (Finset.notMem_empty _ h'))
    (fun n hn i₁ hi₁ i₂ hi₂ hne ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
      rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
      dsimp only [theta34Set] at hu₁ hu₂; rw [Finset.mem_image] at hu₁ hu₂
      rcases hu₁ with ⟨p₁, _, rfl⟩; rcases hu₂ with ⟨p₂, _, heq⟩
      have hx : 30 ≤ n / 18 := by omega
      exact hne (theta34Elem_inj hx hi₁ hi₂ heq.symm).1)
    (fun _ _ _ h' ↦ False.elim (Finset.notMem_empty _ h'))
    (fun _ _ _ _ _ h' ↦ False.elim (Finset.notMem_empty _ h'))
    (fun n hn ↦ by simp [Nat.card_Icc]; omega)

/-- `Θ₃` (`theta3`) is strongly packable. -/
theorem isStronglyPackable_theta3 : IsStronglyPackable theta3 := by
  refine isStronglyPackable_of_theta34 cggEdgeCount_theta3 fun n hn i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hx : 30 ≤ n / 18 := by omega
  have h18 := Nat.div_add_mod n 18; have hr := Nat.mod_lt n (by decide : 0 < 18)
  set a1 := theta34Elem n i 0; set a3 := theta34Elem n i 1
  set a6 := theta34Elem n i 2; set a4 := theta34Elem n i 3
  set a5 := theta34Elem n i 4; set a2 := theta34Elem n i 5
  set c1 := theta34Elem n i 6; set c2 := theta34Elem n i 7; set c3 := theta34Elem n i 8
  have ha12 : a1 + a2 = c1 := by dsimp only [a1, a2, c1, theta34Elem]; omega
  have ha45 : a4 + a5 = c2 := by dsimp only [a4, a5, c2, theta34Elem]; omega
  have ha345 : a3 + a4 + a5 = c3 := by dsimp only [a3, a4, a5, c3, theta34Elem]; omega
  have hsum : a1 + a2 + a3 + a4 + a5 + a6 = n := by
    dsimp only [a1, a2, a3, a4, a5, a6, theta34Elem]; omega
  let v : Fin 6 → ℕ
    | 0 => 0 | 1 => a1 | 2 => a1 + a2 | 3 => a1 + a2 + a3
    | 4 => a1 + a2 + a3 + a4 | 5 => a1 + a2 + a3 + a4 + a5
  have hv_mono : StrictMono v := strictMono_fin (fun k hk ↦ by
    rcases k with _ | _ | _ | _ | _ | _ <;>
      first | omega | (dsimp [v, a1, a2, a3, a4, a5, theta34Elem]; omega))
  have hv_lt : ∀ j, v j < n := fun j ↦ by
    fin_cases j <;> simp only [v, a1, a2, a3, a4, a5, theta34Elem] <;> omega
  let P : List (Fin 9) := [0, 5, 1, 3, 4, 2, 6, 8, 7]
  let L : List ℕ := P.map (theta34Elem n i)
  have hS : theta34Set n i = L.toFinset := by
    have hp_mem : ∀ p : Fin 9, p ∈ P := by decide
    ext u; simp only [theta34Set, L, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp_mem p, hp⟩, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩
  have hnd : L.Nodup := (List.nodup_map_iff_inj_on (by decide : P.Nodup)).mpr
    (fun p₁ _ p₂ _ hp ↦ (theta34Elem_inj hx hi hi hp).2)
  refine exists_cggCopy_of_list _ adj_theta3_iff v hv_lt
    (isCyclicCw_of_strictMono hv_mono hv_lt) L _ hS hnd ?_
  dsimp only [L, P, List.map]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
    (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))
  all_goals simp only [v, a1, a2, a3, a4, a5, theta34Elem]; first
    | rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega
    | rw [cyclicLen_comm, cyclicLen_of_sub_gt_half _ _ ⟨by omega, by omega⟩]; omega

/-- `Θ₄` (`theta4`) is strongly packable. -/
theorem isStronglyPackable_theta4 : IsStronglyPackable theta4 := by
  refine isStronglyPackable_of_theta34 cggEdgeCount_theta4 fun n hn i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hx : 30 ≤ n / 18 := by omega
  have h18 := Nat.div_add_mod n 18; have hr := Nat.mod_lt n (by decide : 0 < 18)
  set a1 := theta34Elem n i 0; set a3 := theta34Elem n i 1
  set a6 := theta34Elem n i 2; set a4 := theta34Elem n i 3
  set a5 := theta34Elem n i 4; set a2 := theta34Elem n i 5
  set c1 := theta34Elem n i 6; set c2 := theta34Elem n i 7; set c3 := theta34Elem n i 8
  have ha12 : a1 + a2 = c1 := by dsimp only [a1, a2, c1, theta34Elem]; omega
  have ha45 : a4 + a5 = c2 := by dsimp only [a4, a5, c2, theta34Elem]; omega
  have ha345 : a3 + a4 + a5 = c3 := by dsimp only [a3, a4, a5, c3, theta34Elem]; omega
  have hsum : a1 + a2 + a3 + a4 + a5 + a6 = n := by
    dsimp only [a1, a2, a3, a4, a5, a6, theta34Elem]; omega
  let v : Fin 6 → ℕ
    | 0 => 0 | 1 => a5 | 2 => a5 + a4 | 3 => a5 + a4 + a3
    | 4 => a5 + a4 + a3 + a6 | 5 => a5 + a4 + a3 + a6 + a1
  have hv_mono : StrictMono v := strictMono_fin (fun k hk ↦ by
    rcases k with _ | _ | _ | _ | _ | _ <;>
      first | omega | (dsimp [v, a5, a4, a3, a6, a1, theta34Elem]; omega))
  have hv_lt : ∀ j, v j < n := fun j ↦ by
    fin_cases j <;> simp only [v, a5, a4, a3, a6, a1, theta34Elem] <;> omega
  let P : List (Fin 9) := [4, 3, 1, 2, 0, 5, 7, 8, 6]
  let L : List ℕ := P.map (theta34Elem n i)
  have hS : theta34Set n i = L.toFinset := by
    have hp_mem : ∀ p : Fin 9, p ∈ P := by decide
    ext u; simp only [theta34Set, L, Finset.mem_image, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp_mem p, hp⟩, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩
  have hnd : L.Nodup := (List.nodup_map_iff_inj_on (by decide : P.Nodup)).mpr
    (fun p₁ _ p₂ _ hp ↦ (theta34Elem_inj hx hi hi hp).2)
  refine exists_cggCopy_of_list _ adj_theta4_iff v hv_lt
    (isCyclicCw_of_strictMono hv_mono hv_lt) L _ hS hnd ?_
  dsimp only [L, P, List.map]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
    (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))
  all_goals simp only [v, a5, a4, a3, a6, a1, theta34Elem]; first
    | rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega
    | rw [cyclicLen_of_sub_gt_half _ _ ⟨by omega, by omega⟩]; omega
    | rw [cyclicLen_comm, cyclicLen_of_sub_gt_half _ _ ⟨by omega, by omega⟩]; omega

end ThetaStrongPacking

/-! ### Section 4.3: Convex Packability of `C_3` and Theorem 4 (`thm:CyclesWithChords`) -/

section TheoremThree

/-- `C_3` (`convexCycle 3`) is convex-packable via Bose's Steiner triple systems of order
`6k + 3 ≤ n` (`SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three`). -/
theorem isConvexPackable_convexCycle_three : IsConvexPackable (convexCycle 3) := by
  classical
  have hc3 : cggEdgeCount (convexCycle 3) = 3 := cggEdgeCount_convexCycle (by omega)
  refine ⟨by rw [hc3]; omega, ?_⟩
  let ratio : ℕ → ℝ := fun n ↦
    ((cggPackingNum (convexCycle 3) n * cggEdgeCount (convexCycle 3) : ℕ) : ℝ) /
      ((Nat.choose n 2 : ℕ) : ℝ)
  let lower : ℕ → ℝ := fun n ↦ (((n - 5) * (n - 6) / 2 : ℕ) : ℝ) / ((Nat.choose n 2 : ℕ) : ℝ)
  have h_lower : Tendsto lower atTop (nhds 1) := by
    have h_eq : ∀ᶠ n in atTop, lower n =
        (1 - (5 : ℝ) / (n : ℝ)) * (1 - (6 : ℝ) / (n : ℝ)) / (1 - (1 : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 10] with n hn
      have hn_real : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      have hsub1_ne : (1 : ℝ) - 1 / (n : ℝ) ≠ 0 := by
        have hlt : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have h2dvd : 2 ∣ (n - 5) * (n - 6) := by
        rw [show n - 6 = (n - 5) - 1 by omega]
        exact (Nat.even_mul_pred_self (n - 5)).two_dvd
      have hnum : (((n - 5) * (n - 6) / 2 : ℕ) : ℝ) * 2 = ((n : ℝ) - 5) * ((n : ℝ) - 6) := by
        have h : ((n - 5) * (n - 6) / 2) * 2 = (n - 5) * (n - 6) := Nat.div_mul_cancel h2dvd
        have h' : (((n - 5) * (n - 6) / 2 : ℕ) : ℝ) * 2 = ((n - 5 : ℕ) : ℝ) * ((n - 6 : ℕ) : ℝ) :=
          by exact_mod_cast h
        rwa [Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 6 ≤ n),
          Nat.cast_ofNat, Nat.cast_ofNat] at h'
      have hden : ((Nat.choose n 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        have h2 : Nat.choose n 2 * 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]
        have h2r : ((Nat.choose n 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast h2
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2r
      have hnum' : (((n - 5) * (n - 6) / 2 : ℕ) : ℝ) = ((n : ℝ) - 5) * ((n : ℝ) - 6) / 2 := by
        linarith
      have hden' : ((Nat.choose n 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
      dsimp only [lower]
      rw [hnum', hden']
      field_simp
    have hlim : ∀ c : ℝ, 0 ≤ c → Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (nhds 1) :=
      fun c hc ↦ by simpa using tendsto_const_nhds.sub (tendsto_const_div_nat_atTop c hc)
    have h_lim_prod : Tendsto
        (fun n : ℕ ↦ (1 - (5 : ℝ) / (n : ℝ)) * (1 - (6 : ℝ) / (n : ℝ)) /
          (1 - (1 : ℝ) / (n : ℝ))) atTop (nhds 1) := by
      have hdiv := ((hlim 5 (by norm_num)).mul (hlim 6 (by norm_num))).div
        (hlim 1 (by norm_num)) (by norm_num)
      simpa only [Pi.div_def, mul_one, div_one] using hdiv
    exact h_lim_prod.congr' (h_eq.mono fun _ h ↦ h.symm)
  have h_le : ∀ᶠ n in atTop, lower n ≤ ratio n := by
    filter_upwards [eventually_ge_atTop 10] with n hn
    set m : ℕ := 6 * ((n - 3) / 6) + 3
    have hm_div := Nat.div_add_mod (n - 3) 6
    have hm_mod := Nat.mod_lt (n - 3) (by decide : 0 < 6)
    have hm_le : m ≤ n := by omega
    have hm_ge : n - 5 ≤ m := by omega
    obtain ⟨blocks, hSTS⟩ :=
      SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three (by omega : m % 6 = 3)
    let _ : IsSteinerTriple blocks := hSTS
    have hcard_blocks : blocks.card = m * (m - 1) / 6 := by
      rw [SteinerTriple.card_blocks blocks, Fintype.card_fin, Nat.choose_two_right,
        Nat.div_div_eq_div_mul]
    let emb : Fin m ↪ Fin n := ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩
    have hblock_copy : ∀ B ∈ blocks, ∃ c : CGGCopy (convexCycle 3) n,
        ∀ e ∈ c.edgeFinset, ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ e = s(emb u, emb v) := by
      intro B hB; let iso := B.orderIsoOfFin (SteinerTriple.card_of_mem hB)
      have hcw : IsCyclicCw (fun i : Fin 3 ↦ emb (iso i).1) :=
        StrictMono.isCyclicCw (fun _ _ hij ↦ Fin.lt_def.mpr (iso.strictMono hij))
      refine ⟨⟨⟨_, hcw.1⟩, Or.inl hcw⟩, fun e he ↦ ?_⟩
      rw [CGGCopy.mem_edgeFinset] at he; rcases he with ⟨p, q, hpq, rfl⟩
      exact ⟨(iso p).1, (iso p).2, (iso q).1, (iso q).2,
        fun h ↦ hpq.ne (iso.injective (Subtype.ext h)), rfl⟩
    let eqv : Fin blocks.card ≃ {B // B ∈ blocks} := blocks.equivFin.symm
    have hpack_sz : IsCGGPackingSize (convexCycle 3) n blocks.card :=
      ⟨fun idx ↦ Classical.choose (hblock_copy (eqv idx).1 (eqv idx).2), fun i₁ i₂ hne ↦ by
        dsimp only
        rw [Finset.disjoint_left]; intro e he₁ he₂
        obtain ⟨u₁, hu₁, v₁, hv₁, huv₁, rfl⟩ :=
          Classical.choose_spec (hblock_copy (eqv i₁).1 (eqv i₁).2) e he₁
        obtain ⟨u₂, hu₂, v₂, hv₂, _, heq⟩ :=
          Classical.choose_spec (hblock_copy (eqv i₂).1 (eqv i₂).2) s(emb u₁, emb v₁) he₂
        rw [Sym2.eq_iff] at heq
        have hB_eq : (eqv i₁).1 = (eqv i₂).1 := by
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu := emb.injective h1; have hv := emb.injective h2; subst hu hv
            exact SteinerTriple.eq_of_mem_of_mem (eqv i₁).2 (eqv i₂).2 huv₁ hu₁ hv₁ hu₂ hv₂
          · have hu := emb.injective h1; have hv := emb.injective h2; subst hu hv
            exact SteinerTriple.eq_of_mem_of_mem (eqv i₁).2 (eqv i₂).2 huv₁ hu₁ hv₁ hv₂ hu₂
        exact hne (eqv.injective (Subtype.ext hB_eq))⟩
    have hmul_le : (n - 5) * (n - 6) / 2 ≤
        cggPackingNum (convexCycle 3) n * cggEdgeCount (convexCycle 3) := by
      rw [hc3]
      have h1 := Nat.mul_le_mul_right 3 (le_cggPackingNum (by rw [hc3]; omega) hpack_sz)
      have h2 := Nat.div_le_div_right (c := 2) (Nat.mul_le_mul hm_ge (by omega : n - 6 ≤ m - 1))
      have hm_pred : m - 1 = 6 * ((n - 3) / 6) + 2 := by omega
      have hm_div6 : m * (m - 1) = 6 * ((2 * ((n - 3) / 6) + 1) * (3 * ((n - 3) / 6) + 1)) := by
        rw [hm_pred]; dsimp only [m]; ring
      have h3 : m * (m - 1) / 2 = m * (m - 1) / 6 * 3 := by omega
      omega
    dsimp only [lower, ratio]; gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds h_le
    (by filter_upwards [eventually_ge_atTop 3] with n hn
        rw [div_le_one (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
        exact_mod_cast cggPackingNum_mul_le (convexCycle 3) n)

/-- **Theorem 4** (`thm:CyclesWithChords`): A plane Hamiltonian CGG on `k ≥ 3` vertices
is convex-packable iff it is convex-isomorphic to `C_3`, `C_4`, `Θ₁`, `Θ₂`, `Θ₃`, or `Θ₄`. -/
theorem cycles_with_chords_convex_packable_iff {k : ℕ} (hk : 3 ≤ k) {G : SimpleGraph (Fin k)}
    (hplane : IsPlaneCGG G) (hham : convexCycle k ≤ G) :
    IsConvexPackable G ↔
      (k = 3 ∧ AreConvexIso G (convexCycle 3)) ∨ (k = 4 ∧ AreConvexIso G (convexCycle 4)) ∨
      (k = 4 ∧ AreConvexIso G theta1) ∨ (k = 5 ∧ AreConvexIso G theta2) ∨
      (k = 6 ∧ AreConvexIso G theta3) ∨ (k = 6 ∧ AreConvexIso G theta4) := by
  refine ⟨fun hpack ↦ ?_, fun h ↦ ?_⟩
  · rcases plane_hamiltonian_cgg_classification hk hplane hham hpack with
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))
  · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      exact h.isConvexPackable_iff.mpr (by
        first | exact isConvexPackable_convexCycle_three
              | exact isStronglyPackable_convexCycle_four.isConvexPackable
              | exact isStronglyPackable_theta1.isConvexPackable
              | exact isStronglyPackable_theta2.isConvexPackable
              | exact isStronglyPackable_theta3.isConvexPackable
              | exact isStronglyPackable_theta4.isConvexPackable)

end TheoremThree

end Papers.arxiv_2111_03933
