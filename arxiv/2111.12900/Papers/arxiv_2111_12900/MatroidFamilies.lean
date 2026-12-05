module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Jingquan Luo, Lvzhou Li,
   "Quantum Speedup and Limitations on Matroid Property Problems", arXiv:2111.12900,
   https://arxiv.org/abs/2111.12900. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12900.Defs

import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Finset.Powerset

/-!
# Finite Matroid Families for Uniform Lower Bounds (Section 3.1)

This module constructs the finite matroid families used in Section 3.1 of `arXiv:2111.12900`
(Theorems 3 and 4):

- **Finite independence builder `mkFinMatroid`**: builds a `Matroid (Fin n)` with ground set
  `Set.univ` from finite independence axioms I0, I1, and I2 (`main.tex`, Definition 1).
- **Uniform matroids `uniformMatroid n r`** (`U_{r,n}`): bases, circuits, girth, rank, flats,
  hyperplanes, counting invariants, pavingness, and non-Eulerianity for `r = ⌊n/2⌋`, `n ≥ 3`.
- **Single-nonbase matroids `minusOneBaseMatroid`** (`A¹_{r,n}`): bases are all `r`-subsets except
  `A`; separates `U_{r,n}` on girth, circuit/base/flat/hyperplane counts, uniformity, and (for odd
  `n`) Eulerianity while differing from `indepOracle (U_{r,n})` on a single bit.
- **Complementary-pair nonbase matroids `minusTwoBaseMatroid`** (`A²_{r,n}`): for even `n = 2r ≥ 4`,
  bases are all `r`-subsets except `A` and `V \ A`; Eulerian while differing from
  `indepOracle (U_{r,n})` on two bits.
-/

public section

namespace Papers.arxiv_2111_12900

open Set

/-! ### Finite Independence Builder on `Fin n` -/

section FinMatroidBuilder

/-- Build a `Matroid (Fin n)` with ground set `Set.univ` from a `Finset (Fin n)` independence
predicate satisfying the finite matroid axioms I0, I1, and I2 (`main.tex`, Definition 1). -/
def mkFinMatroid {n : ℕ} (Indep : Finset (Fin n) → Prop)
    (h0 : Indep ∅)
    (hdown : ∀ ⦃I J : Finset (Fin n)⦄, Indep J → I ⊆ J → Indep I)
    (haug : ∀ ⦃I J : Finset (Fin n)⦄, Indep I → Indep J → I.card < J.card →
      ∃ e ∈ J, e ∉ I ∧ Indep (insert e I)) : Matroid (Fin n) :=
  (IndepMatroid.ofFinset (Set.univ : Set (Fin n)) Indep h0 hdown haug
    (fun _ _ => Set.subset_univ _)).matroid

/-- The ground set of `mkFinMatroid` is `Set.univ`. -/
@[simp] theorem mkFinMatroid_ground {n : ℕ} (Indep : Finset (Fin n) → Prop) (h0 hdown haug) :
    (mkFinMatroid Indep h0 hdown haug).E = Set.univ := by
  rfl

/-- Independence of finsets in `mkFinMatroid` agrees with the defining predicate `Indep`. -/
theorem mkFinMatroid_indep_finset_iff {n : ℕ} (Indep : Finset (Fin n) → Prop) (h0 hdown haug)
    (S : Finset (Fin n)) :
    (mkFinMatroid Indep h0 hdown haug).Indep (S : Set (Fin n)) ↔ Indep S := by
  simpa only [mkFinMatroid, IndepMatroid.matroid_indep_iff] using
    IndepMatroid.ofFinset_indep (Set.univ : Set (Fin n)) Indep h0 hdown haug
      (fun _ _ => Set.subset_univ _) (I := S)

/-- In a matroid on `Fin n` with ground set `Set.univ`, a finset `C` is a circuit iff it is
dependent and every single-element deletion `C.erase e` is independent. -/
theorem isCircuit_finset_iff {n : ℕ} {M : Matroid (Fin n)} (hE : M.E = Set.univ)
    (C : Finset (Fin n)) :
    M.IsCircuit (C : Set (Fin n)) ↔
      ¬ M.Indep (C : Set (Fin n)) ∧
        ∀ e ∈ C, M.Indep ((C.erase e : Finset (Fin n)) : Set (Fin n)) := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  constructor
  · rintro ⟨hdep, hdel⟩
    refine ⟨hdep.not_indep, fun e he => ?_⟩
    simpa only [Finset.coe_erase] using hdel e he
  · rintro ⟨hnot, hdel⟩
    refine ⟨(Matroid.not_indep_iff (by rw [hE]; exact Set.subset_univ _)).mp hnot, fun e he => ?_⟩
    simpa only [Finset.coe_erase] using hdel e he

/-- In a matroid on `Fin n` with ground set `Set.univ`, a finset `B` is a base iff it is
independent and cannot be enlarged by any element outside `B`. -/
theorem isBase_finset_iff {n : ℕ} {M : Matroid (Fin n)} (B : Finset (Fin n)) :
    M.IsBase (B : Set (Fin n)) ↔
      M.Indep (B : Set (Fin n)) ∧
        ∀ e ∉ B, ¬ M.Indep ((insert e B : Finset (Fin n)) : Set (Fin n)) := by
  constructor
  · intro hB
    refine ⟨hB.indep, fun e he hins => ?_⟩
    have hsub : (B : Set (Fin n)) ⊆ (insert e B : Finset (Fin n)) := by
      simp
    have heq := hB.eq_of_subset_indep hins hsub
    have hmem : e ∈ (B : Set (Fin n)) := by
      rw [heq]; simp
    exact he hmem
  · rintro ⟨hI, hmax⟩
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨hI, fun J hJ hBJ => ?_⟩
    intro x hxJ
    by_contra hxB
    have hsub : ((insert x B : Finset (Fin n)) : Set (Fin n)) ⊆ J := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hxJ hBJ
    exact hmax x hxB (hJ.subset hsub)

end FinMatroidBuilder

/-! ### Uniform Matroids `U_{r,n}` on `Fin n` -/

section UniformMatroid

/-- The canonical uniform matroid `U_{r,n}` of rank `min r n` on ground set `Fin n`. -/
def uniformMatroid (n r : ℕ) : Matroid (Fin n) :=
  Matroid.unifOn (Set.univ : Set (Fin n)) r

/-- The ground set of `uniformMatroid n r` is `Set.univ`. -/
@[simp] theorem uniformMatroid_ground (n r : ℕ) :
    (uniformMatroid n r).E = Set.univ :=
  Matroid.unifOn_ground Set.univ r

/-- A finset `S` is independent in `U_{r,n}` iff `|S| ≤ r`. -/
theorem uniformMatroid_indep_finset_iff (n r : ℕ) (S : Finset (Fin n)) :
    (uniformMatroid n r).Indep (S : Set (Fin n)) ↔ S.card ≤ r := by
  rw [uniformMatroid, Matroid.unifOn_indep_iff]
  simp only [Set.subset_univ, true_and, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- For `r ≤ n`, a finset `B` is a base of `U_{r,n}` iff `|B| = r`. -/
theorem uniformMatroid_isBase_finset_iff {n r : ℕ} (hr : r ≤ n) (B : Finset (Fin n)) :
    (uniformMatroid n r).IsBase (B : Set (Fin n)) ↔ B.card = r := by
  rw [uniformMatroid, Matroid.unifOn_isBase_iff_of_le (by simp [hr])]
  simp only [Set.subset_univ, true_and, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]

/-- A finset `C` is a circuit of `U_{r,n}` iff `|C| = r + 1`. -/
theorem uniformMatroid_isCircuit_finset_iff (n r : ℕ) (C : Finset (Fin n)) :
    (uniformMatroid n r).IsCircuit (C : Set (Fin n)) ↔ C.card = r + 1 := by
  rw [uniformMatroid, Matroid.unifOn_isCircuit_iff]
  simp only [Set.subset_univ, true_and, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Iff.rfl

/-- For `r ≤ n`, the rank of `U_{r,n}` is `r`. -/
theorem uniformMatroid_rank {n r : ℕ} (hr : r ≤ n) :
    (uniformMatroid n r).rank = r := by
  rw [uniformMatroid, Matroid.rank_def, Matroid.unifOn_eRank_eq]
  have hle : (r : ℕ∞) ≤ (Set.univ : Set (Fin n)).encard := by simp [hr]
  rw [min_eq_right hle, ENat.toNat_natCast]

/-- The rank of a finset `S` in `U_{r,n}` is `min |S| r`. -/
theorem uniformMatroid_rk (n r : ℕ) (S : Finset (Fin n)) :
    (uniformMatroid n r).rk (S : Set (Fin n)) = min S.card r := by
  rw [uniformMatroid, Matroid.rk_def, Matroid.unifOn_eRk_eq]
  simp only [Set.inter_univ, Set.encard_coe_eq_coe_finsetCard]
  rcases le_total S.card r with h | h
  · rw [min_eq_left (Nat.cast_le.mpr h), ENat.toNat_natCast, min_eq_left h]
  · rw [min_eq_right (Nat.cast_le.mpr h), ENat.toNat_natCast, min_eq_right h]

/-- For `r < n`, the girth of `U_{r,n}` is `r + 1`. -/
theorem uniformMatroid_girth {n r : ℕ} (hr : r < n) :
    matroidGirth (uniformMatroid n r) = ((r + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨C, hC⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simp [Nat.succ_le_of_lt hr] : r + 1 ≤ (Finset.univ : Finset (Fin n)).card)
    have hcirc : (uniformMatroid n r).IsCircuit (C : Set (Fin n)) :=
      (uniformMatroid_isCircuit_finset_iff n r C).mpr hC.2
    calc
      matroidGirth (uniformMatroid n r) ≤ (C : Set (Fin n)).encard :=
        matroidGirth_le_of_isCircuit hcirc
      _ = ((r + 1 : ℕ) : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, hC.2]
  · rw [le_matroidGirth_iff]
    intro C hC
    have hCf := (uniformMatroid_isCircuit_finset_iff n r (Set.Finite.toFinset (Set.toFinite C))).mp
      (by simpa [Set.Finite.coe_toFinset] using hC)
    rw [← Set.Finite.coe_toFinset (Set.toFinite C), Set.encard_coe_eq_coe_finsetCard, hCf]

/-- For `r ≤ n`, `U_{r,n}` has `Nat.choose n r` bases. -/
theorem uniformMatroid_baseCount {n r : ℕ} (hr : r ≤ n) :
    baseCount (uniformMatroid n r) = Nat.choose n r := by
  rw [baseCount_eq_card_of_iff (S := Finset.powersetCard r (Finset.univ : Finset (Fin n)))
    (fun B => by simp [uniformMatroid_isBase_finset_iff hr, Finset.mem_powersetCard]),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `U_{r,n}` has `Nat.choose n (r + 1)` circuits. -/
theorem uniformMatroid_circuitCount (n r : ℕ) :
    circuitCount (uniformMatroid n r) = Nat.choose n (r + 1) := by
  rw [circuitCount_eq_card_of_iff (S := Finset.powersetCard (r + 1) (Finset.univ : Finset (Fin n)))
    (fun C => by simp [uniformMatroid_isCircuit_finset_iff, Finset.mem_powersetCard]),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- A finset `F` is a flat of `U_{r,n}` iff `|F| < r` or `F = Finset.univ`. -/
theorem uniformMatroid_isFlat_finset_iff (n r : ℕ) (F : Finset (Fin n)) :
    (uniformMatroid n r).IsFlat (F : Set (Fin n)) ↔ F.card < r ∨ F = Finset.univ := by
  rw [Matroid.isFlat_iff_closure_eq, closure_eq_setOf_rk_insert]
  constructor
  · intro h
    by_cases hlt : F.card < r
    · exact Or.inl hlt
    · right
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hmem : x ∈ (F : Set (Fin n)) := by
        rw [← h]
        refine ⟨by simp, ?_⟩
        rw [← Finset.coe_insert, uniformMatroid_rk, uniformMatroid_rk]
        have hle : r ≤ (insert x F).card :=
          (Nat.le_of_not_lt hlt).trans (Finset.card_le_card (Finset.subset_insert x F))
        rw [min_eq_right hle, min_eq_right (Nat.le_of_not_lt hlt)]
      exact hmem
  · rintro (hlt | rfl)
    · ext x
      simp only [uniformMatroid_ground, mem_ofPred_eq, Set.mem_univ, true_and]
      rw [← Finset.coe_insert, uniformMatroid_rk, uniformMatroid_rk]
      constructor
      · intro h
        by_contra hx
        rw [Finset.card_insert_of_notMem hx, min_eq_left (Nat.succ_le_of_lt hlt),
          min_eq_left hlt.le] at h
        omega
      · intro hx
        rw [Finset.insert_eq_of_mem hx]
    · ext x
      simp only [Finset.coe_univ, uniformMatroid_ground, mem_ofPred_eq, Set.mem_univ, true_and,
        iff_true]
      rw [Set.insert_eq_of_mem (Set.mem_univ x)]

/-- For `1 ≤ r ≤ n`, a finset `H` is a hyperplane of `U_{r,n}` iff `|H| = r - 1`. -/
theorem uniformMatroid_isHyperplane_finset_iff {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (H : Finset (Fin n)) :
    (uniformMatroid n r).IsHyperplane (H : Set (Fin n)) ↔ H.card = r - 1 := by
  rw [isHyperplane_iff_isFlat_rk_add_one, uniformMatroid_isFlat_finset_iff,
    uniformMatroid_rk, uniformMatroid_rank hrn]
  constructor
  · rintro ⟨hflat | rfl, hrk⟩
    · rw [min_eq_left hflat.le] at hrk
      omega
    · simp only [Finset.card_univ, Fintype.card_fin, min_eq_right hrn] at hrk
      omega
  · intro hcard
    refine ⟨Or.inl (by omega), ?_⟩
    rw [hcard, min_eq_left (by omega)]
    omega

/-- For `1 ≤ r ≤ n`, every hyperplane of `U_{r,n}` has size `r - 1`, so
`maxHyperplaneSize (uniformMatroid n r) = r - 1`. -/
theorem uniformMatroid_maxHyperplaneSize {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    maxHyperplaneSize (uniformMatroid n r) = r - 1 := by
  classical
  set S := Finset.univ.filter fun H : Finset (Fin n) =>
    (uniformMatroid n r).IsHyperplane (H : Set (Fin n))
  rw [maxHyperplaneSize_eq_sup_of_iff (S := S) (fun H => by simp [S])]
  apply le_antisymm
  · refine Finset.sup_le fun H hH => ?_
    have hcard :=
      (uniformMatroid_isHyperplane_finset_iff hr1 hrn H).mp (Finset.mem_filter.mp hH).2
    exact hcard.le
  · obtain ⟨H, _, hH⟩ := Finset.exists_subset_card_eq
      (show r - 1 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
    have hmem : H ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (uniformMatroid_isHyperplane_finset_iff hr1 hrn H).mpr hH⟩
    exact hH ▸ Finset.le_sup (f := Finset.card) hmem

/-- `uniformMatroid n r` is uniform. -/
theorem uniformMatroid_isUniform (n r : ℕ) : IsUniformMatroid (uniformMatroid n r) :=
  isUniformMatroid_iff.mpr ⟨r, by simp [uniformMatroid]⟩

/-- `uniformMatroid n r` is paving. -/
theorem uniformMatroid_isPaving (n r : ℕ) : (uniformMatroid n r).IsPaving :=
  Matroid.isPaving_unifOn Set.univ r

/-- For `n ≥ 3`, the uniform matroid `U_{⌊n/2⌋, n}` is not Eulerian (`main.tex`, proof of
Theorem 4, ``). -/
theorem uniformMatroid_not_eulerian {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsEulerianMatroid (uniformMatroid n (n / 2)) := by
  rw [isEulerianMatroid_iff]
  rintro ⟨p, C, hcirc, hdisj, hunion⟩
  let Cf : Fin p → Finset (Fin n) := fun i => Set.Finite.toFinset (Set.toFinite (C i))
  have hCf_card : ∀ i : Fin p, (Cf i).card = n / 2 + 1 := fun i => by
    have hci := hcirc i
    rw [← Set.Finite.coe_toFinset (Set.toFinite (C i))] at hci
    exact (uniformMatroid_isCircuit_finset_iff n (n / 2) (Cf i)).mp hci
  have hdisj_fin : Pairwise (Function.onFun Disjoint Cf) := by
    intro i j hij
    change Disjoint (Cf i) (Cf j)
    rw [Finset.disjoint_iff_inter_eq_empty]
    ext x
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hxi hxj
    have hi : x ∈ C i := (Set.Finite.mem_toFinset _).mp hxi
    have hj : x ∈ C j := (Set.Finite.mem_toFinset _).mp hxj
    exact Set.disjoint_left.mp (hdisj hij) hi hj
  have hbiUnion : Finset.univ.biUnion Cf = (Finset.univ : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hx : x ∈ ⋃ i, C i := by rw [hunion, uniformMatroid_ground]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, (Set.Finite.mem_toFinset _).mpr hi⟩
  have hcard_eq : n = p * (n / 2 + 1) := by
    have h1 : (Finset.univ : Finset (Fin n)).card = (Finset.univ.biUnion Cf).card := by
      rw [hbiUnion]
    rw [Finset.card_univ, Fintype.card_fin,
      Finset.card_biUnion (fun i _ j _ hij => hdisj_fin hij)] at h1
    simpa only [hCf_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] using h1
  rcases p with _ | _ | p
  · omega
  · omega
  · have : 2 * (n / 2 + 1) ≤ (p + 1 + 1) * (n / 2 + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end UniformMatroid

/-! ### Single-Nonbase Matroids `A¹_{r,n}` (Section 3.1) -/

section MinusOneBase

/-- The matroid `A¹_{r,n}` on `Fin n` whose bases are all `r`-element subsets except `A`
(`main.tex`, Section 3.1, proofs of Theorems 3 and 4). -/
def minusOneBaseMatroid (n r : ℕ) (A : Finset (Fin n)) (hA : A.card = r)
    (hr1 : 1 ≤ r) (_hrn : r < n) : Matroid (Fin n) :=
  mkFinMatroid (fun S : Finset (Fin n) => S.card ≤ r ∧ S ≠ A)
    ⟨by simp, fun h => by rw [← h] at hA; simp at hA; omega⟩
    (fun I J ⟨hJr, hJA⟩ hIJ => by
      refine ⟨(Finset.card_le_card hIJ).trans hJr, fun hIA => ?_⟩
      have hcard : J.card = I.card :=
        le_antisymm (hJr.trans_eq (hIA ▸ hA).symm) (Finset.card_le_card hIJ)
      exact hJA ((Finset.eq_of_subset_of_card_le hIJ hcard.le).symm.trans hIA))
    (fun I J ⟨hIr, _⟩ ⟨hJr, hJA⟩ hlt => by
      by_cases hstrict : I.card + 1 < r
      · obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨e, heJ, heI, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem heI]; omega
        · intro heq
          have hc := congrArg Finset.card heq
          rw [Finset.card_insert_of_notMem heI, hA] at hc
          omega
      · have hIcard : I.card = r - 1 := by omega
        have hJcard : J.card = r := by omega
        obtain ⟨e₁, he₁J, he₁I⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        by_cases h1 : insert e₁ I ≠ A
        · refine ⟨e₁, he₁J, he₁I, ?_, h1⟩
          rw [Finset.card_insert_of_notMem he₁I]; omega
        · push Not at h1
          have hnotSub : ¬ J ⊆ insert e₁ I := by
            intro hsub
            have hcard : (insert e₁ I).card = r := by
              rw [Finset.card_insert_of_notMem he₁I]; omega
            exact hJA ((Finset.eq_of_subset_of_card_le hsub (by omega)).trans h1)
          obtain ⟨e₂, he₂J, he₂not⟩ := Finset.not_subset.mp hnotSub
          have he₂I : e₂ ∉ I := fun h => he₂not (Finset.mem_insert_of_mem h)
          refine ⟨e₂, he₂J, he₂I, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem he₂I]; omega
          · intro h2
            rw [← h1] at h2
            exact he₂not (h2 ▸ Finset.mem_insert_self e₂ I))

/-- The ground set of `A¹_{r,n}` is `Set.univ`. -/
@[simp] theorem minusOneBaseMatroid_ground {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) :
    (minusOneBaseMatroid n r A hA hr1 hrn).E = Set.univ := by
  rfl

/-- A finset `S` is independent in `A¹_{r,n}` iff `|S| ≤ r` and `S ≠ A`. -/
theorem minusOneBaseMatroid_indep_finset_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) (S : Finset (Fin n)) :
    (minusOneBaseMatroid n r A hA hr1 hrn).Indep (S : Set (Fin n)) ↔ S.card ≤ r ∧ S ≠ A :=
  mkFinMatroid_indep_finset_iff _ _ _ _ S

/-- The bases of `A¹_{r,n}` are all `r`-subsets other than `A`. -/
theorem minusOneBaseMatroid_isBase_finset_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) (B : Finset (Fin n)) :
    (minusOneBaseMatroid n r A hA hr1 hrn).IsBase (B : Set (Fin n)) ↔ B.card = r ∧ B ≠ A := by
  rw [isBase_finset_iff, minusOneBaseMatroid_indep_finset_iff]
  constructor
  · rintro ⟨⟨hBr, hBA⟩, hmax⟩
    refine ⟨?_, hBA⟩
    by_contra hlt
    have hB_lt : B.card < r := Nat.lt_of_le_of_ne hBr hlt
    have hex : ∃ e ∉ B, insert e B ≠ A := by
      have hcompl : 2 ≤ (Finset.univ \ B).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ B).card)
      have he₁B : e₁ ∉ B := (Finset.mem_sdiff.mp he₁).2
      have he₂B : e₂ ∉ B := (Finset.mem_sdiff.mp he₂).2
      by_cases h1 : insert e₁ B ≠ A
      · exact ⟨e₁, he₁B, h1⟩
      · refine ⟨e₂, he₂B, fun h2 => hne ?_⟩
        push Not at h1
        have hmem : e₂ ∈ insert e₁ B := by rw [h1, ← h2]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hB
        · rfl
        · exact (he₂B hB).elim
    obtain ⟨e, heB, hene⟩ := hex
    refine hmax e heB ?_
    rw [minusOneBaseMatroid_indep_finset_iff]
    exact ⟨by rw [Finset.card_insert_of_notMem heB]; omega, hene⟩
  · rintro ⟨hBr, hBA⟩
    refine ⟨⟨hBr.le, hBA⟩, fun e heB hins => ?_⟩
    rw [minusOneBaseMatroid_indep_finset_iff, Finset.card_insert_of_notMem heB] at hins
    omega

/-- The rank of `A¹_{r,n}` is `r`. -/
theorem minusOneBaseMatroid_rank {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) :
    (minusOneBaseMatroid n r A hA hr1 hrn).rank = r := by
  obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega : 0 < (Finset.univ \ A).card)
  have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
  let B : Finset (Fin n) := insert b (A.erase a)
  have hBcard : B.card = r := by
    rw [Finset.card_insert_of_notMem (fun h => hbA (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem haA, hA]
    omega
  have hBne : B ≠ A := fun h => hbA (h ▸ Finset.mem_insert_self b _)
  have hBbase : (minusOneBaseMatroid n r A hA hr1 hrn).IsBase (B : Set (Fin n)) :=
    (minusOneBaseMatroid_isBase_finset_iff hA hr1 hrn B).mpr ⟨hBcard, hBne⟩
  have hnc := hBbase.ncard_eq_rank
  rw [Set.ncard_coe_finset, hBcard] at hnc
  exact hnc.symm

/-- Exact subset rank formula for `A¹_{r,n}`: `rk(A) = r - 1`, and `rk(S) = min |S| r` for
`S ≠ A`. -/
theorem minusOneBaseMatroid_rk {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) (S : Finset (Fin n)) :
    (minusOneBaseMatroid n r A hA hr1 hrn).rk (S : Set (Fin n)) =
      if S = A then r - 1 else min S.card r := by
  set M := minusOneBaseMatroid n r A hA hr1 hrn
  have hmax := rk_eq_max_indep_ncard (M := M) (S := (S : Set (Fin n))) (by simp [M])
  by_cases hSA : S = A
  · simp only [hSA, ↓reduceIte]
    rw [hSA] at hmax
    apply le_antisymm
    · obtain ⟨T, hTS, hTind, hTcard⟩ := hmax.2
      rw [← hTcard]
      set Tf := Set.Finite.toFinset (Set.toFinite T)
      have hTf_eq : (Tf : Set (Fin n)) = T := Set.Finite.coe_toFinset _
      have hTf_sub : Tf ⊆ A := fun x hx => hTS (hTf_eq ▸ hx)
      have hTf_ind : Tf.card ≤ r ∧ Tf ≠ A :=
        (minusOneBaseMatroid_indep_finset_iff hA hr1 hrn Tf).mp (hTf_eq ▸ hTind)
      have hTf_lt : Tf.card < A.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTf_sub, hTf_ind.2⟩)
      rw [← hTf_eq, Set.ncard_coe_finset]
      omega
    · obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hsub : ((A.erase a : Finset (Fin n)) : Set (Fin n)) ⊆ (A : Set (Fin n)) :=
        Finset.coe_subset.mpr (Finset.erase_subset a A)
      have hind : M.Indep ((A.erase a : Finset (Fin n)) : Set (Fin n)) := by
        rw [minusOneBaseMatroid_indep_finset_iff]
        refine ⟨by rw [Finset.card_erase_of_mem haA, hA]; omega, fun heq => ?_⟩
        have hc := congrArg Finset.card heq
        rw [Finset.card_erase_of_mem haA, hA] at hc
        omega
      have hle := hmax.1 _ hsub hind
      rw [Set.ncard_coe_finset, Finset.card_erase_of_mem haA, hA] at hle
      exact hle
  · simp only [hSA, ↓reduceIte]
    apply le_antisymm
    · obtain ⟨T, hTS, hTind, hTcard⟩ := hmax.2
      rw [← hTcard]
      set Tf := Set.Finite.toFinset (Set.toFinite T)
      have hTf_eq : (Tf : Set (Fin n)) = T := Set.Finite.coe_toFinset _
      have hTf_sub : Tf ⊆ S := fun x hx => hTS (hTf_eq ▸ hx)
      have hTf_ind := (minusOneBaseMatroid_indep_finset_iff hA hr1 hrn Tf).mp (hTf_eq ▸ hTind)
      rw [← hTf_eq, Set.ncard_coe_finset]
      exact le_min (Finset.card_le_card hTf_sub) hTf_ind.1
    · by_cases hSr : S.card ≤ r
      · have hind : M.Indep (S : Set (Fin n)) :=
          (minusOneBaseMatroid_indep_finset_iff hA hr1 hrn S).mpr ⟨hSr, hSA⟩
        have hle := hmax.1 (S : Set (Fin n)) Subset.rfl hind
        rw [Set.ncard_coe_finset] at hle
        exact (min_le_left _ _).trans hle
      · have hSgt : r < S.card := Nat.lt_of_not_le hSr
        obtain ⟨T₁, hT₁S, hT₁card⟩ := Finset.exists_subset_card_eq hSgt.le
        have hex : ∃ T ⊆ S, T.card = r ∧ T ≠ A := by
          by_cases h1 : T₁ ≠ A
          · exact ⟨T₁, hT₁S, hT₁card, h1⟩
          · push Not at h1
            have hAS : A ⊆ S := h1 ▸ hT₁S
            obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            obtain ⟨b, hbS, hbA⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (by omega : A.card < S.card)
            refine ⟨insert b (A.erase a), ?_, ?_, ?_⟩
            · exact Finset.insert_subset hbS ((Finset.erase_subset a A).trans hAS)
            · rw [Finset.card_insert_of_notMem (fun h => hbA (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem haA, hA]
              omega
            · intro h; exact hbA (h ▸ Finset.mem_insert_self b _)
        obtain ⟨T, hTS, hTcard, hTne⟩ := hex
        have hind : M.Indep (T : Set (Fin n)) :=
          (minusOneBaseMatroid_indep_finset_iff hA hr1 hrn T).mpr ⟨hTcard.le, hTne⟩
        have hle := hmax.1 (T : Set (Fin n)) (Finset.coe_subset.mpr hTS) hind
        rw [Set.ncard_coe_finset, hTcard] at hle
        exact (min_le_right _ _).trans hle

/-- Circuits of `A¹_{r,n}` are `A` together with all `(r + 1)`-subsets not containing `A`. -/
theorem minusOneBaseMatroid_isCircuit_finset_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) (C : Finset (Fin n)) :
    (minusOneBaseMatroid n r A hA hr1 hrn).IsCircuit (C : Set (Fin n)) ↔
      C = A ∨ (C.card = r + 1 ∧ ¬ A ⊆ C) := by
  rw [isCircuit_finset_iff (minusOneBaseMatroid_ground hA hr1 hrn)]
  simp only [minusOneBaseMatroid_indep_finset_iff]
  constructor
  · rintro ⟨hnot, hdel⟩
    by_cases hCA : C = A
    · exact Or.inl hCA
    · right
      have hCgt : r < C.card := by
        by_contra hle
        exact hnot ⟨Nat.le_of_not_lt hle, hCA⟩
      obtain ⟨e, heC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      have her := (hdel e heC).1
      rw [Finset.card_erase_of_mem heC] at her
      have hCcard : C.card = r + 1 := by omega
      refine ⟨hCcard, fun hAC => ?_⟩
      obtain ⟨x, hxC, hxA⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : A.card < C.card)
      have heq : C.erase x = A := (Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.mpr ⟨hAC, hxA⟩)
        (by rw [Finset.card_erase_of_mem hxC, hCcard, hA]; omega)).symm
      exact (hdel x hxC).2 heq
  · rintro (rfl | ⟨hCcard, hnotSub⟩)
    · refine ⟨fun h => h.2 rfl, fun e he => ?_⟩
      rw [Finset.card_erase_of_mem he, hA]
      exact ⟨by omega, fun heq => by
        have hc := congrArg Finset.card heq
        rw [Finset.card_erase_of_mem he, hA] at hc
        omega⟩
    · refine ⟨fun h => by omega, fun e he => ?_⟩
      rw [Finset.card_erase_of_mem he, hCcard]
      exact ⟨by omega, fun heq => hnotSub (heq ▸ Finset.erase_subset e C)⟩

/-- The girth of `A¹_{r,n}` is `r`. -/
theorem minusOneBaseMatroid_girth {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) :
    matroidGirth (minusOneBaseMatroid n r A hA hr1 hrn) = (r : ℕ∞) := by
  apply le_antisymm
  · have hcirc : (minusOneBaseMatroid n r A hA hr1 hrn).IsCircuit (A : Set (Fin n)) :=
      (minusOneBaseMatroid_isCircuit_finset_iff hA hr1 hrn A).mpr (Or.inl rfl)
    calc
      matroidGirth (minusOneBaseMatroid n r A hA hr1 hrn) ≤ (A : Set (Fin n)).encard :=
        matroidGirth_le_of_isCircuit hcirc
      _ = (r : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, hA]
  · rw [le_matroidGirth_iff]
    intro C hC
    set Cf := Set.Finite.toFinset (Set.toFinite C)
    have hCf_eq : (Cf : Set (Fin n)) = C := Set.Finite.coe_toFinset _
    have hCf := (minusOneBaseMatroid_isCircuit_finset_iff hA hr1 hrn Cf).mp (hCf_eq ▸ hC)
    rw [← hCf_eq, Set.encard_coe_eq_coe_finsetCard]
    rcases hCf with rfl | ⟨hcard, _⟩
    · rw [hA]
    · rw [hcard]; exact_mod_cast Nat.le_succ r

/-- `A¹_{r,n}` has `Nat.choose n r - 1` bases. -/
theorem minusOneBaseMatroid_baseCount {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) :
    baseCount (minusOneBaseMatroid n r A hA hr1 hrn) = Nat.choose n r - 1 := by
  have hmem : A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)) := by
    simp [Finset.mem_powersetCard, hA]
  rw [baseCount_eq_card_of_iff
      (S := (Finset.powersetCard r (Finset.univ : Finset (Fin n))).erase A)
      (fun B => by simp [minusOneBaseMatroid_isBase_finset_iff, Finset.mem_powersetCard, and_comm]),
    Finset.card_erase_of_mem hmem, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `r + 2 ≤ n`, `A¹_{r,n}` has strictly fewer circuits than `U_{r,n}`. -/
theorem minusOneBaseMatroid_circuitCount_lt {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn2 : r + 2 ≤ n) :
    circuitCount (minusOneBaseMatroid n r A hA hr1 (by omega)) <
      circuitCount (uniformMatroid n r) := by
  classical
  set S₁ := Finset.univ.filter fun C : Finset (Fin n) =>
    (minusOneBaseMatroid n r A hA hr1 (by omega)).IsCircuit (C : Set (Fin n))
  set S₂ := Finset.univ.filter fun C : Finset (Fin n) =>
    (uniformMatroid n r).IsCircuit (C : Set (Fin n))
  rw [circuitCount_eq_card_of_iff (S := S₁) (fun C => by simp [S₁]),
    circuitCount_eq_card_of_iff (S := S₂) (fun C => by simp [S₂])]
  have hS1_sdiff : S₁ \ S₂ = {A} := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, S₁, S₂, minusOneBaseMatroid_isCircuit_finset_iff,
      uniformMatroid_isCircuit_finset_iff]
    constructor
    · rintro ⟨rfl | ⟨hc, _⟩, hne⟩
      · rfl
      · exact (hne hc).elim
    · rintro rfl
      exact ⟨Or.inl rfl, by omega⟩
  have hS2_sdiff : S₂ \ S₁ = (Finset.univ \ A).image (fun e => insert e A) := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      S₁, S₂, minusOneBaseMatroid_isCircuit_finset_iff, uniformMatroid_isCircuit_finset_iff]
    constructor
    · rintro ⟨hcard, hnot⟩
      push Not at hnot
      have hAC : A ⊆ C := hnot.2 hcard
      obtain ⟨e, heC, heA⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : A.card < C.card)
      refine ⟨e, heA, ?_⟩
      exact Finset.eq_of_subset_of_card_le (Finset.insert_subset heC hAC)
        (by rw [Finset.card_insert_of_notMem heA, hA, hcard])
    · rintro ⟨e, heA, rfl⟩
      refine ⟨by rw [Finset.card_insert_of_notMem heA, hA], ?_⟩
      rintro (heq | ⟨_, hns⟩)
      · exact heA (heq ▸ Finset.mem_insert_self e A)
      · exact hns (Finset.subset_insert e A)
  have hinj : Set.InjOn (fun e : Fin n => insert e A)
      ((Finset.univ \ A : Finset (Fin n)) : Set (Fin n)) := by
    intro e₁ he₁ e₂ _ heq
    dsimp only at heq
    have h1 : e₁ ∉ A := (Finset.mem_sdiff.mp (Finset.mem_coe.mp he₁)).2
    have hmem : e₁ ∈ insert e₂ A := heq ▸ Finset.mem_insert_self e₁ A
    rcases Finset.mem_insert.mp hmem with rfl | hA1
    · rfl
    · exact (h1 hA1).elim
  have hcard1 : (S₁ \ S₂).card = 1 := by rw [hS1_sdiff, Finset.card_singleton]
  have hcard2 : (S₂ \ S₁).card = n - r := by
    rw [hS2_sdiff, Finset.card_image_of_injOn hinj,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
  have hsum1 := Finset.card_sdiff_add_card_inter S₁ S₂
  have hsum2 := Finset.card_sdiff_add_card_inter S₂ S₁
  rw [Finset.inter_comm] at hsum2
  omega

/-- Flats of `A¹_{r,n}`. -/
theorem minusOneBaseMatroid_isFlat_finset_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) (F : Finset (Fin n)) :
    (minusOneBaseMatroid n r A hA hr1 hrn).IsFlat (F : Set (Fin n)) ↔
      F.card < r - 1 ∨ (F.card = r - 1 ∧ ¬ F ⊆ A) ∨ F = A ∨ F = Finset.univ := by
  set M := minusOneBaseMatroid n r A hA hr1 hrn
  rw [Matroid.isFlat_iff_closure_eq, closure_eq_setOf_rk_insert]
  constructor
  · intro h
    by_cases h1 : F.card < r - 1
    · exact Or.inl h1
    · by_cases h2 : F.card = r - 1
      · by_cases hFA : F ⊆ A
        · exfalso
          obtain ⟨a, haA, haF⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (by omega : F.card < A.card)
          have hins : insert a F = A := Finset.eq_of_subset_of_card_le
            (Finset.insert_subset haA hFA)
            (by rw [Finset.card_insert_of_notMem haF, h2, hA]; omega)
          have hmem : a ∈ (F : Set (Fin n)) := by
            rw [← h]
            refine ⟨by simp [M], ?_⟩
            rw [← Finset.coe_insert, minusOneBaseMatroid_rk, minusOneBaseMatroid_rk, hins]
            have hne : F ≠ A := fun he => by rw [he, hA] at h2; omega
            simp [hne, h2]
          exact haF hmem
        · exact Or.inr (Or.inl ⟨h2, hFA⟩)
      · by_cases hFA : F = A
        · exact Or.inr (Or.inr (Or.inl hFA))
        · right; right; right
          ext x
          simp only [Finset.mem_univ, iff_true]
          have hFge : r ≤ F.card := by omega
          have hmem : x ∈ (F : Set (Fin n)) := by
            rw [← h]
            refine ⟨by simp [M], ?_⟩
            rw [← Finset.coe_insert, minusOneBaseMatroid_rk, minusOneBaseMatroid_rk]
            have hins_ne : insert x F ≠ A := fun heq => by
              have hcard_le : F.card ≤ A.card :=
                heq ▸ Finset.card_le_card (Finset.subset_insert x F)
              exact hFA (Finset.eq_of_subset_of_card_le
                (heq ▸ Finset.subset_insert x F) (by omega))
            have hins_ge : r ≤ (insert x F).card :=
              hFge.trans (Finset.card_le_card (Finset.subset_insert x F))
            simp [hFA, hins_ne, min_eq_right hFge, min_eq_right hins_ge]
          exact hmem
  · rintro (h1 | ⟨h2, hnotSub⟩ | hFA | rfl)
    · ext x
      simp only [M, minusOneBaseMatroid_ground, mem_ofPred_eq, Set.mem_univ, true_and]
      rw [← Finset.coe_insert, minusOneBaseMatroid_rk, minusOneBaseMatroid_rk]
      have hne : F ≠ A := fun he => by rw [he, hA] at h1; omega
      constructor
      · intro heq
        by_contra hx
        have hins_ne : insert x F ≠ A := fun h => by
          have hc := congrArg Finset.card h
          rw [Finset.card_insert_of_notMem hx, hA] at hc
          omega
        simp only [hne, hins_ne, ↓reduceIte, Finset.card_insert_of_notMem hx,
          min_eq_left (by omega : F.card + 1 ≤ r), min_eq_left (by omega : F.card ≤ r)] at heq
        omega
      · intro hx; rw [Finset.insert_eq_of_mem hx]
    · ext x
      simp only [M, minusOneBaseMatroid_ground, mem_ofPred_eq, Set.mem_univ, true_and]
      rw [← Finset.coe_insert, minusOneBaseMatroid_rk, minusOneBaseMatroid_rk]
      have hne : F ≠ A := fun he => by rw [he, hA] at h2; omega
      constructor
      · intro heq
        by_contra hx
        have hins_ne : insert x F ≠ A := fun h => hnotSub (h ▸ Finset.subset_insert x F)
        simp only [hne, hins_ne, ↓reduceIte, Finset.card_insert_of_notMem hx,
          min_eq_left (by omega : F.card + 1 ≤ r), min_eq_left (by omega : F.card ≤ r)] at heq
        omega
      · intro hx; rw [Finset.insert_eq_of_mem hx]
    · rw [hFA]
      ext x
      simp only [M, minusOneBaseMatroid_ground, mem_ofPred_eq, Set.mem_univ, true_and]
      rw [← Finset.coe_insert, minusOneBaseMatroid_rk, minusOneBaseMatroid_rk]
      constructor
      · intro heq
        by_contra hx
        have hins_ne : insert x A ≠ A := fun h => hx (h ▸ Finset.mem_insert_self x A)
        simp only [hins_ne, ↓reduceIte, Finset.card_insert_of_notMem hx, hA,
          min_eq_right (Nat.le_succ r)] at heq
        omega
      · intro hx; rw [Finset.insert_eq_of_mem hx]
    · ext x
      simp only [M, Finset.coe_univ, minusOneBaseMatroid_ground, mem_ofPred_eq, Set.mem_univ,
        true_and, iff_true]
      rw [Set.insert_eq_of_mem (Set.mem_univ x)]

/-- For `2 ≤ r < n`, `A¹_{r,n}` has strictly fewer flats than `U_{r,n}`. -/
theorem minusOneBaseMatroid_flatCount_lt {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr2 : 2 ≤ r) (hrn : r < n) :
    flatCount (minusOneBaseMatroid n r A hA (by omega) hrn) <
      flatCount (uniformMatroid n r) := by
  classical
  set S₁ := Finset.univ.filter fun F : Finset (Fin n) =>
    (minusOneBaseMatroid n r A hA (by omega) hrn).IsFlat (F : Set (Fin n))
  set S₂ := Finset.univ.filter fun F : Finset (Fin n) =>
    (uniformMatroid n r).IsFlat (F : Set (Fin n))
  rw [flatCount_eq_card_of_iff (S := S₁) (fun F => by simp [S₁]),
    flatCount_eq_card_of_iff (S := S₂) (fun F => by simp [S₂])]
  have hS1_sdiff : S₁ \ S₂ = {A} := by
    ext F
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, S₁, S₂, minusOneBaseMatroid_isFlat_finset_iff,
      uniformMatroid_isFlat_finset_iff]
    constructor
    · rintro ⟨h1 | ⟨h2, _⟩ | rfl | rfl, hnot⟩
      · exact (hnot (Or.inl (by omega))).elim
      · exact (hnot (Or.inl (by omega))).elim
      · rfl
      · exact (hnot (Or.inr rfl)).elim
    · rintro rfl
      refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rintro (hlt | huniv)
      · omega
      · have hc := congrArg Finset.card huniv
        simp [hA] at hc
        omega
  have hS2_sdiff : S₂ \ S₁ = A.image (fun a => A.erase a) := by
    ext F
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      S₁, S₂, minusOneBaseMatroid_isFlat_finset_iff, uniformMatroid_isFlat_finset_iff]
    constructor
    · rintro ⟨hlt | rfl, hnot⟩
      · push Not at hnot
        have hFcard : F.card = r - 1 := by omega
        have hFA : F ⊆ A := hnot.2.1 hFcard
        obtain ⟨a, haA, haF⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by omega : F.card < A.card)
        refine ⟨a, haA, ?_⟩
        exact (Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hFA, haF⟩)
          (by rw [Finset.card_erase_of_mem haA, hA, hFcard])).symm
      · exact (hnot (Or.inr (Or.inr (Or.inr rfl)))).elim
    · rintro ⟨a, haA, rfl⟩
      refine ⟨Or.inl (by rw [Finset.card_erase_of_mem haA, hA]; omega), ?_⟩
      rintro (h1 | ⟨_, hns⟩ | heq | huniv)
      · rw [Finset.card_erase_of_mem haA, hA] at h1; omega
      · exact hns (Finset.erase_subset a A)
      · have hc := congrArg Finset.card heq
        rw [Finset.card_erase_of_mem haA, hA] at hc; omega
      · have hc := congrArg Finset.card huniv
        rw [Finset.card_erase_of_mem haA, hA, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hinj : Set.InjOn (fun a => A.erase a) (A : Set (Fin n)) := by
    intro a₁ ha₁ a₂ _ heq
    dsimp only at heq
    by_contra hne
    have hmem : a₁ ∈ A.erase a₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp ha₁⟩
    rw [← heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hcard1 : (S₁ \ S₂).card = 1 := by rw [hS1_sdiff, Finset.card_singleton]
  have hcard2 : (S₂ \ S₁).card = r := by
    rw [hS2_sdiff, Finset.card_image_of_injOn hinj, hA]
  have hsum1 := Finset.card_sdiff_add_card_inter S₁ S₂
  have hsum2 := Finset.card_sdiff_add_card_inter S₂ S₁
  rw [Finset.inter_comm] at hsum2
  omega

/-- Hyperplanes of `A¹_{r,n}`. -/
theorem minusOneBaseMatroid_isHyperplane_finset_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) (H : Finset (Fin n)) :
    (minusOneBaseMatroid n r A hA hr1 hrn).IsHyperplane (H : Set (Fin n)) ↔
      (H.card = r - 1 ∧ ¬ H ⊆ A) ∨ H = A := by
  rw [isHyperplane_iff_isFlat_rk_add_one, minusOneBaseMatroid_isFlat_finset_iff,
    minusOneBaseMatroid_rk, minusOneBaseMatroid_rank]
  constructor
  · rintro ⟨h1 | ⟨h2, hns⟩ | hHA | rfl, hrk⟩
    · have hne : H ≠ A := fun h => by rw [h, hA] at h1; omega
      simp only [hne, ↓reduceIte, min_eq_left (by omega : H.card ≤ r)] at hrk
      omega
    · exact Or.inl ⟨h2, hns⟩
    · exact Or.inr hHA
    · have hne : (Finset.univ : Finset (Fin n)) ≠ A := fun h => by
        have hc := congrArg Finset.card h; simp [hA] at hc; omega
      simp only [hne, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
        min_eq_right hrn.le] at hrk
      omega
  · rintro (⟨hcard, hns⟩ | hHA)
    · have hne : H ≠ A := fun h => by rw [h, hA] at hcard; omega
      refine ⟨Or.inr (Or.inl ⟨hcard, hns⟩), ?_⟩
      simp only [hne, ↓reduceIte, hcard, min_eq_left (by omega : r - 1 ≤ r)]
      omega
    · rw [hHA]
      refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      simp only [↓reduceIte]
      omega

/-- For `2 ≤ r < n`, `A¹_{r,n}` has strictly fewer hyperplanes than `U_{r,n}`. -/
theorem minusOneBaseMatroid_hyperplaneCount_lt {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr2 : 2 ≤ r) (hrn : r < n) :
    hyperplaneCount (minusOneBaseMatroid n r A hA (by omega) hrn) <
      hyperplaneCount (uniformMatroid n r) := by
  classical
  set S₁ := Finset.univ.filter fun H : Finset (Fin n) =>
    (minusOneBaseMatroid n r A hA (by omega) hrn).IsHyperplane (H : Set (Fin n))
  set S₂ := Finset.univ.filter fun H : Finset (Fin n) =>
    (uniformMatroid n r).IsHyperplane (H : Set (Fin n))
  rw [hyperplaneCount_eq_card_of_iff (S := S₁) (fun H => by simp [S₁]),
    hyperplaneCount_eq_card_of_iff (S := S₂) (fun H => by simp [S₂])]
  have hS1_sdiff : S₁ \ S₂ = {A} := by
    ext H
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, S₁, S₂, minusOneBaseMatroid_isHyperplane_finset_iff,
      uniformMatroid_isHyperplane_finset_iff (by omega) hrn.le]
    constructor
    · rintro ⟨⟨hc, _⟩ | rfl, hne⟩
      · exact (hne hc).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by omega⟩
  have hS2_sdiff : S₂ \ S₁ = A.image (fun a => A.erase a) := by
    ext H
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      S₁, S₂, minusOneBaseMatroid_isHyperplane_finset_iff,
      uniformMatroid_isHyperplane_finset_iff (by omega) hrn.le]
    constructor
    · rintro ⟨hcard, hnot⟩
      push Not at hnot
      have hHA : H ⊆ A := hnot.1 hcard
      obtain ⟨a, haA, haH⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : H.card < A.card)
      refine ⟨a, haA, ?_⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hHA, haH⟩)
        (by rw [Finset.card_erase_of_mem haA, hA, hcard])).symm
    · rintro ⟨a, haA, rfl⟩
      refine ⟨by rw [Finset.card_erase_of_mem haA, hA], ?_⟩
      rintro (⟨_, hns⟩ | heq)
      · exact hns (Finset.erase_subset a A)
      · have hc := congrArg Finset.card heq
        rw [Finset.card_erase_of_mem haA, hA] at hc; omega
  have hinj : Set.InjOn (fun a => A.erase a) (A : Set (Fin n)) := by
    intro a₁ ha₁ a₂ _ heq
    dsimp only at heq
    by_contra hne
    have hmem : a₁ ∈ A.erase a₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp ha₁⟩
    rw [← heq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hcard1 : (S₁ \ S₂).card = 1 := by rw [hS1_sdiff, Finset.card_singleton]
  have hcard2 : (S₂ \ S₁).card = r := by
    rw [hS2_sdiff, Finset.card_image_of_injOn hinj, hA]
  have hsum1 := Finset.card_sdiff_add_card_inter S₁ S₂
  have hsum2 := Finset.card_sdiff_add_card_inter S₂ S₁
  rw [Finset.inter_comm] at hsum2
  omega

/-- For `1 ≤ r < n`, `A` is a hyperplane of `A¹_{r,n}` of maximum size `r`, so
`maxHyperplaneSize (minusOneBaseMatroid n r A hA hr1 hrn) = r`. -/
theorem minusOneBaseMatroid_maxHyperplaneSize {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) :
    maxHyperplaneSize (minusOneBaseMatroid n r A hA hr1 hrn) = r := by
  classical
  set S := Finset.univ.filter fun H : Finset (Fin n) =>
    (minusOneBaseMatroid n r A hA hr1 hrn).IsHyperplane (H : Set (Fin n))
  rw [maxHyperplaneSize_eq_sup_of_iff (S := S) (fun H => by simp [S])]
  apply le_antisymm
  · refine Finset.sup_le fun H hH => ?_
    rcases (minusOneBaseMatroid_isHyperplane_finset_iff hA hr1 hrn H).mp
      (Finset.mem_filter.mp hH).2 with ⟨hcard, _⟩ | rfl <;> omega
  · have hmem : A ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (minusOneBaseMatroid_isHyperplane_finset_iff hA hr1 hrn A).mpr
        (Or.inr rfl)⟩
    exact hA ▸ Finset.le_sup (f := Finset.card) hmem

/-- `A¹_{r,n}` is not uniform. -/
theorem minusOneBaseMatroid_not_uniform {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) :
    ¬ IsUniformMatroid (minusOneBaseMatroid n r A hA hr1 hrn) := by
  rw [isUniformMatroid_iff_forall_rank_indep]
  intro hall
  have hind := hall (A : Set (Fin n)) (by simp)
    (by rw [Set.ncard_coe_finset, hA, minusOneBaseMatroid_rank])
  exact ((minusOneBaseMatroid_indep_finset_iff hA hr1 hrn A).mp hind).2 rfl

/-- When `n = 2r + 1` is odd (`r ≥ 1`), `A¹_{r,n}` is Eulerian via the disjoint circuit partition
`A ∪ (V \ A) = V` (`main.tex`, proof of Theorem 4). -/
theorem minusOneBaseMatroid_isEulerian_of_odd {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hn : n = 2 * r + 1) :
    IsEulerianMatroid (minusOneBaseMatroid n r A hA hr1 (by omega)) := by
  rw [isEulerianMatroid_iff]
  refine ⟨2, fun i : Fin 2 => if i.1 = 0 then (A : Set (Fin n))
      else ((Finset.univ \ A : Finset (Fin n)) : Set (Fin n)), ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp only [↓reduceIte]
      exact (minusOneBaseMatroid_isCircuit_finset_iff hA hr1 (by omega) A).mpr (Or.inl rfl)
    · simp only [one_ne_zero, ↓reduceIte]
      rw [minusOneBaseMatroid_isCircuit_finset_iff]
      right
      refine ⟨?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hA]
        omega
      · intro hsub
        obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact (Finset.mem_sdiff.mp (hsub haA)).2 haA
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp only [Function.onFun, ↓reduceIte, one_ne_zero]
      rw [Set.disjoint_left]
      intro x hxA hxC
      exact (Finset.mem_sdiff.mp hxC).2 hxA
    · simp only [Function.onFun, ↓reduceIte, one_ne_zero]
      rw [Set.disjoint_left]
      intro x hxC hxA
      exact (Finset.mem_sdiff.mp hxC).2 hxA
    · exact (hij rfl).elim
  · ext x
    simp only [Set.mem_iUnion, minusOneBaseMatroid_ground, Set.mem_univ, iff_true]
    by_cases hx : x ∈ A
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp [hx]⟩

/-- `indepOracle (U_{r,n})` and `indepOracle (A¹_{r,n})` differ at bit `i` if and only if `i`
encodes `A`. -/
theorem indepOracle_minusOneBaseMatroid_ne_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hr1 : 1 ≤ r) (hrn : r < n) (i : Fin (2 ^ n)) :
    indepOracle (uniformMatroid n r) i ≠
      indepOracle (minusOneBaseMatroid n r A hA hr1 hrn) i ↔
      (finsetEquivFin n).symm i = A := by
  set S := (finsetEquivFin n).symm i
  have h1 : indepOracle (uniformMatroid n r) i = true ↔ S.card ≤ r := by
    rw [indepOracle_apply_eq_true, uniformMatroid_indep_finset_iff]
  have h2 : indepOracle (minusOneBaseMatroid n r A hA hr1 hrn) i = true ↔ S.card ≤ r ∧ S ≠ A := by
    rw [indepOracle_apply_eq_true, minusOneBaseMatroid_indep_finset_iff]
  constructor
  · intro hne
    by_contra hSA
    apply hne
    apply Bool.eq_iff_iff.mpr
    rw [h1, h2]
    simp [hSA]
  · intro hSA heq
    have ht : indepOracle (uniformMatroid n r) i = true := h1.mpr (hSA ▸ hA.le)
    rw [heq, h2] at ht
    exact ht.2 hSA

end MinusOneBase

/-! ### Complementary-Pair Nonbase Matroids `A²_{r,n}` for Even `n = 2r ≥ 4` (Section 3.1) -/

section MinusTwoBase

/-- For even `n = 2r` with `r ≥ 2`, the matroid `A²_{r,n}` on `Fin n` whose bases are all
`r`-element subsets except `A` and `V \ A` (`main.tex`, proof of Theorem 4). -/
def minusTwoBaseMatroid (n r : ℕ) (A : Finset (Fin n)) (hA : A.card = r)
    (hn : n = 2 * r) (hr2 : 2 ≤ r) : Matroid (Fin n) :=
  mkFinMatroid (fun S : Finset (Fin n) => S.card ≤ r ∧ S ≠ A ∧ S ≠ Finset.univ \ A)
    (by
      have hAc : (Finset.univ \ A).card = r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hA]
        omega
      refine ⟨by simp, fun h => by rw [← h] at hA; simp at hA; omega,
        fun h => by rw [← h] at hAc; simp at hAc; omega⟩)
    (fun I J ⟨hJr, hJA, hJAc⟩ hIJ => by
      have hAc : (Finset.univ \ A).card = r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hA]
        omega
      refine ⟨(Finset.card_le_card hIJ).trans hJr, fun hIA => ?_, fun hIAc => ?_⟩
      · have hc : J.card = I.card :=
          le_antisymm (hJr.trans_eq (hIA ▸ hA).symm) (Finset.card_le_card hIJ)
        exact hJA ((Finset.eq_of_subset_of_card_le hIJ hc.le).symm.trans hIA)
      · have hc : J.card = I.card :=
          le_antisymm (hJr.trans_eq (hIAc ▸ hAc).symm) (Finset.card_le_card hIJ)
        exact hJAc ((Finset.eq_of_subset_of_card_le hIJ hc.le).symm.trans hIAc))
    (fun I J ⟨hIr, _, _⟩ ⟨hJr, hJA, hJAc⟩ hlt => by
      have hAc : (Finset.univ \ A).card = r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hA]
        omega
      by_cases hstrict : I.card + 1 < r
      · obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        refine ⟨e, heJ, heI, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem heI]; omega
        · intro h
          have hc := congrArg Finset.card h
          rw [Finset.card_insert_of_notMem heI, hA] at hc; omega
        · intro h
          have hc := congrArg Finset.card h
          rw [Finset.card_insert_of_notMem heI, hAc] at hc; omega
      · have hIcard : I.card = r - 1 := by omega
        have hJcard : J.card = r := by omega
        have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨e₁, he₁J, he₁I⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        by_cases h1A : insert e₁ I = A
        · have hnotSub : ¬ J ⊆ insert e₁ I := by
            intro hsub
            have hc : (insert e₁ I).card = r := by rw [Finset.card_insert_of_notMem he₁I]; omega
            exact hJA ((Finset.eq_of_subset_of_card_le hsub (by omega)).trans h1A)
          obtain ⟨e₂, he₂J, he₂not⟩ := Finset.not_subset.mp hnotSub
          have he₂I : e₂ ∉ I := fun h => he₂not (Finset.mem_insert_of_mem h)
          refine ⟨e₂, he₂J, he₂I, by rw [Finset.card_insert_of_notMem he₂I]; omega, ?_, ?_⟩
          · intro h2; rw [← h1A] at h2; exact he₂not (h2 ▸ Finset.mem_insert_self e₂ I)
          · intro h2
            obtain ⟨x, hxI⟩ := hIne
            have hxA : x ∈ A := h1A ▸ Finset.mem_insert_of_mem hxI
            have hxAc : x ∈ Finset.univ \ A := h2 ▸ Finset.mem_insert_of_mem hxI
            exact (Finset.mem_sdiff.mp hxAc).2 hxA
        · by_cases h1Ac : insert e₁ I = Finset.univ \ A
          · have hnotSub : ¬ J ⊆ insert e₁ I := by
              intro hsub
              have hc : (insert e₁ I).card = r := by rw [Finset.card_insert_of_notMem he₁I]; omega
              exact hJAc ((Finset.eq_of_subset_of_card_le hsub (by omega)).trans h1Ac)
            obtain ⟨e₂, he₂J, he₂not⟩ := Finset.not_subset.mp hnotSub
            have he₂I : e₂ ∉ I := fun h => he₂not (Finset.mem_insert_of_mem h)
            refine ⟨e₂, he₂J, he₂I, by rw [Finset.card_insert_of_notMem he₂I]; omega, ?_, ?_⟩
            · intro h2
              obtain ⟨x, hxI⟩ := hIne
              have hxAc : x ∈ Finset.univ \ A := h1Ac ▸ Finset.mem_insert_of_mem hxI
              have hxA : x ∈ A := h2 ▸ Finset.mem_insert_of_mem hxI
              exact (Finset.mem_sdiff.mp hxAc).2 hxA
            · intro h2; rw [← h1Ac] at h2; exact he₂not (h2 ▸ Finset.mem_insert_self e₂ I)
          · exact ⟨e₁, he₁J, he₁I, by rw [Finset.card_insert_of_notMem he₁I]; omega, h1A, h1Ac⟩)

/-- The ground set of `A²_{r,n}` is `Set.univ`. -/
@[simp] theorem minusTwoBaseMatroid_ground {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hn : n = 2 * r) (hr2 : 2 ≤ r) :
    (minusTwoBaseMatroid n r A hA hn hr2).E = Set.univ := by
  rfl

/-- A finset `S` is independent in `A²_{r,n}` iff `|S| ≤ r`, `S ≠ A`, and `S ≠ V \ A`. -/
theorem minusTwoBaseMatroid_indep_finset_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hn : n = 2 * r) (hr2 : 2 ≤ r) (S : Finset (Fin n)) :
    (minusTwoBaseMatroid n r A hA hn hr2).Indep (S : Set (Fin n)) ↔
      S.card ≤ r ∧ S ≠ A ∧ S ≠ Finset.univ \ A :=
  mkFinMatroid_indep_finset_iff _ _ _ _ S

/-- `A²_{r,n}` is Eulerian via the disjoint circuits `A` and `V \ A` (`main.tex`, proof of
Theorem 4). -/
theorem minusTwoBaseMatroid_isEulerian {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hn : n = 2 * r) (hr2 : 2 ≤ r) :
    IsEulerianMatroid (minusTwoBaseMatroid n r A hA hn hr2) := by
  have hAc : (Finset.univ \ A).card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
    omega
  rw [isEulerianMatroid_iff]
  refine ⟨2, fun i : Fin 2 => if i.1 = 0 then (A : Set (Fin n))
      else ((Finset.univ \ A : Finset (Fin n)) : Set (Fin n)), ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp only [↓reduceIte]
      rw [isCircuit_finset_iff (minusTwoBaseMatroid_ground hA hn hr2)]
      simp only [minusTwoBaseMatroid_indep_finset_iff]
      refine ⟨fun h => h.2.1 rfl, fun e he => ?_⟩
      have hc : (A.erase e).card = r - 1 := by rw [Finset.card_erase_of_mem he, hA]
      exact ⟨by omega, fun h => by rw [h, hA] at hc; omega, fun h => by rw [h, hAc] at hc; omega⟩
    · simp only [one_ne_zero, ↓reduceIte]
      rw [isCircuit_finset_iff (minusTwoBaseMatroid_ground hA hn hr2)]
      simp only [minusTwoBaseMatroid_indep_finset_iff]
      refine ⟨fun h => h.2.2 rfl, fun e he => ?_⟩
      have hc : ((Finset.univ \ A).erase e).card = r - 1 := by
        rw [Finset.card_erase_of_mem he, hAc]
      exact ⟨by omega, fun h => by rw [h, hA] at hc; omega, fun h => by rw [h, hAc] at hc; omega⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp only [Function.onFun, ↓reduceIte, one_ne_zero]
      rw [Set.disjoint_left]
      intro x hxA hxC
      exact (Finset.mem_sdiff.mp hxC).2 hxA
    · simp only [Function.onFun, ↓reduceIte, one_ne_zero]
      rw [Set.disjoint_left]
      intro x hxC hxA
      exact (Finset.mem_sdiff.mp hxC).2 hxA
    · exact (hij rfl).elim
  · ext x
    simp only [Set.mem_iUnion, minusTwoBaseMatroid_ground, Set.mem_univ, iff_true]
    by_cases hx : x ∈ A
    · exact ⟨0, by simp [hx]⟩
    · exact ⟨1, by simp [hx]⟩

/-- `indepOracle (U_{r,n})` and `indepOracle (A²_{r,n})` differ at bit `i` iff `i` encodes `A` or
`V \ A`. -/
theorem indepOracle_minusTwoBaseMatroid_ne_iff {n r : ℕ} {A : Finset (Fin n)}
    (hA : A.card = r) (hn : n = 2 * r) (hr2 : 2 ≤ r) (i : Fin (2 ^ n)) :
    indepOracle (uniformMatroid n r) i ≠
      indepOracle (minusTwoBaseMatroid n r A hA hn hr2) i ↔
      (finsetEquivFin n).symm i = A ∨ (finsetEquivFin n).symm i = Finset.univ \ A := by
  set S := (finsetEquivFin n).symm i
  have hAc : (Finset.univ \ A).card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA]
    omega
  have h1 : indepOracle (uniformMatroid n r) i = true ↔ S.card ≤ r := by
    rw [indepOracle_apply_eq_true, uniformMatroid_indep_finset_iff]
  have h2 : indepOracle (minusTwoBaseMatroid n r A hA hn hr2) i = true ↔
      S.card ≤ r ∧ S ≠ A ∧ S ≠ Finset.univ \ A := by
    rw [indepOracle_apply_eq_true, minusTwoBaseMatroid_indep_finset_iff]
  constructor
  · intro hne
    by_contra hnor
    push Not at hnor
    apply hne
    apply Bool.eq_iff_iff.mpr
    rw [h1, h2]
    simp [hnor.1, hnor.2]
  · rintro (hSA | hSAc) heq
    · have ht : indepOracle (uniformMatroid n r) i = true := h1.mpr (hSA ▸ hA.le)
      rw [heq, h2] at ht
      exact ht.2.1 hSA
    · have ht : indepOracle (uniformMatroid n r) i = true := h1.mpr (hSAc ▸ hAc.le)
      rw [heq, h2] at ht
      exact ht.2.2 hSAc

end MinusTwoBase

end Papers.arxiv_2111_12900
