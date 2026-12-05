module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Miguel Arrazola, Olivia Di Matteo,
   Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran, "Universal quantum circuits
   for quantum chemistry", arXiv:2106.13839, https://arxiv.org/abs/2106.13839, DOI:
   https://doi.org/10.22331/q-2022-06-20-742. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13839.Defs
public import Papers.arxiv_2106_13839.TwoLevelDecomp
public import Papers.arxiv_2106_13839.Gates
public import Papers.arxiv_2106_13839.AncillaCascade

import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Tactic.FinCases

/-!
# Universality of controlled single-excitation gates for particle-conserving unitaries

This module formalizes the complete three-step universality proof of Section 3 of Arrazola et al.,
*Universal quantum circuits for quantum chemistry* (`arXiv:2106.13839`):

1. **Section 3.1** (`multiControlledExcitation_universal_sector`): every unitary on a fixed
   `k`-particle subspace `ℋ_k` (`1 ≤ k ≤ n - 1`) is synthesized by a circuit of multi-controlled
   order-`ℓ` excitation gates `C^(n - 2ℓ) G^(ℓ)` (via the two-level unitary decomposition).
2. **Section 3.2** (`twoLevelUnitary_eq_circuit_multiControlledSingleExcitation`,
   `multiControlledSingleExcitation_universal_sector`): every multi-controlled order-`ℓ`
   excitation gate is decomposed into multi-controlled single-excitation gates `C^(n - 2) G`
   (using `2(ℓ - 1)` multi-controlled `SWAP` gates and one `C^(n - 2) G` gate).
3. **Section 3.3** (`controlledSingleExcitation_universal_fixedParticle`,
   `controlledSingleExcitation_universal_particleConserving`): combining Section 3.2 with the
   dual-rail cascade of `AncillaCascade.lean`, three-qubit controlled single-excitation gates
   `CG` are universal both on every fixed-particle subspace `ℋ_k` (`1 ≤ k ≤ n - 1`) and
   simultaneously across all particle sectors of any particle-conserving unitary `U`.

## Main definitions

* `Papers.arxiv_2106_13839.multiControlledExcitationGateSet`,
  `Papers.arxiv_2106_13839.multiControlledSingleExcitationGateSet`: intermediate gate sets for
  Sections 3.1 and 3.2.

## Main results

* `Papers.arxiv_2106_13839.multiControlledExcitation_universal_sector`: Section 3.1 universality.
* `Papers.arxiv_2106_13839.twoLevelUnitary_conj_swap`,
  `Papers.arxiv_2106_13839.twoLevelUnitary_eq_circuit_multiControlledSingleExcitation`,
  `Papers.arxiv_2106_13839.multiControlledSingleExcitation_universal_sector`: Section 3.2
  decomposition and universality.
* `Papers.arxiv_2106_13839.controlledSingleExcitation_universal_fixedParticle`: universality of
  three-qubit controlled single-excitation gates on every fixed-particle subspace `ℋ_k`
  (`1 ≤ k ≤ n - 1`).
* `Papers.arxiv_2106_13839.controlledSingleExcitation_universal_particleConserving`: universality
  of three-qubit controlled single-excitation gates for every particle-conserving unitary across
  all particle sectors simultaneously.

## References

* J. M. Arrazola, O. Di Matteo, N. Quesada, S. Jahangiri, A. Delgado, and N. Killoran,
  *Universal quantum circuits for quantum chemistry*, Quantum **6**, 742 (2022),
  `arXiv:2106.13839`, Section 3.
-/

public section

namespace Papers.arxiv_2106_13839

open scoped BigOperators
open Cslib.Quantum Finset Matrix

/-! ### Sector-lifting and dimension helpers -/

private theorem circuit_isOver_mapWires {m N : ℕ} {G : Set (Σ k, Gate k)} (e : Fin m ↪ Fin N)
    {C : Circuit m} (hC : C.IsOver G) : (Circuit.mapWires e C).IsOver G := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  exact hC g₀ hg₀

private theorem liftSector_twoLevelUnitary {n k : ℕ}
    (x y : {z : Fin n → Bool // hammingWeight z = k}) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) :
    liftSector (twoLevelUnitary x y hxy U) =
      twoLevelUnitary x.1 y.1 (fun h ↦ hxy (Subtype.ext h)) U := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  apply Subtype.ext
  ext a b
  rw [liftSector_apply, twoLevelUnitary_apply]
  by_cases ha : hammingWeight a = k
  · by_cases hb : hammingWeight b = k
    · simp only [ha, hb, ↓reduceDIte, twoLevelUnitary_apply, Subtype.mk.injEq]
    · have hbx : b ≠ x := fun h ↦ hb (h ▸ hx)
      have hby : b ≠ y := fun h ↦ hb (h ▸ hy)
      have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp [ha, hb, hbx, hby, hab]
  · have hax : a ≠ x := fun h ↦ ha (h ▸ hx)
    have hay : a ≠ y := fun h ↦ ha (h ▸ hy)
    simp [ha, hax, hay]

private theorem liftSector_one (n k : ℕ) :
    liftSector (1 : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) = 1 := by
  apply Subtype.ext
  ext a b
  rw [liftSector_apply, OneMemClass.coe_one, OneMemClass.coe_one, Matrix.one_apply]
  by_cases ha : hammingWeight a = k
  · by_cases hb : hammingWeight b = k
    · simp [ha, hb, Matrix.one_apply, Subtype.mk.injEq]
    · simp [ha, hb, show a ≠ b from fun h ↦ hb (h ▸ ha)]
  · simp [ha]

private theorem liftSector_mul {n k : ℕ}
    (U V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) :
    liftSector (U * V) = liftSector U * liftSector V := by
  apply Subtype.ext
  ext a b
  rw [Submonoid.coe_mul, Matrix.mul_apply, liftSector_apply]
  by_cases ha : hammingWeight a = k
  · by_cases hb : hammingWeight b = k
    · simp only [ha, hb, ↓reduceDIte, Submonoid.coe_mul, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.subset_univ
          (univ.filter (fun z : Fin n → Bool ↦ hammingWeight z = k)))]
      · symm
        refine Finset.sum_bij (fun z hz ↦ ⟨z, (mem_filter.mp hz).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro z _; exact ⟨z.1, by simp [z.2], Subtype.ext rfl⟩
        · intro z hz
          have hzk : hammingWeight z = k := (mem_filter.mp hz).2
          simp [liftSector_apply, ha, hb, hzk]
      · intro z _ hz
        have hzk : hammingWeight z ≠ k := by simpa using hz
        simp [liftSector_apply, ha, hzk]
    · simp only [ha, hb, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : hammingWeight z = k
      · simp [liftSector_apply, ha, hb, hz]
      · simp [liftSector_apply, ha, hz]
  · simp only [ha, ↓reduceDIte]
    symm
    rw [Finset.sum_eq_single a]
    · simp [liftSector_apply, ha]
    · intro z _ hza
      simp [liftSector_apply, ha, Ne.symm hza]
    · intro h; exact absurd (mem_univ a) h

private theorem two_le_card_hammingWeight {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    2 ≤ Fintype.card {x : Fin n → Bool // hammingWeight x = k} := by
  let x₁ : Fin n → Bool := fun i ↦ decide (i.val < k)
  let x₂ : Fin n → Bool := fun i ↦ decide (i.val < k - 1 ∨ i.val = k)
  have hx₁ : hammingWeight x₁ = k := by
    rw [hammingWeight_eq_card]
    have hbij : #{i : Fin n | x₁ i = true} = (univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val, by simpa [x₁] using (mem_filter.mp hi).2⟩)
        ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, by simp [x₁, j.isLt], Fin.ext rfl⟩
    simpa using hbij
  have hx₂ : hammingWeight x₂ = k := by
    rw [hammingWeight_eq_card]
    have hbij : #{i : Fin n | x₂ i = true} = (univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun i _ ↦ if hlt : i.val < k - 1 then ⟨i.val, by omega⟩ else ⟨k - 1, by omega⟩)
        ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : i₁.val < k - 1 ∨ i₁.val = k := by simpa [x₂] using (mem_filter.mp hi₁).2
        have h2 : i₂.val < k - 1 ∨ i₂.val = k := by simpa [x₂] using (mem_filter.mp hi₂).2
        split_ifs at h with hlt1 hlt2 hlt2
        · exact Fin.ext (by simpa using congrArg Fin.val h)
        · have := congrArg Fin.val h; simp at this; omega
        · have := congrArg Fin.val h; simp at this; omega
        · exact Fin.ext ((h1.resolve_left hlt1).trans (h2.resolve_left hlt2).symm)
      · intro j _
        by_cases hj : j.val < k - 1
        · exact ⟨⟨j.val, by omega⟩, by simp [x₂, hj], by simp [hj]⟩
        · have hjeq : j.val = k - 1 := by omega
          have hnot : ¬ (k < k - 1) := by omega
          exact ⟨⟨k, by omega⟩, by simp [x₂], by simp [hnot, Fin.ext_iff, hjeq]⟩
    simpa using hbij
  have hne : (⟨x₁, hx₁⟩ : {x : Fin n → Bool // hammingWeight x = k}) ≠ ⟨x₂, hx₂⟩ := by
    intro h
    have hk_eq := congrFun (congrArg Subtype.val h) ⟨k, by omega⟩
    simp [x₁, x₂] at hk_eq
  have hsub : ({⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩} : Finset {x : Fin n → Bool // hammingWeight x = k}) ⊆
      Finset.univ := Finset.subset_univ _
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne, Finset.card_univ] at hcard2
  exact hcard2

/-! ### Step 1 (Section 3.1): Universality of multi-controlled excitation gates -/

/-- The gate set of all multi-controlled order-`ℓ` excitation gates `C^(m) G^(ℓ)`
(Section 3.1, `main.tex:294`). -/
def multiControlledExcitationGateSet : Set (Σ k, Gate k) :=
  {g | ∃ (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ),
    g = ⟨m + 2 * ℓ, multiControlledExcitationGate m ℓ hℓ ctrlVals U⟩}

/-- Characterization of membership in `multiControlledExcitationGateSet`. -/
theorem mem_multiControlledExcitationGateSet {g : Σ k, Gate k} :
    g ∈ multiControlledExcitationGateSet ↔
      ∃ (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ),
        g = ⟨m + 2 * ℓ, multiControlledExcitationGate m ℓ hℓ ctrlVals U⟩ := by
  rfl

/-- **Section 3.1 universality (`main.tex:294-321`)**: for any `1 ≤ k ≤ n - 1`, every unitary
`V ∈ U(ℋ_k)` on the `k`-particle subspace is synthesized (with zero ancillas) by a circuit over
`multiControlledExcitationGateSet`. -/
theorem multiControlledExcitation_universal_sector {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) :
    ∃ C : Circuit n,
      C.IsOver multiControlledExcitationGateSet ∧ Circuit.matrix C = liftSector V := by
  obtain ⟨L, hL, hLprod⟩ :=
    exists_prod_twoLevelUnitary (two_le_card_hammingWeight hk1 hkn) V
  suffices hbuild : ∀ (L : List (unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ)),
      (∀ T ∈ L, IsTwoLevelUnitary T) →
      ∃ C : Circuit n,
        C.IsOver multiControlledExcitationGateSet ∧ Circuit.matrix C = liftSector L.prod by
    obtain ⟨C, hCov, hCmat⟩ := hbuild L hL
    exact ⟨C, hCov, hCmat.trans (congrArg liftSector hLprod)⟩
  intro L'
  induction L' with
  | nil =>
    intro _
    exact ⟨[], by intro g hg; simp at hg, by simp [liftSector_one]⟩
  | cons T Ts ih =>
    intro hmem
    obtain ⟨C_Ts, hC_Ts_ov, hC_Ts_mat⟩ := ih fun S hS ↦ hmem S (List.mem_cons_of_mem _ hS)
    obtain ⟨x, y, hxy, U, rfl⟩ := (isTwoLevelUnitary_iff T).mp (hmem T (List.mem_cons_self ..))
    have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    obtain ⟨m, ℓ, hℓ, ctrlVals, A, _, _, hplace⟩ :=
      twoLevelUnitary_eq_place_multiControlledExcitation hxy' (x.2.trans y.2.symm) U
    let gT : PlacedGate n := ⟨m + 2 * ℓ, multiControlledExcitationGate m ℓ hℓ ctrlVals U, A⟩
    refine ⟨C_Ts ++ [gT], circuit_isOver_append hC_Ts_ov ?_, ?_⟩
    · intro g hg
      have heq : g = gT := List.mem_singleton.mp hg
      subst heq
      exact ⟨m, ℓ, hℓ, ctrlVals, U, rfl⟩
    · rw [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, hC_Ts_mat,
        List.prod_cons, liftSector_mul, liftSector_twoLevelUnitary]
      change place A (multiControlledExcitationGate m ℓ hℓ ctrlVals U) * liftSector Ts.prod = _
      rw [hplace]

/-! ### Step 2 (Section 3.2): Reduction to multi-controlled single-excitation gates -/

/-- The gate set of all multi-controlled single-excitation gates `C^(m) G` (which includes all
multi-controlled SWAP gates `C^(m) SWAP`, Section 3.2, `main.tex:323-339`). -/
def multiControlledSingleExcitationGateSet : Set (Σ k, Gate k) :=
  {g | ∃ (m : ℕ) (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ),
    g = ⟨m + 2, multiControlledSingleExcitationGate m ctrlVals U⟩}

/-- Conjugating a two-level unitary `T_{z, y}(U)` by the basis-state transposition
`T_{x, z}(SWAP)` yields `T_{x, y}(U)` (Section 3.2 ladder step, `main.tex:328-336`). -/
theorem twoLevelUnitary_conj_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y z : ι} (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y) (U : unitaryGroup Bool ℂ) :
    twoLevelUnitary x z hxz swapMat2 * twoLevelUnitary z y hzy U *
        twoLevelUnitary x z hxz swapMat2 =
      twoLevelUnitary x y hxy U := by
  let S := twoLevelUnitary x z hxz swapMat2
  let M := twoLevelUnitary z y hzy U
  let swap (w : ι) : ι := if w = x then z else if w = z then x else w
  have hS_entry (a b : ι) : S.1 a b = if a = swap b then 1 else 0 := by
    simp only [S, swap, twoLevelUnitary_apply, swapMat2_apply]
    by_cases hbx : b = x
    · by_cases hax : a = x <;> by_cases haz : a = z <;> simp [hbx, hax, haz, hxz, hxz.symm]
    · by_cases hbz : b = z
      · by_cases hax : a = x <;> by_cases haz : a = z <;> simp [hbz, hax, haz, hxz.symm]
      · by_cases hax : a = x
        · simp [hbx, hbz, hax, Ne.symm hbx]
        · by_cases haz : a = z
          · simp [hbx, hbz, haz, Ne.symm hbz]
          · simp [hbx, hbz, hax, haz]
  have hswap_inv (w : ι) : swap (swap w) = w := by
    by_cases h1 : w = x <;> by_cases h2 : w = z <;> simp [swap, h1, h2, hxz.symm]
  apply Subtype.ext
  ext a b
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  have hmul : ∑ w : ι, (S.1 * M.1) a w * S.1 w b = M.1 (swap a) (swap b) := by
    rw [Finset.sum_eq_single (swap b)]
    · rw [hS_entry (swap b) b, ite_eq_left rfl, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (swap a)]
      · rw [hS_entry a (swap a), hswap_inv, ite_eq_left rfl, one_mul]
      · intro u _ hua
        rw [hS_entry a u, ite_eq_right, zero_mul]
        intro h; apply hua
        have := congrArg swap h
        rw [hswap_inv] at this
        exact this.symm
      · intro h; exact absurd (mem_univ _) h
    · intro w _ hwb
      rw [hS_entry w b, ite_eq_right hwb, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  change ∑ w : ι, (S.1 * M.1) a w * S.1 w b = _
  rw [hmul]
  simp only [M, twoLevelUnitary_apply, swap]
  have hax_iff : (if a = x then z else if a = z then x else a) = z ↔ a = x := by
    split_ifs with h1 h2
    · simp [h1]
    · simp [hxz, h2, hxz.symm]
    · simp [h1, h2]
  have hay_iff : (if a = x then z else if a = z then x else a) = y ↔ a = y := by
    split_ifs with h1 h2
    · simp [h1, hzy, hxy]
    · simp [h2, hxy, hzy]
    · rfl
  have hbx_iff : (if b = x then z else if b = z then x else b) = z ↔ b = x := by
    split_ifs with h1 h2
    · simp [h1]
    · simp [hxz, h2, hxz.symm]
    · simp [h1, h2]
  have hby_iff : (if b = x then z else if b = z then x else b) = y ↔ b = y := by
    split_ifs with h1 h2
    · simp [h1, hzy, hxy]
    · simp [h2, hxy, hzy]
    · rfl
  have hab_iff : (if a = x then z else if a = z then x else a) =
      (if b = x then z else if b = z then x else b) ↔ a = b := by
    constructor
    · intro h
      have := congrArg swap h
      simpa [swap, hswap_inv] using this
    · rintro rfl; rfl
  simp only [hax_iff, hay_iff, hbx_iff, hby_iff, hab_iff]

/-- **Section 3.2 exact decomposition (`main.tex:323-339`)**: every two-level unitary between
equal-weight `n`-qubit basis states `x, y` at Hamming distance `2ℓ` decomposes into a circuit over
`multiControlledSingleExcitationGateSet` (using `2(ℓ - 1)` multi-controlled `SWAP` gates and one
multi-controlled single-excitation gate). -/
theorem twoLevelUnitary_eq_circuit_multiControlledSingleExcitation {n : ℕ} :
    ∀ (ℓ : ℕ) (_ : 1 ≤ ℓ) {x y : Fin n → Bool} (hxy : x ≠ y)
      (_ : hammingWeight x = hammingWeight y) (_ : hammingDist x y = 2 * ℓ)
      (U : unitaryGroup Bool ℂ),
      ∃ C : Circuit n,
        C.IsOver multiControlledSingleExcitationGateSet ∧
        Circuit.matrix C = twoLevelUnitary x y hxy U := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro hℓ
    omega
  | succ ℓ ih =>
    intro _ x y hxy hw hdist U
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      obtain ⟨m, ctrlVals, A, _, hplace⟩ :=
        twoLevelUnitary_eq_place_multiControlledSingleExcitation hxy hw
          (by simpa using hdist) U
      let g : PlacedGate n := ⟨m + 2, multiControlledSingleExcitationGate m ctrlVals U, A⟩
      refine ⟨[g], ?_, ?_⟩
      · intro g' hg'
        have heq : g' = g := List.mem_singleton.mp hg'
        subst heq
        exact ⟨m, ctrlVals, U, rfl⟩
      · rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
        exact hplace
    · have hℓ1 : 1 ≤ ℓ := by omega
      have hcard10 : #{i : Fin n | x i = true ∧ y i = false} = ℓ + 1 := by
        have h := hammingDist_eq_two_mul_card_true_false hw
        omega
      have hcard01 : #{i : Fin n | x i = false ∧ y i = true} = ℓ + 1 := by
        rw [← card_true_false_eq_false_true hw, hcard10]
      have hne10 : (univ.filter fun i : Fin n ↦ x i = true ∧ y i = false).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hne01 : (univ.filter fun i : Fin n ↦ x i = false ∧ y i = true).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := hne10
      obtain ⟨p, hp⟩ := hne01
      have hqx : x q = true := (mem_filter.mp hq).2.1
      have hqy : y q = false := (mem_filter.mp hq).2.2
      have hpx : x p = false := (mem_filter.mp hp).2.1
      have hpy : y p = true := (mem_filter.mp hp).2.2
      have hpq : p ≠ q := fun h ↦ by rw [h, hqx] at hpx; simp at hpx
      let z : Fin n → Bool := Function.update (Function.update x p true) q false
      have hzp : z p = true := by simp [z, hpq]
      have hzq : z q = false := by simp [z]
      have hz_other : ∀ i : Fin n, i ≠ p → i ≠ q → z i = x i := fun i hip hiq ↦ by
        simp [z, hip, hiq]
      have hxz : x ≠ z := fun h ↦ by
        have := congrFun h p
        rw [hpx, hzp] at this
        simp at this
      have hdist_xz : hammingDist x z = 2 := by
        rw [hammingDist]
        have hset : univ.filter (fun i : Fin n ↦ x i ≠ z i) = {p, q} := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          by_cases hip : i = p
          · subst hip; simp [hpx, hzp]
          · by_cases hiq : i = q
            · subst hiq; simp [hqx, hzq]
            · simp [hip, hiq, hz_other i hip hiq]
        rw [hset, Finset.card_pair hpq]
      have hw_xz : hammingWeight x = hammingWeight z := by
        rw [hammingWeight_eq_card, hammingWeight_eq_card]
        have hfx : univ.filter (fun i : Fin n ↦ x i = true) =
            insert q ((univ.filter fun i : Fin n ↦ x i = true).erase q) :=
          (Finset.insert_erase (mem_filter.mpr ⟨mem_univ q, hqx⟩)).symm
        have hfz : univ.filter (fun i : Fin n ↦ z i = true) =
            insert p ((univ.filter fun i : Fin n ↦ x i = true).erase q) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          by_cases hip : i = p
          · subst hip; simp [hzp]
          · by_cases hiq : i = q
            · subst hiq; simp [hzq, hip]
            · simp [hip, hiq, hz_other i hip hiq]
        have hq_not : q ∉ (univ.filter fun i : Fin n ↦ x i = true).erase q :=
          Finset.notMem_erase q _
        have hp_not : p ∉ (univ.filter fun i : Fin n ↦ x i = true).erase q := by
          simp [hpx]
        rw [hfx, hfz, Finset.card_insert_of_notMem hq_not, Finset.card_insert_of_notMem hp_not]
      have hdist_zy : hammingDist z y = 2 * ℓ := by
        have hset : univ.filter (fun i : Fin n ↦ x i ≠ y i) =
            insert p (insert q (univ.filter fun i : Fin n ↦ z i ≠ y i)) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          by_cases hip : i = p
          · subst hip; simp [hpx, hpy]
          · by_cases hiq : i = q
            · subst hiq; simp [hqx, hqy]
            · simp [hip, hiq, hz_other i hip hiq]
        have hp_not : p ∉ insert q (univ.filter fun i : Fin n ↦ z i ≠ y i) := by
          simp [hpq, hzp, hpy]
        have hq_not : q ∉ univ.filter (fun i : Fin n ↦ z i ≠ y i) := by
          simp [hzq, hqy]
        have hcard := congrArg Finset.card hset
        rw [Finset.card_insert_of_notMem hp_not, Finset.card_insert_of_notMem hq_not] at hcard
        change hammingDist x y = hammingDist z y + 1 + 1 at hcard
        omega
      have hzy : z ≠ y := hammingDist_pos.mp (by omega)
      obtain ⟨C_mid, hC_mid_ov, hC_mid_mat⟩ :=
        ih hℓ1 hzy (hw_xz.symm.trans hw) hdist_zy U
      obtain ⟨mS, ctrlS, AS, _, hplaceS⟩ :=
        twoLevelUnitary_eq_place_multiControlledSingleExcitation hxz hw_xz hdist_xz swapMat2
      let gS : PlacedGate n := ⟨mS + 2, multiControlledSingleExcitationGate mS ctrlS swapMat2, AS⟩
      have hgS_ov : Circuit.IsOver multiControlledSingleExcitationGateSet ([gS] : Circuit n) := by
        intro g hg
        have heq : g = gS := List.mem_singleton.mp hg
        subst heq
        exact ⟨mS, ctrlS, swapMat2, rfl⟩
      refine ⟨[gS] ++ C_mid ++ [gS],
        circuit_isOver_append (circuit_isOver_append hgS_ov hC_mid_ov) hgS_ov, ?_⟩
      rw [Circuit.matrix_append, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil,
        one_mul, hC_mid_mat]
      have hgS_mat : gS.matrix = twoLevelUnitary x z hxz swapMat2 := hplaceS
      rw [hgS_mat, ← mul_assoc]
      exact twoLevelUnitary_conj_swap hxy hxz hzy U

/-- **Section 3.2 universality (`main.tex:323-339`)**: for any `1 ≤ k ≤ n - 1`, every unitary
`V ∈ U(ℋ_k)` on the `k`-particle subspace is synthesized (with zero ancillas) by a circuit over
`multiControlledSingleExcitationGateSet`. -/
theorem multiControlledSingleExcitation_universal_sector {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) :
    ∃ C : Circuit n,
      C.IsOver multiControlledSingleExcitationGateSet ∧ Circuit.matrix C = liftSector V := by
  obtain ⟨L, hL, hLprod⟩ :=
    exists_prod_twoLevelUnitary (two_le_card_hammingWeight hk1 hkn) V
  suffices hbuild : ∀ (L : List (unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ)),
      (∀ T ∈ L, IsTwoLevelUnitary T) →
      ∃ C : Circuit n,
        C.IsOver multiControlledSingleExcitationGateSet ∧ Circuit.matrix C = liftSector L.prod by
    obtain ⟨C, hCov, hCmat⟩ := hbuild L hL
    exact ⟨C, hCov, hCmat.trans (congrArg liftSector hLprod)⟩
  intro L'
  induction L' with
  | nil =>
    intro _
    exact ⟨[], by intro g hg; simp at hg, by simp [liftSector_one]⟩
  | cons T Ts ih =>
    intro hmem
    obtain ⟨C_Ts, hC_Ts_ov, hC_Ts_mat⟩ := ih fun S hS ↦ hmem S (List.mem_cons_of_mem _ hS)
    obtain ⟨x, y, hxy, U, rfl⟩ := (isTwoLevelUnitary_iff T).mp (hmem T (List.mem_cons_self ..))
    have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hw : hammingWeight x.1 = hammingWeight y.1 := x.2.trans y.2.symm
    obtain ⟨ℓ, hdist⟩ := even_hammingDist_of_hammingWeight_eq hw
    have hℓ : 1 ≤ ℓ := by
      have hpos := hammingDist_pos.mpr hxy'
      omega
    obtain ⟨C_T, hC_T_ov, hC_T_mat⟩ :=
      twoLevelUnitary_eq_circuit_multiControlledSingleExcitation ℓ hℓ hxy' hw (by omega) U
    refine ⟨C_Ts ++ C_T, circuit_isOver_append hC_Ts_ov hC_T_ov, ?_⟩
    rw [Circuit.matrix_append, hC_T_mat, hC_Ts_mat, List.prod_cons, liftSector_mul,
      liftSector_twoLevelUnitary]

/-! ### Main Universality Theorems (Section 3, `main.tex:253-376`) -/

/-- **Main Theorem 1 — Universality on every fixed-particle subspace `ℋ_k`**
(Section 3 of `arXiv:2106.13839`): for any `n ≥ 2` and `1 ≤ k ≤ n - 1`, every unitary
`V ∈ U(ℋ_k)` on the `k`-particle subspace is synthesized exactly by a circuit over
`controlledSingleExcitationGateSet` using `2 * max (n - 2) 1` dual-rail ancilla qubits
initialized in `|01⟩^{⊗ max (n - 2) 1}` and returned cleanly to `|01⟩^{⊗ max (n - 2) 1}`. -/
theorem controlledSingleExcitation_universal_fixedParticle {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ) :
    let a : ℕ := max (n - 2) 1
    ∃ C : Circuit (n + 2 * a),
      C.IsOver controlledSingleExcitationGateSet ∧
      ImplementsWithAncilla (dualRailZero a) C (liftSector V) := by
  intro a
  obtain ⟨C₀, hC₀_ov, hC₀_mat⟩ :=
    multiControlledSingleExcitation_universal_sector hk1 hkn V
  let sysEmb : Fin n ↪ Fin (n + 2 * a) := Fin.castAddEmb (2 * a)
  let ancEmb : Fin (2 * a) ↪ Fin (n + 2 * a) := Fin.natAddEmb n
  have hsys_anc : ∀ (i : Fin n) (j : Fin (2 * a)), sysEmb i ≠ ancEmb j := fun i j h ↦ by
    have := congrArg Fin.val h; simp [sysEmb, ancEmb] at this; omega
  have hbuild : ∀ (D : Circuit n), D.IsOver multiControlledSingleExcitationGateSet →
      ∃ C : Circuit (n + 2 * a),
        C.IsOver controlledSingleExcitationGateSet ∧
        ImplementsPlaced ancEmb (dualRailZero a) C (place sysEmb (Circuit.matrix D)) := by
    intro D
    induction D with
    | nil =>
      intro _
      refine ⟨[], by intro g hg; simp at hg, ?_⟩
      rw [implementsPlaced_iff]
      intro y x _
      simp [Circuit.matrix_nil, map_one]
    | cons g D ih =>
      intro hD
      obtain ⟨C_D, hC_D_ov, hC_D_impl⟩ := ih fun g' hg' ↦ hD g' (List.mem_cons_of_mem _ hg')
      obtain ⟨m, ctrlVals, U, hg_eq⟩ := hD g (List.mem_cons_self ..)
      have hm_le : m + 2 ≤ n := by
        have h1 : Fintype.card (Fin g.arity) ≤ Fintype.card (Fin n) :=
          Fintype.card_le_of_injective g.wires g.wires.injective
        simp only [Fintype.card_fin] at h1
        have har : g.arity = m + 2 := congrArg Sigma.fst hg_eq
        omega
      have hm_a : max m 1 ≤ a := by simp only [a]; omega
      have har : g.arity = m + 2 := congrArg Sigma.fst hg_eq
      let gw : Fin (m + 2) ↪ Fin n := (finCongr har.symm).toEmbedding.trans g.wires
      let ctrl : Fin m ↪ Fin (n + 2 * a) :=
        ((Fin.castAddEmb 2).trans gw).trans sysEmb
      let tgt : Fin 2 ↪ Fin (n + 2 * a) :=
        ((Fin.natAddEmb m).trans gw).trans sysEmb
      let ancSub : Fin (2 * max m 1) ↪ Fin (n + 2 * a) :=
        ⟨fun j ↦ ancEmb ⟨j.val, by omega⟩, fun i j h ↦ Fin.ext (by
          have := congrArg Fin.val (ancEmb.injective h); simpa using this)⟩
      have hct : ∀ i j, ctrl i ≠ tgt j := fun i j h ↦ by
        have := congrArg Fin.val (gw.injective (sysEmb.injective h))
        simp at this
        omega
      have hca : ∀ i j, ctrl i ≠ ancSub j := fun i j ↦ hsys_anc _ _
      have hta : ∀ i j, tgt i ≠ ancSub j := fun i j ↦ hsys_anc _ _
      obtain ⟨C_g, hC_g_ov, hC_g_impl⟩ :=
        multiControlledSingleExcitation_decompose_placed ctrl tgt ancSub hct hca hta ctrlVals U
      have hplace_eq : place (combineEmb ctrl tgt hct)
          (multiControlledSingleExcitationGate m ctrlVals U) =
          place sysEmb g.matrix := by
        cases g with
        | mk ar gate wires =>
          simp only [Sigma.mk.injEq] at hg_eq
          obtain ⟨rfl, hgate⟩ := hg_eq
          have hgate' : gate = multiControlledSingleExcitationGate m ctrlVals U := eq_of_heq hgate
          subst hgate'
          change place (combineEmb ctrl tgt hct) _ = place sysEmb (place wires _)
          rw [place_trans]
          refine congrArg (fun e ↦ place e _) ?_
          ext i
          refine Fin.addCases (fun ic ↦ ?_) (fun it ↦ ?_) i
          · simp [combineEmb_castAdd, ctrl, gw]
          · simp [combineEmb_natAdd, tgt, gw]
      rw [hplace_eq] at hC_g_impl
      let jSub : Fin (2 * max m 1) ↪ Fin (2 * a) :=
        ⟨fun j ↦ ⟨j.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hj_trans : jSub.trans ancEmb = ancSub := by ext j; rfl
      have hj_val : dualRailZero a ∘ jSub = dualRailZero (max m 1) := by
        funext j
        rw [Function.comp_apply, dualRailZero_apply, dualRailZero_apply]
        rfl
      have hC_g_impl' : ImplementsPlaced ancEmb (dualRailZero a) C_g (place sysEmb g.matrix) := by
        refine implementsPlaced_of_sub jSub ?_
        rw [hj_trans, hj_val]
        exact hC_g_impl
      have hP_g : PreservesWires ancEmb (place sysEmb g.matrix) :=
        preservesWires_place_of_disjoint sysEmb ancEmb hsys_anc g.matrix
      refine ⟨C_g ++ C_D, circuit_isOver_append hC_g_ov hC_D_ov, ?_⟩
      rw [Circuit.matrix_cons, map_mul]
      exact implementsPlaced_append hC_g_impl' hP_g hC_D_impl
  obtain ⟨C, hCov, hCimpl⟩ := hbuild C₀ hC₀_ov
  rw [hC₀_mat, implementsPlaced_iff] at hCimpl
  refine ⟨C, hCov, ?_⟩
  rw [implementsWithAncilla_iff_entries]
  intro y x
  have hx_anc : Fin.append x (dualRailZero a) ∘ ancEmb = dualRailZero a :=
    funext fun j ↦ by simp [ancEmb, Fin.append_right]
  rw [hCimpl y (Fin.append x (dualRailZero a)) hx_anc, place_apply]
  have hiff : (∀ j : Fin (n + 2 * a), (¬∃ i : Fin n, sysEmb i = j) →
      y j = Fin.append x (dualRailZero a) j) ↔
      (fun j : Fin (2 * a) ↦ y (Fin.natAdd n j)) = dualRailZero a := by
    constructor
    · intro h
      funext j
      have hno : ¬∃ i : Fin n, sysEmb i = Fin.natAdd n j := by
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi; simp [sysEmb] at this; omega
      simpa [Fin.append_right] using h (Fin.natAdd n j) hno
    · intro h j hno
      revert hno
      refine Fin.addCases (fun i hno ↦ absurd ⟨i, rfl⟩ hno)
        (fun r _ ↦ by simpa [Fin.append_right] using congrFun h r) j
  have hcomp_x : Fin.append x (dualRailZero a) ∘ sysEmb = x :=
    funext fun i ↦ by simp [sysEmb, Fin.append_left]
  rw [if_congr hiff rfl rfl, hcomp_x]
  rfl

/-- Implementing the 1-dimensional phase sector `liftSector (restrictSector U hU k)` for `k = 0`
or `k = n` using a dedicated dual-rail phase pair `(p₀, p₁) = |01⟩` and `n + 1` cascade pairs. -/
private theorem controlledSingleExcitation_phaseSector {n : ℕ}
    (U : Gate n) (hU : IsParticleConserving U) (b : Bool) :
    let k : ℕ := if b then n else 0
    ∃ C : Circuit (n + 2 * (n + 2)),
      C.IsOver controlledSingleExcitationGateSet ∧
      ImplementsWithAncilla (dualRailZero (n + 2)) C
        (liftSector (restrictSector U hU k)) := by
  intro k
  let x₀ : Fin n → Bool := fun _ ↦ b
  have hx₀_w : hammingWeight x₀ = k := by
    cases b
    · simp [x₀, k, hammingWeight_allFalse]
    · simp [x₀, k, hammingWeight_allTrue]
  have hx₀_unique : ∀ x : Fin n → Bool, hammingWeight x = k ↔ x = x₀ := by
    intro x
    constructor
    · intro hx
      cases b
      · simp only [k, Bool.false_eq_true, ↓reduceIte] at hx
        funext i
        by_contra hi
        have htrue : x i = true := by cases h : x i <;> simp_all [x₀]
        have hpos : 0 < hammingWeight x := by
          rw [hammingWeight_eq_card]
          exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, htrue⟩⟩
        omega
      · simp only [k, ↓reduceIte] at hx
        funext i
        by_contra hi
        have hfalse : x i = false := by cases h : x i <;> simp_all [x₀]
        have hlt : hammingWeight x < n := by
          rw [hammingWeight_eq_card]
          have hsub : univ.filter (fun j : Fin n ↦ x j = true) ⊂ (univ : Finset (Fin n)) := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
            exact ⟨i, mem_univ i, by simp [hfalse]⟩
          simpa using Finset.card_lt_card hsub
        omega
    · rintro rfl; exact hx₀_w
  let z : ℂ := U.1 x₀ x₀
  have hz_unit : z * star z = 1 := by
    have hV := Matrix.mem_unitaryGroup_iff.mp (restrictSector U hU k).2
    have h00 := congrFun (congrFun hV ⟨x₀, hx₀_w⟩) ⟨x₀, hx₀_w⟩
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left rfl,
      Finset.sum_eq_single ⟨x₀, hx₀_w⟩] at h00
    · simpa [z, Matrix.star_apply, restrictSector_apply] using h00
    · intro w _ hw
      exfalso; apply hw; exact Subtype.ext ((hx₀_unique w.1).mp w.2)
    · intro h; exact absurd (mem_univ _) h
  let D2 : unitaryGroup Bool ℂ := diagUnitary2 z 1 hz_unit (by simp)
  let ctrl : Fin n ↪ Fin (n + 2 * (n + 2)) := Fin.castAddEmb (2 * (n + 2))
  let tgt : Fin 2 ↪ Fin (n + 2 * (n + 2)) :=
    ⟨fun j ↦ Fin.natAdd n ⟨j.val, by omega⟩, fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp at this; omega)⟩
  let ancRest : Fin (2 * max n 1) ↪ Fin (n + 2 * (n + 2)) :=
    ⟨fun j ↦ Fin.natAdd n ⟨j.val + 2, by omega⟩, fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp at this; omega)⟩
  have hct : ∀ i j, ctrl i ≠ tgt j := fun i j h ↦ by
    have := congrArg Fin.val h; simp [ctrl, tgt] at this; omega
  have hca : ∀ i j, ctrl i ≠ ancRest j := fun i j h ↦ by
    have := congrArg Fin.val h; simp [ctrl, ancRest] at this; omega
  have hta : ∀ i j, tgt i ≠ ancRest j := fun i j h ↦ by
    have := congrArg Fin.val h; simp [tgt, ancRest] at this; omega
  obtain ⟨C, hCov, hCimpl⟩ :=
    multiControlledSingleExcitation_decompose_placed ctrl tgt ancRest hct hca hta x₀ D2
  rw [implementsPlaced_iff] at hCimpl
  refine ⟨C, hCov, ?_⟩
  rw [implementsWithAncilla_iff_entries]
  intro y x
  let xFull : Fin (n + 2 * (n + 2)) → Bool := Fin.append x (dualRailZero (n + 2))
  have hx_rest : xFull ∘ ancRest = dualRailZero (max n 1) := by
    funext j
    have hmod : (j.val + 2) % 2 = j.val % 2 := by omega
    change Fin.append x (dualRailZero (n + 2)) (Fin.natAdd n ⟨j.val + 2, by omega⟩) =
      dualRailZero (max n 1) j
    rw [Fin.append_right]
    simp [dualRailZero_apply, hmod]
  change (Circuit.matrix C).1 y xFull = _
  rw [hCimpl y xFull hx_rest, place_multiControlledSingleExcitation_apply]
  have hx_tgt : xFull ∘ tgt = ket01 := by
    funext j
    change Fin.append x (dualRailZero (n + 2)) (Fin.natAdd n ⟨j.val, by omega⟩) = ket01 j
    rw [Fin.append_right]
    fin_cases j <;> simp [dualRailZero_apply, ket01_apply]
  have hx_ctrl : xFull ∘ ctrl = x := funext fun i ↦ by simp [xFull, ctrl, Fin.append_left]
  rw [hx_tgt, hx_ctrl]
  have hD2_ket01 (w : Fin 2 → Bool) :
      (singleExcitationGate D2 : Matrix _ _ ℂ) w ket01 = if w = ket01 then z else 0 := by
    rw [singleExcitationGate_apply, twoLevelUnitary_apply]
    by_cases hw : w = ket01
    · subst hw; simp [D2, diagUnitary2_apply]
    · by_cases hw' : w = ket10
      · subst hw'; simp [D2, diagUnitary2_apply, ket01_ne_ket10.symm]
      · simp [hw, hw']
  simp_rw [hD2_ket01]
  have hoff_iff : ((∀ w : Fin (n + 2 * (n + 2)), (∀ j : Fin 2, tgt j ≠ w) → y w = xFull w) ∧
      y ∘ tgt = ket01) ↔
      (fun j : Fin (2 * (n + 2)) ↦ y (Fin.natAdd n j)) = dualRailZero (n + 2) ∧
      (fun i : Fin n ↦ y (Fin.castAdd (2 * (n + 2)) i)) = x := by
    constructor
    · rintro ⟨hoff, ht⟩
      refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
      · by_cases hj : j.val < 2
        · have hj2 := congrFun ht ⟨j.val, hj⟩
          have hj_eq : j = ⟨j.val, j.isLt⟩ := rfl
          have heq : Fin.natAdd n j = tgt ⟨j.val, hj⟩ := Fin.ext rfl
          rw [heq]
          rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
          · have : (⟨j.val, hj⟩ : Fin 2) = 0 := Fin.ext h0
            rw [this] at hj2 ⊢
            simpa [dualRailZero_apply, ket01_apply, h0] using hj2
          · have : (⟨j.val, hj⟩ : Fin 2) = 1 := Fin.ext h1
            rw [this] at hj2 ⊢
            simpa [dualRailZero_apply, ket01_apply, h1] using hj2
        · have hno : ∀ r : Fin 2, tgt r ≠ Fin.natAdd n j := fun r hr ↦ by
            have := congrArg Fin.val hr; simp [tgt] at this; omega
          simpa [xFull, Fin.append_right] using hoff (Fin.natAdd n j) hno
      · have hno : ∀ r : Fin 2, tgt r ≠ Fin.castAdd (2 * (n + 2)) i := fun r hr ↦ by
          have := congrArg Fin.val hr; simp [tgt] at this; omega
        simpa [xFull, Fin.append_left] using hoff (Fin.castAdd (2 * (n + 2)) i) hno
    · rintro ⟨ha, hs⟩
      refine ⟨fun w hw ↦ ?_, funext fun r ↦ ?_⟩
      · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) w
        · simpa [xFull, Fin.append_left] using congrFun hs i
        · simpa [xFull, Fin.append_right] using congrFun ha j
      · have h0 := congrFun ha ⟨r.val, by omega⟩
        change y (Fin.natAdd n ⟨r.val, by omega⟩) = ket01 r
        rw [h0, dualRailZero_apply]
        fin_cases r <;> rfl
  rw [liftSector_apply]
  by_cases hanc : (fun j : Fin (2 * (n + 2)) ↦ y (Fin.natAdd n j)) = dualRailZero (n + 2)
  · simp only [hanc, ↓reduceIte]
    by_cases hsys : (fun i : Fin n ↦ y (Fin.castAdd (2 * (n + 2)) i)) = x
    · have h1 := hoff_iff.mpr ⟨hanc, hsys⟩
      rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left h1.2]
      simp only [hsys]
      by_cases hx0 : x = x₀
      · subst hx0
        simp [hx₀_w, restrictSector_apply, z]
      · have hwk : hammingWeight x ≠ k := fun h ↦ hx0 ((hx₀_unique x).mp h)
        simp [hx0, hwk]
    · have hnot : ¬((∀ w : Fin (n + 2 * (n + 2)), (∀ j : Fin 2, tgt j ≠ w) → y w = xFull w) ∧
          y ∘ tgt = ket01) := fun h ↦ hsys (hoff_iff.mp h).2
      have hleft : (if ∀ w : Fin (n + 2 * (n + 2)), (∀ j : Fin 2, tgt j ≠ w) → y w = xFull w then
            if x = x₀ then if y ∘ tgt = ket01 then z else 0
            else if y ∘ tgt = ket01 then 1 else 0
          else 0) = 0 := by
        split_ifs with h1 _ h2 h2 <;> first | rfl | exact absurd ⟨h1, h2⟩ hnot
      rw [hleft]
      by_cases hyk : hammingWeight (fun i : Fin n ↦ y (Fin.castAdd (2 * (n + 2)) i)) = k
      · by_cases hxk : hammingWeight x = k
        · exfalso; apply hsys
          exact ((hx₀_unique _).mp hyk).trans ((hx₀_unique x).mp hxk).symm
        · simp [hyk, hxk]
      · simp [hyk, hsys]
  · simp only [hanc, ↓reduceIte]
    have hnot : ¬((∀ w : Fin (n + 2 * (n + 2)), (∀ j : Fin 2, tgt j ≠ w) → y w = xFull w) ∧
        y ∘ tgt = ket01) := fun h ↦ hanc (hoff_iff.mp h).1
    split_ifs with h1 _ h2 h2 <;> first | rfl | exact absurd ⟨h1, h2⟩ hnot

/-- **Main Theorem 2 — Full universality for all particle-conserving unitaries across all sectors**
(Section 3 of `arXiv:2106.13839`): for ANY `n : ℕ` and ANY particle-conserving `n`-qubit unitary
`U : Gate n` (`[U, N] = 0`), there exists a circuit `C` over `controlledSingleExcitationGateSet`
using `2 * (n + 2)` dual-rail ancilla qubits initialized in `|01⟩^{⊗ (n + 2)}` that implements `U`
exactly across all `n + 1` particle sectors simultaneously and returns all ancillas cleanly to
`|01⟩^{⊗ (n + 2)}`. -/
theorem controlledSingleExcitation_universal_particleConserving {n : ℕ}
    (U : Gate n) (hU : IsParticleConserving U) :
    ∃ C : Circuit (n + 2 * (n + 2)),
      C.IsOver controlledSingleExcitationGateSet ∧
      ImplementsWithAncilla (dualRailZero (n + 2)) C U := by
  have hsector : ∀ k : Fin (n + 1),
      ∃ C : Circuit (n + 2 * (n + 2)),
        C.IsOver controlledSingleExcitationGateSet ∧
        ImplementsWithAncilla (dualRailZero (n + 2)) C
          (liftSector (restrictSector U hU k.val)) := by
    intro k
    by_cases hk0 : k.val = 0
    · rw [hk0]
      exact controlledSingleExcitation_phaseSector U hU false
    · by_cases hkn : k.val = n
      · rw [hkn]
        exact controlledSingleExcitation_phaseSector U hU true
      · have hk1 : 1 ≤ k.val := by omega
        have hk_lt : k.val + 1 ≤ n := by omega
        obtain ⟨C₀, hC₀_ov, hC₀_impl⟩ :=
          controlledSingleExcitation_universal_fixedParticle hk1 hk_lt (restrictSector U hU k.val)
        let a : ℕ := max (n - 2) 1
        have ha_le : a ≤ n + 2 := by simp only [a]; omega
        let emb : Fin (n + 2 * a) ↪ Fin (n + 2 * (n + 2)) :=
          ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        refine ⟨Circuit.mapWires emb C₀, circuit_isOver_mapWires emb hC₀_ov, ?_⟩
        rw [implementsWithAncilla_iff_entries] at hC₀_impl ⊢
        intro y x
        let xFull : Fin (n + 2 * (n + 2)) → Bool := Fin.append x (dualRailZero (n + 2))
        change (Circuit.matrix (Circuit.mapWires emb C₀)).1 y xFull = _
        rw [Circuit.matrix_mapWires]
        have hx_emb : xFull ∘ emb = Fin.append x (dualRailZero a) := by
          funext i
          refine Fin.addCases (fun is ↦ ?_) (fun ia ↦ ?_) i
          · have hfin : emb (Fin.castAdd (2 * a) is) = Fin.castAdd (2 * (n + 2)) is :=
              Fin.ext rfl
            simp [Function.comp_apply, hfin, xFull, Fin.append_left]
          · have hfin : emb (Fin.natAdd n ia) = Fin.natAdd n ⟨ia.val, by omega⟩ :=
              Fin.ext rfl
            rw [Function.comp_apply, hfin]
            change Fin.append x (dualRailZero (n + 2)) (Fin.natAdd n ⟨ia.val, by omega⟩) =
              Fin.append x (dualRailZero a) (Fin.natAdd n ia)
            rw [Fin.append_right, Fin.append_right]
            simp [dualRailZero_apply]
        have hy_sys : (fun i : Fin n ↦ (y ∘ emb) (Fin.castAdd (2 * a) i)) =
            fun i : Fin n ↦ y (Fin.castAdd (2 * (n + 2)) i) := by
          funext i; rfl
        have hagree_iff : (AgreeOff emb y xFull ∧
            (fun j : Fin (2 * a) ↦ (y ∘ emb) (Fin.natAdd n j)) = dualRailZero a) ↔
            (fun j : Fin (2 * (n + 2)) ↦ y (Fin.natAdd n j)) = dualRailZero (n + 2) := by
          constructor
          · rintro ⟨hag, hlow⟩
            funext j
            by_cases hj : j.val < 2 * a
            · have h0 := congrFun hlow ⟨j.val, hj⟩
              have hfin : emb (Fin.natAdd n ⟨j.val, hj⟩) = Fin.natAdd n j := Fin.ext rfl
              rw [Function.comp_apply, hfin] at h0
              rw [h0, dualRailZero_apply, dualRailZero_apply]
            · have hno : ∀ i : Fin (n + 2 * a), emb i ≠ Fin.natAdd n j := fun i hi ↦ by
                have := congrArg Fin.val hi
                change i.val = n + j.val at this
                omega
              simpa [xFull, Fin.append_right] using hag (Fin.natAdd n j) hno
          · intro hfull
            refine ⟨fun w hw ↦ ?_, funext fun j ↦ ?_⟩
            · revert hw
              refine Fin.addCases (fun is hw ↦ ?_) (fun ja _ ↦ ?_) w
              · have heq : emb (Fin.castAdd (2 * a) is) = Fin.castAdd (2 * (n + 2)) is :=
                  Fin.ext rfl
                exact absurd heq (hw (Fin.castAdd (2 * a) is))
              · simpa [xFull, Fin.append_right] using congrFun hfull ja
            · have h0 := congrFun hfull ⟨j.val, by omega⟩
              have hfin : emb (Fin.natAdd n j) = Fin.natAdd n ⟨j.val, by omega⟩ := Fin.ext rfl
              rw [Function.comp_apply, hfin, h0, dualRailZero_apply, dualRailZero_apply]
        by_cases hfull : (fun j : Fin (2 * (n + 2)) ↦ y (Fin.natAdd n j)) = dualRailZero (n + 2)
        · have h1 := hagree_iff.mpr hfull
          rw [ite_eq_left h1.1, hx_emb, hC₀_impl (y ∘ emb) x, ite_eq_left h1.2,
            ite_eq_left hfull, hy_sys]
        · rw [ite_eq_right hfull]
          by_cases hag : AgreeOff emb y xFull
          · rw [ite_eq_left hag, hx_emb, hC₀_impl (y ∘ emb) x]
            have hnot : (fun j : Fin (2 * a) ↦ (y ∘ emb) (Fin.natAdd n j)) ≠ dualRailZero a :=
              fun h ↦ hfull (hagree_iff.mp ⟨hag, h⟩)
            rw [ite_eq_right hnot]
          · rw [ite_eq_right hag]
  have hfold : ∀ (L : List (Fin (n + 1))),
      ∃ C : Circuit (n + 2 * (n + 2)),
        C.IsOver controlledSingleExcitationGateSet ∧
        ImplementsWithAncilla (dualRailZero (n + 2)) C
          (L.foldl (fun (acc : Gate n) k ↦ acc * liftSector (restrictSector U hU k.val))
            (1 : Gate n)) := by
    intro L
    suffices haux : ∀ (L : List (Fin (n + 1))) (init : Gate n) (C_init : Circuit (n + 2 * (n + 2))),
        C_init.IsOver controlledSingleExcitationGateSet →
        ImplementsWithAncilla (dualRailZero (n + 2)) C_init init →
        ∃ C : Circuit (n + 2 * (n + 2)),
          C.IsOver controlledSingleExcitationGateSet ∧
          ImplementsWithAncilla (dualRailZero (n + 2)) C
            (L.foldl (fun (acc : Gate n) k ↦ acc * liftSector (restrictSector U hU k.val)) init) by
      exact haux L 1 [] (by intro g hg; simp at hg) (ImplementsWithAncilla.nil _)
    intro L'
    induction L' with
    | nil =>
      intro init C_init hCov hImpl
      exact ⟨C_init, hCov, hImpl⟩
    | cons k ks ih =>
      intro init C_init hCov hImpl
      obtain ⟨C_k, hC_k_ov, hC_k_impl⟩ := hsector k
      exact ih (init * liftSector (restrictSector U hU k.val)) (C_k ++ C_init)
        (circuit_isOver_append hC_k_ov hCov) (hC_k_impl.append hImpl)
  obtain ⟨C, hCov, hImpl⟩ := hfold (List.finRange (n + 1))
  rw [← eq_prod_liftSector_restrictSector U hU] at hImpl
  exact ⟨C, hCov, hImpl⟩

end Papers.arxiv_2106_13839
