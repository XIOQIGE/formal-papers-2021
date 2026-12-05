module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_11549.MainTheorem

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Matroids $T_{k,n}$ and Corollary 1.6

Formalization of the minimal matroid $T_{k,n} = \mathrm{SM}_n(\{2, \ldots, k, n\})$
(`0`-indexed `{1, ..., k - 1, n - 1}`), its isomorphism with `[(1, k - 1), (n - k - 1, 1)]`,
the binomial identity `\eqref{feq}`, and `Corollary \ref{coro2}` (Ferroni's explicit Ehrhart
polynomial formula `\eqref{ehr}` and Ehrhart positivity of $T_{k,n}$) for Neil J. Y. Fan and
Yao Li, *On the Ehrhart Polynomial of Schubert Matroids* (`arXiv:2110.11549`).

## Main declarations

- **Minimal matroid $T_{k,n}$**: `minimalSet`, `minimalSet_def`, `mem_minimalSet_iff`,
  `minimalSet_card`, `minimalMatroid`, `minimalMatroid_def`, `minimalMatroid_E`,
  `minimalMatroid_rank`, `connected_minimalMatroid`, `basePolytopeDim_minimalMatroid`.
- **Simplicial Ehrhart polynomials and binomial identity**: `binomPoly`, `binomPoly_def`,
  `binomPoly_eval_nat`, `minimal_binomial_identity` (`\eqref{feq}`).
- **Corollary 1.6 (`Corollary \ref{coro2}`)**: `minimalEhrhartPoly`, `minimalEhrhartPoly_def`,
  `minimalEhrhartPoly_eval`, `isEhrhartPoly_minimalMatroid`, `isEhrhartPositive_minimalMatroid`.

## Source correspondence

In `main.tex`: Section 1 (`main.tex:228-245`) and Section 4
(`main.tex:873-922`).

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2110_11549

/-! ### 1. Minimal Matroids $T_{k,n}$ -/

section MinimalMatroids

/-- `0`-indexed defining set `{1, ..., k - 1, n - 1}` of the minimal matroid `T_{k,n}`
(`1`-indexed `{2, ..., k, n}`, `main.tex:232, 877`). -/
def minimalSet (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (1 ≤ i.1 ∧ i.1 < k) ∨ i.1 + 1 = n

theorem minimalSet_def (k n : ℕ) :
    minimalSet k n =
      Finset.univ.filter fun i : Fin n ↦ (1 ≤ i.1 ∧ i.1 < k) ∨ i.1 + 1 = n := by
  simp only [minimalSet]

@[simp, grind =]
theorem mem_minimalSet_iff (k n : ℕ) (i : Fin n) :
    i ∈ minimalSet k n ↔ (1 ≤ i.1 ∧ i.1 < k) ∨ i.1 + 1 = n := by
  simp [minimalSet]

theorem minimalSet_card {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalSet k n).card = k := by
  let f : Fin k → Fin n := fun j ↦
    if hj : j.1 + 1 < k then ⟨j.1 + 1, by omega⟩ else ⟨n - 1, by omega⟩
  have hf_img : Finset.univ.image f = minimalSet k n := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_minimalSet_iff]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j.1 + 1 < k
      · simp only [f, hj, ↓reduceDIte, Fin.val_mk]; left; exact ⟨by omega, trivial⟩
      · simp only [f, hj, ↓reduceDIte, Fin.val_mk]; right; omega
    · rintro (⟨h1, h2⟩ | hlast)
      · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
        have hlt : (i.1 - 1) + 1 < k := by omega
        simp only [f, hlt, ↓reduceDIte, Fin.ext_iff]; omega
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        have hnot : ¬ ((k - 1) + 1 < k) := by omega
        simp only [f, hnot, ↓reduceDIte, Fin.ext_iff]; omega
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    by_cases h1 : j₁.1 + 1 < k <;> by_cases h2 : j₂.1 + 1 < k
    · simp only [f, h1, h2, ↓reduceDIte, Fin.ext_iff] at h
      exact Fin.ext (by omega)
    · simp only [f, h1, h2, ↓reduceDIte, Fin.ext_iff] at h; omega
    · simp only [f, h1, h2, ↓reduceDIte, Fin.ext_iff] at h; omega
    · simp only [f, h1, h2, ↓reduceDIte] at h
      have hj₁ := j₁.isLt; have hj₂ := j₂.isLt; exact Fin.ext (by omega)
  rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- The minimal matroid `T_{k,n} = SM_n({2, ..., k, n})` (`main.tex:230-233`). -/
def minimalMatroid (k n : ℕ) : Matroid (Fin n) :=
  schubertMatroid (minimalSet k n)

theorem minimalMatroid_def (k n : ℕ) :
    minimalMatroid k n = schubertMatroid (minimalSet k n) := by
  simp only [minimalMatroid]

@[simp, grind =]
theorem minimalMatroid_E (k n : ℕ) : (minimalMatroid k n).E = Set.univ := by
  simp only [minimalMatroid_def, schubertMatroid_E]

@[simp]
theorem minimalMatroid_rank {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).rank = k := by
  rw [minimalMatroid_def, schubertMatroid_rank, minimalSet_card hk hkn]

theorem connected_minimalMatroid {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).Connected := by
  rw [minimalMatroid_def, schubertMatroid_def]
  exact connected_lowerSchubertMatroid_of_zero_notMem_of_last_mem (by omega)
    (by simp [mem_minimalSet_iff]; omega) (by simp [mem_minimalSet_iff]; omega)

theorem basePolytopeDim_minimalMatroid {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).basePolytopeDim = n - 1 := by
  rw [minimalMatroid_def, schubertMatroid_def]
  exact basePolytopeDim_lowerSchubertMatroid_of_zero_notMem_of_last_mem (by omega)
    (by simp [mem_minimalSet_iff]; omega) (by simp [mem_minimalSet_iff]; omega)

theorem blocksLen_minimalBlocks {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    blocksLen [(1, k - 1), (n - k - 1, 1)] = n := by
  simp only [blocksLen_cons, blocksLen_nil, Nat.add_zero]; omega

/-- For `2 ≤ k < n`, `blocksSet [(1, k - 1), (n - k - 1, 1)]` maps onto `minimalSet k n` under
`Fin.castOrderIso` (`main.tex:230, 883`). -/
theorem blocksSet_minimalBlocks {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    (blocksSet [(1, k - 1), (n - k - 1, 1)]).map
      (Fin.castOrderIso (blocksLen_minimalBlocks hk hkn)).toEmbedding = minimalSet k n := by
  ext i
  simp only [Finset.mem_map, RelIso.coe_toEmbedding, mem_blocksSet_iff,
    blocksMembership_cons, blocksMembership_nil, mem_minimalSet_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [Fin.castOrderIso_apply, Fin.val_cast]
    by_cases h1 : j.1 < 1
    · simp [h1] at hj
    · by_cases h2 : j.1 < 1 + (k - 1)
      · left; omega
      · simp only [h1, h2, ↓reduceIte] at hj
        have hjlt : j.1 < n := j.isLt.trans_eq (blocksLen_minimalBlocks hk hkn)
        by_cases h3 : j.1 - (1 + (k - 1)) < n - k - 1
        · simp [h3] at hj
        · right; omega
  · intro hi
    refine ⟨⟨i.1, by rw [blocksLen_minimalBlocks hk hkn]; exact i.isLt⟩, ?_, Fin.ext rfl⟩
    rcases hi with ⟨h1, h2⟩ | hlast
    · simp [show ¬ (i.1 < 1) by omega, show i.1 < 1 + (k - 1) by omega]
    · simp [show ¬ (i.1 < 1) by omega, show ¬ (i.1 < 1 + (k - 1)) by omega,
        show ¬ (i.1 - (1 + (k - 1)) < n - k - 1) by omega,
        show i.1 - (1 + (k - 1)) < n - k - 1 + 1 by omega]

/-- Canonical isomorphism `blocksSchubert [(1, k - 1), (n - k - 1, 1)] ≅ minimalMatroid k n`. -/
def blocksSchubert_minimalBlocks_iso {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    (blocksSchubert [(1, k - 1), (n - k - 1, 1)]).Iso (minimalMatroid k n) := by
  let e := Fin.castOrderIso (blocksLen_minimalBlocks hk hkn)
  refine Matroid.Iso.ofEquiv (f := e.toEquiv) (Matroid.ext_isBase ?_ fun B _ ↦ ?_)
  · rw [Matroid.mapEquiv_ground_eq, blocksSchubert_def, schubertMatroid_E,
      minimalMatroid_E, Set.image_univ, Equiv.range_eq_univ]
  · obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
    rw [Matroid.mapEquiv_isBase_iff, blocksSchubert_def, minimalMatroid_def]
    have himg : e.toEquiv.symm '' (Bf : Set (Fin n)) =
        ((Bf.map e.symm.toEmbedding :
          Finset (Fin (blocksLen [(1, k - 1), (n - k - 1, 1)]))) : Set _) := by
      ext x; simp
    rw [himg, schubertMatroid_isBase_iff, schubertMatroid_isBase_iff,
      ← Finset.galeLe_map_orderEmbedding_iff e.toOrderEmbedding]
    have hmap : (Bf.map e.symm.toEmbedding).map e.toOrderEmbedding.toEmbedding = Bf := by
      ext y; simp only [Finset.mem_map]
      exact ⟨fun ⟨z, ⟨w, hw, hzw⟩, hzy⟩ ↦ by rw [← hzy, ← hzw]; simpa [e] using hw,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, by simp [e]⟩⟩
    rw [hmap]
    change Bf.GaleLe ((blocksSet [(1, k - 1), (n - k - 1, 1)]).map e.toEmbedding) ↔ _
    rw [show (blocksSet [(1, k - 1), (n - k - 1, 1)]).map e.toEmbedding = minimalSet k n from
      blocksSet_minimalBlocks hk hkn]

theorem ehrhartCount_minimalMatroid_eq_blocksSchubert {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (t : ℕ) :
    (minimalMatroid k n).ehrhartCount t =
      (blocksSchubert [(1, k - 1), (n - k - 1, 1)]).ehrhartCount t :=
  (blocksSchubert_minimalBlocks_iso hk hkn).symm.ehrhartCount_eq t

end MinimalMatroids

/-! ### 2. Simplicial Basis Polynomials, Binomial Identity `\eqref{feq}`, and Corollary 1.6 -/

section MinimalEhrhart

private lemma minimal_binomial_base (s k : ℕ) (hs : 1 ≤ s) :
    ∑ j ∈ Finset.range k, (j + s - 1).choose (s - 1) = (s + k - 1).choose s := by
  induction k with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      cases k with
      | zero =>
          rw [Nat.add_zero, Nat.zero_add, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega),
            Nat.zero_add, show s + 1 - 1 = s by omega, Nat.choose_self]
      | succ k =>
          have h1 : s + (k + 1) - 1 = s + k := by omega
          have h2 : k + 1 + s - 1 = s + k := by omega
          have h3 : s + (k + 1 + 1) - 1 = s + k + 1 := by omega
          rw [h1, h2, h3]
          have hch := Nat.choose_succ_succ (s + k) (s - 1)
          have hsk1 : (s + k).succ = s + k + 1 := rfl
          have hss : (s - 1).succ = s := by omega
          rw [hsk1, hss] at hch
          omega

private lemma minimal_binomial_diff (s t k : ℕ) (hs : 1 ≤ s) :
    ∑ j ∈ Finset.range k,
        (((t + 1 + s).choose s * (j + s - 1).choose (s - 1) * (t + 1 + j).choose j : ℤ) -
         ((t + s).choose s * (j + s - 1).choose (s - 1) * (t + j).choose j : ℤ)) =
      if k = 0 then 0
      else ((s + k - 1).choose s * (t + s).choose (s - 1) * (t + k).choose (k - 1) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      cases k with
      | zero =>
          simp only [↓reduceIte, zero_add, Nat.add_zero, Nat.sub_self, Nat.choose_zero_right,
            Nat.choose_self]
          have h1 : (t + 1 + s).choose s = (t + s).choose (s - 1) + (t + s).choose s := by
            have h := Nat.choose_succ_succ (t + s) (s - 1)
            have h1' : (t + s).succ = t + 1 + s := by omega
            have h2' : (s - 1).succ = s := by omega
            rw [h1', h2'] at h; omega
          have hch : ((t + 1 + s).choose s : ℤ) =
              ((t + s).choose (s - 1) : ℤ) + ((t + s).choose s : ℤ) := by exact_mod_cast h1
          have hprod : ((t + 1 : ℕ) : ℤ) * ((t + s).choose (s - 1) : ℤ) =
              ((s : ℕ) : ℤ) * ((t + s).choose s : ℤ) := by
            have hnat := Nat.choose_succ_right_eq (t + s) (s - 1)
            have hs1 : s - 1 + 1 = s := by omega
            have hs2 : t + s - (s - 1) = t + 1 := by omega
            rw [hs1, hs2] at hnat
            exact_mod_cast (by linarith : (t + 1) * (t + s).choose (s - 1) = s * (t + s).choose s)
          have hs0 : s + 1 - 1 = s := by omega
          rw [hs0, Nat.choose_self]
          push_cast
          linarith
      | succ k' =>
          set k : ℕ := k' + 1
          have hk1 : 1 ≤ k := by omega
          have hne0 : ¬ (k = 0) := by omega
          simp only [hne0, ↓reduceIte]
          set A : ℤ := ((t + s).choose (s - 1) : ℤ)
          set S1 : ℤ := ((t + 1 + s).choose s : ℤ)
          set S0 : ℤ := ((t + s).choose s : ℤ)
          set B : ℤ := ((k + s - 1).choose (s - 1) : ℤ)
          set C : ℤ := ((s + k - 1).choose s : ℤ)
          set C1 : ℤ := ((s + (k + 1) - 1).choose s : ℤ)
          set D : ℤ := ((t + k).choose (k - 1) : ℤ)
          set E0 : ℤ := ((t + k).choose k : ℤ)
          set E1 : ℤ := ((t + 1 + k).choose k : ℤ)
          set F1 : ℤ := ((t + (k + 1)).choose (k + 1 - 1) : ℤ)
          have hS : S1 = A + S0 := by
            dsimp only [S1, A, S0]
            have h := Nat.choose_succ_succ (t + s) (s - 1)
            have h1 : (t + s).succ = t + 1 + s := by omega
            have h2 : (s - 1).succ = s := by omega
            rw [h1, h2] at h; exact_mod_cast (by omega : (t + 1 + s).choose s =
              (t + s).choose (s - 1) + (t + s).choose s)
          have hSA : (s : ℤ) * S0 = (t + 1 : ℤ) * A := by
            have h := Nat.choose_succ_right_eq (t + s) (s - 1)
            have h1 : s - 1 + 1 = s := by omega
            have h2 : t + s - (s - 1) = t + 1 := by omega
            rw [h1, h2] at h
            dsimp only [S0, A]
            exact_mod_cast (by linarith :
              s * (t + s).choose s = (t + 1) * (t + s).choose (s - 1))
          have hCk : (s : ℤ) * C = (k : ℤ) * B := by
            have h := Nat.choose_succ_right_eq (s + k - 1) (s - 1)
            have h1 : s - 1 + 1 = s := by omega
            have h2 : s + k - 1 - (s - 1) = k := by omega
            rw [h1, h2] at h
            dsimp only [C, B]
            rw [show k + s - 1 = s + k - 1 by omega]
            exact_mod_cast (by linarith :
              s * (s + k - 1).choose s = k * (s + k - 1).choose (s - 1))
          have hC1 : (k : ℤ) * C1 = (s + k : ℤ) * C := by
            dsimp only [C1, C]
            rw [show s + (k + 1) - 1 = s + k by omega]
            have h1 := Nat.add_one_mul_choose_eq (s + k - 1) (k - 1)
            rw [show s + k - 1 + 1 = s + k by omega, show k - 1 + 1 = k by omega] at h1
            have hsym1 : (s + k - 1).choose (k - 1) = (s + k - 1).choose s := by
              rw [← Nat.choose_symm (by omega), show s + k - 1 - (k - 1) = s by omega]
            have hsym2 : (s + k).choose k = (s + k).choose s := by
              rw [← Nat.choose_symm (by omega), show s + k - k = s by omega]
            rw [hsym1, hsym2] at h1
            exact_mod_cast (by linarith : k * (s + k).choose s = (s + k) * (s + k - 1).choose s)
          have hE : E1 = D + E0 := by
            dsimp only [E1, D, E0]
            have h := Nat.choose_succ_succ (t + k) (k - 1)
            have h1 : (t + k).succ = t + 1 + k := by omega
            have h2 : (k - 1).succ = k := by omega
            rw [h1, h2] at h; exact_mod_cast (by omega : (t + 1 + k).choose k =
              (t + k).choose (k - 1) + (t + k).choose k)
          have hE0 : (k : ℤ) * E0 = (t + 1 : ℤ) * D := by
            have h := Nat.choose_succ_right_eq (t + k) (k - 1)
            have h1 : k - 1 + 1 = k := by omega
            have h2 : t + k - (k - 1) = t + 1 := by omega
            rw [h1, h2] at h
            dsimp only [E0, D]
            exact_mod_cast (by linarith :
              k * (t + k).choose k = (t + 1) * (t + k).choose (k - 1))
          have hF1 : (k : ℤ) * F1 = (t + k + 1 : ℤ) * D := by
            dsimp only [F1, D]
            rw [show t + (k + 1) = t + k + 1 by omega, show k + 1 - 1 = k by omega]
            have h := Nat.add_one_mul_choose_eq (t + k) (k - 1)
            rw [show k - 1 + 1 = k by omega] at h
            exact_mod_cast (by linarith :
              k * (t + k + 1).choose k = (t + k + 1) * (t + k).choose (k - 1))
          apply Int.eq_of_mul_eq_mul_left (show (s : ℤ) * ((k : ℤ) * (k : ℤ)) ≠ 0 by positivity)
          have hLHS :
              (s : ℤ) * ((k : ℤ) * (k : ℤ)) * (C * A * D + (S1 * B * E1 - S0 * B * E0)) =
                (s : ℤ) * (k : ℤ) * (k : ℤ) * C * A * D +
                (k : ℤ) * (k : ℤ) * A * D * ((s : ℤ) * B) +
                (k : ℤ) * ((s : ℤ) * S0) * ((k : ℤ) * B) * D +
                (s : ℤ) * (k : ℤ) * B * A * ((k : ℤ) * E0) := by
            rw [hS, hE]; ring
          have hRHS :
              (s : ℤ) * ((k : ℤ) * (k : ℤ)) * (C1 * A * F1) =
                (s : ℤ) * A * ((k : ℤ) * C1) * ((k : ℤ) * F1) := by ring
          rw [hLHS, hRHS, hC1, hF1, hSA, hE0]
          have h_elim :
              (s : ℤ) * (k : ℤ) * (k : ℤ) * C * A * D +
                (k : ℤ) * (k : ℤ) * A * D * ((s : ℤ) * B) +
                (k : ℤ) * ((t + 1 : ℤ) * A) * ((k : ℤ) * B) * D +
                (s : ℤ) * (k : ℤ) * B * A * ((t + 1 : ℤ) * D) =
              (k : ℤ) * (k : ℤ) * A * D * ((s : ℤ) * C) +
                (k : ℤ) * (k : ℤ) * A * D * ((s : ℤ) * B) +
                (k : ℤ) * ((t + 1 : ℤ) * A) * ((k : ℤ) * B) * D +
                (k : ℤ) * B * A * ((t + 1 : ℤ) * D) * (s : ℤ) := by ring
          have h_target :
              (s : ℤ) * A * ((s + k : ℤ) * C) * ((t + k + 1 : ℤ) * D) =
                (s : ℤ) * (s + k : ℤ) * (t + k + 1 : ℤ) * A * D * C := by ring
          have h_rhs2 :
              (k : ℤ) * (k : ℤ) * A * D * ((s : ℤ) * C) +
                (k : ℤ) * (k : ℤ) * A * D * ((s : ℤ) * B) +
                (k : ℤ) * ((t + 1 : ℤ) * A) * ((k : ℤ) * B) * D +
                (k : ℤ) * B * A * ((t + 1 : ℤ) * D) * (s : ℤ) =
              (k : ℤ) * (k : ℤ) * A * D * ((s : ℤ) * C) +
                (k : ℤ) * A * D * (k : ℤ) * ((s : ℤ) * B) +
                (k : ℤ) * ((t + 1 : ℤ) * A) * D * ((k : ℤ) * B) +
                (k : ℤ) * A * ((t + 1 : ℤ) * D) * ((s : ℤ) * B) := by ring
          rw [h_elim, h_rhs2, h_target, hCk]
          have h_final :
              (k : ℤ) * (k : ℤ) * A * D * ((k : ℤ) * B) +
                (k : ℤ) * A * D * (k : ℤ) * ((s : ℤ) * B) +
                (k : ℤ) * ((t + 1 : ℤ) * A) * D * ((k : ℤ) * B) +
                (k : ℤ) * A * ((t + 1 : ℤ) * D) * ((s : ℤ) * B) =
              (s + k : ℤ) * (t + k + 1 : ℤ) * A * D * ((k : ℤ) * B) := by ring
          rw [h_final, ← hCk]
          ring

/-- Binomial identity `\eqref{feq}` (`main.tex:908`) for `1 ≤ s`, `1 ≤ k`, and `t : ℕ`. -/
theorem minimal_binomial_identity {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (t : ℕ) :
    (s + k - 1).choose s * ∑ j ∈ Finset.range (t + 1),
        (j + s - 1).choose (s - 1) * (j + k - 1).choose (k - 1) =
      (t + s).choose s * ∑ j ∈ Finset.range k,
        (j + s - 1).choose (s - 1) * (t + j).choose j := by
  have hZ :
      ((s + k - 1).choose s * ∑ j ∈ Finset.range (t + 1),
          (j + s - 1).choose (s - 1) * (j + k - 1).choose (k - 1) : ℤ) =
        ((t + s).choose s * ∑ j ∈ Finset.range k,
          (j + s - 1).choose (s - 1) * (t + j).choose j : ℤ) := by
    induction t with
    | zero =>
        have hsum := minimal_binomial_base s k hs
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, mul_one]
        exact_mod_cast (by simpa using hsum.symm :
          (s + k - 1).choose s * 1 = 1 * ∑ x ∈ Finset.range k, (x + s - 1).choose (s - 1))
    | succ t ih =>
        rw [Finset.sum_range_succ]
        have hmul :
            ((s + k - 1).choose s : ℤ) *
                ((∑ x ∈ Finset.range (t + 1),
                    (x + s - 1).choose (s - 1) * (x + k - 1).choose (k - 1) +
                  (t + 1 + s - 1).choose (s - 1) * (t + 1 + k - 1).choose (k - 1) : ℕ) : ℤ) =
              ((s + k - 1).choose s * ∑ j ∈ Finset.range (t + 1),
                  (j + s - 1).choose (s - 1) * (j + k - 1).choose (k - 1) : ℤ) +
                ((s + k - 1).choose s * (t + 1 + s - 1).choose (s - 1) *
                  (t + 1 + k - 1).choose (k - 1) : ℤ) := by
          push_cast; ring
        rw [hmul, ih]
        have hdiff := minimal_binomial_diff s t k hs
        have hk0 : k ≠ 0 := by omega
        simp only [hk0, ↓reduceIte] at hdiff
        have hstep :
            ((t + 1 + s).choose s *
                ∑ j ∈ Finset.range k, ((j + s - 1).choose (s - 1) * (t + 1 + j).choose j : ℤ)) -
              ((t + s).choose s *
                ∑ j ∈ Finset.range k, ((j + s - 1).choose (s - 1) * (t + j).choose j : ℤ)) =
              ((s + k - 1).choose s * (t + s).choose (s - 1) * (t + k).choose (k - 1) : ℤ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hcongr :
              ∑ j ∈ Finset.range k,
                  ((t + 1 + s).choose s *
                      ((j + s - 1).choose (s - 1) * (t + 1 + j).choose j : ℤ) -
                    (t + s).choose s *
                      ((j + s - 1).choose (s - 1) * (t + j).choose j : ℤ)) =
                ∑ j ∈ Finset.range k,
                  (((t + 1 + s).choose s * (j + s - 1).choose (s - 1) * (t + 1 + j).choose j : ℤ) -
                   ((t + s).choose s * (j + s - 1).choose (s - 1) * (t + j).choose j : ℤ)) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hcongr, hdiff]
        have hts : (t + 1 + s - 1).choose (s - 1) = (t + s).choose (s - 1) := by
          rw [show t + 1 + s - 1 = t + s by omega]
        have htk : (t + 1 + k - 1).choose (k - 1) = (t + k).choose (k - 1) := by
          rw [show t + 1 + k - 1 = t + k by omega]
        rw [hts, htk]
        push_cast at hstep ⊢
        linarith
  exact_mod_cast hZ

/-- Simplicial Ehrhart polynomial `binomPoly d (t) = \binom{t + d}{d}`. -/
noncomputable def binomPoly (d : ℕ) : ℝ[X] :=
  C ((d.factorial : ℝ)⁻¹) * ∏ r ∈ Finset.Icc 1 d, (X + C (r : ℝ))

theorem binomPoly_def (d : ℕ) :
    binomPoly d = C ((d.factorial : ℝ)⁻¹) * ∏ r ∈ Finset.Icc 1 d, (X + C (r : ℝ)) := by
  simp only [binomPoly]

private lemma Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

theorem binomPoly_eval_nat (d t : ℕ) :
    (binomPoly d).eval (t : ℝ) = ((t + d).choose d : ℝ) := by
  rw [binomPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X]
  have hprod : ∏ r ∈ Finset.Icc 1 d, ((t : ℝ) + (r : ℝ)) =
      (d.factorial : ℝ) * ((t + d).choose d : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Icc_one_succ, Finset.prod_insert (by simp), ih]
        have hch := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq (t + d) d)
        rw [show t + d + 1 = t + (d + 1) by omega] at hch
        rw [Nat.factorial_succ]
        push_cast at hch ⊢
        nlinarith
  rw [hprod, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]

private lemma binomPoly_deg_and_coeff_pos (d : ℕ) :
    (binomPoly d).natDegree = d ∧ ∀ m ≤ d, 0 < (binomPoly d).coeff m := by
  have hq : ∀ n : ℕ, (∏ r ∈ Finset.Icc 1 n, (X + C (r : ℝ))).natDegree = n ∧
      ∀ m ≤ n, 0 < (∏ r ∈ Finset.Icc 1 n, (X + C (r : ℝ))).coeff m := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Icc_one_succ, Finset.prod_insert (by simp)]
        have hlin_deg : (X + C ((n + 1 : ℕ) : ℝ)).natDegree = 1 := Polynomial.natDegree_X_add_C _
        have hp_ne : (X + C ((n + 1 : ℕ) : ℝ)) ≠ 0 := Polynomial.X_add_C_ne_zero _
        have hq_ne : (∏ r ∈ Finset.Icc 1 n, (X + C (r : ℝ))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r _ ↦ Polynomial.X_add_C_ne_zero _
        refine ⟨by rw [Polynomial.natDegree_mul hp_ne hq_ne, hlin_deg, ih.1]; omega, fun m hm ↦ ?_⟩
        rw [Polynomial.coeff_mul]
        have hlin_nn : ∀ k : ℕ, 0 ≤ (X + C ((n + 1 : ℕ) : ℝ)).coeff k := fun k ↦ by
          rcases k with _ | _ | k
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
              zero_add]
            positivity
          · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
            exact zero_le_one
          · rw [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
              Polynomial.coeff_C_succ, add_zero]
        have hq_nn : ∀ k : ℕ, 0 ≤ (∏ r ∈ Finset.Icc 1 n, (X + C (r : ℝ))).coeff k := fun k ↦ by
          by_cases hk : k ≤ n
          · exact (ih.2 k hk).le
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        have hnn : ∀ x ∈ Finset.antidiagonal m,
            0 ≤ (X + C ((n + 1 : ℕ) : ℝ)).coeff x.1 *
              (∏ r ∈ Finset.Icc 1 n, (X + C (r : ℝ))).coeff x.2 := fun x _ ↦
          mul_nonneg (hlin_nn x.1) (hq_nn x.2)
        by_cases hmn : m ≤ n
        · have h0 : 0 < (X + C ((n + 1 : ℕ) : ℝ)).coeff 0 := by
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
              zero_add]
            positivity
          have hmem : (0, m) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (zero_add m)
          exact lt_of_lt_of_le (mul_pos h0 (ih.2 m hmn)) (Finset.single_le_sum hnn hmem)
        · have hm_eq : m = n + 1 := by omega
          subst hm_eq
          have h1 : 0 < (X + C ((n + 1 : ℕ) : ℝ)).coeff 1 := by
            rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
            exact zero_lt_one
          have hmem : (1, n) ∈ Finset.antidiagonal (n + 1) :=
            Finset.mem_antidiagonal.mpr (by ring : 1 + n = n + 1)
          exact lt_of_lt_of_le (mul_pos h1 (ih.2 n le_rfl)) (Finset.single_le_sum hnn hmem)
  have hc_pos : 0 < (d.factorial : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [binomPoly_def, Polynomial.natDegree_C_mul hc_pos.ne']
    exact (hq d).1
  · rw [binomPoly_def, Polynomial.coeff_C_mul]
    exact mul_pos hc_pos ((hq d).2 m hm)

/-- Closed Ehrhart polynomial `\eqref{ehr}` (`Corollary \ref{coro2}`, `main.tex:241`) for the
minimal matroid `T_{k,n}` (`2 ≤ k < n`), and `1` outside that range. -/
noncomputable def minimalEhrhartPoly (k n : ℕ) : ℝ[X] :=
  if 2 ≤ k ∧ k < n then
    C (((n - 1).choose (k - 1) : ℝ)⁻¹) * binomPoly (n - k) *
      ∑ j ∈ Finset.range k, C (((n - k + j - 1).choose j : ℝ)) * binomPoly j
  else 1

theorem minimalEhrhartPoly_def (k n : ℕ) :
    minimalEhrhartPoly k n =
      if 2 ≤ k ∧ k < n then
        C (((n - 1).choose (k - 1) : ℝ)⁻¹) * binomPoly (n - k) *
          ∑ j ∈ Finset.range k, C (((n - k + j - 1).choose j : ℝ)) * binomPoly j
      else 1 := by
  simp only [minimalEhrhartPoly]

theorem minimalEhrhartPoly_eval {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) (t : ℕ) :
    (minimalEhrhartPoly k n).eval (t : ℝ) =
      (((n - 1).choose (k - 1) : ℝ)⁻¹) * ((t + n - k).choose (n - k) : ℝ) *
        ∑ j ∈ Finset.range k, ((n - k + j - 1).choose j : ℝ) * ((t + j).choose j : ℝ) := by
  rw [minimalEhrhartPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, hkn⟩ h]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, binomPoly_eval_nat,
    show t + (n - k) = t + n - k by omega]

/-- Ehrhart sum formula `\eqref{ehrt}` (`main.tex:898-900`) for the minimal matroid `T_{k,n}`
(`2 ≤ k < n`). -/
theorem ehrhartCount_minimalMatroid_eq_sum {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) (t : ℕ) :
    (minimalMatroid k n).ehrhartCount t =
      ∑ j ∈ Finset.range (t + 1), (j + n - k - 1).choose (n - k - 1) * (k + j - 1).choose j := by
  rw [ehrhartCount_minimalMatroid_eq_blocksSchubert hk hkn t, ehrhartCount_blocksSchubert]
  let L : List (ℕ × ℕ) := [(1, k - 1), (n - k - 1, 1)]
  have hu0 : uSeq L 0 = 1 := by simp [L, uSeq_def]
  have hu1 : uSeq L 1 = 0 := by simp [L, uSeq_def]
  have hv0 : vSeq L 0 = 0 := by simp [L, vSeq_def]
  have hv1 : vSeq L 1 = 1 := by simp [L, vSeq_def]
  let φ : ℕ → Fin L.length → ℤ := fun j i ↦ if i.1 = 0 then (j : ℤ) else -(j : ℤ)
  have hLset : latticePathSet L t = (Finset.range (t + 1)).image φ := by
    ext c
    rw [mem_latticePathSet_iff, Finset.mem_image]
    constructor
    · rintro ⟨hsum, hbd⟩
      change ∑ i : Fin 2, c i = 0 at hsum
      rw [Fin.sum_univ_two] at hsum
      have h0 := hbd 0
      change -(t : ℤ) * (vSeq L 0 : ℤ) ≤ c 0 ∧ c 0 ≤ (t : ℤ) * (uSeq L 0 : ℤ) ∧
        0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0), c m at h0
      have hf0 : Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0) = {0} := by decide
      rw [hv0, hu0, hf0, Finset.sum_singleton] at h0
      have h0_nn : 0 ≤ c 0 := h0.2.2
      have h0_le : c 0 ≤ t := by
        have hmul : ((t : ℤ) * (1 : ℕ)) = (t : ℤ) := by norm_num
        linarith [h0.2.1]
      refine ⟨(c 0).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      funext i; fin_cases i
      · simp [φ]; omega
      · simp [φ]; omega
    · rintro ⟨j, hj, rfl⟩
      have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine ⟨by change ∑ i : Fin 2, φ j i = 0; rw [Fin.sum_univ_two]; simp [φ], fun i ↦ ?_⟩
      fin_cases i
      · change -(t : ℤ) * (vSeq L 0 : ℤ) ≤ φ j 0 ∧ φ j 0 ≤ (t : ℤ) * (uSeq L 0 : ℤ) ∧
          0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0), φ j m
        have hf0 : Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 0) = {0} := by decide
        refine ⟨by rw [hv0]; simp [φ], by rw [hu0]; simp [φ]; omega, ?_⟩
        rw [hf0, Finset.sum_singleton]; simp [φ]
      · change -(t : ℤ) * (vSeq L 1 : ℤ) ≤ φ j 1 ∧ φ j 1 ≤ (t : ℤ) * (uSeq L 1 : ℤ) ∧
          0 ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 1), φ j m
        have hf1 : Finset.univ.filter (fun m : Fin 2 ↦ m ≤ 1) = {0, 1} := by decide
        refine ⟨by rw [hv1]; simp [φ]; omega, by rw [hu1]; simp [φ], ?_⟩
        rw [hf1, Finset.sum_pair (by decide)]; simp [φ]
  have hφ_inj : Set.InjOn φ (Finset.range (t + 1) : Set ℕ) := fun j₁ _ j₂ _ h ↦ by
    have h0 := congrFun h 0
    simp only [φ, Fin.val_zero, ↓reduceIte] at h0
    exact Int.ofNat.inj h0
  rw [hLset, Finset.sum_image hφ_inj]
  have hrev :
      ∑ j ∈ Finset.range (t + 1), pathWeightCount L t (φ j) =
        ∑ j ∈ Finset.range (t + 1), pathWeightCount L t (φ (t - j)) := by
    refine Finset.sum_bij (fun j _ ↦ t - j)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun b hb ↦ ⟨t - b, Finset.mem_range.mpr (by rw [Finset.mem_range] at hb; omega),
        by rw [Finset.mem_range] at hb; omega⟩)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; congr 2; omega)
  rw [hrev]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [pathWeightCount_def]
  change ∏ i : Fin 2, fCount L[i.1].1 L[i.1].2 (φ (t - j) i) t = _
  rw [Fin.prod_univ_two]
  have hL0 : L[(0 : Fin 2).1] = (1, k - 1) := rfl
  have hL1 : L[(1 : Fin 2).1] = (n - k - 1, 1) := rfl
  have hφ0 : φ (t - j) 0 = ((t - j : ℕ) : ℤ) := rfl
  have hφ1 : φ (t - j) 1 = -((t - j : ℕ) : ℤ) := rfl
  rw [hL0, hL1, hφ0, hφ1]
  have hleft : fCount 1 (k - 1) ((t - j : ℕ) : ℤ) t = (k + j - 1).choose j := by
    rw [fCount_swap, show k - 1 = (k - 1 - 1) + 1 by omega, fCount_shift]
    have hc : -((t - j : ℕ) : ℤ) + (t : ℤ) = (j : ℤ) := by omega
    rw [hc, show k - 1 - 1 + 1 = k - 1 by omega]
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.cast_zero, fCount_zero_right (Or.inl (by omega)) le_rfl (by omega)]
      simp
    · rw [fCount_zero_right (Or.inr (by omega)) (by omega) (by omega), Int.toNat_natCast]
      congr 1; omega
  have hright : fCount (n - k - 1) 1 (-((t - j : ℕ) : ℤ)) t =
      (j + n - k - 1).choose (n - k - 1) := by
    rw [fCount_shift]
    have hc : -((t - j : ℕ) : ℤ) + (t : ℤ) = (j : ℤ) := by omega
    rw [hc, show n - k - 1 + 1 = n - k by omega]
    by_cases hj0 : j = 0
    · subst hj0
      rw [Nat.cast_zero, fCount_zero_right (Or.inl (by omega)) le_rfl (by omega)]
      simp
    · rw [fCount_zero_right (Or.inr (by omega)) (by omega) (by omega), Int.toNat_natCast,
        ← Nat.choose_symm (by omega : j ≤ n - k + j - 1),
        show n - k + j - 1 - j = n - k - 1 by omega, show n - k + j - 1 = j + n - k - 1 by omega]
  rw [hleft, hright, Nat.mul_comm]

/-- **Corollary 1.6** (`Corollary \ref{coro2}`, `main.tex:238-243`): `minimalEhrhartPoly k n` is
the Ehrhart polynomial of `minimalMatroid k n` for `2 ≤ k < n`. -/
theorem isEhrhartPoly_minimalMatroid {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).IsEhrhartPoly (minimalEhrhartPoly k n) := by
  intro t
  rw [minimalEhrhartPoly_eval hk hkn t, ehrhartCount_minimalMatroid_eq_sum hk hkn t]
  have hid := minimal_binomial_identity (s := n - k) (k := k) (by omega) (by omega) t
  have hs1 : n - k + k - 1 = n - 1 := by omega
  have hs2 : (n - 1).choose (n - k) = (n - 1).choose (k - 1) := by
    rw [← Nat.choose_symm (by omega), show n - 1 - (n - k) = k - 1 by omega]
  rw [hs1, hs2] at hid
  have hleft_eq :
      ∑ j ∈ Finset.range (t + 1),
          (j + (n - k) - 1).choose (n - k - 1) * (j + k - 1).choose (k - 1) =
        ∑ j ∈ Finset.range (t + 1), (j + n - k - 1).choose (n - k - 1) * (k + j - 1).choose j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : j + (n - k) - 1 = j + n - k - 1 := by omega
    have h2 : (j + k - 1).choose (k - 1) = (k + j - 1).choose j := by
      rw [← Nat.choose_symm (by omega), show j + k - 1 - (k - 1) = j by omega,
        show j + k - 1 = k + j - 1 by omega]
    rw [h1, h2]
  have hright_eq :
      ∑ j ∈ Finset.range k, (j + (n - k) - 1).choose (n - k - 1) * (t + j).choose j =
        ∑ j ∈ Finset.range k, (n - k + j - 1).choose j * (t + j).choose j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (j + (n - k) - 1).choose (n - k - 1) = (n - k + j - 1).choose j := by
      rw [← Nat.choose_symm (by omega), show j + (n - k) - 1 - (n - k - 1) = j by omega,
        show j + (n - k) - 1 = n - k + j - 1 by omega]
    rw [h1]
  rw [hleft_eq, hright_eq] at hid
  have hidR := congrArg (Nat.cast (R := ℝ)) hid
  push_cast at hidR
  have hne : ((n - 1).choose (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [show t + n - k = t + (n - k) by omega, mul_assoc]
  exact (inv_mul_eq_iff_eq_mul₀ hne).mpr (by
    rw [Nat.cast_sum]
    simpa [Nat.cast_mul] using hidR.symm)

/-- **Corollary 1.6** (`main.tex:245`): every minimal matroid `T_{k,n}` (`2 ≤ k < n`) is Ehrhart
positive. -/
theorem isEhrhartPositive_minimalMatroid {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    (minimalMatroid k n).IsEhrhartPositive := by
  refine ⟨minimalEhrhartPoly k n, isEhrhartPoly_minimalMatroid hk hkn, ?_, fun m hm ↦ ?_⟩
  · rw [minimalEhrhartPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, hkn⟩ h]
    have hdim : (minimalMatroid k n).basePolytopeDim = n - 1 :=
      basePolytopeDim_minimalMatroid hk hkn
    rw [hdim]
    have h1 : (C (((n - 1).choose (k - 1) : ℝ)⁻¹) * binomPoly (n - k)).natDegree = n - k := by
      have hc : (((n - 1).choose (k - 1) : ℝ)⁻¹) ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      rw [Polynomial.natDegree_C_mul hc, (binomPoly_deg_and_coeff_pos (n - k)).1]
    have h2 :
        (∑ j ∈ Finset.range k, C (((n - k + j - 1).choose j : ℝ)) * binomPoly j).natDegree =
          k - 1 := by
      let S : ℝ[X] := ∑ j ∈ Finset.range k, C (((n - k + j - 1).choose j : ℝ)) * binomPoly j
      have hdeg_le : S.natDegree ≤ k - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((binomPoly_deg_and_coeff_pos j).1.le.trans (by omega))
      have hpos_top : 0 < S.coeff (k - 1) := by
        simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (by by_cases hjm : k - 1 ≤ j
              · exact ((binomPoly_deg_and_coeff_pos j).2 (k - 1) hjm).le
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                  ((binomPoly_deg_and_coeff_pos j).1.symm ▸ by omega)])) ⟨k - 1, hmem, ?_⟩
        exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
          ((binomPoly_deg_and_coeff_pos (k - 1)).2 (k - 1) le_rfl)
      exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hpos_top.ne')
    have hp1_ne : C (((n - 1).choose (k - 1) : ℝ)⁻¹) * binomPoly (n - k) ≠ 0 := by
      intro h0
      have hpos := (binomPoly_deg_and_coeff_pos (n - k)).2 0 (Nat.zero_le _)
      have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
      exact (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))) hpos).ne' hcoeff
    have hp2_ne :
        ∑ j ∈ Finset.range k, C (((n - k + j - 1).choose j : ℝ)) * binomPoly j ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (k - 1)) h0
      rw [Polynomial.coeff_zero] at hcoeff
      have hpos :
          0 < (∑ j ∈ Finset.range k,
            C (((n - k + j - 1).choose j : ℝ)) * binomPoly j).coeff (k - 1) := by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (by by_cases hjm : k - 1 ≤ j
              · exact ((binomPoly_deg_and_coeff_pos j).2 (k - 1) hjm).le
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                  ((binomPoly_deg_and_coeff_pos j).1.symm ▸ by omega)]))
          ⟨k - 1, Finset.mem_range.mpr (by omega),
            mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
              ((binomPoly_deg_and_coeff_pos (k - 1)).2 (k - 1) le_rfl)⟩
      exact hpos.ne' hcoeff
    rw [Polynomial.natDegree_mul hp1_ne hp2_ne, h1, h2]
    omega
  · rw [basePolytopeDim_minimalMatroid hk hkn] at hm
    rw [minimalEhrhartPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk, hkn⟩ h]
    let c₀ : ℝ := (((n - 1).choose (k - 1) : ℝ)⁻¹)
    have hc₀ : 0 < c₀ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    let S : ℝ[X] := ∑ j ∈ Finset.range k, C (((n - k + j - 1).choose j : ℝ)) * binomPoly j
    have hS_nn : ∀ d : ℕ, 0 ≤ S.coeff d := fun d ↦ by
      simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
      by_cases hdj : d ≤ j
      · exact ((binomPoly_deg_and_coeff_pos j).2 d hdj).le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((binomPoly_deg_and_coeff_pos j).1.symm ▸
          by omega)]
    have hS_pos : ∀ d ≤ k - 1, 0 < S.coeff d := fun d hd ↦ by
      simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (by by_cases hdj : d ≤ j
            · exact ((binomPoly_deg_and_coeff_pos j).2 d hdj).le
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((binomPoly_deg_and_coeff_pos j).1.symm ▸
                by omega)])) ⟨k - 1, Finset.mem_range.mpr (by omega),
          mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
            ((binomPoly_deg_and_coeff_pos (k - 1)).2 d hd)⟩
    rw [mul_assoc, Polynomial.coeff_C_mul]
    refine mul_pos hc₀ ?_
    rw [Polynomial.coeff_mul]
    have hnn : ∀ x ∈ Finset.antidiagonal m,
        0 ≤ (binomPoly (n - k)).coeff x.1 * S.coeff x.2 := fun x _ ↦
      mul_nonneg (by
        by_cases hx : x.1 ≤ n - k
        · exact ((binomPoly_deg_and_coeff_pos (n - k)).2 x.1 hx).le
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            ((binomPoly_deg_and_coeff_pos (n - k)).1.symm ▸ by omega)]) (hS_nn x.2)
    let a₁ : ℕ := min m (n - k)
    have ha₁ : (a₁, m - a₁) ∈ Finset.antidiagonal m :=
      Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (min_le_left m (n - k)))
    refine lt_of_lt_of_le
      (mul_pos ((binomPoly_deg_and_coeff_pos (n - k)).2 a₁ (min_le_right m (n - k)))
        (hS_pos (m - a₁) (by dsimp only [a₁]; omega)))
      (Finset.single_le_sum hnn ha₁)

end MinimalEhrhart

end Papers.arxiv_2110_11549
