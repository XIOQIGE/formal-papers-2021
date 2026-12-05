module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2111_03526.CompoundedMatrix
public import Papers.arxiv_2111_03526.ProperCounting

/-!
# Universal Compounded Lower Bounds and Block-Diagonal Integer Systems

Formalizes the universal compounded-matrix lower bound (`\label{lemma:compound_matrix_LB}`) from
Section 2.1 (`\label{ssec:compounde-matrices}`) of
`solutions-systems-draft_06.tex`, together with rank, positivity, and
proper-solution theory for Mathlib's block-diagonal matrices `Matrix.blockDiagonal'` over `ℤ`.

## Main declarations

* `zeroForcedCols`, `compoundSuperset`, `compound_matrix_LB`,
  `exists_pos_mul_pow_le_card_properSolFinset_compoundSuperset`: zero-forced completion
  `Q' = Q ∪ zeroForcedCols A Q` and universal lower bound on self-compounded proper solutions.
* `mulVec_blockDiagonal'`, `intRank_blockDiagonal'`,
  `isPositive_blockDiagonal'`, `properSolFinsetBlockDiagonalEquiv`,
  `card_properSolFinset_blockDiagonal'_le_prod`: exact rank additivity, positivity transfer,
  and disjoint-value proper solution bijection for finite block-diagonal integer matrices
  `Matrix.blockDiagonal'`.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:prelimLems}`, Subsection `\label{ssec:compounde-matrices}`:
* `\label{lemma:compound_matrix_LB}`: `compound_matrix_LB`,
  `exists_pos_mul_pow_le_card_properSolFinset_compoundSuperset`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Matrix
open scoped Matrix Finset Asymptotics

/-! ### 1. Zero-forced columns and universal compounded lower bound -/

section CompoundMatrixLB

private lemma exists_forall_ne_zero_sol_of_forall_exists {row col : Type*} [Fintype col]
    {B : Matrix row col ℤ} (hcol : ∀ k : col, ∃ x : col → ℤ, B *ᵥ x = 0 ∧ x k ≠ 0) :
    ∃ z : col → ℤ, B *ᵥ z = 0 ∧ ∀ k : col, z k ≠ 0 := by
  classical
  let zerosOf (y : col → ℤ) : Finset col := Finset.univ.filter fun j ↦ y j = 0
  have step : ∀ k : ℕ, ∀ y : col → ℤ,
      B *ᵥ y = 0 → (zerosOf y).card = k → ∃ z : col → ℤ, B *ᵥ z = 0 ∧ ∀ j, z j ≠ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y hy0 hcard
      by_cases hnz : ∀ j, y j ≠ 0
      · exact ⟨y, hy0, hnz⟩
      · push Not at hnz
        obtain ⟨j₀, hj₀⟩ := hnz
        obtain ⟨x, hx0, hxj₀⟩ := hcol j₀
        let C : ℤ := 1 + ∑ a : col, ((x a).natAbs : ℤ)
        have hC_pos : 0 < C := by
          have hnn : 0 ≤ ∑ a : col, ((x a).natAbs : ℤ) :=
            Finset.sum_nonneg fun a _ ↦ Int.natCast_nonneg _
          omega
        let y' : col → ℤ := C • y + x
        have hy'0 : B *ᵥ y' = 0 := by rw [mulVec_add, mulVec_smul, hy0, smul_zero, zero_add, hx0]
        have hsub : zerosOf y' ⊂ zerosOf y := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩, fun hj' ↦ hxj₀ ?_⟩
            have h0 : C * y j₀ + x j₀ = 0 := (Finset.mem_filter.mp hj').2
            rw [hj₀, mul_zero, zero_add] at h0
            exact h0
          · intro a ha
            rw [Finset.mem_filter] at ha ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hya
            have habs_Cy : C ≤ |C * y a| := by
              rw [abs_mul, abs_of_pos hC_pos]
              exact le_mul_of_one_le_right hC_pos.le (Int.one_le_abs hya)
            have habs_x : |x a| < C := by
              have hle := Finset.single_le_sum (f := fun b : col ↦ ((x b).natAbs : ℤ))
                (fun b _ ↦ Int.natCast_nonneg _) (Finset.mem_univ a)
              change |x a| < 1 + ∑ b : col, ((x b).natAbs : ℤ)
              rw [Int.abs_eq_natAbs]
              omega
            have h0 : C * y a + x a = 0 := ha.2
            have habs_eq : |C * y a| = |x a| := by rw [eq_neg_of_add_eq_zero_left h0, abs_neg]
            omega
        exact ih (zerosOf y').card (hcard ▸ Finset.card_lt_card hsub) y' hy'0 rfl
  exact step (zerosOf 0).card 0 (mulVec_zero _) rfl

/-- Columns outside `Q` that must vanish in every integer kernel solution of
`colSubmatrix A Qᶜ *ᵥ y = 0`. -/
noncomputable def zeroForcedCols {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    Finset (Fin m) :=
  @Finset.filter (Fin m)
    (fun j ↦ ∀ hj : j ∈ Qᶜ, ∀ y : ↥Qᶜ → ℤ, colSubmatrix A Qᶜ *ᵥ y = 0 → y ⟨j, hj⟩ = 0)
    (Classical.decPred _) Qᶜ

theorem zeroForcedCols_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    zeroForcedCols A Q = @Finset.filter (Fin m)
      (fun j ↦ ∀ hj : j ∈ Qᶜ, ∀ y : ↥Qᶜ → ℤ, colSubmatrix A Qᶜ *ᵥ y = 0 → y ⟨j, hj⟩ = 0)
      (Classical.decPred _) Qᶜ := rfl

@[simp, grind =]
theorem mem_zeroForcedCols {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {Q : Finset (Fin m)}
    {j : Fin m} :
    j ∈ zeroForcedCols A Q ↔
      ∃ hj : j ∈ Qᶜ, ∀ y : ↥Qᶜ → ℤ, colSubmatrix A Qᶜ *ᵥ y = 0 → y ⟨j, hj⟩ = 0 := by
  rw [zeroForcedCols_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨hj, h⟩ ↦ ⟨hj, h hj⟩, fun ⟨hj, h⟩ ↦ ⟨hj, fun _ ↦ h⟩⟩

theorem zeroForcedCols_subset_compl {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    zeroForcedCols A Q ⊆ Qᶜ := by
  intro j hj
  exact (mem_zeroForcedCols.mp hj).1

theorem zeroForcedCols_eq_empty_iff {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) :
    zeroForcedCols A Q = ∅ ↔
      ∀ j : ↥Qᶜ, ∃ y : ↥Qᶜ → ℤ, colSubmatrix A Qᶜ *ᵥ y = 0 ∧ y j ≠ 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h ⟨j, hj⟩
    have hnot := h j
    rw [mem_zeroForcedCols] at hnot
    push Not at hnot
    exact hnot hj
  · intro h j hj
    obtain ⟨hjQ, hzero⟩ := mem_zeroForcedCols.mp hj
    obtain ⟨y, hy0, hynz⟩ := h ⟨j, hjQ⟩
    exact hynz (hzero y hy0)

theorem intRank_erase_compl_eq_of_zeroForcedCols_eq_empty {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) (hempty : zeroForcedCols A Q = ∅)
    {j : Fin m} (hj : j ∈ Qᶜ) :
    intRank (colSubmatrix A (Qᶜ.erase j)) = intRank (colSubmatrix A Qᶜ) := by
  rw [exists_sol_colSubmatrix_ne_zero_iff_intRank_erase_eq A hj]
  exact (zeroForcedCols_eq_empty_iff A Q).mp hempty ⟨j, hj⟩

/-- Superset `Q' = Q ∪ zeroForcedCols A Q` obtained by adjoining all columns forced to `0`
in kernel vectors supported on `Qᶜ`. -/
noncomputable def compoundSuperset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) : Finset (Fin m) :=
  Q ∪ zeroForcedCols A Q

theorem compoundSuperset_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    compoundSuperset A Q = Q ∪ zeroForcedCols A Q := rfl

theorem subset_compoundSuperset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    Q ⊆ compoundSuperset A Q :=
  Finset.subset_union_left

theorem compl_compoundSuperset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    (compoundSuperset A Q)ᶜ = Qᶜ \ zeroForcedCols A Q := by
  ext j
  simp only [compoundSuperset_def, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem card_compoundSuperset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    #(compoundSuperset A Q) = #Q + #(zeroForcedCols A Q) := by
  rw [compoundSuperset_def, Finset.card_union_of_disjoint]
  exact disjoint_compl_right.mono_right (zeroForcedCols_subset_compl A Q)

private lemma intRank_colSubmatrix_sdiff_add_card {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q F : Finset (Fin m)) (hF : F ⊆ zeroForcedCols A Q) :
    intRank (colSubmatrix A (Qᶜ \ F)) + #F = intRank (colSubmatrix A Qᶜ) := by
  induction F using Finset.induction_on with
  | empty =>
    have heq : Qᶜ \ ∅ = Qᶜ := by ext j; simp
    rw [heq, Finset.card_empty, add_zero]
  | @insert i s his ih =>
    have hisub : s ⊆ zeroForcedCols A Q := (Finset.subset_insert i s).trans hF
    have hiF : i ∈ zeroForcedCols A Q := hF (Finset.mem_insert_self i s)
    have hiQc : i ∈ Qᶜ := zeroForcedCols_subset_compl A Q hiF
    have hiS : i ∈ Qᶜ \ s := Finset.mem_sdiff.mpr ⟨hiQc, his⟩
    have hsdiff_eq : Qᶜ \ insert i s = (Qᶜ \ s).erase i := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hno : ¬ ∃ z : ↥(Qᶜ \ s) → ℤ,
        colSubmatrix A (Qᶜ \ s) *ᵥ z = 0 ∧ z ⟨i, hiS⟩ ≠ 0 := by
      rintro ⟨z, hz0, hzi⟩
      let y₀ : Fin m → ℤ := fun j ↦ if hj : j ∈ Qᶜ \ s then z ⟨j, hj⟩ else 0
      let y : ↥Qᶜ → ℤ := fun u ↦ y₀ u.1
      have hy₀_mem {j : Fin m} (hj : j ∈ Qᶜ \ s) : y₀ j = z ⟨j, hj⟩ := dite_eq_left hj
      have hy₀_not {j : Fin m} (hj : j ∉ Qᶜ \ s) : y₀ j = 0 := dite_eq_right hj
      have hy0 : colSubmatrix A Qᶜ *ᵥ y = 0 := by
        ext a
        have hza := congrFun hz0 a
        simp only [mulVec, dotProduct, colSubmatrix_apply, Pi.zero_apply] at hza ⊢
        change ∑ u : ↥Qᶜ, A a u.1 * y₀ u.1 = 0
        rw [Finset.sum_coe_sort Qᶜ (fun j ↦ A a j * y₀ j),
          ← Finset.sum_filter_add_sum_filter_not Qᶜ (· ∈ Qᶜ \ s)]
        have h1 : (∑ j ∈ Qᶜ.filter (· ∈ Qᶜ \ s), A a j * y₀ j) = 0 := by
          have hfilt : Qᶜ.filter (· ∈ Qᶜ \ s) = Qᶜ \ s := by
            ext j; simp [Finset.mem_filter, Finset.mem_sdiff]
          rw [hfilt, ← Finset.sum_coe_sort (Qᶜ \ s) (fun j ↦ A a j * y₀ j)]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hza
          rw [hy₀_mem j.2]
        have h2 : (∑ j ∈ Qᶜ.filter (· ∉ Qᶜ \ s), A a j * y₀ j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [hy₀_not (Finset.mem_filter.mp hj).2, mul_zero]
        rw [h1, h2, add_zero]
      have hyi : y ⟨i, hiQc⟩ = 0 := (mem_zeroForcedCols.mp hiF).2 y hy0
      change y₀ i = 0 at hyi
      rw [hy₀_mem hiS] at hyi
      exact hzi hyi
    have hne : intRank (colSubmatrix A ((Qᶜ \ s).erase i)) ≠ intRank (colSubmatrix A (Qᶜ \ s)) :=
      fun heq ↦ hno ((exists_sol_colSubmatrix_ne_zero_iff_intRank_erase_eq A hiS).mp heq)
    have hle1 : intRank (colSubmatrix A ((Qᶜ \ s).erase i)) ≤ intRank (colSubmatrix A (Qᶜ \ s)) :=
      intRank_colSubmatrix_mono A (Finset.erase_subset i _)
    have hle2 : intRank (colSubmatrix A (Qᶜ \ s)) ≤
        intRank (colSubmatrix A ((Qᶜ \ s).erase i)) + 1 := by
      have hins := intRank_colSubmatrix_insert_le_add_one A ((Qᶜ \ s).erase i) i
      rwa [Finset.insert_erase hiS] at hins
    have hstep : intRank (colSubmatrix A (Qᶜ \ insert i s)) + 1 =
        intRank (colSubmatrix A (Qᶜ \ s)) := by
      rw [hsdiff_eq]
      omega
    have hih := ih hisub
    rw [Finset.card_insert_of_notMem his]
    omega

theorem intRank_colSubmatrix_compl_compoundSuperset {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    intRank (colSubmatrix A (compoundSuperset A Q)ᶜ) + #(zeroForcedCols A Q) =
      intRank (colSubmatrix A Qᶜ) := by
  rw [compl_compoundSuperset]
  exact intRank_colSubmatrix_sdiff_add_card A Q _ Finset.Subset.rfl

theorem intRank_compoundedSelf_compoundSuperset {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    intRank (compoundedSelf A (compoundSuperset A Q)) + #(zeroForcedCols A Q) =
      intRank A + intRank (colSubmatrix A Qᶜ) := by
  rw [intRank_compoundedSelf, add_assoc, intRank_colSubmatrix_compl_compoundSuperset]

private lemma exists_ne_zero_sol_compl_compoundSuperset {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    ∃ y : ↥(compoundSuperset A Q)ᶜ → ℤ,
      colSubmatrix A (compoundSuperset A Q)ᶜ *ᵥ y = 0 ∧ ∀ j, y j ≠ 0 := by
  refine exists_forall_ne_zero_sol_of_forall_exists fun j ↦ ?_
  have hj_diff : j.1 ∈ Qᶜ \ zeroForcedCols A Q := by
    rw [← compl_compoundSuperset]
    exact j.2
  have hj_compl : j.1 ∈ Qᶜ := (Finset.mem_sdiff.mp hj_diff).1
  have hj_nmem : j.1 ∉ zeroForcedCols A Q := (Finset.mem_sdiff.mp hj_diff).2
  have hex : ∃ y : ↥Qᶜ → ℤ, colSubmatrix A Qᶜ *ᵥ y = 0 ∧ y ⟨j.1, hj_compl⟩ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hj_nmem (mem_zeroForcedCols.mpr ⟨hj_compl, fun y hy0 ↦ hno y hy0⟩)
  obtain ⟨y, hy0, hynz⟩ := hex
  let y₀ : Fin m → ℤ := fun u ↦ if hu : u ∈ Qᶜ then y ⟨u, hu⟩ else 0
  have hy₀_mem {u : Fin m} (hu : u ∈ Qᶜ) : y₀ u = y ⟨u, hu⟩ := dite_eq_left hu
  refine ⟨fun u ↦ y₀ u.1, ?_, by simpa [hy₀_mem hj_compl] using hynz⟩
  ext a
  have hya := congrFun hy0 a
  simp only [mulVec, dotProduct, colSubmatrix_apply, Pi.zero_apply] at hya ⊢
  have hy_eq : (∑ u : ↥Qᶜ, A a u.1 * y u) = ∑ u : ↥Qᶜ, A a u.1 * y₀ u.1 :=
    Finset.sum_congr rfl fun u _ ↦ by rw [hy₀_mem u.2]
  rw [hy_eq, Finset.sum_coe_sort Qᶜ (fun u ↦ A a u * y₀ u),
    ← Finset.sum_filter_add_sum_filter_not Qᶜ (· ∈ (compoundSuperset A Q)ᶜ)] at hya
  have hzero : (∑ u ∈ Qᶜ.filter (· ∉ (compoundSuperset A Q)ᶜ), A a u * y₀ u) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu_mem := Finset.mem_filter.mp hu
    have hu_zf : u ∈ zeroForcedCols A Q := by
      have : u ∈ Qᶜ \ zeroForcedCols A Q ↔ u ∈ (compoundSuperset A Q)ᶜ := by
        rw [compl_compoundSuperset]
      rw [← this, Finset.mem_sdiff] at hu_mem
      tauto
    have hyu : y ⟨u, hu_mem.1⟩ = 0 := (mem_zeroForcedCols.mp hu_zf).2 y hy0
    rw [hy₀_mem hu_mem.1, hyu, mul_zero]
  have hfilt : Qᶜ.filter (· ∈ (compoundSuperset A Q)ᶜ) = (compoundSuperset A Q)ᶜ := by
    ext u
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hu
    rw [compl_compoundSuperset, Finset.mem_sdiff] at hu
    exact hu.1
  rw [hzero, add_zero, hfilt, ← Finset.sum_coe_sort (compoundSuperset A Q)ᶜ
    (fun u ↦ A a u * y₀ u)] at hya
  exact hya

/-- `compoundedSelf A (compoundSuperset A Q)` is positive whenever `A` is positive. -/
theorem isPositive_compoundedSelf_compoundSuperset {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} (hA : IsPositive A) (Q : Finset (Fin m)) :
    IsPositive (compoundedSelf A (compoundSuperset A Q)) :=
  isPositive_compoundedSelf hA (exists_ne_zero_sol_compl_compoundSuperset A Q)

/-- If `A *ᵥ x = b` has a solution, then `compoundedSelf A Q *ᵥ z = Fin.append b b` has one. -/
theorem nonempty_solSet_compoundedSelf {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {b : Fin r → ℤ} (hne : (solSet A b).Nonempty) (Q : Finset (Fin m)) :
    (solSet (compoundedSelf A Q) (Fin.append b b)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  let idQ : ↥Q ↪ Fin m := Function.Embedding.subtype _
  let z : Fin (m + m - #Q) → ℤ := fun k ↦
    if hk : k.1 < m then x₀ (compLeftInv Q m k hk)
    else x₀ (compRightInv Q idQ k (le_trans (Nat.sub_le _ _) (Nat.le_of_not_lt hk)))
  have hzL : z ∘ compLeftEmb Q idQ = x₀ := funext fun i ↦ by
    simp [z, compLeftEmb_lt_mA]
  have hzR : z ∘ compRightEmb Q idQ = x₀ := funext fun j ↦ by
    by_cases hj : (compRightEmb Q idQ j).1 < m
    · have hjQ : j ∈ Q := by
        by_contra hnj
        have hge := (compRightEmb_ge_mA_iff Q idQ j).mpr (by simpa [idQ] using hnj)
        omega
      have hsame : compLeftEmb Q idQ j = compRightEmb Q idQ j :=
        (compLeftEmb_eq_compRightEmb_iff Q idQ j j).mpr ⟨hjQ, rfl⟩
      change z (compRightEmb Q idQ j) = x₀ j
      rw [← hsame]
      simpa using congrFun hzL j
    · change z (compRightEmb Q idQ j) = x₀ j
      simp [z, hj]
  refine ⟨z, ?_⟩
  rw [compoundedSelf_def, mem_solSet_compounded]
  exact ⟨hzL.symm ▸ hx₀, hzR.symm ▸ hx₀⟩

/-- Concrete lower bound for `\label{lemma:compound_matrix_LB}` using `compoundSuperset A Q`. -/
theorem exists_pos_mul_pow_le_card_properSolFinset_compoundSuperset {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} (hA : IsPositive A) {b : Fin r → ℤ}
    (hne : (solSet A b).Nonempty) (Q : Finset (Fin m)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (2 * m - intRank A - intRank (colSubmatrix A Qᶜ) - #Q) ≤
        (#(properSolFinset (compoundedSelf A (compoundSuperset A Q))
          (Fin.append b b) n) : ℝ) := by
  let Q' := compoundSuperset A Q
  obtain ⟨c, hc0, N₀, hN₀⟩ :=
    exists_pos_mul_pow_le_card_properSolFinset
      (isPositive_compoundedSelf_compoundSuperset hA Q) (nonempty_solSet_compoundedSelf hne Q')
  have hrkA : intRank A ≤ m := by simpa using intRank_le_card_cols A
  have hrkQc : intRank (colSubmatrix A Qᶜ) ≤ m - #Q := by
    simpa [Finset.card_compl] using intRank_le_card_cols (colSubmatrix A Qᶜ)
  have hQ'card : #Q' = #Q + #(zeroForcedCols A Q) := card_compoundSuperset A Q
  have hQ'le : #Q' ≤ m := (Finset.card_le_univ Q').trans_eq (Finset.card_fin m)
  have hQ'rk := intRank_compoundedSelf_compoundSuperset A Q
  have hzf_le : #(zeroForcedCols A Q) ≤ m - #Q := by
    have := Finset.card_le_card (zeroForcedCols_subset_compl A Q)
    rwa [Finset.card_compl, Fintype.card_fin] at this
  have hexp : Fintype.card (Fin (m + m - #Q')) - intRank (compoundedSelf A Q') =
      2 * m - intRank A - intRank (colSubmatrix A Qᶜ) - #Q := by
    have hcard : #Q' = #Q + #(zeroForcedCols A Q) := hQ'card
    have hrk : intRank (compoundedSelf A Q') + #(zeroForcedCols A Q) =
        intRank A + intRank (colSubmatrix A Qᶜ) := hQ'rk
    have hQ_le : #Q ≤ m := (Finset.card_le_univ Q).trans_eq (Finset.card_fin m)
    rw [Fintype.card_fin]
    omega
  rw [hexp] at hN₀
  exact ⟨c, hc0, N₀, hN₀⟩

/-- **Compounded-matrix proper solution lower bound (`\label{lemma:compound_matrix_LB}`):**
for any positive `A` with nonempty solution set and `Q ⊆ Fin m`, there exists `Q' ⊇ Q` such that
`n^(2m - rk(A) - rk(A^{\bar Q}) - |Q|) = O(|S₀(A ×_{id_{Q'}} A, (b, b)) ∩ [n]^{2m-|Q'|}|)`. -/
theorem compound_matrix_LB {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} (hA : IsPositive A)
    {b : Fin r → ℤ} (hne : (solSet A b).Nonempty) (Q : Finset (Fin m)) :
    ∃ Q' : Finset (Fin m), Q ⊆ Q' ∧
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * m - intRank A - intRank (colSubmatrix A Qᶜ) - #Q))
        =O[Filter.atTop]
          fun n : ℕ ↦ (#(properSolFinset (compoundedSelf A Q') (Fin.append b b) n) : ℝ) := by
  refine ⟨compoundSuperset A Q, subset_compoundSuperset A Q, ?_⟩
  obtain ⟨c, hc0, N₀, hN₀⟩ :=
    exists_pos_mul_pow_le_card_properSolFinset_compoundSuperset hA hne Q
  refine Asymptotics.IsBigO.of_bound c⁻¹ (Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div, le_div_iff₀ hc0, mul_comm]
  exact hN₀ n hn

end CompoundMatrixLB

/-! ### 2. Block-diagonal integer matrices (`Matrix.blockDiagonal'`) -/

section BlockDiagonalProps

theorem mulVec_blockDiagonal' {ι : Type*} [DecidableEq ι] {ρ κ : ι → Type*}
    [∀ a, Fintype (κ a)] [Fintype ι] (B : ∀ a, Matrix (ρ a) (κ a) ℤ)
    (x : (Σ a, κ a) → ℤ) (a : ι) (i : ρ a) :
    (blockDiagonal' B *ᵥ x) ⟨a, i⟩ = (B a *ᵥ (fun j ↦ x ⟨a, j⟩)) i := by
  classical
  simp only [mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockDiagonal'_apply_eq]
  · intro b _ hba
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [blockDiagonal'_apply_ne B i j (Ne.symm hba), zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma finrank_iSup_le_sum {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] (S : ι → Submodule K V) [∀ a : ι, FiniteDimensional K (S a)] :
    Module.finrank K ↥(⨆ a : ι, S a) ≤ ∑ a : ι, Module.finrank K ↥(S a) := by
  classical
  have hfin : ∀ t : Finset ι,
      Module.finrank K ↥(t.sup S) ≤ ∑ a ∈ t, Module.finrank K ↥(S a) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, finrank_bot K V, Finset.sum_empty]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sup_insert]
      exact (Submodule.finrank_add_le_finrank_add_finrank (S a) (s.sup S)).trans
        (Nat.add_le_add_left ih _)
  have heq : (⨆ a : ι, S a) = Finset.univ.sup S := by
    rw [Finset.sup_eq_iSup]
    simp only [Finset.mem_univ, iSup_pos]
  rw [heq]
  exact hfin Finset.univ

private theorem intRank_blockDiagonal'_fin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {κ : ι → Type*} [∀ a, Fintype (κ a)]
    (B : ∀ a, Matrix (Fin (n a)) (κ a) ℤ) :
    intRank (blockDiagonal' B) = ∑ a : ι, intRank (B a) := by
  classical
  let d := Fintype.card ι
  let e : ι ≃ Fin d := Fintype.equivFin ι
  let eR : (Σ k : Fin d, Fin (n (e.symm k))) ≃ (Σ a : ι, Fin (n a)) :=
    Equiv.sigmaCongrLeft (β := fun a ↦ Fin (n a)) e.symm
  let eC : (Σ k : Fin d, κ (e.symm k)) ≃ (Σ a : ι, κ a) := Equiv.sigmaCongrLeft e.symm
  let Mℚ : Matrix (Σ k : Fin d, Fin (n (e.symm k))) (Σ k : Fin d, κ (e.symm k)) ℚ :=
    ((blockDiagonal' B).submatrix eR eC).map ((↑) : ℤ → ℚ)
  have hupper : Mℚ.IsUpperBlockTriangularBy Sigma.fst Sigma.fst := by
    rintro ⟨k, i⟩ ⟨l, j⟩ hlt
    have hne : e.symm k ≠ e.symm l := e.symm.injective.ne (ne_of_gt hlt)
    simp only [Mℚ, map_apply, submatrix_apply]
    dsimp only [eR, eC]
    rw [Equiv.sigmaCongrLeft_apply, Equiv.sigmaCongrLeft_apply,
      blockDiagonal'_apply_ne B i j hne, Int.cast_zero]
  have hlb_sum := hupper.sum_rank_diagFiberBlock_le
  have hdiag (k : Fin d) :
      (Mℚ.diagFiberBlock Sigma.fst Sigma.fst k).rank = intRank (B (e.symm k)) := by
    have hre : (Mℚ.diagFiberBlock Sigma.fst Sigma.fst k).submatrix
        (Equiv.sigmaSubtype k).symm (Equiv.sigmaSubtype k).symm =
        (B (e.symm k)).map ((↑) : ℤ → ℚ) := by
      ext i j
      change ((blockDiagonal' B (eR ⟨k, i⟩) (eC ⟨k, j⟩) : ℤ) : ℚ) = ((B (e.symm k) i j : ℤ) : ℚ)
      dsimp only [eR, eC]
      rw [Equiv.sigmaCongrLeft_apply, Equiv.sigmaCongrLeft_apply, blockDiagonal'_apply_eq]
    rw [intRank_def, ← hre, rank_submatrix]
  have hlb : ∑ a : ι, intRank (B a) ≤ intRank (blockDiagonal' B) := by
    calc ∑ a : ι, intRank (B a)
        = ∑ k : Fin d, intRank (B (e.symm k)) := (e.symm.sum_comp fun a ↦ intRank (B a)).symm
      _ = ∑ k : Fin d, (Mℚ.diagFiberBlock Sigma.fst Sigma.fst k).rank :=
          Finset.sum_congr rfl fun k _ ↦ (hdiag k).symm
      _ ≤ Mℚ.rank := hlb_sum
      _ = intRank ((blockDiagonal' B).submatrix eR eC) := rfl
      _ = intRank (blockDiagonal' B) := intRank_submatrix (blockDiagonal' B) eR eC
  have hub : intRank (blockDiagonal' B) ≤ ∑ a : ι, intRank (B a) := by
    let Nℚ : Matrix (Σ a, Fin (n a)) (Σ a, κ a) ℚ := (blockDiagonal' B).map ((↑) : ℤ → ℚ)
    let Bℚ (a : ι) : Matrix (Fin (n a)) (κ a) ℚ := (B a).map ((↑) : ℤ → ℚ)
    let extL (a : ι) : (κ a → ℚ) →ₗ[ℚ] ((Σ b, κ b) → ℚ) :=
      { toFun := fun w ⟨b, j⟩ ↦ if h : a = b then w (h ▸ j) else 0
        map_add' := fun u v ↦ funext fun ⟨b, j⟩ ↦ by by_cases h : a = b <;> simp [h]
        map_smul' := fun c u ↦ funext fun ⟨b, j⟩ ↦ by by_cases h : a = b <;> simp [h] }
    have hrange : LinearMap.range Nℚᵀ.mulVecLin ≤
        ⨆ a : ι, Submodule.map (extL a) (LinearMap.range (Bℚ a)ᵀ.mulVecLin) := by
      rintro _ ⟨v, rfl⟩
      have heq : Nℚᵀ.mulVecLin v = ∑ a : ι, extL a ((Bℚ a)ᵀ.mulVecLin (fun i ↦ v ⟨a, i⟩)) := by
        ext ⟨b, j⟩
        simp only [coe_mulVecLin, mulVec, dotProduct, transpose_apply, Nℚ, map_apply,
          Finset.sum_apply]
        rw [← Finset.univ_sigma_univ, Finset.sum_sigma,
          Finset.sum_eq_single b _ (fun hb ↦ absurd (Finset.mem_univ b) hb),
          Finset.sum_eq_single b _ (fun hb ↦ absurd (Finset.mem_univ b) hb)]
        · dsimp only [extL, LinearMap.coe_mk, AddHom.coe_mk, coe_mulVecLin, mulVec, dotProduct,
            transpose_apply, Bℚ, map_apply]
          rw [dite_eq_left rfl]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [blockDiagonal'_apply_eq]
        · intro a _ hab
          dsimp only [extL, LinearMap.coe_mk, AddHom.coe_mk]
          exact dite_eq_right hab
        · intro a _ hab
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [blockDiagonal'_apply_ne B i j hab, Int.cast_zero, zero_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.mem_iSup_of_mem a
        (Submodule.mem_map_of_mem ⟨fun i ↦ v ⟨a, i⟩, rfl⟩)
    calc intRank (blockDiagonal' B)
        = Nℚ.rank := rfl
      _ = Nℚᵀ.rank := (rank_transpose Nℚ).symm
      _ = Module.finrank ℚ (LinearMap.range Nℚᵀ.mulVecLin) := rfl
      _ ≤ Module.finrank ℚ
            ↥(⨆ a : ι, Submodule.map (extL a) (LinearMap.range (Bℚ a)ᵀ.mulVecLin)) :=
          Submodule.finrank_mono hrange
      _ ≤ ∑ a : ι, Module.finrank ℚ
            ↥(Submodule.map (extL a) (LinearMap.range (Bℚ a)ᵀ.mulVecLin)) :=
          finrank_iSup_le_sum _
      _ ≤ ∑ a : ι, Module.finrank ℚ (LinearMap.range (Bℚ a)ᵀ.mulVecLin) :=
          Finset.sum_le_sum fun a _ ↦ Submodule.finrank_map_le (extL a) _
      _ = ∑ a : ι, intRank (B a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (Bℚ a)ᵀ.rank = intRank (B a)
          rw [rank_transpose]; rfl
  exact le_antisymm hub hlb

/-- Exact integer rank additivity for `Matrix.blockDiagonal'`:
`intRank (blockDiagonal' B) = ∑ a, intRank (B a)`. -/
theorem intRank_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ κ : ι → Type*}
    [∀ a, Finite (ρ a)] [∀ a, Fintype (κ a)] (B : ∀ a, Matrix (ρ a) (κ a) ℤ) :
    intRank (blockDiagonal' B) = ∑ a : ι, intRank (B a) := by
  classical
  have hex : ∀ a : ι, ∃ n : ℕ, Nonempty (ρ a ≃ Fin n) := fun a ↦ Finite.exists_equiv_fin (ρ a)
  choose n hne using hex
  let eRho (a : ι) : Fin (n a) ≃ ρ a := (hne a).some.symm
  let eR : (Σ a, Fin (n a)) ≃ (Σ a, ρ a) := Equiv.sigmaCongrRight eRho
  have hre : (blockDiagonal' B).submatrix eR (Equiv.refl _) =
      blockDiagonal' fun a ↦ (B a).submatrix (eRho a) (Equiv.refl _) := by
    ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
    simp only [submatrix_apply, Equiv.refl_apply, blockDiagonal'_apply]
    dsimp only [eR]
    rw [Equiv.sigmaCongrRight_apply]
  rw [← intRank_submatrix (blockDiagonal' B) eR (Equiv.refl _), hre, intRank_blockDiagonal'_fin]
  exact Finset.sum_congr rfl fun a _ ↦ intRank_submatrix (B a) (eRho a) (Equiv.refl _)

/-- Positivity transfers from every diagonal block `B a` to `Matrix.blockDiagonal' B`. -/
theorem isPositive_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ κ : ι → Type*}
    [∀ a, Fintype (κ a)] {B : ∀ a, Matrix (ρ a) (κ a) ℤ} (hB : ∀ a, IsPositive (B a)) :
    IsPositive (blockDiagonal' B) := by
  choose xPos hxPos0 hxPosGt using fun a ↦ (hB a).1
  refine ⟨⟨fun ⟨a, j⟩ ↦ xPos a j, ?_, fun ⟨a, j⟩ ↦ hxPosGt a j⟩, ?_⟩
  · ext ⟨a, i⟩
    rw [mulVec_blockDiagonal']
    exact congrFun (hxPos0 a) i
  · rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ hne
    rcases eq_or_ne a₁ a₂ with rfl | ha
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg (Sigma.mk a₁) h)
      obtain ⟨w, hw0, hwne⟩ := (hB a₁).2 j₁ j₂ hj
      refine ⟨fun ⟨c, j⟩ ↦ if h : c = a₁ then w (h ▸ j) else 0, ?_, ?_⟩
      · ext ⟨c, i⟩
        rw [mulVec_blockDiagonal']
        rcases eq_or_ne c a₁ with rfl | hc
        · have heq : (fun j ↦ if h : c = c then w (h ▸ j) else 0) = w :=
            funext fun j ↦ dite_eq_left rfl
          rw [heq]
          exact congrFun hw0 i
        · have heq : (fun j ↦ if h : c = a₁ then w (h ▸ j) else 0) = 0 :=
            funext fun j ↦ dite_eq_right hc
          rw [heq, mulVec_zero]
          rfl
      · simpa using hwne
    · refine ⟨fun ⟨c, j⟩ ↦ if h : c = a₁ then xPos a₁ (h ▸ j) else 0, ?_, ?_⟩
      · ext ⟨c, i⟩
        rw [mulVec_blockDiagonal']
        rcases eq_or_ne c a₁ with rfl | hc
        · have heq : (fun j ↦ if h : c = c then xPos c (h ▸ j) else 0) = xPos c :=
            funext fun j ↦ dite_eq_left rfl
          rw [heq]
          exact congrFun (hxPos0 c) i
        · have heq : (fun j ↦ if h : c = a₁ then xPos a₁ (h ▸ j) else 0) = 0 :=
            funext fun j ↦ dite_eq_right hc
          rw [heq, mulVec_zero]
          rfl
      · simp only [dite_eq_right ha.symm]
        exact (hxPosGt a₁ j₁).ne'

/-- Equivalence between proper solutions of `Matrix.blockDiagonal' B` in `[n]` and families of
proper solutions of `B a` in `[n]` having pairwise disjoint value sets across `a : ι`. -/
noncomputable def properSolFinsetBlockDiagonalEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ κ : ι → Type*} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (B : ∀ a, Matrix (ρ a) (κ a) ℤ) (b : (Σ a, ρ a) → ℤ) (n : ℕ) :
    ↥(properSolFinset (blockDiagonal' B) b n) ≃
      {x : ∀ a, κ a → ℤ | (∀ a, x a ∈ properSolFinset (B a) (fun i ↦ b ⟨a, i⟩) n) ∧
        Pairwise fun a₁ a₂ ↦ Disjoint (Finset.univ.image (x a₁)) (Finset.univ.image (x a₂))} where
  toFun z := ⟨fun a j ↦ z.1 ⟨a, j⟩, by
    have hz := mem_properSolFinset.mp z.2
    refine ⟨fun a ↦ mem_properSolFinset.mpr ⟨?_, fun j₁ j₂ hj ↦ ?_, fun j ↦ hz.2.2 ⟨a, j⟩⟩, ?_⟩
    · ext i
      rw [← mulVec_blockDiagonal']
      exact congrFun hz.1 ⟨a, i⟩
    · exact Sigma.mk.inj_iff.mp (hz.2.1 hj) |>.2 |> eq_of_heq
    · intro a₁ a₂ ha
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hv₁
      obtain ⟨j₂, -, hjeq⟩ := Finset.mem_image.mp hv₂
      have heq := hz.2.1 hjeq.symm
      exact ha (Sigma.ext_iff.mp heq).1⟩
  invFun x := ⟨fun ⟨a, j⟩ ↦ x.1 a j, by
    refine mem_properSolFinset.mpr ⟨?_, ?_, fun ⟨a, j⟩ ↦ (mem_properSolFinset.mp (x.2.1 a)).2.2 j⟩
    · ext ⟨a, i⟩
      rw [mulVec_blockDiagonal']
      exact congrFun (mem_properSolFinset.mp (x.2.1 a)).1 i
    · rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
      by_cases ha : a₁ = a₂
      · subst ha
        have hj : j₁ = j₂ := (mem_properSolFinset.mp (x.2.1 a₁)).2.1 h
        rw [hj]
      · exfalso
        have hdisj := x.2.2 ha
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, h.symm⟩)⟩
  left_inv z := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
  right_inv x := Subtype.ext (funext fun _ ↦ funext fun _ ↦ rfl)

theorem card_properSolFinset_blockDiagonal'_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ κ : ι → Type*} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)]
    (B : ∀ a, Matrix (ρ a) (κ a) ℤ) (b : (Σ a, ρ a) → ℤ) (n : ℕ) :
    #(properSolFinset (blockDiagonal' B) b n) ≤
      ∏ a : ι, #(properSolFinset (B a) (fun i ↦ b ⟨a, i⟩) n) := by
  classical
  let φ : ((Σ a, κ a) → ℤ) → (∀ a, κ a → ℤ) := fun z a j ↦ z ⟨a, j⟩
  have hmaps : Set.MapsTo φ (properSolFinset (blockDiagonal' B) b n)
      (Fintype.piFinset fun a ↦ properSolFinset (B a) (fun i ↦ b ⟨a, i⟩) n) := by
    intro z hz
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact (properSolFinsetBlockDiagonalEquiv B b n ⟨z, hz⟩).2.1
  have hinj : Set.InjOn φ (properSolFinset (blockDiagonal' B) b n) := by
    intro z₁ _ z₂ _ h
    ext ⟨a, j⟩
    exact congrFun (congrFun h a) j
  simpa [Fintype.card_piFinset] using Finset.card_le_card_of_injOn φ hmaps hinj

end BlockDiagonalProps

end Papers.arxiv_2111_03526
