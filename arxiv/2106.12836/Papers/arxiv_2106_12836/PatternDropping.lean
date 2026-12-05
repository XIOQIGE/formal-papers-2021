module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjie Lu, "A sparse approximate inverse
   for triangular matrices based on Jacobi iteration", arXiv:2106.12836v2,
   https://arxiv.org/abs/2106.12836. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12836.TriangularJacobi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.WalkPattern
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

/-!
# Pattern-Based Dropping and Walk-Closure Sparsity for SAIT

Formalization of pattern-based SAIT (`SAIT_Pat`) and structural walk-closure sparsity from
Section 3 and Section 4.3 of Zhongjie Lu, *A sparse approximate inverse for triangular matrices
based on Jacobi iteration* (`arXiv:2106.12836v2`, updated `2021-11-18`; initial `v1` submitted
`2021-06-24`), under standard Lean axioms (`saitPatSet`, `saitPatCore`, `saitPat`, `walkPattern`).
-/

public section

namespace Papers.arxiv_2106_12836

open Finset Function PaperLib
open scoped Matrix

/-! ### Pattern-based SAIT algorithm (`SAIT_Pat`) -/

section SAITPat

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Fixed sparsity pattern extracted after `p` un-dropped Horner steps of basic SAIT on `T`. -/
@[expose] noncomputable def saitPatSet (T : Matrix ι ι K) (p : ℕ) : Set (ι × ι) :=
  (saitBasicCore (jacobiIterMatrix T) id p).supportPattern

/-- Definitional expansion of `saitPatSet`. -/
theorem saitPatSet_def (T : Matrix ι ι K) (p : ℕ) :
    saitPatSet T p = (saitBasicCore (jacobiIterMatrix T) id p).supportPattern := rfl

/-- Membership characterization for `saitPatSet`. -/
@[simp, grind =]
theorem mem_saitPatSet_iff {T : Matrix ι ι K} {p : ℕ} {e : ι × ι} :
    e ∈ saitPatSet T p ↔ saitBasicCore (jacobiIterMatrix T) id p e.1 e.2 ≠ 0 := Iff.rfl

/-- Core `m`-step pattern-dropped Horner iteration on `saitPatSet T p`. -/
@[expose] noncomputable def saitPatCore (T : Matrix ι ι K) (p m : ℕ) : Matrix ι ι K := by
  classical
  exact (saitStep (jacobiIterMatrix T) (Matrix.sparsityProj (saitPatSet T p)))^[m]
    (saitBasicCore (jacobiIterMatrix T) id p)

/-- Definitional expansion of `saitPatCore`. -/
theorem saitPatCore_def (T : Matrix ι ι K) (p m : ℕ) : saitPatCore T p m = by
    classical
    exact (saitStep (jacobiIterMatrix T) (Matrix.sparsityProj (saitPatSet T p)))^[m]
      (saitBasicCore (jacobiIterMatrix T) id p) := rfl

/-- At `m = 0`, `saitPatCore T p 0 = saitBasicCore (jacobiIterMatrix T) id p`. -/
@[simp, grind =]
theorem saitPatCore_zero (T : Matrix ι ι K) (p : ℕ) :
    saitPatCore T p 0 = saitBasicCore (jacobiIterMatrix T) id p := rfl

/-- Recurrence step for `saitPatCore`. -/
theorem saitPatCore_succ (T : Matrix ι ι K) (p m : ℕ) : saitPatCore T p (m + 1) = by
    classical
    exact Matrix.sparsityProj (saitPatSet T p) (jacobiIterMatrix T * saitPatCore T p m + 1) := by
  classical
  rw [saitPatCore_def, Function.iterate_succ_apply', saitStep_def]; rfl

/-- Entrywise value of `saitPatCore T p (m + 1)` on `(i, j) ∈ saitPatSet T p`. -/
theorem saitPatCore_succ_apply_of_mem {T : Matrix ι ι K} {p m : ℕ} {i j : ι}
    (hij : (i, j) ∈ saitPatSet T p) :
    saitPatCore T p (m + 1) i j = (jacobiIterMatrix T * saitPatCore T p m + 1) i j := by
  classical
  rw [saitPatCore_succ, Matrix.sparsityProj_apply, ite_eq_left hij]

/-- Entrywise vanishing of `saitPatCore T p (m + 1)` outside `saitPatSet T p`. -/
theorem saitPatCore_succ_apply_of_notMem {T : Matrix ι ι K} {p m : ℕ} {i j : ι}
    (hij : (i, j) ∉ saitPatSet T p) : saitPatCore T p (m + 1) i j = 0 := by
  classical
  rw [saitPatCore_succ, Matrix.sparsityProj_apply, ite_eq_right hij]

/-- Output `saitPatCore T p m * T.diagPart⁻¹` of pattern-based SAIT. -/
@[expose] noncomputable def saitPat (T : Matrix ι ι K) (p m : ℕ) : Matrix ι ι K :=
  saitPatCore T p m * T.diagPart⁻¹

/-- Definitional expansion of `saitPat`. -/
theorem saitPat_def (T : Matrix ι ι K) (p m : ℕ) :
    saitPat T p m = saitPatCore T p m * T.diagPart⁻¹ := rfl

/-- At `m = 0`, `saitPat T p 0` agrees with `saitBasic T id p`. -/
@[simp, grind =]
theorem saitPat_zero (T : Matrix ι ι K) (p : ℕ) : saitPat T p 0 = saitBasic T id p := rfl

/-- Recurrence formula for `saitPat`. -/
theorem saitPat_succ (T : Matrix ι ι K) (p m : ℕ) : saitPat T p (m + 1) = (by
    classical
    exact Matrix.sparsityProj (saitPatSet T p)
      (jacobiIterMatrix T * saitPatCore T p m + 1)) * T.diagPart⁻¹ := by
  rw [saitPat_def, saitPatCore_succ]

/-- For every `m : ℕ`, `saitPatCore T p m ∈ Matrix.sparsitySubmodule K (saitPatSet T p)`. -/
theorem saitPatCore_mem_sparsitySubmodule (T : Matrix ι ι K) (p m : ℕ) :
    saitPatCore T p m ∈ Matrix.sparsitySubmodule K (saitPatSet T p) := by
  cases m with
  | zero => rw [saitPatCore_zero, Matrix.mem_sparsitySubmodule_iff_supportPattern_subset]; rfl
  | succ m =>
    classical
    rw [saitPatCore_succ]; exact Matrix.sparsityProj_mem_sparsitySubmodule (saitPatSet T p) _

/-- For every `m : ℕ`, `saitPat T p m ∈ Matrix.sparsitySubmodule K (saitPatSet T p)`. -/
theorem saitPat_mem_sparsitySubmodule (T : Matrix ι ι K) (p m : ℕ) :
    saitPat T p m ∈ Matrix.sparsitySubmodule K (saitPatSet T p) := by
  rw [saitPat_def]
  by_cases hdiag : ∀ i : ι, T i i ≠ 0
  · rw [diagPart_inv_eq_diagonal hdiag]
    exact Matrix.mul_diagonal_mem_sparsitySubmodule (saitPatCore_mem_sparsitySubmodule T p m) _
  · rw [Matrix.nonsing_inv_apply_not_isUnit T.diagPart (by
      rw [← T.diagPart.isUnit_iff_isUnit_det, Matrix.isUnit_diagPart_iff]; exact hdiag),
      Matrix.mul_zero]; exact Submodule.zero_mem _

/-- Every entry outside `saitPatSet T p` vanishes in `saitPat T p m`. -/
theorem supportPattern_saitPat_subset (T : Matrix ι ι K) (p m : ℕ) :
    (saitPat T p m).supportPattern ⊆ saitPatSet T p :=
  Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mp (saitPat_mem_sparsitySubmodule T p m)

/-- Uniform sparsity bound independent of `m`: `(saitPat T p m).nnz ≤ (saitPatSet T p).ncard`. -/
theorem nnz_saitPat_le (T : Matrix ι ι K) (p m : ℕ) :
    (saitPat T p m).nnz ≤ (saitPatSet T p).ncard :=
  Set.ncard_le_ncard (supportPattern_saitPat_subset T p m) (Set.toFinite _)

section TriangularPatternTheory

variable [LinearOrder ι]

/-- When `T` is triangular with nonzero diagonal, `Matrix.diagSparsity ι ⊆ saitPatSet T p`. -/
theorem diagSparsity_subset_saitPatSet {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (p : ℕ) :
    Matrix.diagSparsity ι ⊆ saitPatSet T p := by
  rintro ⟨i, j⟩ (hij : i = j); subst hij; rw [mem_saitPatSet_iff]; dsimp only
  rcases hT with hU | hL
  · rw [(saitBasicCore_jacobiIterMatrix_isUpperUnitriangular
      (drop := id) hU hdiag (fun _ h ↦ h) p).apply_diag i]; exact one_ne_zero
  · rw [(saitBasicCore_jacobiIterMatrix_isUnitLowerTriangular
      (drop := id) hL hdiag (fun _ h ↦ h) p).apply_diag i]; exact one_ne_zero

omit [LinearOrder ι] in
private lemma saitPatCore_blockTriangular_and_diag {β : Type*} [LinearOrder β] (b : ι → β)
    {T : Matrix ι ι K} (p : ℕ) (hT₀ : (jacobiIterMatrix T).IsStrictlyBlockTriangular b)
    (hdiagS : Matrix.diagSparsity ι ⊆ saitPatSet T p)
    (hbase : (saitBasicCore (jacobiIterMatrix T) id p).BlockTriangular b ∧
      ∀ i : ι, saitBasicCore (jacobiIterMatrix T) id p i i = 1) (m : ℕ) :
    (saitPatCore T p m).BlockTriangular b ∧ ∀ i : ι, saitPatCore T p m i i = 1 := by
  induction m with
  | zero => exact hbase
  | succ m ih =>
    have hmul := hT₀.mul_right ih.1
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · by_cases hmem : (i, j) ∈ saitPatSet T p
      · rw [saitPatCore_succ_apply_of_mem hmem, Matrix.add_apply, hmul.blockTriangular hij,
          Matrix.one_apply_ne (fun h ↦ hij.ne (congrArg b h.symm)), add_zero]
      · exact saitPatCore_succ_apply_of_notMem hmem
    · rw [saitPatCore_succ_apply_of_mem (hdiagS (by simp)), Matrix.add_apply,
        hmul.diag_eq_zero i, Matrix.one_apply_eq, zero_add]

/-- For upper-triangular `T` with nonzero diagonal, `saitPatCore T p m` is upper unitriangular. -/
theorem saitPatCore_isUpperUnitriangular {T : Matrix ι ι K}
    (hT : T.IsUpperTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) (p m : ℕ) :
    (saitPatCore T p m).IsUpperUnitriangular := by
  have h0 := saitBasicCore_jacobiIterMatrix_isUpperUnitriangular hT hdiag (fun _ h ↦ h) p
  exact (Matrix.isUpperUnitriangular_def _).mpr (saitPatCore_blockTriangular_and_diag id p
    (isStrictlyUpperTriangular_jacobiIterMatrix hT hdiag) (diagSparsity_subset_saitPatSet
      hT.isTriangular hdiag p) ⟨h0.isUpperTriangular, h0.apply_diag⟩ m)

/-- For lower-triangular `T` with nonzero diagonal, `saitPatCore T p m` is unit lower
triangular. -/
theorem saitPatCore_isUnitLowerTriangular {T : Matrix ι ι K}
    (hT : T.IsLowerTriangular) (hdiag : ∀ i : ι, T i i ≠ 0) (p m : ℕ) :
    (saitPatCore T p m).IsUnitLowerTriangular := by
  have h0 := saitBasicCore_jacobiIterMatrix_isUnitLowerTriangular hT hdiag (fun _ h ↦ h) p
  exact (Matrix.isUnitLowerTriangular_def _).mpr (saitPatCore_blockTriangular_and_diag
    OrderDual.toDual p (isStrictlyBlockTriangular_jacobiIterMatrix_toDual hT hdiag)
    (diagSparsity_subset_saitPatSet hT.isTriangular hdiag p) ⟨h0.isLowerTriangular,
      h0.apply_diag⟩ m)

/-- If `T` is upper triangular with nonzero diagonal, `saitPat T p m` is upper triangular. -/
theorem saitPat_isUpperTriangular {T : Matrix ι ι K} (hT : T.IsUpperTriangular)
    (hdiag : ∀ i : ι, T i i ≠ 0) (p m : ℕ) : (saitPat T p m).IsUpperTriangular := by
  rw [saitPat_def, diagPart_inv_eq_diagonal hdiag]
  exact (saitPatCore_isUpperUnitriangular hT hdiag p m).isUpperTriangular.mul
    (Matrix.blockTriangular_diagonal _)

/-- If `T` is lower triangular with nonzero diagonal, `saitPat T p m` is lower triangular. -/
theorem saitPat_isLowerTriangular {T : Matrix ι ι K} (hT : T.IsLowerTriangular)
    (hdiag : ∀ i : ι, T i i ≠ 0) (p m : ℕ) : (saitPat T p m).IsLowerTriangular := by
  rw [saitPat_def, diagPart_inv_eq_diagonal hdiag]
  exact (saitPatCore_isUnitLowerTriangular hT hdiag p m).isLowerTriangular.mul
    (Matrix.blockTriangular_diagonal _)

/-- If `T` is triangular with nonzero diagonal, then `saitPat T p m` is triangular. -/
theorem saitPat_isTriangular {T : Matrix ι ι K} (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    (p m : ℕ) : IsTriangular (saitPat T p m) :=
  hT.elim (fun h ↦ Or.inl (saitPat_isUpperTriangular h hdiag p m))
    fun h ↦ Or.inr (saitPat_isLowerTriangular h hdiag p m)

/-- If `T` is triangular with nonzero diagonal, `saitPat T p m i i = (T i i)⁻¹`. -/
theorem saitPat_diag {T : Matrix ι ι K} (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    (p m : ℕ) (i : ι) : saitPat T p m i i = (T i i)⁻¹ := by
  rw [saitPat_def, diagPart_inv_eq_diagonal hdiag, Matrix.mul_diagonal]
  rcases hT with hU | hL
  · rw [(saitPatCore_isUpperUnitriangular hU hdiag p m).apply_diag i, one_mul]
  · rw [(saitPatCore_isUnitLowerTriangular hL hdiag p m).apply_diag i, one_mul]

/-- If `T` is triangular with nonzero diagonal, then `saitPat T p m` is invertible (`IsUnit`). -/
theorem isUnit_saitPat {T : Matrix ι ι K} (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    (p m : ℕ) : IsUnit (saitPat T p m) :=
  isUnit_of_isTriangular (saitPat_isTriangular hT hdiag p m) fun i ↦ by
    rw [saitPat_diag hT hdiag p m i]; exact inv_ne_zero (hdiag i)

/-- If `T` is triangular with nonzero diagonal, `(saitPat T p m).rank = Fintype.card ι`. -/
theorem rank_saitPat {T : Matrix ι ι K} (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0)
    (p m : ℕ) : (saitPat T p m).rank = Fintype.card ι :=
  Matrix.rank_of_isUnit _ (isUnit_saitPat hT hdiag p m)

end TriangularPatternTheory

/-- At `p = 0`, `saitPatSet T 0 = Matrix.diagSparsity ι`. -/
@[simp, grind =] theorem saitPatSet_zero (T : Matrix ι ι K) :
    saitPatSet T 0 = Matrix.diagSparsity ι := by
  rw [saitPatSet_def, saitBasicCore_zero, Matrix.supportPattern_one]

/-- At `p = 0` with nonzero diagonal, `saitPatCore T 0 m = 1` for all `m : ℕ`. -/
theorem saitPatCore_zero_eq_one {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    saitPatCore T 0 m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [saitPatCore_succ_apply_of_mem (by simp), ih, Matrix.mul_one, Matrix.add_apply,
        jacobiIterMatrix_apply hdiag, ite_eq_left rfl, Matrix.one_apply_eq, zero_add]
    · rw [saitPatCore_succ_apply_of_notMem (by simp [hij]), Matrix.one_apply_ne hij]

/-- At `p = 0` with nonzero diagonal, `saitPat T 0 m = T.diagPart⁻¹` for all `m : ℕ`. -/
theorem saitPat_zero_eq {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    saitPat T 0 m = T.diagPart⁻¹ := by
  rw [saitPat_def, saitPatCore_zero_eq_one hdiag m, Matrix.one_mul]

/-- At `p = 1` with nonzero diagonal, `saitPatSet T 1 = T.supportPattern`. -/
theorem saitPatSet_one {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    saitPatSet T 1 = T.supportPattern := by
  ext ⟨i, j⟩
  rw [mem_saitPatSet_iff, saitBasicCore_id_one, Matrix.mem_supportPattern_iff,
    Matrix.add_apply, jacobiIterMatrix_apply hdiag]
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · simp [hij, hdiag i]

/-- At `p = 1` with nonzero diagonal, `saitPat T 1 m` lies in `T.supportPattern` subspace. -/
theorem saitPat_one_mem_sparsitySubmodule {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    saitPat T 1 m ∈ Matrix.sparsitySubmodule K T.supportPattern :=
  saitPatSet_one hdiag ▸ saitPat_mem_sparsitySubmodule T 1 m

/-- At `p = 1` with nonzero diagonal, `(saitPat T 1 m).nnz ≤ T.nnz`. -/
theorem nnz_saitPat_one_le {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (m : ℕ) :
    (saitPat T 1 m).nnz ≤ T.nnz :=
  (nnz_saitPat_le T 1 m).trans_eq (by rw [saitPatSet_one hdiag, Matrix.nnz_def])

/-- Stabilization of `saitPatCore T p m` when `Fintype.card ι ≤ p + 1`. -/
theorem saitPatCore_eq_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {p : ℕ}
    (hp : Fintype.card ι ≤ p + 1) (m : ℕ) :
    saitPatCore T p m = saitBasicCore (jacobiIterMatrix T) id p := by
  have hfix : jacobiIterMatrix T * saitBasicCore (jacobiIterMatrix T) id p + 1 =
      saitBasicCore (jacobiIterMatrix T) id p := by
    rw [← saitBasicCore_id_succ, saitBasicCore_id_eq_neumannTruncated,
      saitBasicCore_id_eq_neumannTruncated, Matrix.neumannTruncated_succ,
      jacobiIterMatrix_pow_eq_zero_of_card_le hT hdiag hp, add_zero]
  induction m with
  | zero => rfl
  | succ m ih =>
    classical
    rw [saitPatCore_succ, ih, hfix]
    exact Matrix.sparsityProj_eq_self_iff.mpr (saitPatCore_mem_sparsitySubmodule T p 0)

/-- Exact inversion `saitPat T p m = T⁻¹` when `Fintype.card ι ≤ p + 1`. -/
theorem saitPat_eq_inv_of_card_le [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) {p : ℕ}
    (hp : Fintype.card ι ≤ p + 1) (m : ℕ) : saitPat T p m = T⁻¹ := by
  rw [saitPat_def, saitPatCore_eq_of_card_le hT hdiag hp m]
  exact saitBasic_id_eq_inv hT hdiag hp

private lemma jacobiIterMatrix_mul_add_one_congr (T : Matrix ι ι K) (lt : ι → ι → Prop)
    (hT₀ : ∀ a b : ι, jacobiIterMatrix T a b ≠ 0 → lt a b) {M N : Matrix ι ι K}
    (hM : ∀ a b : ι, (M a b ≠ 0 → lt a b ∨ a = b) ∧ M b b = 1)
    (hN : ∀ a b : ι, (N a b ≠ 0 → lt a b ∨ a = b) ∧ N b b = 1)
    {i j : ι} (hagree : ∀ l : ι, lt i l → lt l j → M l j = N l j) :
    (jacobiIterMatrix T * M + 1) i j = (jacobiIterMatrix T * N + 1) i j := by
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine congrArg (· + (1 : Matrix ι ι K) i j) (Finset.sum_congr rfl fun l _ ↦ ?_)
  by_cases hT0 : jacobiIterMatrix T i l = 0
  · simp [hT0]
  · by_cases hzero : M l j = 0 ∧ N l j = 0
    · simp [hzero.1, hzero.2]
    · rcases (not_and_or.mp hzero).elim (fun h ↦ (hM l j).1 h) (fun h ↦ (hN l j).1 h) with
        hlt | rfl <;> [rw [hagree l (hT₀ i l hT0) hlt]; rw [(hM l l).2, (hN l l).2]]

private lemma saitPatCore_stabilize_of_blockTriangular {β : Type*} [LinearOrder β]
    (b : ι → β) (hb : Function.Injective b) (T : Matrix ι ι K) (p : ℕ)
    (hT₀ : (jacobiIterMatrix T).IsStrictlyBlockTriangular b)
    (hcore : ∀ p' k : ℕ, (saitPatCore T p' k).BlockTriangular b ∧
      ∀ i : ι, saitPatCore T p' k i i = 1)
    {m : ℕ} (hm : Fintype.card ι ≤ m) :
    saitPatCore T p m = saitPatCore T p (Fintype.card ι) := by
  classical
  have hlt : ∀ a c : ι, jacobiIterMatrix T a c ≠ 0 → b a < b c :=
    fun a c hac ↦ lt_of_not_ge fun hle ↦ hac (hT₀ hle.not_gt)
  have hprops : ∀ p' k a c, (saitPatCore T p' k a c ≠ 0 → b a < b c ∨ a = c) ∧
      saitPatCore T p' k c c = 1 := fun p' k a c ↦
    ⟨fun hac ↦ (lt_or_eq_of_le (le_of_not_gt fun h ↦ hac ((hcore p' k).1 h))).imp_right (@hb a c),
     (hcore p' k).2 c⟩
  cases hn : Fintype.card ι with
  | zero => exact funext fun i ↦ (Fintype.card_eq_zero_iff.mp hn).elim i
  | succ d =>
    let between : ι → ι → Finset ι := fun a c ↦ Finset.univ.filter fun x ↦ b a < b x ∧ b x < b c
    have hlt_card : ∀ {a l c : ι}, b a < b l → b l < b c →
        (between l c).card < (between a c).card := fun {a l c} hal hlc ↦
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hal.trans hx.2.1, hx.2.2⟩).mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hal, hlc⟩,
          fun hl ↦ lt_irrefl (b l) (Finset.mem_filter.mp hl).2.1⟩)
    have hstep_k : ∀ k i j, (between i j).card ≤ k →
        saitPatCore T p (k + 1) i j = saitPatCore T p k i j := fun k ↦ by
      induction k with
      | zero =>
        intro i j hij
        by_cases hmem : (i, j) ∈ saitPatSet T p
        · cases p with
          | zero =>
            obtain rfl : i = j := by by_contra hne; exact hmem (Matrix.one_apply_ne hne)
            rw [(hcore 0 1).2 i, (hcore 0 0).2 i]
          | succ q =>
            rw [saitPatCore_succ_apply_of_mem hmem]
            conv_rhs => rw [saitPatCore_zero, saitBasicCore_id_succ, ← saitPatCore_zero]
            exact jacobiIterMatrix_mul_add_one_congr T (fun x y ↦ b x < b y) hlt
              (hprops (q + 1) 0) (hprops q 0) fun l hil hlc ↦
                False.elim (Nat.not_lt_zero _ (Nat.le_zero.mp hij ▸ hlt_card hil hlc))
        · rw [saitPatCore_succ_apply_of_notMem hmem, saitPatCore_zero]
          by_contra hne; exact hmem (mem_saitPatSet_iff.mpr fun h ↦ hne h.symm)
      | succ k ih =>
        intro i j hij
        by_cases hmem : (i, j) ∈ saitPatSet T p
        · rw [saitPatCore_succ_apply_of_mem hmem, saitPatCore_succ_apply_of_mem hmem]
          exact jacobiIterMatrix_mul_add_one_congr T (fun x y ↦ b x < b y) hlt
            (hprops p (k + 1)) (hprops p k)
            fun l hil hlc ↦ ih l j (Nat.lt_succ_iff.mp ((hlt_card hil hlc).trans_le hij))
        · rw [saitPatCore_succ_apply_of_notMem hmem, saitPatCore_succ_apply_of_notMem hmem]
    have hfix : saitPatCore T p (d + 1) = saitPatCore T p d := by
      ext i j
      have hsub : between i j ⊆ Finset.univ.erase i := fun x hx ↦ Finset.mem_erase.mpr
        ⟨fun hxi ↦ lt_irrefl (b i) (hxi ▸ (Finset.mem_filter.mp hx).2.1), Finset.mem_univ x⟩
      have hcard : (between i j).card < Fintype.card ι :=
        (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem (Finset.mem_univ i))
      exact hstep_k d i j (by omega)
    have hshift : ∀ t : ℕ, saitPatCore T p (d + t) = saitPatCore T p d := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [← add_assoc, saitPatCore_succ, ih, ← saitPatCore_succ, hfix]
    rw [hn] at hm; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hm)
    rw [hshift t, hfix]

/-- Stabilization in step count `m`: for any triangular matrix `T` with nonzero diagonal,
`saitPat T p m = saitPat T p (Fintype.card ι)` whenever `Fintype.card ι ≤ m`. -/
theorem saitPat_eq_of_card_le_steps [LinearOrder ι] {T : Matrix ι ι K}
    (hT : IsTriangular T) (hdiag : ∀ i : ι, T i i ≠ 0) (p : ℕ) {m : ℕ}
    (hm : Fintype.card ι ≤ m) : saitPat T p m = saitPat T p (Fintype.card ι) := by
  rw [saitPat_def, saitPat_def]; congr 1
  rcases hT with hU | hL
  · exact saitPatCore_stabilize_of_blockTriangular id Function.injective_id T p
      (isStrictlyUpperTriangular_jacobiIterMatrix hU hdiag)
      (fun p' k ↦ have hk := saitPatCore_isUpperUnitriangular hU hdiag p' k
        ⟨hk.isUpperTriangular, hk.apply_diag⟩) hm
  · exact saitPatCore_stabilize_of_blockTriangular OrderDual.toDual OrderDual.toDual.injective
      T p (isStrictlyBlockTriangular_jacobiIterMatrix_toDual hL hdiag)
      (fun p' k ↦ have hk := saitPatCore_isUnitLowerTriangular hL hdiag p' k
        ⟨hk.isLowerTriangular, hk.apply_diag⟩) hm

end SAITPat

/-! ### Structural Boolean walk-closure patterns -/

section WalkPattern

/-- `k`-step structural walk closure of a directed graph / sparsity pattern `S ⊆ ι × ι`. -/
abbrev walkPattern {ι : Type*} (S : Set (ι × ι)) : ℕ → Set (ι × ι) := Matrix.walkPattern S

/-- Definitional recursion formula for `walkPattern`. -/
theorem walkPattern_def {ι : Type*} (S : Set (ι × ι)) (k : ℕ) : walkPattern S k = Nat.rec
    (Matrix.diagSparsity ι) (fun _ ih ↦ {e : ι × ι | ∃ l : ι, (e.1, l) ∈ ih ∧ (l, e.2) ∈ S}) k :=
  Matrix.walkPattern_def S k

/-- At `k = 0`, `walkPattern S 0 = Matrix.diagSparsity ι`. -/
theorem walkPattern_zero {ι : Type*} (S : Set (ι × ι)) :
    walkPattern S 0 = Matrix.diagSparsity ι := Matrix.walkPattern_zero S

/-- Recursive characterization of `walkPattern S (k + 1)`. -/
theorem walkPattern_succ {ι : Type*} (S : Set (ι × ι)) (k : ℕ) : walkPattern S (k + 1) =
    {e : ι × ι | ∃ l : ι, (e.1, l) ∈ walkPattern S k ∧ (l, e.2) ∈ S} := Matrix.walkPattern_succ S k

/-- At `k = 1`, `walkPattern S 1 = S`. -/
theorem walkPattern_one {ι : Type*} (S : Set (ι × ι)) : walkPattern S 1 = S :=
    Matrix.walkPattern_one S

/-- Membership characterization for `walkPattern S (k + 1)`. -/
theorem mem_walkPattern_succ_iff {ι : Type*} {S : Set (ι × ι)} {k : ℕ} {e : ι × ι} :
    e ∈ walkPattern S (k + 1) ↔ ∃ l : ι, (e.1, l) ∈ walkPattern S k ∧ (l, e.2) ∈ S :=
  Matrix.mem_walkPattern_succ_iff

/-- `walkPattern` is monotone in the underlying edge set `S`. -/
theorem walkPattern_mono_set {ι : Type*} {S₁ S₂ : Set (ι × ι)} (hS : S₁ ⊆ S₂) :
    ∀ k : ℕ, walkPattern S₁ k ⊆ walkPattern S₂ k := Matrix.walkPattern_mono_set hS

/-- If `Matrix.diagSparsity ι ⊆ S`, then `walkPattern S` is monotone in walk length. -/
theorem walkPattern_mono {ι : Type*} {S : Set (ι × ι)} (hdiag : Matrix.diagSparsity ι ⊆ S)
    {a b : ℕ} (hab : a ≤ b) : walkPattern S a ⊆ walkPattern S b :=
  Matrix.walkPattern_mono hdiag hab

/-- Walk composition for `walkPattern`. -/
theorem walkPattern_add {ι : Type*} {S : Set (ι × ι)} {a b : ℕ} {i l j : ι}
    (hil : (i, l) ∈ walkPattern S a) (hlj : (l, j) ∈ walkPattern S b) :
    (i, j) ∈ walkPattern S (a + b) := Matrix.walkPattern_add hil hlj

/-- Splitting `T.supportPattern` into diagonal and `jacobiIterMatrix T` supports. -/
theorem supportPattern_eq_diagSparsity_union_jacobiIterMatrix {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) :
    T.supportPattern = Matrix.diagSparsity ι ∪ (jacobiIterMatrix T).supportPattern :=
  Matrix.supportPattern_eq_diagSparsity_union_jacobiIterMatrix hdiag

/-- Adjoining `Matrix.diagSparsity ι` turns `p`-step walks into walks of length `≤ p` in `B`. -/
theorem walkPattern_diagSparsity_union {ι : Type*} (B : Set (ι × ι)) :
    ∀ p : ℕ, walkPattern (Matrix.diagSparsity ι ∪ B) p = ⋃ r ≤ p, walkPattern B r :=
  Matrix.walkPattern_diagSparsity_union B

/-- Union characterization of `walkPattern T.supportPattern p` for nonzero diagonal `T`. -/
theorem walkPattern_supportPattern_eq_iUnion {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (p : ℕ) :
    walkPattern T.supportPattern p = ⋃ r ≤ p, walkPattern (jacobiIterMatrix T).supportPattern r :=
  Matrix.walkPattern_supportPattern_eq_iUnion hdiag p

/-- Structural support upper bound for matrix powers over any semiring. -/
theorem supportPattern_pow_subset_walkPattern {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (T : Matrix ι ι R) :
    ∀ p : ℕ, (T ^ p).supportPattern ⊆ walkPattern T.supportPattern p :=
  Matrix.supportPattern_pow_subset_walkPattern T

/-- Support equality `(jacobiApproxInv T (p + 1)).supportPattern = saitPatSet T p`. -/
theorem supportPattern_jacobiApproxInv_succ_eq_saitPatSet {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (p : ℕ) :
    (jacobiApproxInv T (p + 1)).supportPattern = saitPatSet T p := by
  ext ⟨i, j⟩
  rw [← saitBasic_id_eq_jacobiApproxInv, saitBasic_def, Matrix.mem_supportPattern_iff,
    diagPart_inv_eq_diagonal hdiag, Matrix.mul_diagonal, mem_saitPatSet_iff]
  exact mul_ne_zero_iff_right (inv_ne_zero (hdiag j))

/-- Structural support upper bound `saitPatSet T p ⊆ walkPattern T.supportPattern p`. -/
theorem saitPatSet_subset_walkPattern {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (p : ℕ) :
    saitPatSet T p ⊆ walkPattern T.supportPattern p := by
  rw [walkPattern_supportPattern_eq_iUnion hdiag p]
  rintro ⟨i, j⟩ hij
  rw [mem_saitPatSet_iff, saitBasicCore_id_eq_neumannTruncated, Matrix.neumannTruncated_def,
    Matrix.sum_apply] at hij
  obtain ⟨r, hr, hpow⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact Set.mem_iUnion₂.mpr
    ⟨r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), supportPattern_pow_subset_walkPattern _ r hpow⟩

/-- Structural support upper bound for `jacobiApproxInv T (p + 1)` when diagonal is nonzero. -/
theorem supportPattern_jacobiApproxInv_succ_subset_walkPattern {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (p : ℕ) :
    (jacobiApproxInv T (p + 1)).supportPattern ⊆ walkPattern T.supportPattern p :=
  Matrix.supportPattern_jacobiApproxInv_succ_subset_walkPattern hdiag p

/-- Structural support upper bound for `saitPat T p m`. -/
theorem supportPattern_saitPat_subset_walkPattern {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {T : Matrix ι ι K} (hdiag : ∀ i : ι, T i i ≠ 0) (p m : ℕ) :
    (saitPat T p m).supportPattern ⊆ walkPattern T.supportPattern p :=
  (supportPattern_saitPat_subset T p m).trans (saitPatSet_subset_walkPattern hdiag p)

section RealNoCancellation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pow_nonneg_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ k : ℕ, ∀ i j : ι, 0 ≤ (A ^ k) i j
  | 0, i, j => by rw [pow_zero]; exact if hij : i = j then by subst hij; simp else by simp [hij]
  | k + 1, i, j => Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA k i l) (hA l j)

/-- Non-cancellation support equality `(T ^ p).supportPattern = walkPattern T.supportPattern p`. -/
theorem supportPattern_pow_eq_walkPattern_of_nonneg {T : Matrix ι ι ℝ} (hT : ∀ i j : ι, 0 ≤ T i j)
    (p : ℕ) : (T ^ p).supportPattern = walkPattern T.supportPattern p :=
  Matrix.supportPattern_pow_eq_walkPattern_of_nonneg hT p

private lemma jacobiIterMatrix_nonneg_of_sign {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0) (i j : ι) :
    0 ≤ jacobiIterMatrix T i j := by
  rw [jacobiIterMatrix_apply (fun k ↦ (hdiag k).ne')]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij, neg_mul, neg_mul_eq_mul_neg]
    exact mul_nonneg (inv_nonneg.mpr (hdiag i).le) (neg_nonneg.mpr (hoff i j hij))

/-- M-matrix equality `saitPatSet T p = walkPattern T.supportPattern p`. -/
theorem saitPatSet_eq_walkPattern_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0) (p : ℕ) :
    saitPatSet T p = walkPattern T.supportPattern p := by
  have hdiag_ne : ∀ i : ι, T i i ≠ 0 := fun i ↦ (hdiag i).ne'
  have hT₀ := jacobiIterMatrix_nonneg_of_sign hdiag hoff
  refine Set.Subset.antisymm (saitPatSet_subset_walkPattern hdiag_ne p) ?_
  rw [walkPattern_supportPattern_eq_iUnion hdiag_ne p]
  rintro ⟨i, j⟩ hij
  obtain ⟨r, hr, hrij⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hij
  rw [← supportPattern_pow_eq_walkPattern_of_nonneg hT₀ r, Matrix.mem_supportPattern_iff] at hrij
  rw [mem_saitPatSet_iff, saitBasicCore_id_eq_neumannTruncated, Matrix.neumannTruncated_def,
    Matrix.sum_apply]
  exact (lt_of_lt_of_le (lt_of_le_of_ne (pow_nonneg_of_nonneg hT₀ r i j) (Ne.symm hrij))
    (Finset.single_le_sum (fun s _ ↦ pow_nonneg_of_nonneg hT₀ s i j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))).ne'

private lemma saitPatCore_ge_basic_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0) (p m : ℕ) :
    ∀ i j : ι, saitBasicCore (jacobiIterMatrix T) id p i j ≤ saitPatCore T p m i j := by
  have hT₀ := jacobiIterMatrix_nonneg_of_sign hdiag hoff
  induction m with
  | zero => exact fun _ _ ↦ le_rfl
  | succ m ih =>
    intro i j
    by_cases hmem : (i, j) ∈ saitPatSet T p
    · rw [saitPatCore_succ_apply_of_mem hmem]
      refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_left (ih l j) (hT₀ i l)) le_rfl)
      rw [← Matrix.mul_apply, ← Matrix.add_apply, ← saitBasicCore_id_succ,
        saitBasicCore_id_eq_neumannTruncated (m := p),
        saitBasicCore_id_eq_neumannTruncated (m := p + 1),
        Matrix.neumannTruncated_succ, Matrix.add_apply]
      exact le_add_of_nonneg_right (pow_nonneg_of_nonneg hT₀ (p + 1) i j)
    · rw [saitPatCore_succ_apply_of_notMem hmem]
      by_contra hne; exact hmem (mem_saitPatSet_iff.mpr (ne_of_gt (not_le.mp hne)))

/-- Constant `nnz` for M-matrices: `(saitPat T p m).nnz = (saitPatSet T p).ncard`. -/
theorem nnz_saitPat_eq_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0) (p m : ℕ) :
    (saitPat T p m).nnz = (saitPatSet T p).ncard := by
  have hdiag_ne : ∀ i : ι, T i i ≠ 0 := fun i ↦ (hdiag i).ne'
  rw [Matrix.nnz_def]
  refine congrArg Set.ncard (Set.Subset.antisymm (supportPattern_saitPat_subset T p m) ?_)
  rintro ⟨i, j⟩ hij
  have hnonneg : 0 ≤ saitBasicCore (jacobiIterMatrix T) id p i j := by
    rw [saitBasicCore_id_eq_neumannTruncated, Matrix.neumannTruncated_def,
      Matrix.sum_apply]
    exact Finset.sum_nonneg fun s _ ↦
      pow_nonneg_of_nonneg (jacobiIterMatrix_nonneg_of_sign hdiag hoff) s i j
  have hpos := lt_of_lt_of_le (lt_of_le_of_ne hnonneg (Ne.symm (mem_saitPatSet_iff.mp hij)))
    (saitPatCore_ge_basic_of_nonneg hdiag hoff p m i j)
  rw [Matrix.mem_supportPattern_iff, saitPat_def, diagPart_inv_eq_diagonal hdiag_ne,
    Matrix.mul_diagonal]
  exact mul_ne_zero hpos.ne' (inv_ne_zero (hdiag_ne j))

/-- Monotonicity of `saitPatSet T p` in `p` for M-matrices. -/
theorem saitPatSet_mono_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0)
    {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) : saitPatSet T p₁ ⊆ saitPatSet T p₂ := by
  rw [saitPatSet_eq_walkPattern_of_nonneg hdiag hoff p₁,
    saitPatSet_eq_walkPattern_of_nonneg hdiag hoff p₂]
  refine walkPattern_mono (fun q (hq : q.1 = q.2) ↦ ?_) hp
  rw [Matrix.mem_supportPattern_iff, hq]; exact (hdiag q.2).ne'

/-- Monotonicity of `(saitPat T p m).nnz` in `p` for M-matrices. -/
theorem nnz_saitPat_mono_of_nonneg {T : Matrix ι ι ℝ}
    (hdiag : ∀ i : ι, 0 < T i i) (hoff : ∀ i j : ι, i ≠ j → T i j ≤ 0)
    {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (m₁ m₂ : ℕ) :
    (saitPat T p₁ m₁).nnz ≤ (saitPat T p₂ m₂).nnz := by
  rw [nnz_saitPat_eq_of_nonneg hdiag hoff p₁ m₁, nnz_saitPat_eq_of_nonneg hdiag hoff p₂ m₂]
  exact Set.ncard_le_ncard (saitPatSet_mono_of_nonneg hdiag hoff hp) (Set.toFinite _)

end RealNoCancellation

end WalkPattern

end Papers.arxiv_2106_12836
