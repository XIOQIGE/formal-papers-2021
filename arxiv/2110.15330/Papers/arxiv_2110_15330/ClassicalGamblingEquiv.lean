module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.ClassicalReduction
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Gambling Games on Bipartite Classical States

Section VI.A (`main2.tex` lines 710–717) and Appendix A
(`main2.tex` lines 1503–1616) of Sarah Brandsen, Isabelle J. Geng,
Mark M. Wilde, and Gilad Gour, *"Quantum conditional entropy from information-theoretic
principles"*, `arXiv:2110.15330v1`, formalized under standard Lean axioms.

## Main declarations

- `condGameRewardZero_classicalBipartiteState`, `condGameRewardOne_classicalBipartiteState`,
  `condGameRewardOne_classicalBipartiteState_eq`, and
  `gameConditionallyMajorizedBy_classicalBipartiteState_iff_prob`: reduction of quantum
  conditional gambling rewards on classical bipartite states to classical winning probabilities.
- `SubGameConditionallyMajorizedBy`, `subGameConditionallyMajorizedBy_classicalBipartiteState_iff`,
  `classicalConditionallyMajorizedBy_iff_subGameProb`, and
  `conditionallyMajorizedBy_classicalBipartiteState_iff_subGame`: Gour–Brandsen equivalence across
  classical conditional majorization, quantum conditional majorization on classical states, and
  conditional gambling games over possibly incomplete transition matrices (`IsSubGameMatrix`).
- `exists_classical_gameConditionallyMajorizedBy_not_classicalConditionallyMajorizedBy`: concrete
  `Fin 2 × Fin 2` separation showing complete game matrices (`IsGameMatrix`) are strictly weaker.
- `classicalCondGameProb_fixedW_le_of_forall`,
  `exists_classical_fixedW_eq_not_classicalCondGameProb_le`,
  `classicalCondGameProb_le_of_fixedW_of_unique_choice`, and
  `classicalCondGameProb_le_of_fixedW_of_unique_cond`: fixed-$w$ game reduction, `Fin 3 × Fin 2`
  adaptive counterexample, and sharp converses under `[Unique Z']` or `[Unique B] [Unique B']`.

## Source correspondence

- Section VI.A (`main2.tex` lines 712–717, Figure 3 ``) and Appendix A
  (`main2.tex` lines 1503–1616, ``).

## Formalization Notes

- Appendix A (`main2.tex` line 1506) states the classical gambling equivalence for $\precsim_{(A)}$
  without repeating Figure 3's (`main2.tex` line 712) allowability of possibly incomplete
  transition matrices (`IsSubGameMatrix`); restricting to complete `IsGameMatrix` on
  $w \in \{1, \dots, |A|\}$ strictly weakens the preorder on `Fin 2 × Fin 2`
  (`exists_classical_gameConditionallyMajorizedBy_not_classicalConditionallyMajorizedBy`), while
  `IsSubGameMatrix` restores exact equivalence
  (`subGameConditionallyMajorizedBy_classicalBipartiteState_iff`).
- In the second lemma of Appendix A (`main2.tex` lines 1571–1616), lines 1609–1610 factor the
  $w$-dependent weight $\tilde{p}_x$ out of $\sum_w$; on `Fin 3 × Fin 2` with
  $z'_x \in \mathrm{Fin}\,2$, equal fixed-$w$ rewards fail to imply dominance for `IsGameMatrix`
  (`exists_classical_fixedW_eq_not_classicalCondGameProb_le`), whereas the converse holds sharply
  when `[Unique Z']` or when `[Unique B]` and `[Unique B']`.
-/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2110_15330

local notation "EndMat " A:max => Matrix A A ℂ

/-! ### Ky Fan Norm of Classical Diagonal Matrices and Doubly Stochastic Contraction -/

private lemma posSemidef_diag_re_nonneg {n : Type*} {M : EndMat n} (hM : M.PosSemidef) (i : n) :
    0 ≤ (M i i).re := (Complex.le_def.mp (hM.diag_nonneg (i := i))).1

private lemma posSemidef_diag_ofReal_re {n : Type*} {M : EndMat n} (hM : M.PosSemidef) (i : n) :
    ((M i i).re : ℂ) = M i i :=
  Complex.ext (by simp) (by simpa using (Complex.le_def.mp (hM.diag_nonneg (i := i))).2)

private lemma kyFanNorm_sum_le {ι A B : Type*} [Fintype A] [Fintype B] (w : ℕ) (s : Finset ι)
    (F : ι → Matrix A B ℂ) : kyFanNorm w (∑ i ∈ s, F i) ≤ ∑ i ∈ s, kyFanNorm w (F i) := by
  classical
  refine Finset.induction_on s (by simp) fun i t hit ih ↦ ?_
  rw [Finset.sum_insert hit, Finset.sum_insert hit]
  exact (kyFanNorm_add_le w _ _).trans (add_le_add le_rfl ih)

private lemma kyFanNorm_diagonal_comp_equiv {A₁ A₂ : Type*} [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] (e : A₁ ≃ A₂) (g : A₂ → ℂ) (w : ℕ) :
    kyFanNorm w (Matrix.diagonal (g ∘ e)) = kyFanNorm w (Matrix.diagonal g) := by
  let V : Matrix A₁ A₂ ℂ := Matrix.of fun a₁ a₂ ↦ if e a₁ = a₂ then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext b₁ b₂; simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (e.symm b₁) (fun a _ ha ↦ by simp [ha, ← e.eq_symm_apply]) (by simp)]
    simp
  have hiso : isometricChannel V (Matrix.diagonal g) = Matrix.diagonal (g ∘ e) := by
    ext a₁ a₂
    rw [isometricChannel_apply, Matrix.mul_apply, Finset.sum_eq_single (e a₂)
      (fun b _ hb ↦ by simp [V, Matrix.conjTranspose_apply, hb.symm]) (by simp),
      Matrix.mul_apply, Finset.sum_eq_single (e a₁) (fun b _ hb ↦ by simp [V, hb.symm]) (by simp)]
    by_cases ha : a₁ = a₂ <;> simp [V, ha, e.injective.eq_iff]
  rw [← hiso, kyFanNorm_isometricChannel hV]

private lemma exists_convex_permMatrix_of_doublyStochastic {X : Type*} [Fintype X] [DecidableEq X]
    {D : Matrix X X ℝ} (hD : D ∈ doublyStochastic ℝ X) :
    ∃ α : Equiv.Perm X → ℝ, (∀ π, 0 ≤ α π) ∧ ∑ π, α π = 1 ∧
      D = ∑ π : Equiv.Perm X, α π • π.permMatrix ℝ := by
  classical
  have hmem : D ∈ convexHull ℝ {M : Matrix X X ℝ | ∃ π : Equiv.Perm X, π.permMatrix ℝ = M} := by
    rwa [← doublyStochastic_eq_convexHull_permMatrix]
  refine convexHull_min (t := {M | ∃ α : Equiv.Perm X → ℝ, (∀ π, 0 ≤ α π) ∧ ∑ π, α π = 1 ∧
      M = ∑ π : Equiv.Perm X, α π • π.permMatrix ℝ}) ?_ ?_ hmem
  · rintro _ ⟨π₀, rfl⟩; exact ⟨Pi.single π₀ 1, fun π ↦ by by_cases h : π = π₀ <;> simp [h],
      by simp, by rw [Finset.sum_eq_single π₀ (fun _ _ hπ ↦ by simp [hπ]) (by simp)]; simp⟩
  · rintro _ ⟨α₁, hα₁0, hα₁1, rfl⟩ _ ⟨α₂, hα₂0, hα₂1, rfl⟩ a b ha hb hab
    refine ⟨a • α₁ + b • α₂, fun π ↦ add_nonneg (mul_nonneg ha (hα₁0 π)) (mul_nonneg hb (hα₂0 π)),
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hα₁1, hα₂1, hab], ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
    simp_rw [← smul_smul, ← Finset.smul_sum]

private lemma kyFanNorm_diagonal_doublyStochastic_le {A : Type*} [Fintype A] [DecidableEq A]
    {D : Matrix A A ℝ} (hD : D ∈ doublyStochastic ℝ A) (v : A → ℝ) (w : ℕ) :
    kyFanNorm w (Matrix.diagonal fun a ↦ ((∑ a', D a a' * v a' : ℝ) : ℂ)) ≤
      kyFanNorm w (Matrix.diagonal fun a ↦ (v a : ℂ)) := by
  obtain ⟨α, hα_nn, hα_sum, hD_eq⟩ := exists_convex_permMatrix_of_doublyStochastic hD
  have hdiag : (Matrix.diagonal fun a ↦ ((∑ a', D a a' * v a' : ℝ) : ℂ)) =
      ∑ π : Equiv.Perm A, α π • Matrix.diagonal (fun a ↦ (v (π a) : ℂ)) := by
    ext a₁ a₂; by_cases ha : a₁ = a₂
    · subst ha
      have hDa (a') : D a₁ a' = ∑ π : Equiv.Perm A, α π * π.permMatrix ℝ a₁ a' := by
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (· a₁ a') hD_eq
      simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul, hDa, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [Finset.sum_eq_single (π a₁)
        (fun a' _ ha' ↦ by simp [Equiv.Perm.permMatrix, ha'.symm]) (by simp)]
      simp [Equiv.Perm.permMatrix]
    · simp [ha, Matrix.sum_apply]
  rw [hdiag]; refine (kyFanNorm_sum_le w _ _).trans ((Finset.sum_congr rfl fun π _ ↦ ?_).trans
    (by rw [← Finset.sum_mul, hα_sum, one_mul])).le
  rw [kyFanNorm_smul_of_nonneg w (hα_nn π)]
  exact congrArg (α π * ·) (kyFanNorm_diagonal_comp_equiv π (fun a ↦ (v a : ℂ)) w)

private lemma isRankOnePVM_finCast {d : ℕ} :
    IsRankOnePVM (fun j : Fin (Fintype.card (Fin d)) ↦
      basisState (Fin.cast (Fintype.card_fin d) j)) := by
  have hp (j : Fin (Fintype.card (Fin d))) :=
    isPureState_basisState (Fin.cast (Fintype.card_fin d) j)
  refine isRankOnePVM_iff.mpr ⟨isProjectiveMeasurement_iff.mpr
    ⟨fun j ↦ ⟨(hp j).isHermitian, (hp j).mul_self⟩, ?_⟩, hp⟩
  ext i₁ i₂; simp only [Matrix.sum_apply, basisState_apply, Matrix.one_apply]
  trans ∑ i : Fin d, if i = i₁ ∧ i = i₂ then (1 : ℂ) else 0
  · exact Finset.sum_bij (fun x _ ↦ Fin.cast (Fintype.card_fin d) x) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (Fin.castOrderIso (Fintype.card_fin d)).injective h)
      (fun b _ ↦ ⟨Fin.cast (Fintype.card_fin d).symm b, Finset.mem_univ _, by simp⟩) fun _ _ ↦ rfl
  · by_cases hi : i₁ = i₂
    · subst hi; rw [Finset.sum_eq_single i₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
    · simp [hi]

private lemma kyFanNorm_diagonal_eq_prefixSum_of_antitone {d : ℕ} {u : Fin d → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu : Antitone u) (w : ℕ) :
    kyFanNorm w (Matrix.diagonal fun i : Fin d ↦ (u i : ℂ)) = TauCeti.prefixSum w u := by
  let M : EndMat (Fin d) := Matrix.diagonal fun i : Fin d ↦ (u i : ℂ)
  have hM : M.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by simpa using hu0 i
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP, hP_eq⟩ := PosSemidef.exists_isRankOnePVM_sum_re_trace_mul_eq_kyFanNorm hM
    obtain ⟨hP_pm, hP_pure⟩ := isRankOnePVM_iff.mp hP
    obtain ⟨_, hP_sum⟩ := isProjectiveMeasurement_iff.mp hP_pm
    rw [← hP_eq w, TauCeti.prefixSum_def]
    let S := Finset.univ.filter fun j : Fin (Fintype.card (Fin d)) ↦ (j : ℕ) < w
    let T_set := Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < w
    let c : Fin d → ℝ := fun i ↦ ∑ j ∈ S, (P j i i).re
    have htr_sum : ∑ j ∈ S, RCLike.re (P j * M).trace = ∑ i : Fin d, u i * c i := by
      have hterm (j) : RCLike.re (P j * M).trace = ∑ i : Fin d, u i * (P j i i).re := by
        simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, RCLike.re_eq_complex_re,
          Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.mul_re, mul_comm]
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum S _ (u i)).symm
    change ∑ j ∈ S, RCLike.re (P j * M).trace ≤ ∑ i ∈ T_set, u i; rw [htr_sum]
    have hc0 (i : Fin d) : 0 ≤ c i := Finset.sum_nonneg fun j _ ↦
      posSemidef_diag_re_nonneg (isDensityMatrix_of_isPureState (hP_pure j)).posSemidef i
    have hc1 (i : Fin d) : c i ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun j ↦ posSemidef_diag_re_nonneg
        (isDensityMatrix_of_isPureState (hP_pure j)).posSemidef i).trans_eq <| by
          simpa [Matrix.sum_apply, Complex.re_sum] using congrArg (fun Z ↦ (Z i i).re) hP_sum
    have hST_card : S.card = T_set.card :=
      Finset.card_bij (fun j _ ↦ Fin.cast (Fintype.card_fin d) j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ (Fin.castOrderIso (Fintype.card_fin d)).injective h) fun i hi ↦
          ⟨Fin.cast (Fintype.card_fin d).symm i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by simp⟩
    have hc_sum : ∑ i : Fin d, c i = (T_set.card : ℝ) := by
      dsimp only [c]; rw [Finset.sum_comm]
      have htr1 (j) : ∑ i : Fin d, (P j i i).re = 1 := by
        simpa [Matrix.trace, Complex.re_sum] using
          congrArg Complex.re (isDensityMatrix_of_isPureState (hP_pure j)).trace
      simp_rw [htr1, Finset.sum_const, nsmul_eq_mul, mul_one, hST_card]
    rcases Nat.eq_zero_or_pos w with rfl | hw_pos
    · have hT0 : T_set = ∅ := by ext i; simp [T_set]
      rw [hT0] at hc_sum ⊢; simp only [Finset.card_empty, Nat.cast_zero] at hc_sum
      simp [fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc0 k).mp hc_sum i
        (Finset.mem_univ i)]
    · rcases le_or_gt d w with hdw | hwd
      · rw [show T_set = Finset.univ from Finset.filter_true_of_mem fun i _ ↦ i.isLt.trans_le hdw]
        exact Finset.sum_le_sum fun i _ ↦
          (mul_le_mul_of_nonneg_left (hc1 i) (hu0 i)).trans_eq (mul_one _)
      · let m : Fin d := ⟨w - 1, by omega⟩
        have hcard_T : T_set.card = w :=
          (Finset.card_bij (fun (i : Fin d) _ ↦ (i : ℕ))
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans hwd⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩).trans
            (Finset.card_range w)
        have hterm_le (i : Fin d) : (u i - u m) * c i ≤ if i ∈ T_set then u i - u m else 0 := by
          by_cases hi : i ∈ T_set <;> simp only [hi, ↓reduceIte]
          · have hle : i ≤ m := Fin.le_def.mpr
              (by have := (Finset.mem_filter.mp hi).2; change i.1 ≤ w - 1; omega)
            exact (mul_le_mul_of_nonneg_left (hc1 i) (sub_nonneg.mpr (hu hle))).trans_eq (mul_one _)
          · have hge : m ≤ i := Fin.le_def.mpr (by
              have : ¬ (i : ℕ) < w := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              change w - 1 ≤ i.1; omega)
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu hge)) (hc0 i)
        have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hc_sum, hcard_T,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul] at hsum_le
        linarith
  · refine (PosSemidef.sum_re_trace_mul_le_kyFanNorm hM isRankOnePVM_finCast w).trans_eq' ?_
    rw [TauCeti.prefixSum_def]
    refine Finset.sum_bij (fun i _ ↦ Fin.cast (Fintype.card_fin d) i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ (Fin.castOrderIso (Fintype.card_fin d)).injective h)
      (fun j hj ↦ ⟨Fin.cast (Fintype.card_fin d).symm j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by simp⟩)
      fun i _ ↦ ?_
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, basisState_apply,
      RCLike.re_eq_complex_re]
    rw [Finset.sum_eq_single (Fin.cast (Fintype.card_fin d) i) (fun b _ hb ↦ by simp [hb.symm])
      (by simp)]; simp

private lemma kyFanNorm_diagonal_eq_prefixSum_decSort {A : Type*} [Fintype A] [DecidableEq A]
    {d : ℕ} (e : A ≃ Fin d) {v : A → ℝ} (hv : ∀ a, 0 ≤ v a) (w : ℕ) :
    kyFanNorm w (Matrix.diagonal fun a : A ↦ (v a : ℂ)) =
      TauCeti.prefixSum w (TauCeti.decSort (v ∘ e.symm)) := by
  let u : Fin d → ℝ := v ∘ e.symm
  have hdec : TauCeti.decSort u = u ∘ Tuple.sortDesc u := TauCeti.decSort_eq_comp_sortDesc u
  have h0 (i : Fin d) : 0 ≤ TauCeti.decSort u i := by rw [hdec]; exact hv _
  rw [← kyFanNorm_diagonal_eq_prefixSum_of_antitone h0 (TauCeti.decSort_antitone u) w, hdec]
  exact (kyFanNorm_diagonal_comp_equiv ((Tuple.sortDesc u).trans e.symm)
    (fun a : A ↦ (v a : ℂ)) w).symm

/-! ### Appendix A, First Lemma: Quantum Gambling Rewards on Classical Bipartite States -/

private def compBasisPVM (S : Type*) [Fintype S] [DecidableEq S] :
    Fin (Fintype.card S) → EndMat S := fun z ↦ basisState ((Fintype.equivFin S).symm z)

private lemma isRankOnePVM_compBasisPVM (S : Type*) [Fintype S] [DecidableEq S] :
    IsRankOnePVM (compBasisPVM S) := by
  have hp (z) : IsPureState (compBasisPVM S z) := isPureState_basisState _
  refine isRankOnePVM_iff.mpr ⟨isProjectiveMeasurement_iff.mpr
    ⟨fun z ↦ ⟨(hp z).isHermitian, (hp z).mul_self⟩, ?_⟩, hp⟩
  ext b₁ b₂; simp only [Matrix.sum_apply, compBasisPVM, basisState_apply, Matrix.one_apply]
  rw [Equiv.sum_comp (Fintype.equivFin S).symm (fun b ↦ if b = b₁ ∧ b = b₂ then (1 : ℂ) else 0)]
  by_cases hb : b₁ = b₂
  · subst hb; rw [Finset.sum_eq_single b₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  · simp [hb]

private lemma partialTraceRight_sum {ι A B : Type*} [Fintype B] (s : Finset ι)
    (F : ι → EndMat (A × B)) :
    (∑ r ∈ s, F r).partialTraceRight = ∑ r ∈ s, (F r).partialTraceRight := by
  ext; simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply]; exact Finset.sum_comm

private lemma condBranch_classicalBipartiteState {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (P : A × B → ℝ) (M : EndMat B) :
    (tensorChannel LinearMap.id (isometricChannel M)
      (classicalBipartiteState P)).partialTraceRight =
      ∑ b : B, ((isometricChannel M (basisState b)).trace.re : ℝ) •
        Matrix.diagonal (fun a : A ↦ (P (a, b) : ℂ)) := by
  have hcb : classicalBipartiteState P =
      ∑ a : A, ∑ b : B, (P (a, b) : ℂ) • (basisState a ⊗ₖ basisState b) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [classicalBipartiteState_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, basisState_apply, smul_eq_mul, Prod.ext_iff]
    by_cases hab : a₁ = a₂ ∧ b₁ = b₂
    · rcases hab with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single a₁ (fun _ _ h ↦ by simp [h]) (by simp),
        Finset.sum_eq_single b₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp
    · simp only [hab, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind
  have htr_real (b : B) : (isometricChannel M (basisState b)).trace =
      (((isometricChannel M (basisState b)).trace.re : ℝ) : ℂ) := by
    have hpsd := (isCPMap_isometricChannel M).posSemidef (isDensityMatrix_basisState b).posSemidef
    rw [Matrix.trace, Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ (posSemidef_diag_ofReal_re hpsd b').symm
  rw [hcb]
  simp only [map_sum, LinearMap.map_smul, tensorChannel_kronecker, LinearMap.id_coe, id_eq,
    partialTraceRight_sum, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_kronecker]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  ext a₁ a₂; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    basisState_apply, Complex.real_smul, smul_eq_mul]; rw [htr_real b]
  by_cases ha : a₁ = a₂
  · subst ha; rw [Finset.sum_eq_single a₁ (fun _ _ h ↦ by simp [h]) (by simp)]; simp [mul_comm]
  · simp only [ha, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun x _ ↦ by
      split_ifs with h; exacts [absurd (h.1.symm.trans h.2) ha, by simp]

/-- For every classical joint distribution `P` on `A × B` and nonnegative game transition matrix
`T`, the $p = 0$ quantum conditional gambling reward on `classicalBipartiteState P` equals the
classical conditional game winning probability `classicalCondGameProb T P`. -/
theorem condGameRewardZero_classicalBipartiteState {A B Z' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z')
    {P : A × B → ℝ} (hP : IsJointDist P) :
    condGameRewardZero T (classicalBipartiteState P) = classicalCondGameProb T P := by
  let _ := hP
  let diagP : B → EndMat A := fun b ↦ Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)
  have hub : ∀ r ∈ { r : ℝ | ∃ (PB : Fin (Fintype.card B) → EndMat B)
        (f : Fin (Fintype.card B) → Z'),
      IsRankOnePVM PB ∧ r = condGameStrategyVal T (classicalBipartiteState P) PB f },
      r ≤ classicalCondGameProb T P := by
    rintro _ ⟨PB, f, hPB, rfl⟩
    let q : Fin (Fintype.card B) → B → ℝ :=
      fun z b ↦ (isometricChannel (PB z) (basisState b)).trace.re
    have hq_nn (z) (b) : 0 ≤ q z b := by
      have hpsd := (isCPMap_isometricChannel (PB z)).posSemidef
        (isDensityMatrix_basisState b).posSemidef
      dsimp only [q]; rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun b' _ ↦ posSemidef_diag_re_nonneg hpsd b'
    have hq_sum (b : B) : ∑ z : Fin (Fintype.card B), q z b = 1 := by
      obtain ⟨hPBi, hPBsum⟩ := isProjectiveMeasurement_iff.mp (isRankOnePVM_iff.mp hPB).1
      have htr (z) : (isometricChannel (PB z) (basisState b)).trace = (PB z * basisState b).trace :=
        by rw [isometricChannel_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hPBi z).1.eq,
          (hPBi z).2]
      have hsum_c : ∑ z, (isometricChannel (PB z) (basisState b)).trace = 1 := by
        simp_rw [htr, ← Matrix.trace_sum, ← Matrix.sum_mul, hPBsum, Matrix.one_mul,
          (isDensityMatrix_basisState b).trace]
      dsimp only [q]; simpa [Complex.re_sum] using congrArg Complex.re hsum_c
    have hstep (z : Fin (Fintype.card B)) :
        ∑ w : Fin (Fintype.card A), T w (f z) * kyFanNorm ((w : ℕ) + 1)
          ((tensorChannel LinearMap.id (isometricChannel (PB z))
            (classicalBipartiteState P)).partialTraceRight) ≤
        ∑ b : B, q z b * Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
          ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (diagP b) := by
      rw [condBranch_classicalBipartiteState]
      calc ∑ w, T w (f z) * kyFanNorm ((w : ℕ) + 1) (∑ b : B, q z b • diagP b)
          ≤ ∑ w, T w (f z) * ∑ b : B, q z b * kyFanNorm ((w : ℕ) + 1) (diagP b) :=
            Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
              ((kyFanNorm_sum_le _ _ _).trans_eq <| Finset.sum_congr rfl fun b _ ↦
                kyFanNorm_smul_of_nonneg _ (hq_nn z b) _) (hT w (f z))
        _ = ∑ b : B, q z b * ∑ w, T w (f z) * kyFanNorm ((w : ℕ) + 1) (diagP b) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
        _ ≤ ∑ b : B, q z b * Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
              ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1) (diagP b) :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (f := fun z' ↦ ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1) (diagP b))
                (Finset.mem_univ (f z))) (hq_nn z b)
    rw [condGameStrategyVal_def]; refine (Finset.sum_le_sum fun z _ ↦ hstep z).trans_eq ?_
    rw [Finset.sum_comm, classicalCondGameProb_def]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hq_sum b, one_mul]
  have hmem : classicalCondGameProb T P ∈
      { r : ℝ | ∃ (PB : Fin (Fintype.card B) → EndMat B) (f : Fin (Fintype.card B) → Z'),
        IsRankOnePVM PB ∧ r = condGameStrategyVal T (classicalBipartiteState P) PB f } := by
    choose g _ hg using fun b : B ↦ Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun z' : Z' ↦ ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (diagP b))
    let eB := Fintype.equivFin B
    refine ⟨compBasisPVM B, fun z ↦ g (eB.symm z), isRankOnePVM_compBasisPVM B, ?_⟩
    rw [condGameStrategyVal_def, classicalCondGameProb_def,
      ← Equiv.sum_comp eB.symm (fun b : B ↦ Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
        ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (diagP b))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [hg (eB.symm z)]
    refine Finset.sum_congr rfl fun w _ ↦ congrArg (T w (g (eB.symm z)) * kyFanNorm _ ·) ?_
    rw [condBranch_classicalBipartiteState, Finset.sum_eq_single (eB.symm z)]
    · have hp := isPureState_basisState (eB.symm z)
      have hmul : isometricChannel (compBasisPVM B z) (basisState (eB.symm z)) =
          basisState (eB.symm z) := by
        dsimp only [compBasisPVM, eB]
        rw [isometricChannel_apply, hp.isHermitian.eq, hp.mul_self, hp.mul_self]
      rw [hmul, (isDensityMatrix_basisState (eB.symm z)).trace, Complex.one_re, one_smul]
    · intro b _ hb
      have h0 : isometricChannel (compBasisPVM B z) (basisState b) = 0 := by
        ext b₁ b₂; simp only [compBasisPVM, isometricChannel_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, basisState_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind
      rw [h0, Matrix.trace_zero, Complex.zero_re, zero_smul]
    · simp
  rw [condGameRewardZero_def]; exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- For every classical joint distribution `P` on `A × B` and nonnegative game transition matrix
`T`, the $p = 1$ adversarial quantum conditional gambling reward on `classicalBipartiteState P`
equals $\max_{z'} \sum_w t_{w|z'} \|\mathbf{u}_A\|_{(w+1)}$, attained by pinching `A` in a basis
mutually unbiased with respect to the computational basis. -/
theorem condGameRewardOne_classicalBipartiteState {A B Z' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z')
    {P : A × B → ℝ} (hP : IsJointDist P) :
    condGameRewardOne T (classicalBipartiteState P) =
      Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
        ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (maxMixedState A) := by
  have _ : Nonempty A := hP.nonempty_left
  let v : OrthonormalBasis A ℂ (EuclideanSpace ℂ A) := EuclideanSpace.basisFun A ℂ
  refine condGameRewardOne_eq_of_diag_orthonormalBasis hT hP.isDensityMatrix_classicalBipartiteState
    v (fun k ↦ Matrix.diagonal fun b : B ↦ (P (k, b) : ℂ)) ?_
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [classicalBipartiteState_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.diagonal_apply, Prod.ext_iff, v,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
  by_cases hab : a₁ = a₂ ∧ b₁ = b₂
  · rcases hab with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single a₁ (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
  · simp only [hab, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> grind

/-- Any two classical joint distributions `Q : A × B' → ℝ` and `P : A × B → ℝ` sharing subsystem `A`
have identical $p = 1$ adversarial quantum conditional gambling rewards for every nonnegative
game transition matrix `T`. -/
theorem condGameRewardOne_classicalBipartiteState_eq {A B B' Z' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Finite Z'] [Nonempty Z']
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z')
    {Q : A × B' → ℝ} (hQ : IsJointDist Q) {P : A × B → ℝ} (hP : IsJointDist P) :
    condGameRewardOne T (classicalBipartiteState Q) =
      condGameRewardOne T (classicalBipartiteState P) := by
  have := Fintype.ofFinite Z'
  rw [condGameRewardOne_classicalBipartiteState hT hQ,
    condGameRewardOne_classicalBipartiteState hT hP]

/-- Nonemptiness of the combined conditioning choice index `Fin (max (Fintype.card B) ...)` induced
by a joint probability distribution on `A × B`. -/
theorem IsJointDist.nonempty_fin_max {A B : Type*} [Fintype A] [Fintype B] (B' : Type*) [Fintype B']
    {P : A × B → ℝ} (hP : IsJointDist P) :
    Nonempty (Fin (max (Fintype.card B) (Fintype.card B'))) := by
  have _ : Nonempty B := hP.nonempty_right
  exact ⟨⟨0, lt_of_lt_of_le Fintype.card_pos (Nat.le_max_left _ _)⟩⟩

/-- Quantum conditional gambling game majorization (`GameConditionallyMajorizedBy`) between two
classical bipartite states reduces to dominance of classical conditional game winning probabilities
`classicalCondGameProb` over all complete game transition matrices (`IsGameMatrix`). -/
theorem gameConditionallyMajorizedBy_classicalBipartiteState_iff_prob {A B B' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    {Q : A × B' → ℝ} (hQ : IsJointDist Q) {P : A × B → ℝ} (hP : IsJointDist P) :
    GameConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) ↔
      ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
        IsGameMatrix T →
          @classicalCondGameProb _ _ _ _ _ _ _ (hP.nonempty_fin_max B') T Q ≤
            @classicalCondGameProb _ _ _ _ _ _ _ (hP.nonempty_fin_max B') T P := by
  let _ : Nonempty (Fin (max (Fintype.card B) (Fintype.card B'))) := hP.nonempty_fin_max B'
  rw [gameConditionallyMajorizedBy_iff_zero_and_one]
  have hsub (T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ) :
      T.submatrix (Fin.cast (rfl : Fintype.card A = Fintype.card A)) id = T := by ext; simp
  refine ⟨fun ⟨hc, h⟩ T hT ↦ ?_, fun h ↦ ⟨rfl, fun T hT ↦ ?_⟩⟩
  · obtain rfl : hc = rfl := Subsingleton.elim _ _
    have h0 := (h T hT).1
    rwa [hsub, condGameRewardZero_classicalBipartiteState (isGameMatrix_iff.mp hT).1 hQ,
      condGameRewardZero_classicalBipartiteState (isGameMatrix_iff.mp hT).1 hP] at h0
  · rw [hsub, condGameRewardZero_classicalBipartiteState (isGameMatrix_iff.mp hT).1 hQ,
      condGameRewardZero_classicalBipartiteState (isGameMatrix_iff.mp hT).1 hP,
      condGameRewardOne_classicalBipartiteState_eq (isGameMatrix_iff.mp hT).1 hQ hP]
    exact ⟨h T hT, le_rfl⟩

/-! ### Section VI.A & Appendix A: Gambling Equivalence and Complete-Game Separation -/

/-- Conditional majorization on bipartite quantum states induced by quantum conditional gambling
games over all possibly incomplete (column-substochastic) game transition matrices
(`IsSubGameMatrix`), where remaining column probability mass represents zero-guess outcomes. -/
def SubGameConditionallyMajorizedBy {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (σ : EndMat (A' × B')) (ρ : EndMat (A × B)) : Prop :=
  ∃ hcard : Fintype.card A = Fintype.card A', ∀ p ∈ Set.Icc (0 : ℝ) 1,
    ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
      IsSubGameMatrix T →
        condGameReward (T.submatrix (Fin.cast hcard.symm) id) p σ ≤ condGameReward T p ρ

theorem subGameConditionallyMajorizedBy_def {A B A' B' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (σ : EndMat (A' × B')) (ρ : EndMat (A × B)) : SubGameConditionallyMajorizedBy σ ρ =
      (∃ hcard : Fintype.card A = Fintype.card A', ∀ p ∈ Set.Icc (0 : ℝ) 1,
        ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
          IsSubGameMatrix T →
            condGameReward (T.submatrix (Fin.cast hcard.symm) id) p σ ≤
              condGameReward T p ρ) := by rfl

/-- Reduction of `SubGameConditionallyMajorizedBy` to extreme adversarial probabilities
$p \in \{0, 1\}$. -/
theorem subGameConditionallyMajorizedBy_iff_zero_and_one {A B A' B' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] {σ : EndMat (A' × B')} {ρ : EndMat (A × B)} :
    SubGameConditionallyMajorizedBy σ ρ ↔
      ∃ hcard : Fintype.card A = Fintype.card A',
        ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
          IsSubGameMatrix T →
            condGameRewardZero (T.submatrix (Fin.cast hcard.symm) id) σ ≤ condGameRewardZero T ρ ∧
            condGameRewardOne (T.submatrix (Fin.cast hcard.symm) id) σ ≤ condGameRewardOne T ρ := by
  rw [subGameConditionallyMajorizedBy_def]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun T hT ↦ ⟨by simpa using h 0 ⟨le_rfl, zero_le_one⟩ T hT,
      by simpa using h 1 ⟨zero_le_one, le_rfl⟩ T hT⟩⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun p hp T hT ↦ by
      obtain ⟨h0, h1⟩ := h T hT; rw [condGameReward_def, condGameReward_def]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hp.1)
        (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp.2))⟩⟩

/-- Dominance over all possibly incomplete games implies dominance over all complete games. -/
theorem SubGameConditionallyMajorizedBy.gameConditionallyMajorizedBy {A B A' B' : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A']
    [Fintype B'] [DecidableEq B'] {σ : EndMat (A' × B')} {ρ : EndMat (A × B)}
    (h : SubGameConditionallyMajorizedBy σ ρ) : GameConditionallyMajorizedBy σ ρ := by
  rw [subGameConditionallyMajorizedBy_def] at h; rw [gameConditionallyMajorizedBy_def]
  rcases h with ⟨hc, h⟩; exact ⟨hc, fun p hp T hT ↦ h p hp T hT.isSubGameMatrix⟩

/-- Sub-game conditional majorization (`SubGameConditionallyMajorizedBy`) between two classical
bipartite states reduces to dominance of classical conditional game winning probabilities
`classicalCondGameProb` over all possibly incomplete game matrices (`IsSubGameMatrix`). -/
theorem subGameConditionallyMajorizedBy_classicalBipartiteState_iff_prob {A B B' : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    {Q : A × B' → ℝ} (hQ : IsJointDist Q) {P : A × B → ℝ} (hP : IsJointDist P) :
    SubGameConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) ↔
      ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
        IsSubGameMatrix T →
          @classicalCondGameProb _ _ _ _ _ _ _ (hP.nonempty_fin_max B') T Q ≤
            @classicalCondGameProb _ _ _ _ _ _ _ (hP.nonempty_fin_max B') T P := by
  let _ : Nonempty (Fin (max (Fintype.card B) (Fintype.card B'))) := hP.nonempty_fin_max B'
  rw [subGameConditionallyMajorizedBy_iff_zero_and_one]
  have hsub (T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ) :
      T.submatrix (Fin.cast (rfl : Fintype.card A = Fintype.card A)) id = T := by ext; simp
  refine ⟨fun ⟨hc, h⟩ T hT ↦ ?_, fun h ↦ ⟨rfl, fun T hT ↦ ?_⟩⟩
  · obtain rfl : hc = rfl := Subsingleton.elim _ _
    have h0 := (h T hT).1
    rwa [hsub, condGameRewardZero_classicalBipartiteState (isSubGameMatrix_iff.mp hT).1 hQ,
      condGameRewardZero_classicalBipartiteState (isSubGameMatrix_iff.mp hT).1 hP] at h0
  · rw [hsub, condGameRewardZero_classicalBipartiteState (isSubGameMatrix_iff.mp hT).1 hQ,
      condGameRewardZero_classicalBipartiteState (isSubGameMatrix_iff.mp hT).1 hP,
      condGameRewardOne_classicalBipartiteState_eq (isSubGameMatrix_iff.mp hT).1 hQ hP]
    exact ⟨h T hT, le_rfl⟩

/-- Classical conditional majorization `Q ≼_C P` implies monotonicity of `classicalCondGameProb T`
for every nonnegative game transition matrix `T`. -/
theorem ClassicalConditionallyMajorizedBy.classicalCondGameProb_le {A B B' Z' : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype B'] [Fintype Z'] [Nonempty Z']
    {Q : A × B' → ℝ} {P : A × B → ℝ} (hQP : ClassicalConditionallyMajorizedBy Q P)
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z') :
    classicalCondGameProb T Q ≤ classicalCondGameProb T P := by
  obtain ⟨R, D, hR, hD, hQ_eq⟩ := classicalConditionallyMajorizedBy_iff.mp hQP
  obtain ⟨hR0, hR1⟩ := isRowStochasticMatrix_iff.mp hR
  let diagQ : B' → EndMat A := fun b' ↦ Matrix.diagonal fun a : A ↦ (Q (a, b') : ℂ)
  let diagP : B → EndMat A := fun b ↦ Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)
  have hkf (b' : B') (w : Fin (Fintype.card A)) :
      kyFanNorm ((w : ℕ) + 1) (diagQ b') ≤
        ∑ b : B, R b b' * kyFanNorm ((w : ℕ) + 1) (diagP b) := by
    have hdiag : diagQ b' = ∑ b : B, R b b' •
        Matrix.diagonal (fun a : A ↦ ((∑ a' : A, D (b, b') a a' * P (a', b) : ℝ) : ℂ)) := by
      ext a₁ a₂; by_cases ha : a₁ = a₂
      · subst ha; simp [diagQ, hQ_eq a₁ b', Matrix.sum_apply, Complex.real_smul]
      · simp [diagQ, ha, Matrix.sum_apply]
    rw [hdiag]
    refine (kyFanNorm_sum_le _ _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [kyFanNorm_smul_of_nonneg _ (hR0 b b')]
    exact mul_le_mul_of_nonneg_left
      (kyFanNorm_diagonal_doublyStochastic_le (hD (b, b')) (fun a' ↦ P (a', b)) _) (hR0 b b')
  have hsup (b' : B') :
      (Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
        ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (diagQ b')) ≤
      ∑ b : B, R b b' * Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦
        ∑ w : Fin (Fintype.card A), T w z' * kyFanNorm ((w : ℕ) + 1) (diagP b) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun z' _ ↦ ?_
    calc ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1) (diagQ b')
        ≤ ∑ w, T w z' * ∑ b : B, R b b' * kyFanNorm ((w : ℕ) + 1) (diagP b) :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hkf b' w) (hT w z')
      _ = ∑ b : B, R b b' * ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1) (diagP b) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
      _ ≤ ∑ b : B, R b b' * Finset.univ.sup' Finset.univ_nonempty fun z'' : Z' ↦
            ∑ w, T w z'' * kyFanNorm ((w : ℕ) + 1) (diagP b) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun z'' ↦ ∑ w, T w z'' * kyFanNorm ((w : ℕ) + 1) (diagP b))
              (Finset.mem_univ z')) (hR0 b b')
  rw [classicalCondGameProb_def, classicalCondGameProb_def]
  refine (Finset.sum_le_sum fun b' _ ↦ hsup b').trans_eq ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hR1 b, one_mul]

/-- Classical conditional majorization implies quantum conditional gambling game majorization over
complete game matrices (`GameConditionallyMajorizedBy`) on the associated classical bipartite
states. -/
theorem ClassicalConditionallyMajorizedBy.gameConditionallyMajorizedBy {A B B' : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    {Q : A × B' → ℝ} (hQ : IsJointDist Q) {P : A × B → ℝ} (hP : IsJointDist P)
    (hQP : ClassicalConditionallyMajorizedBy Q P) :
    GameConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) := by
  let _ := hP.nonempty_fin_max B'
  exact (gameConditionallyMajorizedBy_classicalBipartiteState_iff_prob hQ hP).mpr fun T hT ↦
    hQP.classicalCondGameProb_le (isGameMatrix_iff.mp hT).1

private lemma convex_and_isClosed_classicalConditionallyMajorizedBy {A B B' : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype B'] (P : A × B → ℝ) :
    Convex ℝ {Q' : A × B' → ℝ | ClassicalConditionallyMajorizedBy Q' P} ∧
      IsClosed {Q' : A × B' → ℝ | ClassicalConditionallyMajorizedBy Q' P} := by
  let ι := (B × B') ⊕ (B × B' × A × A)
  let C₁ : Set (ι → ℝ) := ⋂ b : B, {x | ∑ b' : B', x (Sum.inl (b, b')) = 1}
  let C₂ : Set (ι → ℝ) := ⋂ p : B × B' × A,
    {x | ∑ a' : A, x (Sum.inr (p.1, p.2.1, p.2.2, a')) = x (Sum.inl (p.1, p.2.1))}
  let C₃ : Set (ι → ℝ) := ⋂ p : B × B' × A,
    {x | ∑ a : A, x (Sum.inr (p.1, p.2.1, a, p.2.2)) = x (Sum.inl (p.1, p.2.1))}
  let K : Set (ι → ℝ) := Set.Icc 0 1 ∩ (C₁ ∩ C₂ ∩ C₃)
  let Φ : (ι → ℝ) → (A × B' → ℝ) := fun x ab' ↦
    ∑ b : B, ∑ a' : A, x (Sum.inr (b, ab'.2, ab'.1, a')) * P (a', b)
  have hΦ_eq : Φ '' K = {Q' : A × B' → ℝ | ClassicalConditionallyMajorizedBy Q' P} := by
    ext Q'; constructor
    · rintro ⟨x, ⟨⟨hx0, _⟩, ⟨hxC₁, hxC₂⟩, hxC₃⟩, rfl⟩
      let R : Matrix B B' ℝ := fun b b' ↦ x (Sum.inl (b, b'))
      let D : B × B' → Matrix A A ℝ := fun bb' ↦ if R bb'.1 bb'.2 = 0 then 1
        else (R bb'.1 bb'.2)⁻¹ • Matrix.of fun a a' ↦ x (Sum.inr (bb'.1, bb'.2, a, a'))
      have hD_ds (bb' : B × B') : D bb' ∈ doublyStochastic ℝ A := by
        rcases bb' with ⟨b, b'⟩; dsimp only [D]; split_ifs with h0
        · exact Submonoid.one_mem _
        · have hpos : 0 < R b b' := lt_of_le_of_ne (hx0 (Sum.inl (b, b'))) (Ne.symm h0)
          exact mem_doublyStochastic_iff_sum.mpr
            ⟨fun a a' ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hx0 (Sum.inr (b, b', a, a'))),
             fun a ↦ by
               have hr : ∑ a', x (Sum.inr (b, b', a, a')) = R b b' :=
                 Set.mem_iInter.mp hxC₂ (b, b', a)
               simp [← Finset.mul_sum, hr, inv_mul_cancel₀ h0],
             fun a' ↦ by
               have hc : ∑ a, x (Sum.inr (b, b', a, a')) = R b b' :=
                 Set.mem_iInter.mp hxC₃ (b, b', a')
               simp [← Finset.mul_sum, hc, inv_mul_cancel₀ h0]⟩
      have hRD (b : B) (b' : B') (a a' : A) :
          R b b' * D (b, b') a a' = x (Sum.inr (b, b', a, a')) := by
        dsimp only [D]; split_ifs with h0
        · rw [h0, zero_mul]
          have hcz : ∑ z : A, x (Sum.inr (b, b', z, a')) = 0 :=
            (Set.mem_iInter.mp hxC₃ (b, b', a')).trans h0
          exact ((Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
            hx0 (Sum.inr (b, b', z, a'))).mp hcz a (Finset.mem_univ a)).symm
        · simp [Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h0]
      refine classicalConditionallyMajorizedBy_iff.mpr ⟨R, D,
        isRowStochasticMatrix_iff.mpr ⟨fun b b' ↦ hx0 (Sum.inl (b, b')), Set.mem_iInter.mp hxC₁⟩,
        hD_ds, fun a b' ↦ Finset.sum_congr rfl fun b _ ↦ ?_⟩
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a' _ ↦ by rw [← mul_assoc, hRD b b' a a']
    · intro hQ'
      obtain ⟨R, D, hR, hD, hQ_eq⟩ := classicalConditionallyMajorizedBy_iff.mp hQ'
      obtain ⟨hR0, hR1⟩ := isRowStochasticMatrix_iff.mp hR
      let x : ι → ℝ := Sum.elim (fun bb' ↦ R bb'.1 bb'.2)
        (fun p ↦ R p.1 p.2.1 * D (p.1, p.2.1) p.2.2.1 p.2.2.2)
      refine ⟨x, ⟨⟨?_, ?_⟩, ⟨Set.mem_iInter.mpr hR1, ?_⟩, ?_⟩, ?_⟩
      · rintro (⟨b, b'⟩ | ⟨b, b', a, a'⟩)
        · exact hR0 b b'
        · exact mul_nonneg (hR0 b b') (nonneg_of_mem_doublyStochastic (hD (b, b')))
      · rintro (⟨b, b'⟩ | ⟨b, b', a, a'⟩)
        · exact (Finset.single_le_sum (fun b'' _ ↦ hR0 b b'') (Finset.mem_univ b')).trans_eq (hR1 b)
        · obtain ⟨hD0, hDrow, _⟩ := mem_doublyStochastic_iff_sum.mp (hD (b, b'))
          exact (mul_le_mul ((Finset.single_le_sum (fun b'' _ ↦ hR0 b b'')
              (Finset.mem_univ b')).trans_eq (hR1 b))
            ((Finset.single_le_sum (fun a'' _ ↦ hD0 a a'') (Finset.mem_univ a')).trans_eq (hDrow a))
            (hD0 a a') zero_le_one).trans_eq (one_mul 1)
      · exact Set.mem_iInter.mpr fun ⟨b, b', a⟩ ↦ by
          simp [x, ← Finset.mul_sum, sum_row_of_mem_doublyStochastic (hD (b, b')) a]
      · exact Set.mem_iInter.mpr fun ⟨b, b', a'⟩ ↦ by
          simp [x, ← Finset.mul_sum, sum_col_of_mem_doublyStochastic (hD (b, b')) a']
      · ext ⟨a, b'⟩; simp [Φ, x, hQ_eq a b', Finset.mul_sum, mul_assoc]
  rw [← hΦ_eq]
  have hK_conv : Convex ℝ K := by
    rintro x ⟨⟨hx0, hx1⟩, ⟨hxC₁, hxC₂⟩, hxC₃⟩ y ⟨⟨hy0, hy1⟩, ⟨hyC₁, hyC₂⟩, hyC₃⟩ u v hu hv huv
    refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg hu (hx0 i)) (mul_nonneg hv (hy0 i)), fun i ↦ ?_⟩,
      ⟨Set.mem_iInter.mpr fun b ↦ ?_, Set.mem_iInter.mpr fun ⟨b, b', a⟩ ↦ ?_⟩,
      Set.mem_iInter.mpr fun ⟨b, b', a'⟩ ↦ ?_⟩
    · change u * x i + v * y i ≤ 1
      have hx1i : x i ≤ 1 := hx1 i; have hy1i : y i ≤ 1 := hy1 i
      exact (add_le_add (mul_le_mul_of_nonneg_left hx1i hu)
        (mul_le_mul_of_nonneg_left hy1i hv)).trans_eq (by linarith)
    · change ∑ b' : B', (u * x (Sum.inl (b, b')) + v * y (Sum.inl (b, b'))) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Set.mem_iInter.mp hxC₁ b,
        Set.mem_iInter.mp hyC₁ b]; linarith
    · change ∑ a' : A, (u * x (Sum.inr (b, b', a, a')) + v * y (Sum.inr (b, b', a, a'))) =
        u * x (Sum.inl (b, b')) + v * y (Sum.inl (b, b'))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Set.mem_iInter.mp hxC₂ (b, b', a), Set.mem_iInter.mp hyC₂ (b, b', a)]
    · change ∑ a : A, (u * x (Sum.inr (b, b', a, a')) + v * y (Sum.inr (b, b', a, a'))) =
        u * x (Sum.inl (b, b')) + v * y (Sum.inl (b, b'))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Set.mem_iInter.mp hxC₃ (b, b', a'), Set.mem_iInter.mp hyC₃ (b, b', a')]
  have hΦ_conv : Convex ℝ (Φ '' K) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
    refine ⟨u • x + v • y, hK_conv hx hy hu hv huv, ?_⟩
    ext ab'; simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  have hK_comp : IsCompact K := isCompact_Icc.inter_right
    (((isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop))).inter
        (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)))
  exact ⟨hΦ_conv, (hK_comp.image (by fun_prop : Continuous Φ)).isClosed⟩

private lemma sum_eq_of_classicalConditionallyMajorizedBy {A B B' : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype B'] {Q' : A × B' → ℝ} {P : A × B → ℝ}
    (h : ClassicalConditionallyMajorizedBy Q' P) : ∑ ab', Q' ab' = ∑ ab, P ab := by
  obtain ⟨R, D, hR, hD, hQ_eq⟩ := classicalConditionallyMajorizedBy_iff.mp h
  obtain ⟨_, hR1⟩ := isRowStochasticMatrix_iff.mp hR
  have hslice (b' : B') : ∑ a : A, Q' (a, b') = ∑ b : B, R b b' * ∑ a' : A, P (a', b) := by
    simp_rw [hQ_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]; refine congrArg (R b b' * ·) ?_
    exact Finset.sum_congr rfl fun a' _ ↦ by
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic (hD (b, b')) a', one_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [hslice]; rw [Finset.sum_comm]
  trans ∑ b : B, ∑ a' : A, P (a', b)
  · exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hR1 b, one_mul]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]

private def abelDiff {d : ℕ} (s : Fin d → ℝ) (w : Fin d) : ℝ :=
  if h : (w : ℕ) + 1 < d then s w - s ⟨(w : ℕ) + 1, h⟩ else s w

private lemma abelDiff_nonneg {d : ℕ} {s : Fin d → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hs : Antitone s)
    (w : Fin d) : 0 ≤ abelDiff s w := by
  dsimp only [abelDiff]; split_ifs with h
  · exact sub_nonneg.mpr (hs (Fin.le_def.mpr (Nat.le_succ _)))
  · exact hs0 w

private lemma sum_ite_le_abelDiff {d : ℕ} (s : Fin d → ℝ) (j : Fin d) :
    (∑ w : Fin d, if j ≤ w then abelDiff s w else 0) = s j := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < d then s ⟨k, hk⟩ else 0
  have hab (w : Fin d) : abelDiff s w = g w.1 - g (w.1 + 1) := by
    simp only [abelDiff, g, w.isLt, ↓reduceDIte]; split_ifs with h <;> simp
  rw [← Finset.sum_filter]
  have hbij : (∑ w ∈ Finset.univ.filter (fun w : Fin d ↦ j ≤ w), abelDiff s w) =
      ∑ i ∈ Finset.range (d - j.1), (g (j.1 + i) - g (j.1 + (i + 1))) :=
    Finset.sum_bij (fun w _ ↦ w.1 - j.1)
      (fun w hw ↦ Finset.mem_range.mpr
        (by have hle : j.1 ≤ w.1 := (Finset.mem_filter.mp hw).2; have := w.isLt; omega))
      (fun w₁ hw₁ w₂ hw₂ h ↦ Fin.ext (by
        have : j.1 ≤ w₁.1 := (Finset.mem_filter.mp hw₁).2
        have : j.1 ≤ w₂.1 := (Finset.mem_filter.mp hw₂).2; omega))
      (fun i hi ↦ ⟨⟨j.1 + i, by have := Finset.mem_range.mp hi; have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_add_right _ _)⟩,
        Nat.add_sub_cancel_left _ _⟩)
      fun w hw ↦ by
        have hle : j.1 ≤ w.1 := (Finset.mem_filter.mp hw).2; rw [hab w]; congr 2 <;> omega
  rw [hbij, Finset.sum_range_sub' (fun i ↦ g (j.1 + i)) (d - j.1)]
  simp [g, j.isLt, Nat.add_sub_of_le j.isLt.le]

private lemma sum_abelDiff_mul_prefixSum {d : ℕ} (s u : Fin d → ℝ) :
    ∑ w : Fin d, abelDiff s w * TauCeti.prefixSum ((w : ℕ) + 1) u = ∑ j : Fin d, s j * u j := by
  have hps (w : Fin d) : abelDiff s w * TauCeti.prefixSum ((w : ℕ) + 1) u =
      ∑ j : Fin d, (if j ≤ w then abelDiff s w else 0) * u j := by
    rw [TauCeti.prefixSum_def, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ≤ w <;> simp [Nat.lt_succ_iff.trans Fin.le_def.symm, hj]
  simp_rw [hps]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, sum_ite_le_abelDiff]

private lemma prefixSum_le_prefixSum_decSort {d : ℕ} (x : Fin d → ℝ) (k : ℕ) :
    TauCeti.prefixSum k x ≤ TauCeti.prefixSum k (TauCeti.decSort x) := by
  let S := Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k
  have hcard : S.card = min k d :=
    (Finset.card_bij (fun (i : Fin d) _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩))
      (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, (Nat.lt_min.mp (Finset.mem_range.mp hm)).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.lt_min.mp (Finset.mem_range.mp hm)).1⟩,
        rfl⟩).trans (Finset.card_range _)
  have hle := TauCeti.sum_le_prefixSum_decSort x S
  rwa [← TauCeti.prefixSum_def, hcard, TauCeti.prefixSum_min] at hle

/-- Gour–Brandsen classical conditional gambling characterization: for joint probability
distributions `Q : A × B' → ℝ` and `P : A × B → ℝ`, classical conditional majorization
`ClassicalConditionallyMajorizedBy Q P` holds if and only if `classicalCondGameProb T Q ≤
classicalCondGameProb T P` for all possibly incomplete game matrices `IsSubGameMatrix T`. -/
theorem classicalConditionallyMajorizedBy_iff_subGameProb {A B B' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [Fintype B']
    {Q : A × B' → ℝ} (hQ : IsJointDist Q) {P : A × B → ℝ} (hP : IsJointDist P) :
    ClassicalConditionallyMajorizedBy Q P ↔
      ∀ T : Matrix (Fin (Fintype.card A)) (Fin (max (Fintype.card B) (Fintype.card B'))) ℝ,
        IsSubGameMatrix T →
          @classicalCondGameProb _ _ _ _ _ _ _ (hP.nonempty_fin_max B') T Q ≤
            @classicalCondGameProb _ _ _ _ _ _ _ (hP.nonempty_fin_max B') T P := by
  classical
  let _ : Nonempty (Fin (max (Fintype.card B) (Fintype.card B'))) := hP.nonempty_fin_max B'
  refine ⟨fun hQP T hT ↦ hQP.classicalCondGameProb_le (isSubGameMatrix_iff.mp hT).1, fun hprob ↦ ?_⟩
  by_contra hnot
  have _ : Nonempty A := hP.nonempty_left; have _ : Nonempty B := hP.nonempty_right
  have _ : Nonempty B' := hQ.nonempty_right
  obtain ⟨hQ0, hQ1⟩ := isJointDist_iff.mp hQ; obtain ⟨hP0, hP1⟩ := isJointDist_iff.mp hP
  let S : Set (A × B' → ℝ) := {Q' | ClassicalConditionallyMajorizedBy Q' P}
  obtain ⟨hS_conv, hS_closed⟩ := convex_and_isClosed_classicalConditionallyMajorizedBy (B' := B') P
  obtain ⟨f, u, hf_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hnot
  let W : A × B' → ℝ := fun ab' ↦ f (Pi.single ab' 1)
  have hf_eq (X : A × B' → ℝ) : f X = ∑ ab', W ab' * X ab' := by
    conv_lhs => rw [show X = ∑ ab' : A × B', X ab' • Pi.single ab' 1 by
      ext ab'; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, W]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  obtain ⟨b'₀⟩ := ‹Nonempty B'›
  let Q'₀ : A × B' → ℝ := fun ab' ↦ ∑ b : B, (if ab'.2 = b'₀ then 1 else 0) * P (ab'.1, b)
  have hQ'₀_mem : Q'₀ ∈ S := classicalConditionallyMajorizedBy_iff.mpr
    ⟨fun _ b' ↦ if b' = b'₀ then 1 else 0, fun _ ↦ 1,
      isRowStochasticMatrix_iff.mpr ⟨fun _ _ ↦ by split_ifs <;> norm_num,
        fun _ ↦ by rw [Finset.sum_eq_single b'₀ (fun _ _ h ↦ by simp [h]) (by simp)]; simp⟩,
      fun _ ↦ Submonoid.one_mem _, fun a b' ↦ by simp [Q'₀, Matrix.one_apply]⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty W
  let M_max : ℝ := Finset.univ.sup' Finset.univ_nonempty W
  have hm_le (ab') : m ≤ W ab' := Finset.inf'_le W (Finset.mem_univ ab')
  have hle_M (ab') : W ab' ≤ M_max := Finset.le_sup' W (Finset.mem_univ ab')
  have hdiff_pos : 0 < M_max - m := by
    rcases lt_or_eq_of_le (sub_nonneg.mpr ((hm_le (Classical.arbitrary (A × B'))).trans
      (hle_M _))) with hpos | heq
    · exact hpos
    · exfalso
      have hW_const (ab') : W ab' = m :=
        le_antisymm ((by linarith : M_max = m) ▸ hle_M ab') (hm_le ab')
      have hfQ'₀ : f Q'₀ = m := by
        rw [hf_eq]; simp_rw [hW_const, ← Finset.mul_sum,
          sum_eq_of_classicalConditionallyMajorizedBy hQ'₀_mem, hP1, mul_one]
      have hfQ : f Q = m := by rw [hf_eq]; simp_rw [hW_const, ← Finset.mul_sum, hQ1, mul_one]
      linarith [hf_lt Q'₀ hQ'₀_mem]
  let Wt : A × B' → ℝ := fun ab' ↦ (W ab' - m) / (M_max - m)
  have hWt0 (ab') : 0 ≤ Wt ab' := div_nonneg (sub_nonneg.mpr (hm_le ab')) hdiff_pos.le
  have hWt1 (ab') : Wt ab' ≤ 1 := (div_le_one hdiff_pos).mpr (sub_le_sub_right (hle_M ab') m)
  have hWt_sum {X : A × B' → ℝ} (hX1 : ∑ ab', X ab' = 1) :
      ∑ ab', Wt ab' * X ab' = (f X - m) / (M_max - m) := by
    simp only [Wt, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hX1, mul_one, ← hf_eq]
  let d := Fintype.card A; have hd : 0 < d := Fintype.card_pos
  let eA : A ≃ Fin d := Fintype.equivFin A
  let eB' : B' ≃ Fin (Fintype.card B') := Fintype.equivFin B'
  let wVec : B' → Fin d → ℝ := fun b' i ↦ Wt (eA.symm i, b')
  let s : B' → Fin d → ℝ := fun b' ↦ TauCeti.decSort (wVec b')
  have hs0 (b') (i : Fin d) : 0 ≤ s b' i := by
    dsimp only [s]; rw [TauCeti.decSort_eq_comp_sortDesc]; exact hWt0 _
  have hs1 (b') (i : Fin d) : s b' i ≤ 1 := by
    dsimp only [s]; rw [TauCeti.decSort_eq_comp_sortDesc]; exact hWt1 _
  let T₀ : Matrix (Fin d) B' ℝ := fun w b' ↦ abelDiff (s b') w
  have hT₀_nn (w) (b') : 0 ≤ T₀ w b' := abelDiff_nonneg (hs0 b') (TauCeti.decSort_antitone _) w
  have hT₀_sum (b') : ∑ w : Fin d, T₀ w b' ≤ 1 := by
    have h0_le (w : Fin d) : (⟨0, hd⟩ : Fin d) ≤ w := Fin.le_def.mpr (Nat.zero_le _)
    have htel := sum_ite_le_abelDiff (s b') ⟨0, hd⟩
    simp only [h0_le, ↓reduceIte] at htel; exact htel.trans_le (hs1 b' ⟨0, hd⟩)
  let Z_max := Fin (max (Fintype.card B) (Fintype.card B'))
  let ιB' : B' → Z_max := fun b' ↦ Fin.castLE (Nat.le_max_right _ _) (eB' b')
  let T : Matrix (Fin d) Z_max ℝ := fun w z' ↦
    if hz : (z' : ℕ) < Fintype.card B' then T₀ w (eB'.symm ⟨z'.1, hz⟩) else 0
  have hT_sub : IsSubGameMatrix T := isSubGameMatrix_iff.mpr
    ⟨fun w z' ↦ by dsimp only [T]; split_ifs with hz; exacts [hT₀_nn w _, le_rfl],
     fun z' ↦ by dsimp only [T]; split_ifs with hz; exacts [hT₀_sum _, by simp]⟩
  have hT_ι (w : Fin d) (b' : B') : T w (ιB' b') = T₀ w b' := by
    have hz : ((ιB' b' : Z_max) : ℕ) < Fintype.card B' := (eB' b').isLt
    simp only [T, hz, ↓reduceDIte]
    rw [show (⟨(ιB' b' : ℕ), hz⟩ : Fin (Fintype.card B')) = eB' b' from Fin.ext rfl,
      Equiv.symm_apply_apply]
  have hQ_lb : ∑ ab', Wt ab' * Q ab' ≤ classicalCondGameProb T Q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, classicalCondGameProb_def]
    refine Finset.sum_le_sum fun b' _ ↦ (Finset.le_sup' (f := fun z' : Z_max ↦ ∑ w : Fin d,
      T w z' * kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (Q (a, b') : ℂ)))
        (Finset.mem_univ (ιB' b'))).trans' ?_
    rw [show ∑ w : Fin d, T w (ιB' b') * kyFanNorm ((w : ℕ) + 1)
          (Matrix.diagonal fun a : A ↦ (Q (a, b') : ℂ)) =
        ∑ w : Fin d, T₀ w b' * TauCeti.prefixSum ((w : ℕ) + 1)
          (TauCeti.decSort ((fun a ↦ Q (a, b')) ∘ eA.symm)) from
      Finset.sum_congr rfl fun w _ ↦ by
        rw [hT_ι w b', kyFanNorm_diagonal_eq_prefixSum_decSort eA (fun a ↦ hQ0 (a, b'))]]
    let qVec : Fin d → ℝ := (fun a ↦ Q (a, b')) ∘ eA.symm
    let σW : Equiv.Perm (Fin d) := Tuple.sortDesc (wVec b')
    have hrew : ∑ a : A, Wt (a, b') * Q (a, b') = ∑ j : Fin d, s b' j * (qVec ∘ σW) j := by
      rw [← Equiv.sum_comp eA.symm (fun a ↦ Wt (a, b') * Q (a, b')),
        ← Equiv.sum_comp σW (fun i ↦ Wt (eA.symm i, b') * Q (eA.symm i, b')),
        show s b' = wVec b' ∘ σW from TauCeti.decSort_eq_comp_sortDesc (wVec b')]; rfl
    rw [hrew, ← sum_abelDiff_mul_prefixSum (s b') (qVec ∘ σW)]
    refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (hT₀_nn w b')
    simpa [TauCeti.decSort_comp_perm] using prefixSum_le_prefixSum_decSort (qVec ∘ σW) ((w : ℕ) + 1)
  have hP_sup (b : B) :
      (Finset.univ.sup' Finset.univ_nonempty fun z' : Z_max ↦ ∑ w : Fin d, T w z' *
        kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ))) =
      Finset.univ.sup' Finset.univ_nonempty fun b' : B' ↦ ∑ w : Fin d, T₀ w b' *
        kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)) := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun z' _ ↦ ?_)
      (Finset.sup'_le Finset.univ_nonempty _ fun b' _ ↦ ?_)
    · by_cases hz : (z' : ℕ) < Fintype.card B'
      · simp only [T, hz, ↓reduceDIte]
        exact Finset.le_sup' (f := fun b'' : B' ↦ ∑ w : Fin d, T₀ w b'' *
          kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)))
            (Finset.mem_univ (eB'.symm ⟨z'.1, hz⟩))
      · simp only [T, hz, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
        exact (Finset.sum_nonneg fun w _ ↦ mul_nonneg (hT₀_nn w b'₀) (kyFanNorm_nonneg _ _)).trans
          (Finset.le_sup' (f := fun b'' : B' ↦ ∑ w : Fin d, T₀ w b'' *
            kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)))
              (Finset.mem_univ b'₀))
    · rw [show (∑ w : Fin d, T₀ w b' * kyFanNorm ((w : ℕ) + 1)
            (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ))) =
          ∑ w : Fin d, T w (ιB' b') * kyFanNorm ((w : ℕ) + 1)
            (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)) from
        Finset.sum_congr rfl fun w _ ↦ by rw [hT_ι w b']]
      exact Finset.le_sup' (f := fun z' : Z_max ↦ ∑ w : Fin d, T w z' *
        kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)))
          (Finset.mem_univ (ιB' b'))
  choose β _ hβ using fun b : B ↦ Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b' : B' ↦ ∑ w : Fin d, T₀ w b' * kyFanNorm ((w : ℕ) + 1)
      (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)))
  let σW : B' → Equiv.Perm (Fin d) := fun b' ↦ Tuple.sortDesc (wVec b')
  let σP : B → Equiv.Perm (Fin d) := fun b ↦ Tuple.sortDesc ((fun a ↦ P (a, b)) ∘ eA.symm)
  let π : B → Equiv.Perm A := fun b ↦ eA.trans (((σW (β b)).symm.trans (σP b)).trans eA.symm)
  let Q_star : A × B' → ℝ := fun ab' ↦
    ∑ b : B, (if ab'.2 = β b then 1 else 0) * ∑ a' : A, (π b).permMatrix ℝ ab'.1 a' * P (a', b)
  have hQ_star_mem : Q_star ∈ S := classicalConditionallyMajorizedBy_iff.mpr
    ⟨fun b b' ↦ if b' = β b then 1 else 0, fun bb' ↦ (π bb'.1).permMatrix ℝ,
      isRowStochasticMatrix_iff.mpr ⟨fun _ _ ↦ by split_ifs <;> norm_num,
        fun b ↦ by rw [Finset.sum_eq_single (β b) (fun _ _ h ↦ by simp [h]) (by simp)]; simp⟩,
      fun _ ↦ permMatrix_mem_doublyStochastic, fun _ _ ↦ rfl⟩
  have hP_eq : classicalCondGameProb T P = ∑ ab', Wt ab' * Q_star ab' := by
    rw [classicalCondGameProb_def]
    have hb_eq (b : B) :
        (Finset.univ.sup' Finset.univ_nonempty fun z' : Z_max ↦ ∑ w : Fin d, T w z' *
          kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ))) =
        ∑ a : A, Wt (a, β b) * P (π b a, b) := by
      rw [hP_sup b, hβ b, show ∑ w : Fin d, T₀ w (β b) * kyFanNorm ((w : ℕ) + 1)
            (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)) =
          ∑ w : Fin d, abelDiff (s (β b)) w *
            TauCeti.prefixSum ((w : ℕ) + 1) (TauCeti.decSort ((fun a ↦ P (a, b)) ∘ eA.symm)) from
        Finset.sum_congr rfl fun w _ ↦ by
          rw [kyFanNorm_diagonal_eq_prefixSum_decSort eA (fun a ↦ hP0 (a, b))],
        sum_abelDiff_mul_prefixSum]
      dsimp only [s]
      rw [TauCeti.decSort_eq_comp_sortDesc (wVec (β b)),
        TauCeti.decSort_eq_comp_sortDesc ((fun a ↦ P (a, b)) ∘ eA.symm)]
      change ∑ j : Fin d, wVec (β b) (σW (β b) j) * P (eA.symm (σP b j), b) = _
      have h1 := Equiv.sum_comp (σW (β b)).symm fun j : Fin d ↦
        wVec (β b) (σW (β b) j) * P (eA.symm (σP b j), b)
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1, ← Equiv.sum_comp eA fun i : Fin d ↦
        wVec (β b) i * P (eA.symm (σP b ((σW (β b)).symm i)), b)]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [wVec, π]
    refine (Finset.sum_congr rfl fun b _ ↦ hb_eq b).trans ?_; symm; rw [Fintype.sum_prod_type]
    have hrow (a : A) : ∑ b' : B', Wt (a, b') * Q_star (a, b') =
        ∑ b : B, Wt (a, β b) * P (π b a, b) := by
      dsimp only [Q_star]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single (β b) (fun _ _ h ↦ by simp [h]) (by simp)]
      simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (π b a)
        (fun a' _ ha' ↦ by simp [Equiv.Perm.permMatrix, ha'.symm]) (by simp)]
      simp [Equiv.Perm.permMatrix]
    simp_rw [hrow]; exact Finset.sum_comm
  have hle_prob := hprob T hT_sub
  have hlt1 : (u - m) / (M_max - m) < ∑ ab', Wt ab' * Q ab' := by
    rw [hWt_sum hQ1]; exact (div_lt_div_iff_of_pos_right hdiff_pos).mpr (by linarith)
  have hlt2 : ∑ ab', Wt ab' * Q_star ab' < (u - m) / (M_max - m) := by
    rw [hWt_sum ((sum_eq_of_classicalConditionallyMajorizedBy hQ_star_mem).trans hP1)]
    exact (div_lt_div_iff_of_pos_right hdiff_pos).mpr (by linarith [hf_lt Q_star hQ_star_mem])
  linarith

/-- Equivalence between classical conditional majorization (`ClassicalConditionallyMajorizedBy`) and
quantum conditional gambling majorization over possibly incomplete game matrices
(`SubGameConditionallyMajorizedBy`) on classical bipartite states. -/
theorem subGameConditionallyMajorizedBy_classicalBipartiteState_iff {A B B' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    {Q : A × B' → ℝ} (hQ : IsJointDist Q) {P : A × B → ℝ} (hP : IsJointDist P) :
    ClassicalConditionallyMajorizedBy Q P ↔
      SubGameConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) :=
  (classicalConditionallyMajorizedBy_iff_subGameProb hQ hP).trans
    (subGameConditionallyMajorizedBy_classicalBipartiteState_iff_prob hQ hP).symm

/-- Equivalence between quantum conditional majorization (`ConditionallyMajorizedBy`) and quantum
conditional gambling majorization over possibly incomplete game matrices
(`SubGameConditionallyMajorizedBy`) on classical bipartite states. -/
theorem conditionallyMajorizedBy_classicalBipartiteState_iff_subGame {A B B' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    {Q : A × B' → ℝ} (hQ : IsJointDist Q) {P : A × B → ℝ} (hP : IsJointDist P) :
    ConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) ↔
      SubGameConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) := by
  have _ : Nonempty A := hP.nonempty_left
  exact (conditionallyMajorizedBy_classicalBipartiteState_iff Q P).trans
    (subGameConditionallyMajorizedBy_classicalBipartiteState_iff hQ hP)

private lemma sum_card_fin {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (Fintype.card (Fin n)) → M) :
    ∑ w : Fin (Fintype.card (Fin n)), f w =
      ∑ i : Fin n, f (Fin.cast (Fintype.card_fin n).symm i) :=
  (Equiv.sum_comp (Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv f).symm

private lemma kyFanSum_diag_fin2_of_ge {Z' : Type*} {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (T : Matrix (Fin (Fintype.card (Fin 2))) Z' ℝ) (z' : Z')
    (ht : T (Fin.cast (Fintype.card_fin 2).symm 0) z' +
      T (Fin.cast (Fintype.card_fin 2).symm 1) z' = 1) :
    ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : Fin 2 ↦ ((![x, y] a : ℝ) : ℂ)) =
      (x + y) - y * T (Fin.cast (Fintype.card_fin 2).symm 0) z' := by
  have hu0 : ∀ i : Fin 2, 0 ≤ ![x, y] i := fun i ↦ by (fin_cases i <;> simp) <;> linarith
  have hu : Antitone ![x, y] := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp at hij ⊢); linarith
  have hk1 : kyFanNorm 1 (Matrix.diagonal fun a : Fin 2 ↦ ((![x, y] a : ℝ) : ℂ)) = x := by
    rw [kyFanNorm_diagonal_eq_prefixSum_of_antitone hu0 hu 1, TauCeti.prefixSum_def,
      show (Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1) = {0} by ext i; fin_cases i <;> simp]
    simp
  have hk2 : kyFanNorm 2 (Matrix.diagonal fun a : Fin 2 ↦ ((![x, y] a : ℝ) : ℂ)) = x + y := by
    rw [kyFanNorm_diagonal_eq_prefixSum_of_antitone hu0 hu 2,
      TauCeti.prefixSum_of_le (le_rfl : 2 ≤ 2), Fin.sum_univ_two]; simp
  rw [sum_card_fin, Fin.sum_univ_two]
  change T _ z' * kyFanNorm 1 _ + T _ z' * kyFanNorm 2 _ = _
  rw [hk1, hk2]; linear_combination (x + y) * ht

/-- Genuine-carrier separation on `Fin 2 × Fin 2`: restricting conditional gambling games to
complete column-stochastic transition matrices (`IsGameMatrix`) strictly weakens classical
conditional majorization (`GameConditionallyMajorizedBy` holds while
`ClassicalConditionallyMajorizedBy` fails). -/
theorem exists_classical_gameConditionallyMajorizedBy_not_classicalConditionallyMajorizedBy :
    ∃ Q P : Fin 2 × Fin 2 → ℝ,
      IsJointDist Q ∧ IsJointDist P ∧
        GameConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) ∧
        ¬ ClassicalConditionallyMajorizedBy Q P := by
  let Q : Fin 2 × Fin 2 → ℝ := fun ab' ↦
    if ab'.2 = 0 then ![(1 / 2 : ℝ), 0] ab'.1 else ![(1 / 4 : ℝ), 1 / 4] ab'.1
  let P : Fin 2 × Fin 2 → ℝ := fun ab ↦ ![(3 / 8 : ℝ), 1 / 8] ab.1
  have hQ : IsJointDist Q := isJointDist_iff.mpr
    ⟨fun ⟨a, b'⟩ ↦ by fin_cases a <;> fin_cases b' <;> simp [Q],
     by simp [Fintype.sum_prod_type, Fin.sum_univ_two, Q]; norm_num⟩
  have hP : IsJointDist P := isJointDist_iff.mpr
    ⟨fun ⟨a, b⟩ ↦ by (fin_cases a <;> fin_cases b <;> simp [P]) <;> norm_num,
     by simp [Fintype.sum_prod_type, Fin.sum_univ_two, P]; norm_num⟩
  refine ⟨Q, P, hQ, hP, ?_, ?_⟩
  · let _ := hP.nonempty_fin_max (Fin 2)
    rw [gameConditionallyMajorizedBy_classicalBipartiteState_iff_prob hQ hP]
    intro T hT
    have ht_eq (z') : T (Fin.cast (Fintype.card_fin 2).symm 0) z' +
        T (Fin.cast (Fintype.card_fin 2).symm 1) z' = 1 := by
      have ht := (isGameMatrix_iff.mp hT).2 z'; rwa [sum_card_fin, Fin.sum_univ_two] at ht
    rw [classicalCondGameProb_def, classicalCondGameProb_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hQ0 (z') : ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1)
        (Matrix.diagonal fun a ↦ (Q (a, 0) : ℂ)) = 1 / 2 := by
      simpa [Q] using kyFanSum_diag_fin2_of_ge (x := 1 / 2) (y := 0) le_rfl (by norm_num) T z'
        (ht_eq z')
    have hQ1 (z') : ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1)
        (Matrix.diagonal fun a ↦ (Q (a, 1) : ℂ)) =
          1 / 2 - (1 / 4) * T (Fin.cast (Fintype.card_fin 2).symm 0) z' := by
      have hd : (fun a : Fin 2 ↦ (Q (a, 1) : ℂ)) =
          fun a ↦ ((![(1 / 4 : ℝ), 1 / 4] a : ℝ) : ℂ) := by ext a; simp [Q]
      rw [hd, kyFanSum_diag_fin2_of_ge (x := 1 / 4) (y := 1 / 4) (by norm_num) le_rfl T z'
        (ht_eq z')]; ring
    have hPb (b : Fin 2) (z') : ∑ w, T w z' * kyFanNorm ((w : ℕ) + 1)
        (Matrix.diagonal fun a ↦ (P (a, b) : ℂ)) =
          1 / 2 - (1 / 8) * T (Fin.cast (Fintype.card_fin 2).symm 0) z' := by
      have hd : (fun a : Fin 2 ↦ (P (a, b) : ℂ)) =
          fun a ↦ ((![(3 / 8 : ℝ), 1 / 8] a : ℝ) : ℂ) := rfl
      rw [hd, kyFanSum_diag_fin2_of_ge (x := 3 / 8) (y := 1 / 8) (by norm_num) (by norm_num)
        T z' (ht_eq z')]; ring
    simp_rw [hQ0, hQ1, hPb, Finset.sup'_const]
    obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun z' ↦ (1 / 2 : ℝ) - (1 / 4) * T (Fin.cast (Fintype.card_fin 2).symm 0) z')
    rw [hz₀]
    linarith [Finset.le_sup' (f := fun z' ↦ (1 / 2 : ℝ) - (1 / 8) *
      T (Fin.cast (Fintype.card_fin 2).symm 0) z') (Finset.mem_univ z₀)]
  · intro hQP
    obtain ⟨R, D, hR, hD, hQ_eq⟩ := classicalConditionallyMajorizedBy_iff.mp hQP
    obtain ⟨hR0, _⟩ := isRowStochasticMatrix_iff.mp hR
    have hcol (b a' : Fin 2) : D (b, 0) 0 a' + D (b, 0) 1 a' = 1 := by
      simpa [Fin.sum_univ_two] using sum_col_of_mem_doublyStochastic (hD (b, 0)) a'
    have hrow (b : Fin 2) : D (b, 0) 0 0 + D (b, 0) 0 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_row_of_mem_doublyStochastic (hD (b, 0)) 0
    have hD_nn (b a a' : Fin 2) : 0 ≤ D (b, 0) a a' := nonneg_of_mem_doublyStochastic (hD (b, 0))
    have hQ00 : (1 / 2 : ℝ) = R 0 0 * (D (0, 0) 0 0 * (3 / 8) + D (0, 0) 0 1 * (1 / 8)) +
        R 1 0 * (D (1, 0) 0 0 * (3 / 8) + D (1, 0) 0 1 * (1 / 8)) := by
      simpa [Fin.sum_univ_two, Q, P] using hQ_eq 0 0
    have hQ10 : (0 : ℝ) = R 0 0 * (D (0, 0) 1 0 * (3 / 8) + D (0, 0) 1 1 * (1 / 8)) +
        R 1 0 * (D (1, 0) 1 0 * (3 / 8) + D (1, 0) 1 1 * (1 / 8)) := by
      simpa [Fin.sum_univ_two, Q, P] using hQ_eq 1 0
    have htot : (1 / 2 : ℝ) = (1 / 2) * (R 0 0 + R 1 0) := by
      linear_combination hQ00 + hQ10 + (3 / 8) * R 0 0 * hcol 0 0 + (1 / 8) * R 0 0 * hcol 0 1 +
        (3 / 8) * R 1 0 * hcol 1 0 + (1 / 8) * R 1 0 * hcol 1 1
    have hb0 : D (0, 0) 0 0 * (3 / 8) + D (0, 0) 0 1 * (1 / 8) ≤ 3 / 8 := by
      linarith [hrow 0, hD_nn 0 0 1]
    have hb1 : D (1, 0) 0 0 * (3 / 8) + D (1, 0) 0 1 * (1 / 8) ≤ 3 / 8 := by
      linarith [hrow 1, hD_nn 1 0 1]
    linarith [mul_le_mul_of_nonneg_left hb0 (hR0 0 0), mul_le_mul_of_nonneg_left hb1 (hR0 1 0)]

/-! ### Appendix A, Second Lemma: Fixed-$w$ Games, Adaptive Counterexample, and Sharp Converses -/

/-- The classical winning probability in the deterministic fixed-$w$ game `fixedWGameMatrix Z' w₀`
equals the sum over Bob's outcomes of the Ky Fan `(w₀ + 1)`-norms of the conditional slices. -/
@[simp] theorem classicalCondGameProb_fixedWGameMatrix {A B Z' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype Z'] [Nonempty Z'] (w₀ : Fin (Fintype.card A)) (P : A × B → ℝ) :
    classicalCondGameProb (fixedWGameMatrix Z' w₀) P =
      ∑ b : B, kyFanNorm ((w₀ : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)) := by
  rw [classicalCondGameProb_def]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsum (z' : Z') : ∑ w : Fin (Fintype.card A), fixedWGameMatrix Z' w₀ w z' *
        kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)) =
      kyFanNorm ((w₀ : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, b) : ℂ)) := by
    rw [Finset.sum_eq_single w₀ (fun _ _ hw ↦ by simp [hw]) (by simp)]; simp
  simp_rw [hsum, Finset.sup'_const]

/-- Forward implication of the fixed-$w$ game reduction: dominance of `classicalCondGameProb` over
all complete game transition matrices implies dominance on every deterministic fixed-$w$ game
`fixedWGameMatrix Z' w₀`. -/
theorem classicalCondGameProb_fixedW_le_of_forall {A B B' Z' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype B'] [Fintype Z'] [Nonempty Z'] {Q : A × B' → ℝ} {P : A × B → ℝ}
    (h : ∀ T : Matrix (Fin (Fintype.card A)) Z' ℝ, IsGameMatrix T →
      classicalCondGameProb T Q ≤ classicalCondGameProb T P)
    (w₀ : Fin (Fintype.card A)) :
    classicalCondGameProb (fixedWGameMatrix Z' w₀) Q ≤
      classicalCondGameProb (fixedWGameMatrix Z' w₀) P :=
  h (fixedWGameMatrix Z' w₀) (isGameMatrix_fixedWGameMatrix Z' w₀)

private lemma kyFanNorm_diag_fin3_of_ge {x y z : ℝ} (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x) :
    kyFanNorm 1 (Matrix.diagonal fun a : Fin 3 ↦ ((![x, y, z] a : ℝ) : ℂ)) = x ∧
      kyFanNorm 2 (Matrix.diagonal fun a : Fin 3 ↦ ((![x, y, z] a : ℝ) : ℂ)) = x + y ∧
      kyFanNorm 3 (Matrix.diagonal fun a : Fin 3 ↦ ((![x, y, z] a : ℝ) : ℂ)) = x + y + z := by
  have hu0 : ∀ i : Fin 3, 0 ≤ ![x, y, z] i := fun i ↦ by (fin_cases i <;> simp) <;> linarith
  have hu : Antitone ![x, y, z] := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp at hij ⊢) <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [kyFanNorm_diagonal_eq_prefixSum_of_antitone hu0 hu 1, TauCeti.prefixSum_def,
      show (Finset.univ.filter fun i : Fin 3 ↦ (i : ℕ) < 1) = {0} by ext i; fin_cases i <;> simp]
    simp
  · rw [kyFanNorm_diagonal_eq_prefixSum_of_antitone hu0 hu 2, TauCeti.prefixSum_def,
      show (Finset.univ.filter fun i : Fin 3 ↦ (i : ℕ) < 2) = {0, 1} by
        ext i; fin_cases i <;> simp]
    simp
  · rw [kyFanNorm_diagonal_eq_prefixSum_of_antitone hu0 hu 3,
      TauCeti.prefixSum_of_le (le_rfl : 3 ≤ 3), Fin.sum_univ_three]; simp [add_assoc]

private lemma sup'_univ_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  simp [show (Finset.univ : Finset (Fin 2)) = {0, 1} by ext i; fin_cases i <;> simp]

/-- Genuine-carrier counterexample on `Fin 3 × Fin 2` to the unrestricted converse of the fixed-$w$
game reduction: there exist classical joint distributions `Q, P : Fin 3 × Fin 2 → ℝ` and a complete
2-column game matrix `T` such that `Q` and `P` achieve identical winning probabilities (`5/12`,
`5/6`, `1`) in every fixed-$w$ game, yet `classicalCondGameProb T P = 5/6 < 8/9 =
classicalCondGameProb T Q`, so `GameConditionallyMajorizedBy` fails. -/
theorem exists_classical_fixedW_eq_not_classicalCondGameProb_le :
    ∃ (Q P : Fin 3 × Fin 2 → ℝ) (T : Matrix (Fin (Fintype.card (Fin 3))) (Fin 2) ℝ),
      IsJointDist Q ∧ IsJointDist P ∧ IsGameMatrix T ∧
        (∀ w₀ : Fin (Fintype.card (Fin 3)),
          classicalCondGameProb (fixedWGameMatrix (Fin 2) w₀) Q =
            classicalCondGameProb (fixedWGameMatrix (Fin 2) w₀) P) ∧
        classicalCondGameProb T P < classicalCondGameProb T Q ∧
        ¬ GameConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) := by
  let Q : Fin 3 × Fin 2 → ℝ := fun ab' ↦
    if ab'.2 = 0 then ![(1 / 4 : ℝ), 1 / 4, 0] ab'.1 else ![(1 / 6 : ℝ), 1 / 6, 1 / 6] ab'.1
  let P : Fin 3 × Fin 2 → ℝ := fun ab ↦ ![(5 / 24 : ℝ), 5 / 24, 1 / 12] ab.1
  let c3 := Fintype.card_fin 3
  let T : Matrix (Fin (Fintype.card (Fin 3))) (Fin 2) ℝ := fun w z' ↦
    if z' = 0 then ![(0 : ℝ), 1, 0] (Fin.cast c3 w) else ![(1 / 3 : ℝ), 0, 2 / 3] (Fin.cast c3 w)
  have hQ : IsJointDist Q := isJointDist_iff.mpr
    ⟨fun ⟨a, b'⟩ ↦ by fin_cases a <;> fin_cases b' <;> simp [Q],
     by simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Q]; norm_num⟩
  have hP : IsJointDist P := isJointDist_iff.mpr
    ⟨fun ⟨a, b⟩ ↦ by (fin_cases a <;> fin_cases b <;> simp [P]) <;> norm_num,
     by simp [Fintype.sum_prod_type, Fin.sum_univ_three, P]; norm_num⟩
  have hT : IsGameMatrix T := isGameMatrix_iff.mpr
    ⟨fun w z' ↦ by
       dsimp only [T]; generalize Fin.cast c3 w = i
       (fin_cases z' <;> fin_cases i <;> simp); norm_num,
     fun z' ↦ by rw [sum_card_fin, Fin.sum_univ_three]; (fin_cases z' <;> simp [T]); norm_num⟩
  have hdQ0 : (fun a : Fin 3 ↦ (Q (a, 0) : ℂ)) =
      fun a ↦ ((![(1 / 4 : ℝ), 1 / 4, 0] a : ℝ) : ℂ) := by ext a; simp [Q]
  have hdQ1 : (fun a : Fin 3 ↦ (Q (a, 1) : ℂ)) =
      fun a ↦ ((![(1 / 6 : ℝ), 1 / 6, 1 / 6] a : ℝ) : ℂ) := by ext a; simp [Q]
  have hdP (b : Fin 2) : (fun a : Fin 3 ↦ (P (a, b) : ℂ)) =
      fun a ↦ ((![(5 / 24 : ℝ), 5 / 24, 1 / 12] a : ℝ) : ℂ) := by ext a; simp [P]
  obtain ⟨hkQ0_1, hkQ0_2, hkQ0_3⟩ :=
    kyFanNorm_diag_fin3_of_ge (x := 1 / 4) (y := 1 / 4) (z := 0) le_rfl (by norm_num) le_rfl
  obtain ⟨hkQ1_1, hkQ1_2, hkQ1_3⟩ :=
    kyFanNorm_diag_fin3_of_ge (x := 1 / 6) (y := 1 / 6) (z := 1 / 6) (by norm_num) le_rfl le_rfl
  obtain ⟨hkP_1, hkP_2, hkP_3⟩ := kyFanNorm_diag_fin3_of_ge (x := 5 / 24) (y := 5 / 24)
    (z := 1 / 12) (by norm_num) (by norm_num) le_rfl
  have hfw (w₀ : Fin (Fintype.card (Fin 3))) :
      classicalCondGameProb (fixedWGameMatrix (Fin 2) w₀) Q =
        classicalCondGameProb (fixedWGameMatrix (Fin 2) w₀) P := by
    rw [classicalCondGameProb_fixedWGameMatrix, classicalCondGameProb_fixedWGameMatrix,
      Fin.sum_univ_two, Fin.sum_univ_two, hdQ0, hdQ1, hdP 0, hdP 1]
    rcases (⟨Fin.cast c3 w₀, by simp⟩ : ∃ i : Fin 3, w₀ = Fin.cast c3.symm i) with ⟨i, rfl⟩
    fin_cases i
    · change kyFanNorm 1 _ + kyFanNorm 1 _ = kyFanNorm 1 _ + kyFanNorm 1 _
      rw [hkQ0_1, hkQ1_1, hkP_1]; norm_num
    · change kyFanNorm 2 _ + kyFanNorm 2 _ = kyFanNorm 2 _ + kyFanNorm 2 _
      rw [hkQ0_2, hkQ1_2, hkP_2]; norm_num
    · change kyFanNorm 3 _ + kyFanNorm 3 _ = kyFanNorm 3 _ + kyFanNorm 3 _
      rw [hkQ0_3, hkQ1_3, hkP_3]; norm_num
  have hTz0 (f : Fin (Fintype.card (Fin 3)) → ℝ) : ∑ w, T w 0 * f w = f (Fin.cast c3.symm 1) := by
    rw [sum_card_fin, Fin.sum_univ_three]; simp [T]
  have hTz1 (f : Fin (Fintype.card (Fin 3)) → ℝ) :
      ∑ w, T w 1 * f w = (1 / 3) * f (Fin.cast c3.symm 0) + (2 / 3) * f (Fin.cast c3.symm 2) := by
    rw [sum_card_fin, Fin.sum_univ_three]; simp [T]
  have hprobP : classicalCondGameProb T P = 5 / 6 := by
    rw [classicalCondGameProb_def, Fin.sum_univ_two]; simp_rw [hdP, sup'_univ_fin2, hTz0, hTz1]
    change max (kyFanNorm 2 _) ((1 / 3) * kyFanNorm 1 _ + (2 / 3) * kyFanNorm 3 _) +
      max (kyFanNorm 2 _) ((1 / 3) * kyFanNorm 1 _ + (2 / 3) * kyFanNorm 3 _) = 5 / 6
    rw [hkP_1, hkP_2, hkP_3]; norm_num
  have hprobQ : classicalCondGameProb T Q = 8 / 9 := by
    rw [classicalCondGameProb_def, Fin.sum_univ_two, sup'_univ_fin2, sup'_univ_fin2]
    simp_rw [hdQ0, hdQ1, hTz0, hTz1]
    change max (kyFanNorm 2 _) ((1 / 3) * kyFanNorm 1 _ + (2 / 3) * kyFanNorm 3 _) +
      max (kyFanNorm 2 _) ((1 / 3) * kyFanNorm 1 _ + (2 / 3) * kyFanNorm 3 _) = 8 / 9
    rw [hkQ0_1, hkQ0_2, hkQ0_3, hkQ1_1, hkQ1_2, hkQ1_3]; norm_num
  refine ⟨Q, P, T, hQ, hP, hT, hfw, by rw [hprobP, hprobQ]; norm_num, fun hgm ↦ ?_⟩
  let _ := hP.nonempty_fin_max (Fin 2)
  have hc2 : max (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
  let T' : Matrix (Fin (Fintype.card (Fin 3)))
      (Fin (max (Fintype.card (Fin 2)) (Fintype.card (Fin 2)))) ℝ := T.submatrix id (Fin.cast hc2)
  have hT' : IsGameMatrix T' := isGameMatrix_iff.mpr
    ⟨fun w z' ↦ (isGameMatrix_iff.mp hT).1 w (Fin.cast hc2 z'),
     fun z' ↦ (isGameMatrix_iff.mp hT).2 (Fin.cast hc2 z')⟩
  have hsub_prob (X : Fin 3 × Fin 2 → ℝ) :
      classicalCondGameProb T' X = classicalCondGameProb T X := by
    rw [classicalCondGameProb_def, classicalCondGameProb_def]
    refine Finset.sum_congr rfl fun b _ ↦ le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun z' _ ↦
        Finset.le_sup' (f := fun z : Fin 2 ↦ ∑ w, T w z *
          kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a ↦ (X (a, b) : ℂ)))
            (Finset.mem_univ (Fin.cast hc2 z')))
      (Finset.sup'_le Finset.univ_nonempty _ fun z _ ↦
        (Finset.le_sup' (f := fun z' ↦ ∑ w, T' w z' *
          kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a ↦ (X (a, b) : ℂ)))
            (Finset.mem_univ (Fin.cast hc2.symm z))).trans_eq' (by simp [T']))
  have hle := (gameConditionallyMajorizedBy_classicalBipartiteState_iff_prob hQ hP).mp hgm T' hT'
  rw [hsub_prob Q, hsub_prob P, hprobP, hprobQ] at hle; norm_num at hle

private lemma classicalCondGameProb_eq_of_unique_choice {A C Z' : Type*} [Fintype A]
    [DecidableEq A] [Fintype C] [Fintype Z'] [Unique Z']
    (T : Matrix (Fin (Fintype.card A)) Z' ℝ) (X : A × C → ℝ) :
    classicalCondGameProb T X =
      ∑ w : Fin (Fintype.card A), T w default *
        classicalCondGameProb (fixedWGameMatrix Z' w) X := by
  rw [classicalCondGameProb_def]
  have hsup (c : C) :
      (Finset.univ.sup' Finset.univ_nonempty fun z' : Z' ↦ ∑ w : Fin (Fintype.card A),
        T w z' * kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (X (a, c) : ℂ))) =
      ∑ w : Fin (Fintype.card A), T w default *
        kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (X (a, c) : ℂ)) := by
    simp [Finset.univ_unique]
  simp_rw [hsup, classicalCondGameProb_fixedWGameMatrix, Finset.mul_sum]; exact Finset.sum_comm

/-- Sharp repaired converse of the fixed-$w$ game reduction for non-adaptive choice spaces
(`[Unique Z']`): when Bob has a single choice `z'`, `classicalCondGameProb T` is linear in `T`, so
fixed-$w$ game dominance implies dominance for every nonnegative matrix `T`. -/
theorem classicalCondGameProb_le_of_fixedW_of_unique_choice {A B B' Z' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [Fintype B'] [Fintype Z'] [Unique Z']
    {Q : A × B' → ℝ} {P : A × B → ℝ}
    (hfixed : ∀ w : Fin (Fintype.card A),
      classicalCondGameProb (fixedWGameMatrix Z' w) Q ≤
        classicalCondGameProb (fixedWGameMatrix Z' w) P)
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z') :
    classicalCondGameProb T Q ≤ classicalCondGameProb T P := by
  rw [classicalCondGameProb_eq_of_unique_choice T Q, classicalCondGameProb_eq_of_unique_choice T P]
  exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hfixed w) (hT w default)

/-- Equivalence between general complete-game dominance and fixed-$w$ game dominance when the
player's choice space is non-adaptive (`[Unique Z']`). -/
theorem classicalCondGameProb_forall_iff_fixedW_of_unique_choice {A B B' Z' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [Fintype B'] [Fintype Z'] [Unique Z']
    {Q : A × B' → ℝ} {P : A × B → ℝ} :
    (∀ T : Matrix (Fin (Fintype.card A)) Z' ℝ, IsGameMatrix T →
      classicalCondGameProb T Q ≤ classicalCondGameProb T P) ↔
      ∀ w : Fin (Fintype.card A),
        classicalCondGameProb (fixedWGameMatrix Z' w) Q ≤
          classicalCondGameProb (fixedWGameMatrix Z' w) P :=
  ⟨classicalCondGameProb_fixedW_le_of_forall, fun hfixed _ hT ↦
    classicalCondGameProb_le_of_fixedW_of_unique_choice hfixed (isGameMatrix_iff.mp hT).1⟩

/-- Sharp repaired converse of the fixed-$w$ game reduction for trivial conditioning systems
(`[Unique B]` and `[Unique B']`): when both conditioning alphabets are singletons, fixed-$w$ game
dominance implies dominance for every choice space `Z'` and every nonnegative game transition
matrix `T`. -/
theorem classicalCondGameProb_le_of_fixedW_of_unique_cond {A B B' Z' : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [Unique B] [Fintype B'] [Unique B'] [Fintype Z'] [Nonempty Z']
    {Q : A × B' → ℝ} {P : A × B → ℝ}
    (hfixed : ∀ w : Fin (Fintype.card A),
      classicalCondGameProb (fixedWGameMatrix Z' w) Q ≤
        classicalCondGameProb (fixedWGameMatrix Z' w) P)
    {T : Matrix (Fin (Fintype.card A)) Z' ℝ} (hT : ∀ w z', 0 ≤ T w z') :
    classicalCondGameProb T Q ≤ classicalCondGameProb T P := by
  have hkf (w : Fin (Fintype.card A)) :
      kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (Q (a, default) : ℂ)) ≤
        kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, default) : ℂ)) := by
    simpa [classicalCondGameProb_fixedWGameMatrix, Finset.univ_unique] using hfixed w
  rw [classicalCondGameProb_def, classicalCondGameProb_def]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sup'_le Finset.univ_nonempty _ fun z' _ ↦
    (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hkf w) (hT w z')).trans
      (Finset.le_sup' (f := fun z'' : Z' ↦ ∑ w, T w z'' *
        kyFanNorm ((w : ℕ) + 1) (Matrix.diagonal fun a : A ↦ (P (a, default) : ℂ)))
          (Finset.mem_univ z'))

/-- For trivial conditioning systems (`[Unique B]` and `[Unique B']`), quantum conditional gambling
game majorization (`GameConditionallyMajorizedBy`) and fixed-$w$ game dominance coincide on
classical bipartite states. -/
theorem gameConditionallyMajorizedBy_classicalBipartiteState_iff_fixedW_of_unique_cond
    {A B B' Z' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Unique B]
    [Fintype B'] [DecidableEq B'] [Unique B'] [Fintype Z'] [Nonempty Z']
    {Q : A × B' → ℝ} (hQ : IsJointDist Q) {P : A × B → ℝ} (hP : IsJointDist P) :
    GameConditionallyMajorizedBy (classicalBipartiteState Q) (classicalBipartiteState P) ↔
      ∀ w : Fin (Fintype.card A),
        classicalCondGameProb (fixedWGameMatrix Z' w) Q ≤
          classicalCondGameProb (fixedWGameMatrix Z' w) P := by
  let _ := hP.nonempty_fin_max B'
  rw [gameConditionallyMajorizedBy_classicalBipartiteState_iff_prob hQ hP]
  refine ⟨fun h w ↦ ?_, fun hfixed T hT ↦ ?_⟩
  · simpa [classicalCondGameProb_fixedWGameMatrix] using h _ (isGameMatrix_fixedWGameMatrix _ w)
  · have hfixed_max (w : Fin (Fintype.card A)) :
        classicalCondGameProb
            (fixedWGameMatrix (Fin (max (Fintype.card B) (Fintype.card B'))) w) Q ≤
          classicalCondGameProb
            (fixedWGameMatrix (Fin (max (Fintype.card B) (Fintype.card B'))) w) P := by
      simpa [classicalCondGameProb_fixedWGameMatrix] using hfixed w
    exact classicalCondGameProb_le_of_fixedW_of_unique_cond hfixed_max (isGameMatrix_iff.mp hT).1

/-- For trivial conditioning systems (`[Unique B]` and `[Unique B']`), classical conditional
majorization and fixed-$w$ game dominance coincide on joint probability distributions. -/
theorem classicalConditionallyMajorizedBy_iff_fixedW_of_unique_cond {A B B' Z' : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Unique B] [Fintype B'] [Unique B']
    [Fintype Z'] [Nonempty Z'] {Q : A × B' → ℝ} (hQ : IsJointDist Q)
    {P : A × B → ℝ} (hP : IsJointDist P) :
    ClassicalConditionallyMajorizedBy Q P ↔
      ∀ w : Fin (Fintype.card A),
        classicalCondGameProb (fixedWGameMatrix Z' w) Q ≤
          classicalCondGameProb (fixedWGameMatrix Z' w) P := by
  refine ⟨fun hQP w ↦ hQP.classicalCondGameProb_le
    (isGameMatrix_iff.mp (isGameMatrix_fixedWGameMatrix Z' w)).1, fun hfixed ↦ ?_⟩
  let _ := hP.nonempty_fin_max B'
  have hfixed_max (w : Fin (Fintype.card A)) :
      classicalCondGameProb
          (fixedWGameMatrix (Fin (max (Fintype.card B) (Fintype.card B'))) w) Q ≤
        classicalCondGameProb
          (fixedWGameMatrix (Fin (max (Fintype.card B) (Fintype.card B'))) w) P := by
    simpa [classicalCondGameProb_fixedWGameMatrix] using hfixed w
  exact (classicalConditionallyMajorizedBy_iff_subGameProb hQ hP).mpr fun T hT ↦
    classicalCondGameProb_le_of_fixedW_of_unique_cond hfixed_max (isSubGameMatrix_iff.mp hT).1

end Papers.arxiv_2110_15330
