module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Intersections of various
   spectra of operator matrices", arXiv:2108.12310, https://arxiv.org/abs/2108.12310. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12310.MatrixLemmas

/-!
# Inductive Spectral Inclusions and Fredholm Index Additivity for $T_n^d(A)$

This module proves the inductive spectral inclusions and Fredholm index additivity for upper
triangular operator matrices $T_n^d(A)$ on $\bigoplus_{i=1}^n X_i$ (Lemma 2.5 /
`\label{POMOCNALEMA}` and the $\subseteq$ inclusions used throughout Sections 3 and 4 of
`arXiv:2108.12310`).

## Main declarations

- `Papers.arxiv_2108_12310.piFinSuccEquiv`
- `Papers.arxiv_2108_12310.piFinSuccEquiv_comp_upperTriangularOp`
- `Papers.arxiv_2108_12310.leadingUpperTriangularOp`
- `Papers.arxiv_2108_12310.leftEssentialSpectrum_leadingBlock_subset`
- `Papers.arxiv_2108_12310.leftEssentialSpectrum_fst_subset`
- `Papers.arxiv_2108_12310.leftEssentialSpectrum_subset_iUnion`
- `Papers.arxiv_2108_12310.rightEssentialSpectrum_last_subset`
- `Papers.arxiv_2108_12310.rightEssentialSpectrum_subset_iUnion`
- `Papers.arxiv_2108_12310.leftWeylSpectrum_subset_iUnion`
- `Papers.arxiv_2108_12310.rightWeylSpectrum_subset_iUnion`
- `Papers.arxiv_2108_12310.isFredholm_upperTriangularOp_and_index_eq_sum`
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap

private lemma isLeftFredholm_iff_of_comp_eq
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (e : E ≃L[ℂ] F)
    (hconj : e.toContinuousLinearMap.comp P = Q.comp e.toContinuousLinearMap) :
    IsLeftFredholm P ↔ IsLeftFredholm Q := by
  have hP_eq : P = (e.symm.toContinuousLinearMap.comp Q).comp e.toContinuousLinearMap := by
    ext x
    have h1 := DFunLike.congr_fun hconj x
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1 ⊢
    rw [← h1, e.symm_apply_apply]
  have hQ_eq : Q = (e.toContinuousLinearMap.comp P).comp e.symm.toContinuousLinearMap := by
    ext y
    have h1 := DFunLike.congr_fun hconj (e.symm y)
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h1 ⊢
    exact h1.symm
  rw [isLeftFredholm_iff_isUpperSemiFredholm, isLeftFredholm_iff_isUpperSemiFredholm]
  refine ⟨fun hP ↦ ?_, fun hQ ↦ ?_⟩
  · rw [hQ_eq]
    exact e.isFredholm.isUpperSemiFredholm.comp (hP.comp e.symm.isFredholm.isUpperSemiFredholm)
  · rw [hP_eq]
    exact e.symm.isFredholm.isUpperSemiFredholm.comp (hQ.comp e.isFredholm.isUpperSemiFredholm)

section InductiveSpectralInclusions

/-- Continuous linear equivalence splitting `∀ i : Fin (m + 1), X i` into
`(∀ i : Fin m, X i.castSucc) × X (Fin.last m)`. -/
noncomputable def piFinSuccEquiv {m : ℕ} (X : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] :
    (∀ i : Fin (m + 1), X i) ≃L[ℂ] (∀ i : Fin m, X i.castSucc) × X (Fin.last m) where
  toFun x := (fun i ↦ x i.castSucc, x (Fin.last m))
  invFun p := Fin.lastCases p.2 p.1
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) ?_ <;> simp
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  continuous_toFun :=
    (continuous_pi fun i ↦ continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last m))
  continuous_invFun := continuous_pi fun i ↦ by
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact continuous_snd
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      exact (continuous_apply j).comp continuous_fst

private lemma piFinSuccEquiv_apply {m : ℕ} (X : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (x : ∀ i : Fin (m + 1), X i) :
    piFinSuccEquiv X x = (fun i : Fin m ↦ x i.castSucc, x (Fin.last m)) := rfl

/-- Under `piFinSuccEquiv X`, `upperTriangularOp D A` on `Fin (m + 1)` conjugates to
`upperTriangular2` of the leading $m \times m$ block, the last column, and `D (Fin.last m)`. -/
theorem piFinSuccEquiv_comp_upperTriangularOp {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin (m + 1), X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    (piFinSuccEquiv X : _ →L[ℂ] _).comp (upperTriangularOp D A) =
      (upperTriangular2
        (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
          (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)))
        (ContinuousLinearMap.pi fun i : Fin m ↦
          A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
        (D (Fin.last m))).comp (piFinSuccEquiv X : _ →L[ℂ] _) := by
  refine ContinuousLinearMap.ext fun x ↦ Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [comp_apply, ContinuousLinearEquiv.coe_coe, piFinSuccEquiv_apply,
      upperTriangular2_apply]
    change (upperTriangularOp D A x) i.castSucc =
      (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
          (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
          (fun i ↦ x i.castSucc)) i +
        A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i) (x (Fin.last m))
    rw [upperTriangularOp_apply, upperTriangularOp_apply, Fin.sum_univ_castSucc, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)) ?_
    · by_cases hij : i < j
      · have hij' : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
        simp [hij, hij']
      · have hij' : ¬ i.castSucc < j.castSucc := fun h ↦ hij (Fin.castSucc_lt_castSucc_iff.mp h)
        simp [hij, hij']
    · simp [Fin.castSucc_lt_last]
  · simp only [comp_apply, ContinuousLinearEquiv.coe_coe, piFinSuccEquiv_apply,
      upperTriangular2_apply, upperTriangularOp_apply]
    have hsum0 : (∑ j : Fin (m + 1), if h : Fin.last m < j then A (Fin.last m) j h (x j) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ Fin.last m < j := not_lt.mpr (Fin.le_last j)
      simp [hnot]
    rw [hsum0, add_zero]

private lemma piFinSuccEquiv_comp_shiftOp_upperTriangularOp {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin (m + 1), X i →L[ℂ] X i) (A : UpperTriangularTuple X) (μ : ℂ) :
    ((piFinSuccEquiv X : _ →L[ℂ] _).comp (shiftOp (upperTriangularOp D A) μ)) =
      (upperTriangular2
        (shiftOp (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
          (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))) μ)
        (ContinuousLinearMap.pi fun i : Fin m ↦
          -A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
        (shiftOp (D (Fin.last m)) μ)).comp (piFinSuccEquiv X : _ →L[ℂ] _) := by
  rw [shiftOp_upperTriangularOp, shiftOp_upperTriangularOp,
    piFinSuccEquiv_comp_upperTriangularOp]

/-- Leading $k \times k$ sub-block of `upperTriangularOp D A` for `k ≤ n`. -/
noncomputable def leadingUpperTriangularOp {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X)
    (k : ℕ) (hk : k ≤ n) :
    (∀ i : Fin k, X (Fin.castLE hk i)) →L[ℂ] (∀ i : Fin k, X (Fin.castLE hk i)) :=
  upperTriangularOp
    (fun i : Fin k ↦ D (Fin.castLE hk i))
    (fun i j hij ↦ A (Fin.castLE hk i) (Fin.castLE hk j) hij)

/-- For any $k \le n$, $\sigma_{le}(T_k^{D|_{<k}}(A|_{<k})) \subseteq \sigma_{le}(T_n^d(A))$. -/
theorem leftEssentialSpectrum_leadingBlock_subset {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X)
    (k : ℕ) (hk : k ≤ n) :
    leftEssentialSpectrum (leadingUpperTriangularOp D A k hk) ⊆
      leftEssentialSpectrum (upperTriangularOp D A) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    intro μ hμ; exact hμ
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · intro μ hμ
      simpa [leadingUpperTriangularOp] using hμ
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hstep :
          leftEssentialSpectrum (leadingUpperTriangularOp (fun i : Fin m ↦ D i.castSucc)
            (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
            k hkm) ⊆
          leftEssentialSpectrum (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
            (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))) :=
        ih _ _ hkm
      have hlead_eq :
          leadingUpperTriangularOp D A k hk =
            leadingUpperTriangularOp (fun i : Fin m ↦ D i.castSucc)
              (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
              k hkm := rfl
      rw [hlead_eq]
      intro μ hμ hM
      apply hstep hμ
      have h2 := (isLeftFredholm_iff_of_comp_eq (piFinSuccEquiv X)
        (piFinSuccEquiv_comp_shiftOp_upperTriangularOp D A μ)).mp hM
      exact isLeftFredholm_fst_of_isLeftFredholm_upperTriangular2 _ h2

/-- Inclusion $\sigma_{le}(D_1) \subseteq \sigma_{le}(T_n^d(A))$ for $0 < n$. -/
theorem leftEssentialSpectrum_fst_subset {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    leftEssentialSpectrum (D ⟨0, hn⟩) ⊆ leftEssentialSpectrum (upperTriangularOp D A) := by
  have h1 := leftEssentialSpectrum_leadingBlock_subset D A 1 hn
  intro μ hμ
  apply h1
  rw [mem_leftEssentialSpectrum_iff] at hμ ⊢
  intro hL
  apply hμ
  let e : (∀ i : Fin 1, X (Fin.castLE hn i)) ≃L[ℂ] X ⟨0, hn⟩ :=
    { toFun := fun f ↦ f 0
      invFun := fun x i ↦
        have hi : Fin.castLE hn i = ⟨0, hn⟩ := by ext; fin_cases i; rfl
        hi ▸ x
      left_inv := fun f ↦ by
        ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_apply 0
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i; exact continuous_id }
  have he_apply : ∀ f : ∀ i : Fin 1, X (Fin.castLE hn i), e f = f 0 := fun _ ↦ rfl
  have hconj :
      e.toContinuousLinearMap.comp (shiftOp (leadingUpperTriangularOp D A 1 hn) μ) =
        (shiftOp (D ⟨0, hn⟩) μ).comp e.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, he_apply, leadingUpperTriangularOp,
      shiftOp_apply, Pi.sub_apply, Pi.smul_apply, upperTriangularOp_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, lt_self_iff_false, ↓reduceDIte, add_zero]
    rfl
  exact (isLeftFredholm_iff_of_comp_eq e hconj).mp hL

/-- Inclusion $\sigma_{le}(T_n^d(A)) \subseteq \bigcup_{k=1}^n \sigma_{le}(D_k)$. -/
theorem leftEssentialSpectrum_subset_iUnion {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    leftEssentialSpectrum (upperTriangularOp D A) ⊆
      ⋃ k : Fin n, leftEssentialSpectrum (D k) := by
  induction n with
  | zero =>
    intro μ hμ
    exfalso
    apply hμ
    rw [isLeftFredholm_iff]
    have : Finite (∀ i : Fin 0, X i) := Finite.of_subsingleton
    exact ⟨inferInstance, isClosed_discrete _⟩
  | succ m ih =>
    intro μ hμ
    by_contra hnot
    rw [Set.mem_iUnion, not_exists] at hnot
    apply hμ
    have hhead : IsLeftFredholm
        (shiftOp (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
          (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))) μ) := by
      by_contra hhead_not
      have hmem := ih (fun i : Fin m ↦ D i.castSucc)
        (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)) hhead_not
      rw [Set.mem_iUnion] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact hnot j.castSucc hj
    have hlast : IsLeftFredholm (shiftOp (D (Fin.last m)) μ) := by
      have := hnot (Fin.last m)
      simpa [mem_leftEssentialSpectrum_iff] using this
    exact (isLeftFredholm_iff_of_comp_eq (piFinSuccEquiv X)
      (piFinSuccEquiv_comp_shiftOp_upperTriangularOp D A μ)).mpr
      (isLeftFredholm_upperTriangular2 _ hhead hlast)

/-- Inclusion $\sigma_{re}(D_n) \subseteq \sigma_{re}(T_n^d(A))$ for $0 < n$. -/
theorem rightEssentialSpectrum_last_subset {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ⊆
      rightEssentialSpectrum (upperTriangularOp D A) := by
  intro μ hμ
  rw [rightEssentialSpectrum_upperTriangularOp_eq]
  have hfst := leftEssentialSpectrum_fst_subset hn
    (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
      StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
    (dualUpperTriangularTuple A)
  apply hfst
  have hrev0 : Fin.rev (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext; simp [Fin.rev]
  have hpre_shift :
      (precomp ℂ (shiftOp (D (Fin.rev ⟨0, hn⟩)) μ) :
        StrongDual ℂ (X (Fin.rev ⟨0, hn⟩)) →L[ℂ] StrongDual ℂ (X (Fin.rev ⟨0, hn⟩))) =
        shiftOp (precomp ℂ (D (Fin.rev ⟨0, hn⟩))) μ := by
    ext f x; simp [shiftOp_apply]
  rw [mem_leftEssentialSpectrum_iff, ← hpre_shift, ← isRightFredholm_iff_isLeftFredholm_precomp,
    hrev0]
  exact hμ

/-- Inclusion $\sigma_{re}(T_n^d(A)) \subseteq \bigcup_{k=1}^n \sigma_{re}(D_k)$. -/
theorem rightEssentialSpectrum_subset_iUnion {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    rightEssentialSpectrum (upperTriangularOp D A) ⊆
      ⋃ k : Fin n, rightEssentialSpectrum (D k) := by
  intro μ hμ
  rw [rightEssentialSpectrum_upperTriangularOp_eq] at hμ
  have hsub := leftEssentialSpectrum_subset_iUnion
    (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
      StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
    (dualUpperTriangularTuple A) hμ
  rw [Set.mem_iUnion] at hsub ⊢
  obtain ⟨i, hi⟩ := hsub
  refine ⟨Fin.rev i, ?_⟩
  rw [mem_leftEssentialSpectrum_iff] at hi
  rw [mem_rightEssentialSpectrum_iff, isRightFredholm_iff_isLeftFredholm_precomp]
  have hpre_shift :
      (precomp ℂ (shiftOp (D (Fin.rev i)) μ) :
        StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))) =
        shiftOp (precomp ℂ (D (Fin.rev i))) μ := by
    ext f x; simp [shiftOp_apply]
  rwa [hpre_shift]

/-- Inclusion $\sigma_{lw}(T_n^d(A)) \subseteq \bigcup_{k=1}^n \sigma_{lw}(D_k)$. -/
theorem leftWeylSpectrum_subset_iUnion {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    leftWeylSpectrum (upperTriangularOp D A) ⊆
      ⋃ k : Fin n, leftWeylSpectrum (D k) := by
  induction n with
  | zero =>
    intro μ hμ
    exfalso
    apply hμ
    rw [isLeftWeyl_iff]
    have : Finite (∀ i : Fin 0, X i) := Finite.of_subsingleton
    refine ⟨?_, ?_⟩
    · rw [isLeftFredholm_iff]
      exact ⟨inferInstance, isClosed_discrete _⟩
    · have h0 : (shiftOp (upperTriangularOp D A) μ).nullity = 0 := by
        rw [nullity_def, LinearMap.nullity_def]
        simp
      simp [h0]
  | succ m ih =>
    intro μ hμ
    by_contra hnot
    rw [Set.mem_iUnion, not_exists] at hnot
    apply hμ
    set e := piFinSuccEquiv X
    have hconj := piFinSuccEquiv_comp_shiftOp_upperTriangularOp D A μ
    have hhead : IsLeftWeyl
        (shiftOp (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
          (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))) μ) := by
      by_contra hhead_not
      have hmem := ih (fun i : Fin m ↦ D i.castSucc)
        (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)) hhead_not
      rw [Set.mem_iUnion] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact hnot j.castSucc hj
    have hlast : IsLeftWeyl (shiftOp (D (Fin.last m)) μ) := by
      have hlast_not := hnot (Fin.last m)
      rw [mem_leftWeylSpectrum_iff, not_not] at hlast_not
      exact hlast_not
    have h2 : IsLeftWeyl
        (upperTriangular2
          (shiftOp (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
            (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))) μ)
          (ContinuousLinearMap.pi fun i : Fin m ↦
            -A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
          (shiftOp (D (Fin.last m)) μ)) :=
      isLeftWeyl_upperTriangular2 _ hhead hlast
    set P := shiftOp (upperTriangularOp D A) μ
    set Q := upperTriangular2
      (shiftOp (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
        (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))) μ)
      (ContinuousLinearMap.pi fun i : Fin m ↦
        -A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
      (shiftOp (D (Fin.last m)) μ)
    have hker_map : P.ker.map (e : _ →ₗ[ℂ] _) = Q.ker := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe]
      refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        have h1 := DFunLike.congr_fun hconj x
        simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1
        change Q (e x) = 0
        rw [← h1, hx, map_zero]
      · apply e.injective
        have h1 : e (P (e.symm y)) = Q (e (e.symm y)) := DFunLike.congr_fun hconj (e.symm y)
        rw [e.apply_symm_apply] at h1
        change e (P (e.symm y)) = e 0
        rw [h1, hy, map_zero]
    have hrange_map : P.range.map (e : _ →ₗ[ℂ] _) = Q.range := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe]
      refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨P (e.symm z), ⟨e.symm z, rfl⟩, ?_⟩⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨e x, ?_⟩
        have h1 := DFunLike.congr_fun hconj x
        simpa [comp_apply] using h1.symm
      · have h1 : e (P (e.symm z)) = Q (e (e.symm z)) := DFunLike.congr_fun hconj (e.symm z)
        rw [e.apply_symm_apply] at h1
        change e (P (e.symm z)) = y
        rw [h1, hz]
    have hker_equiv : P.ker ≃ₗ[ℂ] Q.ker :=
      (e.toLinearEquiv.submoduleMap P.ker).trans (LinearEquiv.ofEq _ _ hker_map)
    have hcoker_equiv :
        ((∀ i, X i) ⧸ P.range) ≃ₗ[ℂ]
          (((∀ i : Fin m, X i.castSucc) × X (Fin.last m)) ⧸ Q.range) :=
      Submodule.Quotient.equiv P.range Q.range e.toLinearEquiv hrange_map
    have hL_iff : IsLeftFredholm P ↔ IsLeftFredholm Q :=
      isLeftFredholm_iff_of_comp_eq e hconj
    have hnul_eq : P.nullity = Q.nullity := nullity_eq_of_ker_linearEquiv hker_equiv
    have hdef_eq : P.deficiency = Q.deficiency := deficiency_eq_of_coker_linearEquiv hcoker_equiv
    rw [isLeftWeyl_iff, hL_iff, hnul_eq, hdef_eq]
    exact h2

/-- Inclusion $\sigma_{rw}(T_n^d(A)) \subseteq \bigcup_{k=1}^n \sigma_{rw}(D_k)$. -/
theorem rightWeylSpectrum_subset_iUnion {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X) :
    rightWeylSpectrum (upperTriangularOp D A) ⊆
      ⋃ k : Fin n, rightWeylSpectrum (D k) := by
  intro μ hμ
  rw [rightWeylSpectrum_upperTriangularOp_eq] at hμ
  have hsub := leftWeylSpectrum_subset_iUnion
    (fun i ↦ (precomp ℂ (D (Fin.rev i)) :
      StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))))
    (dualUpperTriangularTuple A) hμ
  rw [Set.mem_iUnion] at hsub ⊢
  obtain ⟨i, hi⟩ := hsub
  refine ⟨Fin.rev i, ?_⟩
  rw [mem_leftWeylSpectrum_iff] at hi
  rw [mem_rightWeylSpectrum_iff, isRightWeyl_iff_isLeftWeyl_precomp]
  have hpre_shift :
      (precomp ℂ (shiftOp (D (Fin.rev i)) μ) :
        StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i))) =
        shiftOp (precomp ℂ (D (Fin.rev i))) μ := by
    ext f x; simp [shiftOp_apply]
  rwa [hpre_shift]

/-- If every diagonal operator $D_i \in \mathcal{B}(X_i)$ is Fredholm, then $T_n^d(A)$ is
Fredholm with $\mathrm{ind}(T_n^d(A)) = \sum_{i=1}^n \mathrm{ind}(D_i)$. -/
theorem isFredholm_upperTriangularOp_and_index_eq_sum {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (A : UpperTriangularTuple X)
    (hD : ∀ i : Fin n, (D i).IsFredholm) :
    (upperTriangularOp D A).IsFredholm ∧
      (upperTriangularOp D A).index = ∑ i : Fin n, (D i).index := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [isFredholm_iff_isLeftFredholm_and_isRightFredholm]
      have : Finite (∀ i : Fin 0, X i) := Finite.of_subsingleton
      refine ⟨?_, ?_⟩
      · rw [isLeftFredholm_iff]
        exact ⟨inferInstance, isClosed_discrete _⟩
      · rw [isRightFredholm_iff]
        infer_instance
    · have : Subsingleton (∀ i : Fin 0, X i) := inferInstance
      simp [index_def, LinearMap.index_eq_finrank_sub, Module.finrank_zero_of_subsingleton]
  | succ m ih =>
    obtain ⟨hhead_fred, hhead_idx⟩ := ih (fun i : Fin m ↦ D i.castSucc)
      (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun i ↦ hD i.castSucc)
    obtain ⟨h2_fred, h2_idx⟩ := isFredholm_upperTriangular2_and_index
      (ContinuousLinearMap.pi fun i : Fin m ↦
        A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
      hhead_fred (hD (Fin.last m))
    let e := piFinSuccEquiv X
    have hconj := piFinSuccEquiv_comp_upperTriangularOp D A
    have hP_eq : upperTriangularOp D A =
        (e.symm.toContinuousLinearMap.comp
          (upperTriangular2
            (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
              (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)))
            (ContinuousLinearMap.pi fun i : Fin m ↦
              A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
            (D (Fin.last m)))).comp e.toContinuousLinearMap := by
      ext x
      have h1 := DFunLike.congr_fun hconj x
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1 ⊢
      rw [← h1, e.symm_apply_apply]
    have hP_fred : (upperTriangularOp D A).IsFredholm := by
      rw [hP_eq]
      exact e.symm.isFredholm.comp (h2_fred.comp e.isFredholm)
    refine ⟨hP_fred, ?_⟩
    have hc1 := (e.symm.isFredholm.comp h2_fred).index_comp e.isFredholm
    have hc2 := e.symm.isFredholm.index_comp h2_fred
    have hP_idx : (upperTriangularOp D A).index =
        (upperTriangular2
          (upperTriangularOp (fun i : Fin m ↦ D i.castSucc)
            (fun i j hij ↦ A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)))
          (ContinuousLinearMap.pi fun i : Fin m ↦
            A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
          (D (Fin.last m))).index := by
      conv_lhs => rw [hP_eq]
      rw [ContinuousLinearMap.index_def, hc1, hc2, ← ContinuousLinearMap.index_def,
        ← ContinuousLinearMap.index_def, ← ContinuousLinearMap.index_def,
        e.symm.index_eq_zero, e.index_eq_zero]
      linarith
    rw [hP_idx, h2_idx, hhead_idx, Fin.sum_univ_castSucc]

end InductiveSpectralInclusions

end Papers.arxiv_2108_12310
