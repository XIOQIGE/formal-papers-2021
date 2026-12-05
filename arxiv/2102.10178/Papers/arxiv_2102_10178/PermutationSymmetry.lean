module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10178.GaussianSK

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2102_10178.CavityRemovalTwoPt
import Papers.arxiv_2102_10178.PolyBounds

/-!
# Site-Permutation Symmetry and Summed Mixed-Moment Cavity Removal

Site-permutation invariance of `skStdMeasure` and finite-volume Sherrington–Kirkpatrick (SK)
Gibbs observables under standard Lean axioms, together with the summed mixed-moment cavity
removal $L^2$ estimate (`eq:app2`) at high temperature $0 \le t < \log 2$.

## Main declarations

- **Permutation equivariance and Gaussian invariance**:
  `Papers.arxiv_2102_10178.skMag_perm_empty`,
  `Papers.arxiv_2102_10178.skTwoPt_perm_empty`,
  `Papers.arxiv_2102_10178.integral_skScaledMatrix_perm_eq`,
  `Papers.arxiv_2102_10178.skTwoPt_sq_integral_perm_eq`,
  `Papers.arxiv_2102_10178.skMag_mul_skTwoPt_avg_sq_integral_perm_eq`,
  `Papers.arxiv_2102_10178.skOneSubMagSq_sq_integral_perm_eq`.
- **Summed mixed-moment cavity removal (`eq:app2`)**:
  `Papers.arxiv_2102_10178.skMag_mul_skTwoPt_avg_sub_removed_sq_integral_le`.

## Source correspondence

In `main.tex`:
- Section 6 (`eq:app2` and site-permutation symmetry in mixed-moment and second-moment identities,
  lines 846–892): `integral_skScaledMatrix_perm_eq`, `skTwoPt_sq_integral_perm_eq`,
  `skMag_mul_skTwoPt_avg_sq_integral_perm_eq`, `skOneSubMagSq_sq_integral_perm_eq`,
  `skMag_mul_skTwoPt_avg_sub_removed_sq_integral_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section BasicHelpers

private noncomputable abbrev skUnif {N : ℕ} (t : ℝ) (w : SKBond N → ℝ) : Fin N → Fin N → ℝ :=
  skScaledMatrix (fun _ ↦ t) w

private lemma two_le_of_ne_ps {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 2 ≤ N :=
  Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)

private lemma int_pdb_sq {N : ℕ} (t : ℝ) {f : (Fin N → Fin N → ℝ) → ℝ}
    (hf : PolyDerivBounded f) : Integrable (fun w ↦ (f (skUnif t w)) ^ 2) (skStdMeasure N) :=
  integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t) hf.sq

private lemma sum_le_mul_of_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ s, f x ≤ M) {K : ℝ} (hK : (s.card : ℝ) ≤ K) : ∑ x ∈ s, f x ≤ K * M := by
  have hconst : ∑ _ ∈ s, M = (s.card : ℝ) * M := by simp
  exact (Finset.sum_le_sum h).trans (hconst.trans_le (mul_le_mul_of_nonneg_right hK hM))

end BasicHelpers

section PermutationInvariance

private lemma skBondOfNe_eq_iff {N : ℕ} {a b : Fin N} (hab : b ≠ a) (e : SKBond N) :
    skBondOfNe hab = e ↔ (a = e.1.1 ∧ b = e.1.2) ∨ (a = e.1.2 ∧ b = e.1.1) := by
  rw [skBondOfNe_def]; split_ifs with h
  · exact ⟨fun he ↦ Or.inl ⟨congrArg (fun x : SKBond N ↦ x.1.1) he,
        congrArg (fun x : SKBond N ↦ x.1.2) he⟩,
      fun h0 ↦ h0.elim (fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h1 h2))
        (fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ h) (lt_asymm e.2))⟩
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp h) hab
    exact ⟨fun he ↦ Or.inr ⟨congrArg (fun x : SKBond N ↦ x.1.2) he,
        congrArg (fun x : SKBond N ↦ x.1.1) he⟩,
      fun h0 ↦ h0.elim (fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ hba) (lt_asymm e.2))
        (fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext h2 h1))⟩

private def skBondPerm {N : ℕ} (π : Equiv.Perm (Fin N)) : SKBond N ≃ SKBond N where
  toFun e := skBondOfNe (π.injective.ne e.2.ne).symm
  invFun e := skBondOfNe (π.symm.injective.ne e.2.ne).symm
  left_inv e := by
    have h1 := (skBondOfNe_eq_iff (π.injective.ne e.2.ne).symm
      (skBondOfNe (π.injective.ne e.2.ne).symm)).mp rfl
    apply (skBondOfNe_eq_iff _ e).mpr
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨by rw [← ha, Equiv.symm_apply_apply], by rw [← hb, Equiv.symm_apply_apply]⟩
    · right; exact ⟨by rw [← hb, Equiv.symm_apply_apply], by rw [← ha, Equiv.symm_apply_apply]⟩
  right_inv e := by
    have h1 := (skBondOfNe_eq_iff (π.symm.injective.ne e.2.ne).symm
      (skBondOfNe (π.symm.injective.ne e.2.ne).symm)).mp rfl
    apply (skBondOfNe_eq_iff _ e).mpr
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨by rw [← ha, Equiv.apply_symm_apply], by rw [← hb, Equiv.apply_symm_apply]⟩
    · right; exact ⟨by rw [← hb, Equiv.apply_symm_apply], by rw [← ha, Equiv.apply_symm_apply]⟩

private lemma skBondPerm_skBondOfNe {N : ℕ} (π : Equiv.Perm (Fin N)) {a b : Fin N}
    (hba : b ≠ a) : skBondPerm π (skBondOfNe hba) = skBondOfNe (π.injective.ne hba) := by
  let e₀ := skBondOfNe hba
  have h0 := (skBondOfNe_eq_iff hba e₀).mp rfl
  have h1 := (skBondOfNe_eq_iff (π.injective.ne e₀.2.ne).symm (skBondPerm π e₀)).mp rfl
  refine ((skBondOfNe_eq_iff (π.injective.ne hba) (skBondPerm π e₀)).mpr ?_).symm
  rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]; exact h1
  · rw [ha, hb]; rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · exact Or.inr ⟨h1b, h1a⟩
    · exact Or.inl ⟨h1b, h1a⟩

private lemma skScaledMatrix_piCongrLeft {N : ℕ} (t : ℝ) (π : Equiv.Perm (Fin N))
    (w : SKBond N → ℝ) :
    skUnif t (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (skBondPerm π).symm w) =
      fun a b ↦ skUnif t w (π a) (π b) := by
  ext a b; by_cases hab : b = a
  · subst hab; simp [skScaledMatrix_diag]
  · have hpab : π b ≠ π a := π.injective.ne hab
    dsimp only [skUnif]
    rw [skScaledMatrix_def, skSymMatrix_skBondOfNe _ hab,
      skScaledMatrix_def, skSymMatrix_skBondOfNe _ hpab]
    congr 1; rw [← skBondPerm_skBondOfNe π hab]
    simpa only [Equiv.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) (skBondPerm π).symm
        w (skBondPerm π (skBondOfNe hab))

private lemma skReducedHam_empty_eq_half {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (hdiag : ∀ a, g a a = 0) (h : ℝ) (σ : Fin N → Bool) :
    skReducedHam g h ∅ ∅ σ =
      (1 / 2 : ℝ) * (∑ a : Fin N, ∑ b : Fin N, g a b * isingSpin (σ a) * isingSpin (σ b)) +
        ∑ a : Fin N, h * isingSpin (σ a) := by
  have hsplit :
      (∑ a : Fin N, ∑ b : Fin N, g a b * isingSpin (σ a) * isingSpin (σ b)) =
      (∑ a : Fin N, ∑ b : Fin N, if a < b then g a b * isingSpin (σ a) * isingSpin (σ b) else 0) +
      (∑ a : Fin N, ∑ b : Fin N,
        if b < a then g a b * isingSpin (σ a) * isingSpin (σ b) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, not_lt.mpr hab.le]
    · simp [hdiag a]
    · simp [hba, not_lt.mpr hba.le]
  have hgt :
      (∑ a : Fin N, ∑ b : Fin N,
        if b < a then g a b * isingSpin (σ a) * isingSpin (σ b) else 0) =
      ∑ a : Fin N, ∑ b : Fin N,
        if a < b then g a b * isingSpin (σ a) * isingSpin (σ b) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with hba
    · rw [hsym b a]; ring
    · rfl
  rw [skReducedHam_def, hsplit, hgt]
  simp only [Finset.union_empty, Finset.notMem_empty, not_false_eq_true, and_true,
    ↓reduceIte, Finset.sum_empty, add_zero]
  ring

private lemma skReducedHam_perm_empty {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (hdiag : ∀ a, g a a = 0)
    (π : Equiv.Perm (Fin N)) (h : ℝ) (σ : Fin N → Bool) :
    skReducedHam (fun a b ↦ g (π a) (π b)) h ∅ ∅ σ = skReducedHam g h ∅ ∅ (σ ∘ π.symm) := by
  rw [skReducedHam_empty_eq_half (fun a b ↦ hsym (π a) (π b)) (fun a ↦ hdiag (π a)),
    skReducedHam_empty_eq_half hsym hdiag]
  have hq : (∑ a : Fin N, ∑ b : Fin N, g (π a) (π b) * isingSpin (σ a) * isingSpin (σ b)) =
      ∑ a : Fin N, ∑ b : Fin N, g a b * isingSpin ((σ ∘ π.symm) a) * isingSpin ((σ ∘ π.symm) b) :=
    Fintype.sum_equiv π _ _ fun a ↦ Fintype.sum_equiv π _ _ fun b ↦ by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hl : (∑ a : Fin N, h * isingSpin (σ a)) =
      ∑ a : Fin N, h * isingSpin ((σ ∘ π.symm) a) :=
    Fintype.sum_equiv π _ _ fun a ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [hq, hl]

private lemma skExpect_perm_empty {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (hdiag : ∀ a, g a a = 0)
    (π : Equiv.Perm (Fin N)) (h : ℝ) (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) :
    skExpect (fun a b ↦ g (π a) (π b)) h ∅ ∅ τ f =
      skExpect g h ∅ ∅ τ (fun σ ↦ f (σ ∘ π)) := by
  let eσ : (Fin N → Bool) ≃ (Fin N → Bool) :=
    ⟨(· ∘ π.symm), (· ∘ π), fun σ ↦ by ext a; simp, fun σ ↦ by ext a; simp⟩
  have hwt (σ : Fin N → Bool) :
      skWeight (fun a b ↦ g (π a) (π b)) h ∅ ∅ σ = skWeight g h ∅ ∅ (eσ σ) := by
    simp only [skWeight_def, skReducedHam_perm_empty hsym hdiag π h σ]; rfl
  have hp : skPartition (fun a b ↦ g (π a) (π b)) h ∅ ∅ τ = skPartition g h ∅ ∅ τ := by
    simp only [skPartition_def, skConfigSet_empty]; exact Fintype.sum_equiv eσ _ _ fun σ ↦ hwt σ
  have hnum :
      (∑ σ ∈ skConfigSet (∅ : Finset (Fin N)) ∅ τ,
        skWeight (fun a b ↦ g (π a) (π b)) h ∅ ∅ σ * f σ) =
      ∑ σ ∈ skConfigSet (∅ : Finset (Fin N)) ∅ τ, skWeight g h ∅ ∅ σ * f (σ ∘ π) := by
    simp only [skConfigSet_empty]; refine Fintype.sum_equiv eσ _ _ fun σ ↦ ?_
    rw [hwt σ]; congr 2; ext a; simp [eσ]
  simp only [skExpect_def, hp, hnum]

/-- Equivariance of unconditioned SK magnetizations under a site permutation `π` of a symmetric
zero-diagonal coupling matrix `g`. -/
theorem skMag_perm_empty {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (hdiag : ∀ a, g a a = 0)
    (π : Equiv.Perm (Fin N)) (h : ℝ) (τ : Fin N → Bool) (i : Fin N) :
    skMag (fun a b ↦ g (π a) (π b)) h ∅ ∅ τ i = skMag g h ∅ ∅ τ (π i) := by
  simpa only [skMag_def, Function.comp_apply] using
    skExpect_perm_empty hsym hdiag π h τ fun σ ↦ isingSpin (σ i)

/-- Equivariance of unconditioned SK two-point correlations under a site permutation `π` of a
symmetric zero-diagonal coupling matrix `g`. -/
theorem skTwoPt_perm_empty {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (hdiag : ∀ a, g a a = 0)
    (π : Equiv.Perm (Fin N)) (h : ℝ) (τ : Fin N → Bool) (i j : Fin N) :
    skTwoPt (fun a b ↦ g (π a) (π b)) h ∅ ∅ τ i j = skTwoPt g h ∅ ∅ τ (π i) (π j) := by
  simp only [skTwoPt_def, skMag_perm_empty hsym hdiag π h τ]; congr 1
  simpa only [Function.comp_apply] using
    skExpect_perm_empty hsym hdiag π h τ fun σ ↦ isingSpin (σ i) * isingSpin (σ j)

/-- Site-permutation invariance of expectations under `skStdMeasure N` for observables of the
uniformly scaled SK coupling matrix `skScaledMatrix (fun _ ↦ t) w`. -/
theorem integral_skScaledMatrix_perm_eq {N : ℕ} (t : ℝ) (π : Equiv.Perm (Fin N))
    (F : (Fin N → Fin N → ℝ) → ℝ) :
    ∫ w, F (fun a b ↦ skScaledMatrix (fun _ ↦ t) w (π a) (π b)) ∂skStdMeasure N =
      ∫ w, F (skScaledMatrix (fun _ ↦ t) w) ∂skStdMeasure N := by
  have hmp := measurePreserving_piCongrLeft (fun _ : SKBond N ↦ gaussianReal 0 1)
    (skBondPerm π).symm
  calc ∫ w, F (fun a b ↦ skUnif t w (π a) (π b)) ∂skStdMeasure N
      = ∫ w, F (skUnif t (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
          (skBondPerm π).symm w)) ∂skStdMeasure N :=
          integral_congr_ae
            (ae_of_all _ fun w ↦ congrArg F (skScaledMatrix_piCongrLeft t π w).symm)
    _ = ∫ w, F (skUnif t w) ∂skStdMeasure N := by
          simpa only [skStdMeasure_def] using hmp.integral_comp' (fun w ↦ F (skUnif t w))

/-- Permutation invariance of the second moment $\mathbb{E}[m_{ij}^2]$ over distinct site
pairs `i ≠ j` and `r ≠ l`. -/
theorem skTwoPt_sq_integral_perm_eq {N : ℕ} (t h : ℝ) (τ : Fin N → Bool)
    {i j r l : Fin N} (hij : i ≠ j) (hrl : r ≠ l) :
    ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N =
      ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ r l) ^ 2 ∂skStdMeasure N := by
  let σ₁ : Equiv.Perm (Fin N) := Equiv.swap r i
  let π : Equiv.Perm (Fin N) := σ₁.trans (Equiv.swap (σ₁ l) j)
  have hπr : π r = i := by
    have hne1 : σ₁ l ≠ i := by
      rw [← show σ₁ r = i from Equiv.swap_apply_left r i]; exact σ₁.injective.ne hrl.symm
    change Equiv.swap (σ₁ l) j (σ₁ r) = i
    rw [Equiv.swap_apply_left r i, Equiv.swap_apply_of_ne_of_ne hne1.symm hij]
  have hπl : π l = j := by
    change Equiv.swap (σ₁ l) j (σ₁ l) = j; exact Equiv.swap_apply_left (σ₁ l) j
  rw [← integral_skScaledMatrix_perm_eq t π (fun g ↦ (skTwoPt g h ∅ ∅ τ r l) ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  rw [skTwoPt_perm_empty (skScaledMatrix_symm _ w) (skScaledMatrix_diag _ w) π h τ r l, hπr, hπl]

/-- Permutation invariance of the mixed-moment average
$\mathbb{E}[(N^{-1}\sum_{l \ne i, k} m_l m_{lk})^2]$ across sites $k \ne i$ and $j \ne i$. -/
theorem skMag_mul_skTwoPt_avg_sq_integral_perm_eq {N : ℕ} (t h : ℝ) (τ : Fin N → Bool)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) :
    ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ (Finset.univ.erase i).erase k,
        skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ l *
          skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ l k) ^ 2 ∂skStdMeasure N =
      ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ (Finset.univ.erase i).erase j,
        skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ l *
          skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ l j) ^ 2 ∂skStdMeasure N := by
  let π : Equiv.Perm (Fin N) := Equiv.swap j k
  have hπi : π i = i := Equiv.swap_apply_of_ne_of_ne hij hik
  have hπj : π j = k := Equiv.swap_apply_left j k
  rw [← integral_skScaledMatrix_perm_eq t π (fun g ↦ ((N : ℝ)⁻¹ *
    ∑ l ∈ (Finset.univ.erase i).erase j, skMag g h ∅ ∅ τ l * skTwoPt g h ∅ ∅ τ l j) ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  have hsum :
      (∑ l ∈ (Finset.univ.erase i).erase j,
        skMag (fun a b ↦ skUnif t w (π a) (π b)) h ∅ ∅ τ l *
          skTwoPt (fun a b ↦ skUnif t w (π a) (π b)) h ∅ ∅ τ l j) =
      ∑ l ∈ (Finset.univ.erase i).erase k,
        skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ ∅ τ l k := by
    refine Finset.sum_bij (fun l _ ↦ π l) (fun l hl ↦ ?_) (fun _ _ _ _ h1 ↦ π.injective h1)
      (fun l' hl' ↦ ⟨π.symm l', ?_, Equiv.apply_symm_apply π l'⟩) (fun l _ ↦ ?_)
    · rw [Finset.mem_erase, Finset.mem_erase] at hl ⊢
      exact ⟨fun he ↦ hl.1 (π.injective (he.trans hπj.symm)),
        fun he ↦ hl.2.1 (π.injective (he.trans hπi.symm)), Finset.mem_univ _⟩
    · rw [Finset.mem_erase, Finset.mem_erase] at hl' ⊢
      exact ⟨fun he ↦ hl'.1 (by rw [← hπj, ← he, Equiv.apply_symm_apply]),
        fun he ↦ hl'.2.1 (by rw [← hπi, ← he, Equiv.apply_symm_apply]), Finset.mem_univ _⟩
    · rw [skMag_perm_empty (skScaledMatrix_symm _ w) (skScaledMatrix_diag _ w) π h τ l,
        skTwoPt_perm_empty (skScaledMatrix_symm _ w) (skScaledMatrix_diag _ w) π h τ l j, hπj]
  dsimp only [skUnif] at hsum; rw [hsum]

/-- Permutation invariance of $\mathbb{E}[(1 - m_i^2)^2]$ across sites `i` and `j`. -/
theorem skOneSubMagSq_sq_integral_perm_eq {N : ℕ} (t h : ℝ) (τ : Fin N → Bool) (i j : Fin N) :
    ∫ w, (1 - skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i ^ 2) ^ 2 ∂skStdMeasure N =
      ∫ w, (1 - skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j ^ 2) ^ 2 ∂skStdMeasure N := by
  let π : Equiv.Perm (Fin N) := Equiv.swap j i
  rw [← integral_skScaledMatrix_perm_eq t π (fun g ↦ (1 - skMag g h ∅ ∅ τ j ^ 2) ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [skMag_perm_empty (skScaledMatrix_symm _ w) (skScaledMatrix_diag _ w) π h τ j,
    Equiv.swap_apply_left j i]

end PermutationInvariance

section SummedCavityRemoval

/-- Summed mixed-moment cavity removal $L^2$ bound: for $0 \le t < \log 2$ and distinct $i \ne j$,
$$\mathbb{E}\Bigl[\Bigl(\frac{1}{N} \sum_{l \neq i, j} \bigl(m_l m_{lj} -
  m_l^{(i)} m_{lj}^{(i)}\bigr)\Bigr)^2\Bigr] \le \frac{C}{N^{1 + \varepsilon/2}}.$$ -/
theorem skMag_mul_skTwoPt_avg_sub_removed_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ (Finset.univ.erase i).erase j,
          (skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ l *
              skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ l j -
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l *
              skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l j)) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := skMag_mul_skTwoPt_sub_removed_sq_integral_le ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun N h τ i j hij ↦ ?_⟩
  have hN2 := two_le_of_ne_ps hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let S : Finset (Fin N) := (Finset.univ.erase i).erase j
  let d (l : Fin N) (w : SKBond N → ℝ) : ℝ :=
    skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ ∅ τ l j -
      skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j
  have hd_pdb (l : Fin N) :
      PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦
        skMag g h ∅ ∅ τ l * skTwoPt g h ∅ ∅ τ l j -
          skMag g h ∅ {i} τ l * skTwoPt g h ∅ {i} τ l j) :=
    ((polyDerivBounded_skMag h ∅ ∅ τ l).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ l j)).sub
      ((polyDerivBounded_skMag h ∅ {i} τ l).mul (polyDerivBounded_skTwoPt h ∅ {i} τ l j))
  have him := integral_mono
    (int_pdb_sq t ((polyDerivBounded_sum S fun l _ ↦ hd_pdb l).smul (N : ℝ)⁻¹))
    ((integrable_finsetSum S fun l _ ↦ int_pdb_sq t (hd_pdb l)).const_mul
      ((N : ℝ)⁻¹ ^ 2 * (S.card : ℝ))) fun w ↦ by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
  rw [integral_const_mul, integral_finsetSum S fun l _ ↦ int_pdb_sq t (hd_pdb l)] at him
  have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hsum_bd : (∑ l ∈ S, ∫ w, (d l w) ^ 2 ∂skStdMeasure N) ≤
      (N : ℝ) * (C / (N : ℝ) ^ (1 + ε / 2)) :=
    sum_le_mul_of_le S _ (by positivity) (fun l hl ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      dsimp only [d, skUnif]
      simpa only [Finset.insert_empty] using hbdC N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅
        hl.2.1.symm hij hl.1 (Finset.notMem_empty i) (Finset.notMem_empty l)
        (Finset.notMem_empty j) τ) hcard
  have hcoeff : (N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) * (N : ℝ) ≤ 1 := by
    calc (N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) * (N : ℝ)
        ≤ (N : ℝ)⁻¹ ^ 2 * (N : ℝ) * (N : ℝ) := by gcongr
      _ = 1 := by field_simp [hNpos.ne']
  calc ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ S, d l w) ^ 2 ∂skStdMeasure N
      ≤ (N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) * ∑ l ∈ S, ∫ w, (d l w) ^ 2 ∂skStdMeasure N := him
    _ ≤ (N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) * ((N : ℝ) * (C / (N : ℝ) ^ (1 + ε / 2))) := by gcongr
    _ = ((N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) * (N : ℝ)) * (C / (N : ℝ) ^ (1 + ε / 2)) := by ring
    _ ≤ 1 * (C / (N : ℝ) ^ (1 + ε / 2)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = C / (N : ℝ) ^ (1 + ε / 2) := one_mul _

end SummedCavityRemoval

end Papers.arxiv_2102_10178
