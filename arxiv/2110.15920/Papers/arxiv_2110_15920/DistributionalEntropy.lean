module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_15920.ContinuousBalanceLaw

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distributional Entropy Admissibility and Continuous Balance Witnesses (`arXiv:2110.15920v2`)

Distributional entropy admissibility inequality, classical-to-distributional implication,
pointwise recovery, box integral entropy inequality, and non-vacuity/sharpness witnesses for
Section 3.1 of Waruszewski et al. (`arXiv:2110.15920v2`, `blesdg.tex`, ll. 529–552).

## Main declarations

- `Papers.arxiv_2110_15920`: `IsDistributionalEntropyAdmissible`,
  `isDistributionalEntropyAdmissible_of_classical`,
  `pointwise_ineq_of_isDistributionalEntropyAdmissible`, `integral_entropy_inequality_box`,
  `integral_entropy_inequality_box_of_admissible`, `witness_joint_nonvacuity`,
  `strict_dissipation_admissible_witness`, `not_isEntropyFluxCompatibleAt_witness_neg`.

## Source correspondence (`blesdg.tex`, ll. 529–552)

- Eqs. (14)–(15) (Sec. 3.1): `IsDistributionalEntropyAdmissible`,
  `isDistributionalEntropyAdmissible_of_classical`,
  `pointwise_ineq_of_isDistributionalEntropyAdmissible`, `integral_entropy_inequality_box`,
  `integral_entropy_inequality_box_of_admissible`.
-/

@[expose] public section

namespace Papers.arxiv_2110_15920

open MeasureTheory Set Filter Topology
open scoped Matrix

noncomputable section

section IntegralAndDistributional

private lemma ae_mem_interior_diff_of_countable {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {s : Set (Fin (n + 1) → ℝ)} (hs : s.Countable) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s := by
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      x ∈ Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Ioo (a i) (b i) := by
    have h_ae :
        (Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Ioo (a i) (b i)) =ᵐ[volume] Set.Icc a b :=
      Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
    rw [Measure.restrict_congr_set h_ae.symm]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  filter_upwards [h1, ae_restrict_of_ae (hs.ae_notMem volume)] with x hx1 hx2 using ⟨hx1, hx2⟩

/-- Distributional entropy admissibility on a space-time
domain `D`: for every nonnegative compactly supported `C^1` test function `ψ` supported in `D`,
`-∫∫ η ∂_t ψ - ∑ j, ∫∫ ζ_j ∂_{x_j} ψ ≤ ∫∫ P ψ`. -/
def IsDistributionalEntropyAdmissible {d nc : ℕ}
    (η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ) (ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ)
    (P : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ) (q : (Fin d → ℝ) → ℝ → Fin nc → ℝ)
    (D : Set ((Fin d → ℝ) × ℝ)) : Prop :=
  ∀ ψ : (Fin d → ℝ) → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) →
    HasCompactSupport (Function.uncurry ψ) → tsupport (Function.uncurry ψ) ⊆ D →
    (∀ x t, 0 ≤ ψ x t) →
    -(∫ p : (Fin d → ℝ) × ℝ, η (q p.1 p.2) p.1 * deriv (fun τ ↦ ψ p.1 τ) p.2) -
      ∑ j : Fin d, ∫ p : (Fin d → ℝ) × ℝ,
        ζ j (q p.1 p.2) p.1 * fderiv ℝ (fun y ↦ ψ y p.2) p.1 (Pi.single j 1) ≤
      ∫ p : (Fin d → ℝ) × ℝ, P (q p.1 p.2) p.1 * ψ p.1 p.2

/-- Definitional unfolding of `IsDistributionalEntropyAdmissible`. -/
@[grind =]
theorem isDistributionalEntropyAdmissible_iff {d nc : ℕ}
    {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
    {P : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ}
    {D : Set ((Fin d → ℝ) × ℝ)} :
    IsDistributionalEntropyAdmissible η ζ P q D ↔
      ∀ ψ : (Fin d → ℝ) → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) →
        HasCompactSupport (Function.uncurry ψ) → tsupport (Function.uncurry ψ) ⊆ D →
        (∀ x t, 0 ≤ ψ x t) →
        -(∫ p : (Fin d → ℝ) × ℝ, η (q p.1 p.2) p.1 * deriv (fun τ ↦ ψ p.1 τ) p.2) -
          ∑ j : Fin d, ∫ p : (Fin d → ℝ) × ℝ,
            ζ j (q p.1 p.2) p.1 * fderiv ℝ (fun y ↦ ψ y p.2) p.1 (Pi.single j 1) ≤
          ∫ p : (Fin d → ℝ) × ℝ, P (q p.1 p.2) p.1 * ψ p.1 p.2 := Iff.rfl

private lemma contDiff_mul_of_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D) {f g : E → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (hg : ContDiff ℝ 1 g) (hsupp : tsupport g ⊆ D) : ContDiff ℝ 1 (fun p ↦ f p * g p) := by
  rw [contDiff_iff_contDiffAt]; intro p; by_cases hp : p ∈ D
  · exact (hf.contDiffAt (hD.mem_nhds hp)).mul hg.contDiffAt
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun hm ↦ hp (hsupp hm)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private lemma continuous_mul_of_continuousOn {E : Type*} [TopologicalSpace E]
    {D : Set E} (hD : IsOpen D) {f g : E → ℝ} (hf : ContinuousOn f D)
    (hg : Continuous g) (hsupp : tsupport g ⊆ D) : Continuous (fun p ↦ f p * g p) := by
  rw [continuous_iff_continuousAt]; intro p; by_cases hp : p ∈ D
  · exact (hf.continuousAt (hD.mem_nhds hp)).mul hg.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds fun hm ↦ hp (hsupp hm)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private lemma deriv_snd_prod_eq_fderiv {d : ℕ} {F : (Fin d → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (p : (Fin d → ℝ) × ℝ) :
    deriv (fun τ ↦ F (p.1, τ)) p.2 = fderiv ℝ F p (0, 1) :=
  ((hF.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private lemma fderiv_fst_prod_eq_fderiv {d : ℕ} {F : (Fin d → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (p : (Fin d → ℝ) × ℝ) (j : Fin d) :
    fderiv ℝ (fun y ↦ F (y, p.2)) p.1 (Pi.single j 1) = fderiv ℝ F p (Pi.single j 1, 0) := by
  have h2 := HasFDerivAt.comp (f := fun y : Fin d → ℝ ↦ (y, p.2)) (g := F) p.1
    (hF.differentiable one_ne_zero p).hasFDerivAt
    ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  simpa [Function.comp_def] using
    congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) h2.fderiv

private lemma eqOn_deriv_snd_fderivWithin {d : ℕ} {D : Set ((Fin d → ℝ) × ℝ)} (hD : IsOpen D)
    {f : (Fin d → ℝ) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    Set.EqOn (fun p ↦ deriv (fun τ ↦ f (p.1, τ)) p.2)
      (fun p ↦ fderivWithin ℝ f D p (0, 1)) D := fun p hp ↦ by
  have hd := ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hid : HasDerivAt (fun τ : ℝ ↦ τ) 1 p.2 := hasDerivAt_id p.2
  have hd' := (hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk hid)).deriv
  dsimp only [Function.comp_def] at hd'
  dsimp only
  rw [hd', fderivWithin_of_isOpen hD hp]

private lemma eqOn_fderiv_fst_fderivWithin {d : ℕ} {D : Set ((Fin d → ℝ) × ℝ)} (hD : IsOpen D)
    {f : (Fin d → ℝ) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) (j : Fin d) :
    Set.EqOn (fun p ↦ fderiv ℝ (fun y ↦ f (y, p.2)) p.1 (Pi.single j 1))
      (fun p ↦ fderivWithin ℝ f D p (Pi.single j 1, 0)) D := fun p hp ↦ by
  have hd := ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := HasFDerivAt.comp (f := fun y : Fin d → ℝ ↦ (y, p.2)) (g := f) p.1 hd
    ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  have hfeq := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) h2.fderiv
  simpa [Function.comp_def, fderivWithin_of_isOpen hD hp] using hfeq

private lemma tsupport_fderiv_apply_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (v : E) : tsupport (fun p : E ↦ fderiv ℝ F p v) ⊆ tsupport F := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport F)
  by_contra hnot; exact hp (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ hnot]; simp)

private lemma hasCompactSupport_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hsupp : HasCompactSupport F) (v : E) :
    HasCompactSupport (fun p : E ↦ fderiv ℝ F p v) :=
  HasCompactSupport.of_support_subset_isCompact hsupp
    (subset_closure.trans (tsupport_fderiv_apply_subset v))

private lemma integral_deriv_snd_prod_eq_zero {d : ℕ} {F : (Fin d → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) :
    ∫ p : (Fin d → ℝ) × ℝ, deriv (fun τ ↦ F (p.1, τ)) p.2 = 0 := by
  have hcont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ deriv (fun τ ↦ F (p.1, τ)) p.2) := by
    simp_rw [deriv_snd_prod_eq_fderiv hF]
    exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ deriv (fun τ ↦ F (p.1, τ)) p.2) := by
    simp_rw [deriv_snd_prod_eq_fderiv hF] at hcont ⊢
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_fderiv_apply hsupp (0, 1))
  change ∫ p : (Fin d → ℝ) × ℝ, deriv (fun τ ↦ F (p.1, τ)) p.2 ∂(volume.prod volume) = 0
  rw [integral_prod _ hint]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  obtain ⟨R, hR, hbd⟩ := hsupp.isBounded.exists_pos_norm_lt
  have hnot : ∀ c : ℝ, R ≤ |c| → (x, c) ∉ tsupport F := fun c hc hm ↦ by
    have hlt := hbd (x, c) hm
    have hle : |c| ≤ ‖(x, c)‖ := by simp [Real.norm_eq_abs, Prod.norm_def]
    linarith
  have hFx_cd : ContDiff ℝ 1 (fun τ ↦ F (x, τ)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hFx_supp : HasCompactSupport (fun τ ↦ F (x, τ)) :=
    HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
      fun τ hτ ↦ ⟨(x, τ), subset_tsupport F hτ, rfl⟩
  have hint_t : Integrable (fun τ ↦ deriv (fun s ↦ F (x, s)) τ) :=
    (hFx_cd.continuous_deriv le_rfl).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hFx_supp fun τ hτ ↦ by
        by_contra hn; exact hτ (by simp [deriv_of_notMem_tsupport hn]))
  have hset : ∫ τ : ℝ, deriv (fun s ↦ F (x, s)) τ = ∫ τ in (-R)..R, deriv (fun s ↦ F (x, s)) τ := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro τ hτ
    have hc : R ≤ |τ| := by
      rcases le_or_gt τ (-R) with h1 | h1
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have : R < τ := by by_contra hle; exact hτ ⟨h1, not_lt.mp hle⟩
        rw [abs_of_pos (by linarith)]; linarith
    rw [deriv_snd_prod_eq_fderiv hF (x, τ), fderiv_of_notMem_tsupport ℝ (hnot τ hc)]; simp
  rw [hset, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ (hFx_cd.differentiable one_ne_zero τ).hasDerivAt) hint_t.intervalIntegrable]
  simp [image_eq_zero_of_notMem_tsupport (hnot R (by rw [abs_of_pos hR])),
    image_eq_zero_of_notMem_tsupport (hnot (-R) (by rw [abs_neg, abs_of_pos hR]))]

private lemma integral_fderiv_fst_prod_eq_zero {d : ℕ} {F : (Fin d → ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) (j : Fin d) :
    ∫ p : (Fin d → ℝ) × ℝ, fderiv ℝ (fun y ↦ F (y, p.2)) p.1 (Pi.single j 1) = 0 := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    have hcont : Continuous (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
        fderiv ℝ (fun y ↦ F (y, p.2)) p.1 (Pi.single j 1)) := by
      simp_rw [fderiv_fst_prod_eq_fderiv hF _ j]
      exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
        fderiv ℝ (fun y ↦ F (y, p.2)) p.1 (Pi.single j 1)) := by
      simp_rw [fderiv_fst_prod_eq_fderiv hF _ j] at hcont ⊢
      exact hcont.integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hsupp (Pi.single j 1, 0))
    change ∫ p : (Fin (n + 1) → ℝ) × ℝ,
      fderiv ℝ (fun y ↦ F (y, p.2)) p.1 (Pi.single j 1) ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun τ ↦ ?_); dsimp only
    obtain ⟨R, hR, hbd⟩ := hsupp.isBounded.exists_pos_norm_lt
    have hnot_x : ∀ y : Fin (n + 1) → ℝ, R ≤ ‖y‖ → (y, τ) ∉ tsupport F := fun y hy hm ↦ by
      have hlt := hbd (y, τ) hm; have hle : ‖y‖ ≤ ‖(y, τ)‖ := by simp [Prod.norm_def]
      linarith
    let a : Fin (n + 1) → ℝ := fun _ ↦ -R
    let b : Fin (n + 1) → ℝ := fun _ ↦ R
    let G : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun k y ↦ if k = j then F (y, τ) else 0
    have hFτ_cd : ContDiff ℝ 1 (fun y ↦ F (y, τ)) := hF.comp (contDiff_id.prodMk contDiff_const)
    have hG_cd : ∀ k, ContDiff ℝ 1 (G k) := fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [G] using hFτ_cd
      · simpa [G, hk] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin (n + 1) → ℝ ↦ (0 : ℝ))
    have hG_sum : ∀ y : Fin (n + 1) → ℝ, (∑ k : Fin (n + 1), fderiv ℝ (G k) y (Pi.single k 1)) =
        fderiv ℝ (fun z ↦ F (z, τ)) y (Pi.single j 1) := fun y ↦ by
      have ht : ∀ k : Fin (n + 1), fderiv ℝ (G k) y (Pi.single k 1) =
          if k = j then fderiv ℝ (fun z ↦ F (z, τ)) y (Pi.single j 1) else 0 := fun k ↦ by
        by_cases hk : k = j <;> simp [G, hk]
      simp [ht]
    have hint_x : Integrable (fun y ↦ fderiv ℝ (fun z ↦ F (z, τ)) y (Pi.single j 1)) :=
      ((hFτ_cd.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
          fun y hy ↦ by
            by_contra hn; have hfn : (y, τ) ∉ tsupport F := fun hm ↦ hn ⟨(y, τ), hm, rfl⟩
            exact hy (by dsimp only; rw [fderiv_fst_prod_eq_fderiv hF (y, τ) j,
              fderiv_of_notMem_tsupport ℝ hfn]; simp))
    have hzero_out : ∀ y ∉ Set.Icc a b,
        fderiv ℝ (fun z ↦ F (z, τ)) y (Pi.single j 1) = 0 := fun y hy ↦ by
      have hge : R ≤ ‖y‖ := le_of_not_gt fun hlt ↦ hy ⟨fun k ↦
        (abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm y k) hlt)).1.le, fun k ↦
        (abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm y k) hlt)).2.le⟩
      rw [fderiv_fst_prod_eq_fderiv hF (y, τ) j, fderiv_of_notMem_tsupport ℝ (hnot_x y hge)]; simp
    have hface_zero : ∀ (k : Fin (n + 1)) (c : ℝ), |c| = R → ∀ z : Fin n → ℝ,
        G k (k.insertNth (α := fun _ ↦ ℝ) c z) = 0 := fun k c hc z ↦ by
      by_cases hk : k = j
      · subst hk
        have h := norm_le_pi_norm (k.insertNth (α := fun _ ↦ ℝ) c z) k
        have hge : R ≤ ‖k.insertNth (α := fun _ ↦ ℝ) c z‖ := by
          simpa [Fin.insertNth_apply_same, Real.norm_eq_abs, hc] using h
        simp [G, image_eq_zero_of_notMem_tsupport (hnot_x _ hge)]
      · simp [G, hk]
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
      a b (fun _ ↦ by linarith) G (fun k y ↦ fderiv ℝ (G k) y) ∅ countable_empty
      (fun k ↦ (hG_cd k).continuous.continuousOn)
      (fun y _ k ↦ ((hG_cd k).differentiable one_ne_zero y).hasFDerivAt)
      (by simp_rw [hG_sum]; exact hint_x.integrableOn)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    simp_rw [← hG_sum]; rw [hdiv]
    simp [a, b, hface_zero _ R (abs_of_pos hR), hface_zero _ (-R) (by rw [abs_neg, abs_of_pos hR])]

private lemma integral_fderiv_dir_mul_eq_neg {d : ℕ}
    {D : Set ((Fin d → ℝ) × ℝ)} (hD : IsOpen D) {f ψ : (Fin d → ℝ) × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f D) (hψ : ContDiff ℝ 1 ψ)
    (hsupp : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ D) (v : (Fin d → ℝ) × ℝ)
    (hdir : ∀ F : (Fin d → ℝ) × ℝ → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      ∫ p : (Fin d → ℝ) × ℝ, fderiv ℝ F p v = 0) :
    Integrable (fun p : (Fin d → ℝ) × ℝ ↦ fderivWithin ℝ f D p v * ψ p) ∧
    -(∫ p : (Fin d → ℝ) × ℝ, f p * fderiv ℝ ψ p v) =
      ∫ p : (Fin d → ℝ) × ℝ, fderivWithin ℝ f D p v * ψ p := by
  let F : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ f p * ψ p
  have hF_cd : ContDiff ℝ 1 F := contDiff_mul_of_open hD hf hψ hsub
  have hF_supp : HasCompactSupport F := hsupp.mul_left
  have hF_zero := hdir F hF_cd hF_supp
  have hleib : ∀ p : (Fin d → ℝ) × ℝ,
      fderiv ℝ F p v = fderivWithin ℝ f D p v * ψ p + f p * fderiv ℝ ψ p v := fun p ↦ by
    by_cases hp : p ∈ D
    · have hf1 : HasFDerivAt f (fderivWithin ℝ f D p) p := by
        rw [fderivWithin_of_isOpen hD hp]
        exact ((hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
      have hmul : HasFDerivAt F (f p • fderiv ℝ ψ p + ψ p • fderivWithin ℝ f D p) p :=
        hf1.mul (hψ.differentiable one_ne_zero p).hasFDerivAt
      rw [hmul.fderiv]; simp [mul_comm, add_comm]
    · have hp_not : p ∉ tsupport ψ := fun hm ↦ hp (hsub hm)
      have hFnot : p ∉ tsupport F := fun hm ↦
        hp_not (tsupport_mul_subset_right (f := f) (g := ψ) hm)
      simp [image_eq_zero_of_notMem_tsupport hp_not, fderiv_of_notMem_tsupport ℝ hp_not,
        fderiv_of_notMem_tsupport ℝ hFnot]
  have hint_fψ : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ f p * fderiv ℝ ψ p v) :=
    (continuous_mul_of_continuousOn hD hf.continuousOn
      ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((tsupport_fderiv_apply_subset v).trans hsub)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp v).mul_left
  have hint_dfψ : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ fderivWithin ℝ f D p v * ψ p) := by
    have heq : (fun p : (Fin d → ℝ) × ℝ ↦ fderivWithin ℝ f D p v * ψ p) =
        fun p ↦ fderiv ℝ F p v - f p * fderiv ℝ ψ p v := funext fun p ↦ by linarith [hleib p]
    rw [heq]
    exact (((hF_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hF_supp v)).sub hint_fψ
  refine ⟨hint_dfψ, ?_⟩
  simp_rw [hleib] at hF_zero; rw [integral_add hint_dfψ hint_fψ] at hF_zero; linarith

section ClassicalAdmissible

variable {d nc : ℕ} {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
  {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {P : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
  {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ} {D : Set ((Fin d → ℝ) × ℝ)} (hD : IsOpen D)
  (hη_cd : ContDiffOn ℝ 1 (fun p : (Fin d → ℝ) × ℝ ↦ η (q p.1 p.2) p.1) D)
  (hζ_cd : ∀ j : Fin d, ContDiffOn ℝ 1 (fun p : (Fin d → ℝ) × ℝ ↦ ζ j (q p.1 p.2) p.1) D)
  (hP_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ P (q p.1 p.2) p.1) D)

include hD hη_cd hζ_cd hP_cont

private lemma integral_distrib_balance_eq_classical {ψ : (Fin d → ℝ) → ℝ → ℝ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (hsupp : HasCompactSupport (Function.uncurry ψ))
    (hsub : tsupport (Function.uncurry ψ) ⊆ D) :
    Integrable (fun p : (Fin d → ℝ) × ℝ ↦
      (deriv (fun τ ↦ η (q p.1 τ) p.1) p.2 +
        ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1)) * ψ p.1 p.2) ∧
    Integrable (fun p : (Fin d → ℝ) × ℝ ↦ P (q p.1 p.2) p.1 * ψ p.1 p.2) ∧
    -(∫ p : (Fin d → ℝ) × ℝ, η (q p.1 p.2) p.1 * deriv (fun τ ↦ ψ p.1 τ) p.2) -
        ∑ j : Fin d, ∫ p : (Fin d → ℝ) × ℝ,
          ζ j (q p.1 p.2) p.1 * fderiv ℝ (fun y ↦ ψ y p.2) p.1 (Pi.single j 1) =
      ∫ p : (Fin d → ℝ) × ℝ,
        (deriv (fun τ ↦ η (q p.1 τ) p.1) p.2 +
          ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1)) * ψ p.1 p.2 := by
  let uψ : (Fin d → ℝ) × ℝ → ℝ := Function.uncurry ψ
  have heq_t : (fun p : (Fin d → ℝ) × ℝ ↦ deriv (fun τ ↦ η (q p.1 τ) p.1) p.2 * uψ p) =
      fun p ↦ fderivWithin ℝ (fun p' : (Fin d → ℝ) × ℝ ↦ η (q p'.1 p'.2) p'.1) D p (0, 1) *
        uψ p := funext fun p ↦ by
    by_cases hp : p ∈ D
    · simpa using congrArg (· * uψ p) (eqOn_deriv_snd_fderivWithin hD hη_cd hp)
    · have h0 : uψ p = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hsub hm)); simp [h0]
  have ⟨hint_t, hibp_t⟩ := integral_fderiv_dir_mul_eq_neg hD hη_cd hψ hsupp hsub (0, 1)
    fun F hF hFs ↦ by
      simp_rw [← deriv_snd_prod_eq_fderiv hF]; exact integral_deriv_snd_prod_eq_zero hF hFs
  rw [← heq_t] at hint_t hibp_t; simp_rw [← deriv_snd_prod_eq_fderiv hψ] at hibp_t
  have hζ_parts : ∀ j : Fin d,
      Integrable (fun p : (Fin d → ℝ) × ℝ ↦
        fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1) * uψ p) ∧
      -(∫ p : (Fin d → ℝ) × ℝ,
          ζ j (q p.1 p.2) p.1 * fderiv ℝ (fun y ↦ ψ y p.2) p.1 (Pi.single j 1)) =
        ∫ p : (Fin d → ℝ) × ℝ,
          fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1) * uψ p := by
    intro j
    have heq_j : (fun p : (Fin d → ℝ) × ℝ ↦
          fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1) * uψ p) =
        fun p ↦ fderivWithin ℝ (fun p' : (Fin d → ℝ) × ℝ ↦ ζ j (q p'.1 p'.2) p'.1) D p
          (Pi.single j 1, 0) * uψ p := funext fun p ↦ by
      by_cases hp : p ∈ D
      · simpa using congrArg (· * uψ p) (eqOn_fderiv_fst_fderivWithin hD (hζ_cd j) j hp)
      · have h0 : uψ p = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hsub hm)); simp [h0]
    have ⟨hint_j, hibp_j⟩ := integral_fderiv_dir_mul_eq_neg hD (hζ_cd j) hψ hsupp hsub
      (Pi.single j 1, 0) fun F hF hFs ↦ by
        simp_rw [← fderiv_fst_prod_eq_fderiv hF _ j]
        exact integral_fderiv_fst_prod_eq_zero hF hFs j
    rw [← heq_j] at hint_j hibp_j; simp_rw [← fderiv_fst_prod_eq_fderiv hψ _ j] at hibp_j
    exact ⟨hint_j, hibp_j⟩
  have hint_Pψ : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ P (q p.1 p.2) p.1 * ψ p.1 p.2) :=
    (continuous_mul_of_continuousOn hD hP_cont hψ.continuous hsub).integrable_of_hasCompactSupport
      hsupp.mul_left
  have hint_sum : Integrable (fun p : (Fin d → ℝ) × ℝ ↦
      (deriv (fun τ ↦ η (q p.1 τ) p.1) p.2 +
        ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1)) * ψ p.1 p.2) := by
    simp_rw [add_mul, Finset.sum_mul]
    exact hint_t.add (MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hζ_parts j).1)
  refine ⟨hint_sum, hint_Pψ, ?_⟩
  change -(∫ p : (Fin d → ℝ) × ℝ, η (q p.1 p.2) p.1 * deriv (fun τ ↦ ψ p.1 τ) p.2) = _ at hibp_t
  rw [sub_eq_add_neg, hibp_t, ← Finset.sum_neg_distrib]; simp_rw [(hζ_parts _).2]
  rw [← integral_finsetSum _ fun j _ ↦ (hζ_parts j).1, ← integral_add hint_t
    (MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hζ_parts j).1)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [uψ, Function.uncurry, add_mul, Finset.sum_mul]

/-- Classical-to-distributional soundness: every `C^1` solution on an open space-time domain `D`
satisfying `η_t + ∑ j, ∂_{x_j} ζ_j ≤ P` pointwise on `D` is distributionally entropy admissible
on `D`. -/
theorem isDistributionalEntropyAdmissible_of_classical
    (hineq : ∀ p ∈ D,
      deriv (fun τ ↦ η (q p.1 τ) p.1) p.2 +
          ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1) ≤
        P (q p.1 p.2) p.1) :
    IsDistributionalEntropyAdmissible η ζ P q D := by
  intro ψ hψ hsupp hsub hnn
  obtain ⟨hint_sum, hint_Pψ, hlhs_eq⟩ :=
    integral_distrib_balance_eq_classical hD hη_cd hζ_cd hP_cont hψ hsupp hsub
  rw [hlhs_eq]
  refine integral_mono hint_sum hint_Pψ fun p ↦ ?_
  by_cases hp : p ∈ D
  · exact mul_le_mul_of_nonneg_right (hineq p hp) (hnn p.1 p.2)
  · have h0 : Function.uncurry ψ p = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hsub hm))
    change ψ p.1 p.2 = 0 at h0; simp [h0]

/-- Converse regularity bridge: a `C^1` solution on an open space-time domain `D` that satisfies
`IsDistributionalEntropyAdmissible` satisfies `η_t + ∑ j, ∂_{x_j} ζ_j ≤ P` pointwise on `D`. -/
theorem pointwise_ineq_of_isDistributionalEntropyAdmissible
    (hadm : IsDistributionalEntropyAdmissible η ζ P q D) :
    ∀ p ∈ D,
      deriv (fun τ ↦ η (q p.1 τ) p.1) p.2 +
          ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1) ≤
        P (q p.1 p.2) p.1 := by
  intro p₀ hp₀; by_contra hlt; push Not at hlt
  let R : (Fin d → ℝ) × ℝ → ℝ := fun p ↦
    deriv (fun τ ↦ η (q p.1 τ) p.1) p.2 +
      ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1) - P (q p.1 p.2) p.1
  have hR_cont : ContinuousOn R D := ContinuousOn.sub
    (ContinuousOn.add
      (((hη_cd.continuousOn_fderivWithin hD.uniqueDiffOn le_rfl).clm_apply
        continuousOn_const).congr (eqOn_deriv_snd_fderivWithin hD hη_cd))
      (continuousOn_finsetSum _ fun j _ ↦
        (((hζ_cd j).continuousOn_fderivWithin hD.uniqueDiffOn le_rfl).clm_apply
          continuousOn_const).congr (eqOn_fderiv_fst_fderivWithin hD (hζ_cd j) j))) hP_cont
  have hopen_pos : IsOpen (D ∩ {p | 0 < R p}) := hR_cont.isOpen_inter_preimage hD isOpen_Ioi
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pos p₀ ⟨hp₀, sub_pos.mpr hlt⟩
  let b : ContDiffBump p₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ψ : (Fin d → ℝ) → ℝ → ℝ := fun x t ↦ b (x, t)
  have hψ_tsupp : tsupport (Function.uncurry ψ) ⊆ D ∩ {p | 0 < R p} := fun p hp ↦ by
    have hmem : p ∈ Metric.closedBall p₀ (r / 2) := by
      change p ∈ tsupport (b : (Fin d → ℝ) × ℝ → ℝ) at hp; rwa [b.tsupport_eq] at hp
    exact hr_sub (Metric.closedBall_subset_ball (half_lt_self hr_pos) hmem)
  have hψ_sub : tsupport (Function.uncurry ψ) ⊆ D := hψ_tsupp.trans Set.inter_subset_left
  have hadm_ψ := hadm ψ b.contDiff b.hasCompactSupport hψ_sub fun _ _ ↦ b.nonneg
  obtain ⟨hint_sum, hint_Pψ, hlhs_eq⟩ := integral_distrib_balance_eq_classical
    hD hη_cd hζ_cd hP_cont (ψ := ψ) b.contDiff b.hasCompactSupport hψ_sub
  rw [hlhs_eq] at hadm_ψ
  have hR_eq : (fun p : (Fin d → ℝ) × ℝ ↦ R p * ψ p.1 p.2) =
      fun p ↦ (deriv (fun τ ↦ η (q p.1 τ) p.1) p.2 +
        ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y p.2) y) p.1 (Pi.single j 1)) * ψ p.1 p.2 -
        P (q p.1 p.2) p.1 * ψ p.1 p.2 := funext fun p ↦ sub_mul _ _ _
  have hint_R : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ R p * ψ p.1 p.2) := by
    rw [hR_eq]; exact hint_sum.sub hint_Pψ
  have hnonpos : ∫ p : (Fin d → ℝ) × ℝ, R p * ψ p.1 p.2 ≤ 0 := by
    rw [hR_eq, integral_sub hint_sum hint_Pψ, sub_nonpos]; exact hadm_ψ
  have hR_nonneg : ∀ p : (Fin d → ℝ) × ℝ, 0 ≤ R p * ψ p.1 p.2 := fun p ↦ by
    by_cases hp : p ∈ tsupport (Function.uncurry ψ)
    · exact mul_nonneg (hψ_tsupp hp).2.le (b.nonneg' p)
    · have h0 : Function.uncurry ψ p = 0 := image_eq_zero_of_notMem_tsupport hp
      change ψ p.1 p.2 = 0 at h0; simp [h0]
  have hpos : 0 < ∫ p : (Fin d → ℝ) × ℝ, R p * ψ p.1 p.2 := by
    rw [integral_pos_iff_support_of_nonneg hR_nonneg hint_R]
    refine (Metric.measure_ball_pos volume p₀ (half_pos hr_pos)).trans_le
      (measure_mono fun p hp ↦ ?_)
    exact (mul_pos (hr_sub (Metric.ball_subset_ball (half_lt_self hr_pos).le hp)).2
      (b.pos_of_mem_ball hp)).ne'
  linarith

end ClassicalAdmissible

/-- Integral entropy admissibility inequality on a box
`Set.Icc a b` when the distributional inequality holds a.e. on `Set.Icc a b`. -/
theorem integral_entropy_inequality_box {n nc : ℕ}
    {ζ : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {P : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {q : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ} {ηt : (Fin (n + 1) → ℝ) → ℝ}
    {Dζ : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (t : ℝ) {s : Set (Fin (n + 1) → ℝ)} (hs : s.Countable)
    (Hζ_cont : ∀ j : Fin (n + 1), ContinuousOn (fun y ↦ ζ j (q y t) y) (Set.Icc a b))
    (Hζ_diff : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      ∀ j : Fin (n + 1), HasFDerivAt (fun y ↦ ζ j (q y t) y) (Dζ j x) x)
    (Hi_ηt : IntegrableOn ηt (Set.Icc a b))
    (Hi_div : IntegrableOn (fun x ↦ ∑ j : Fin (n + 1), Dζ j x (Pi.single j 1)) (Set.Icc a b))
    (Hi_P : IntegrableOn (fun x ↦ P (q x t) x) (Set.Icc a b))
    (hineq_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      ηt x + ∑ j : Fin (n + 1), Dζ j x (Pi.single j 1) ≤ P (q x t) x) :
    (∫ x in Set.Icc a b, ηt x) + boxBoundaryEntropyFlux ζ q a b t ≤
      ∫ x in Set.Icc a b, P (q x t) x := by
  rw [boxBoundaryEntropyFlux_eq_integral_div hle t hs Hζ_cont Hζ_diff Hi_div,
    ← integral_add Hi_ηt Hi_div]
  exact integral_mono_ae (Hi_ηt.add Hi_div) Hi_P hineq_ae

/-- Integral entropy admissibility inequality on a box
`Set.Icc a b` derived from `IsDistributionalEntropyAdmissible` on an open space-time domain `D`
covering `((Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s) ×ˢ {t}` for a countable set `s`. -/
theorem integral_entropy_inequality_box_of_admissible {n nc : ℕ}
    {η : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {ζ : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {P : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ} {q : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ}
    {D : Set ((Fin (n + 1) → ℝ) × ℝ)} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (t : ℝ)
    {s : Set (Fin (n + 1) → ℝ)} (hs : s.Countable) (hD : IsOpen D)
    (hcover : ((Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s) ×ˢ {t} ⊆ D)
    (hη_cd : ContDiffOn ℝ 1 (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ η (q p.1 p.2) p.1) D)
    (hζ_cd : ∀ j : Fin (n + 1),
      ContDiffOn ℝ 1 (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ ζ j (q p.1 p.2) p.1) D)
    (hP_cont : ContinuousOn (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ P (q p.1 p.2) p.1) D)
    (hadm : IsDistributionalEntropyAdmissible η ζ P q D)
    (Hζ_cont : ∀ j : Fin (n + 1), ContinuousOn (fun y ↦ ζ j (q y t) y) (Set.Icc a b))
    (Hi_ηt : IntegrableOn (fun x ↦ deriv (fun τ ↦ η (q x τ) x) t) (Set.Icc a b))
    (Hi_div : IntegrableOn
      (fun x ↦ ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1))
      (Set.Icc a b))
    (Hi_P : IntegrableOn (fun x ↦ P (q x t) x) (Set.Icc a b)) :
    (∫ x in Set.Icc a b, deriv (fun τ ↦ η (q x τ) x) t) + boxBoundaryEntropyFlux ζ q a b t ≤
      ∫ x in Set.Icc a b, P (q x t) x := by
  have hpt := pointwise_ineq_of_isDistributionalEntropyAdmissible hD hη_cd hζ_cd hP_cont hadm
  have Hζ_diff : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s, ∀ j : Fin (n + 1),
      HasFDerivAt (fun y ↦ ζ j (q y t) y) (fderiv ℝ (fun y ↦ ζ j (q y t) y) x) x := fun x hx j ↦
    (HasFDerivAt.comp (f := fun y ↦ (y, t))
      (g := fun p : (Fin (n + 1) → ℝ) × ℝ ↦ ζ j (q p.1 p.2) p.1) x
      (((hζ_cd j).contDiffAt (hD.mem_nhds (hcover (Set.mk_mem_prod hx rfl)))).differentiableAt
        one_ne_zero).hasFDerivAt
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).differentiableAt.hasFDerivAt
  have hineq_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      deriv (fun τ ↦ η (q x τ) x) t +
          ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1) ≤
        P (q x t) x := by
    filter_upwards [ae_mem_interior_diff_of_countable hs] with x hx
    exact hpt (x, t) (hcover (Set.mk_mem_prod hx rfl))
  exact integral_entropy_inequality_box hle t hs Hζ_cont Hζ_diff Hi_ηt Hi_div Hi_P hineq_ae

end IntegralAndDistributional

/-! ### 5. Joint Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private abbrev wA : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ _ _ ↦ Matrix.diagonal ![2, 3]
private abbrev wH : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ q _ ↦ q
private abbrev wG : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ _ ↦ 0
private abbrev wQ : (Fin 1 → ℝ) → ℝ → Fin 2 → ℝ := fun x t ↦ ![(x 0 - 2 * t) ^ 2, (x 0 - 3 * t) ^ 2]
private abbrev wEta : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun q _ ↦ 2⁻¹ * (q 0 ^ 2 + q 1 ^ 2)
private abbrev wBeta : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun q _ ↦ q
private abbrev wZeta : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ :=
  fun _ q _ ↦ q 0 ^ 2 + (3 / 2 : ℝ) * q 1 ^ 2

private lemma witness_hasFDerivAt_coord_sq (k : Fin 2) (q₀ : Fin 2 → ℝ) :
    HasFDerivAt (fun q' : Fin 2 → ℝ ↦ q' k ^ 2)
      ((2 * q₀ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) q₀ := by
  let πk : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
  simp_rw [pow_two]; refine (πk.hasFDerivAt.fun_mul πk.hasFDerivAt).congr_fderiv ?_
  ext v; simp [πk]; ring

private lemma witness_hasDerivAt_q (x : Fin 1 → ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ wQ x τ) ![-4 * (x 0 - 2 * t), -6 * (x 0 - 3 * t)] t := by
  rw [hasDerivAt_pi]; intro k; fin_cases k <;> simp_rw [wQ, pow_two]
  · have h1 : HasDerivAt (fun τ : ℝ ↦ x 0 - 2 * τ) (-2) t := ((hasDerivAt_const t (x 0)).fun_sub
      ((hasDerivAt_id t).const_mul (2 : ℝ))).congr_deriv (by ring)
    exact (h1.fun_mul h1).congr_deriv (by simp; ring)
  · have h1 : HasDerivAt (fun τ : ℝ ↦ x 0 - 3 * τ) (-3) t := ((hasDerivAt_const t (x 0)).fun_sub
      ((hasDerivAt_id t).const_mul (3 : ℝ))).congr_deriv (by ring)
    exact (h1.fun_mul h1).congr_deriv (by simp; ring)

private lemma witness_hasFDerivAt_q (x : Fin 1 → ℝ) (t : ℝ) :
    HasFDerivAt (fun y : Fin 1 → ℝ ↦ wQ y t)
      (ContinuousLinearMap.pi
        ![(2 * (x 0 - 2 * t)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0,
          (2 * (x 0 - 3 * t)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0]) x := by
  rw [hasFDerivAt_pi]; intro k
  let π₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  fin_cases k <;> simp_rw [wQ, pow_two]
  · have h1 := π₀.hasFDerivAt.sub (hasFDerivAt_const (2 * t) x)
    refine (h1.fun_mul h1).congr_fderiv ?_; ext v; simp [π₀]; ring
  · have h1 := π₀.hasFDerivAt.sub (hasFDerivAt_const (3 * t) x)
    refine (h1.fun_mul h1).congr_fderiv ?_; ext v; simp [π₀]; ring

private lemma witness_isEntropyVarsAt (q₀ : Fin 2 → ℝ) (x₀ : Fin 1 → ℝ) :
    IsEntropyVarsAt wEta wBeta q₀ x₀ := by
  refine (((witness_hasFDerivAt_coord_sq 0 q₀).add
    (witness_hasFDerivAt_coord_sq 1 q₀)).const_smul (2⁻¹ : ℝ)).congr_fderiv ?_; ext v; simp; ring

private lemma witness_isEntropyFluxCompatibleAt (q₀ : Fin 2 → ℝ) (x₀ : Fin 1 → ℝ) :
    IsEntropyFluxCompatibleAt wBeta wA wH wZeta q₀ x₀ := by
  intro j
  have hζ := (witness_hasFDerivAt_coord_sq 0 q₀).add
    ((witness_hasFDerivAt_coord_sq 1 q₀).const_smul (3 / 2 : ℝ))
  have hh := hasFDerivAt_id (𝕜 := ℝ) q₀
  change HasFDerivAt (fun q' : Fin 2 → ℝ ↦ wZeta j q' x₀) _ q₀ at hζ
  change HasFDerivAt (fun q' : Fin 2 → ℝ ↦ wH j q' x₀) _ q₀ at hh
  refine ⟨hζ.differentiableAt, hh.differentiableAt, fun α ↦ ?_⟩; rw [hζ.fderiv, hh.fderiv]
  fin_cases α <;> simp [wA, wBeta, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two] <;> ring

private lemma witness_contDiff_q_comp (c : ℝ) :
    ContDiff ℝ 1 (fun p : (Fin 1 → ℝ) × ℝ ↦ (p.1 0 - c * p.2) ^ 2) := by
  have hx : ContDiff ℝ 1 (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 0) := by
    simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst
  exact (hx.sub (contDiff_const.mul contDiff_snd)).pow 2

private lemma witness_contDiff_eta :
    ContDiff ℝ 1 (fun p : (Fin 1 → ℝ) × ℝ ↦ wEta (wQ p.1 p.2) p.1) := by
  have heq : (fun p : (Fin 1 → ℝ) × ℝ ↦ wEta (wQ p.1 p.2) p.1) =
      fun p ↦ (2⁻¹ : ℝ) * (((p.1 0 - 2 * p.2) ^ 2) ^ 2 + ((p.1 0 - 3 * p.2) ^ 2) ^ 2) :=
    funext fun p ↦ by simp [wEta, wQ]
  rw [heq]; exact contDiff_const.mul
    (((witness_contDiff_q_comp 2).pow 2).add ((witness_contDiff_q_comp 3).pow 2))

private lemma witness_contDiff_zeta (j : Fin 1) :
    ContDiff ℝ 1 (fun p : (Fin 1 → ℝ) × ℝ ↦ wZeta j (wQ p.1 p.2) p.1) := by
  have heq : (fun p : (Fin 1 → ℝ) × ℝ ↦ wZeta j (wQ p.1 p.2) p.1) =
      fun p ↦ ((p.1 0 - 2 * p.2) ^ 2) ^ 2 + (3 / 2 : ℝ) * ((p.1 0 - 3 * p.2) ^ 2) ^ 2 :=
    funext fun p ↦ by simp [wZeta, wQ]
  rw [heq]; exact ((witness_contDiff_q_comp 2).pow 2).add
    (contDiff_const.mul ((witness_contDiff_q_comp 3).pow 2))

private lemma witness_zeta_prod_contDiff (j : Fin 1) :
    ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ wZeta j p.1 p.2) := by
  have hp0 : ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) := by
    simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst
  have hp1 : ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 1) := by
    simpa [Function.comp_def] using (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp contDiff_fst
  exact (hp0.pow 2).add (contDiff_const.mul (hp1.pow 2))

private lemma witness_isBalanceLawOn : IsBalanceLawOn wA wH wG wQ Set.univ Set.univ := by
  intro x _ t _
  refine ⟨![-4 * (x 0 - 2 * t), -6 * (x 0 - 3 * t)], witness_hasDerivAt_q x t,
    fun i ↦ (witness_hasFDerivAt_q x t).differentiableAt, ?_⟩
  dsimp only [wH]; rw [(witness_hasFDerivAt_q x t).fderiv]
  ext k; fin_cases k <;> simp [wA, wG, Matrix.mulVec_diagonal] <;> ring

private lemma witness_companion_deriv_eq_zero (x : Fin 1 → ℝ) (t : ℝ) :
    deriv (fun τ ↦ wEta (wQ x τ) x) t +
      ∑ j : Fin 1, fderiv ℝ (fun y ↦ wZeta j (wQ y t) y) x (Pi.single j 1) = 0 := by
  obtain ⟨qt, hbal⟩ := witness_isBalanceLawOn x trivial t trivial
  have hlaw := companion_balance_law_of_residual_zero hbal (witness_isEntropyVarsAt (wQ x t) x)
    (witness_hasFDerivAt_q x t) (fun _ ↦ differentiableAt_fst)
    (fun j ↦ (witness_zeta_prod_contDiff j).differentiable one_ne_zero (wQ x t, x))
    (witness_isEntropyFluxCompatibleAt (wQ x t) x)
    (spatialEntropyResidual_eq_zero_of_autonomous wBeta wA (fun _ q' ↦ q')
      (fun _ q' ↦ q' 0 ^ 2 + (3 / 2 : ℝ) * q' 1 ^ 2) (wQ x t) x)
  rw [hlaw.deriv]; simp [wZeta, wQ]

private lemma witness_hi_eta (t : ℝ) :
    IntegrableOn (fun x ↦ deriv (fun τ ↦ wEta (wQ x τ) x) t)
      (Set.Icc (![0] : Fin 1 → ℝ) ![1]) := by
  have heq : (fun x : Fin 1 → ℝ ↦ deriv (fun τ ↦ wEta (wQ x τ) x) t) =
      fun x ↦ -4 * (x 0 - 2 * t) ^ 3 - 6 * (x 0 - 3 * t) ^ 3 := funext fun x ↦ by
    have hd := ((witness_isEntropyVarsAt (wQ x t) x).hasFDerivAt.comp_hasDerivAt t
      (witness_hasDerivAt_q x t)).deriv
    dsimp only [Function.comp_def] at hd
    rw [hd]; simp [wQ, wBeta, dotProduct, Fin.sum_univ_two]; ring
  rw [heq]; exact ((continuous_const.mul (((continuous_apply 0).sub continuous_const).pow 3)).sub
    (continuous_const.mul (((continuous_apply 0).sub continuous_const).pow 3))).integrableOn_Icc

private lemma witness_hi_div (t : ℝ) :
    IntegrableOn
      (fun x ↦ ∑ j : Fin 1, fderiv ℝ (fun y ↦ wZeta j (wQ y t) y) x (Pi.single j 1))
      (Set.Icc (![0] : Fin 1 → ℝ) ![1]) := by
  have heq : (fun x : Fin 1 → ℝ ↦
        ∑ j : Fin 1, fderiv ℝ (fun y ↦ wZeta j (wQ y t) y) x (Pi.single j 1)) =
      fun x ↦ -deriv (fun τ ↦ wEta (wQ x τ) x) t :=
    funext fun x ↦ eq_neg_of_add_eq_zero_right (witness_companion_deriv_eq_zero x t)
  rw [heq]; exact (witness_hi_eta t).neg

private lemma witness_box_balance_eq (t : ℝ) :
    (∫ x in Set.Icc (![0] : Fin 1 → ℝ) ![1], deriv (fun τ ↦ wEta (wQ x τ) x) t) +
        boxBoundaryEntropyFlux wZeta wQ ![0] ![1] t =
      ∫ x in Set.Icc (![0] : Fin 1 → ℝ) ![1],
        entropyProduction wBeta wA wH wG wZeta (wQ x t) x := by
  have hζ_cont : ∀ j : Fin 1,
      ContinuousOn (fun y ↦ wZeta j (wQ y t) y) (Set.Icc (![0] : Fin 1 → ℝ) ![1]) := fun j ↦ by
    have heq : (fun y : Fin 1 → ℝ ↦ wZeta j (wQ y t) y) =
        fun y ↦ ((y 0 - 2 * t) ^ 2) ^ 2 + (3 / 2 : ℝ) * ((y 0 - 3 * t) ^ 2) ^ 2 :=
      funext fun y ↦ by simp [wZeta, wQ]
    rw [heq]; exact (((((continuous_apply 0).sub continuous_const).pow 2).pow 2).add
      (continuous_const.mul
        ((((continuous_apply 0).sub continuous_const).pow 2).pow 2))).continuousOn
  exact integral_entropy_balance_box (n := 0) (nc := 2) (nd := 2) (A := wA) (h := wH) (g := wG)
    (η := wEta) (β := wBeta) (ζ := wZeta) (q := wQ) (a := (![0] : Fin 1 → ℝ))
    (b := (![1] : Fin 1 → ℝ)) (fun i ↦ by fin_cases i; norm_num) t countable_empty
    (fun x _ ↦ witness_isBalanceLawOn x trivial t trivial)
    (fun x _ ↦ witness_isEntropyVarsAt (wQ x t) x)
    (fun x _ ↦ (witness_hasFDerivAt_q x t).differentiableAt) (fun x _ _ ↦ differentiableAt_fst)
    (fun x _ j ↦ (witness_zeta_prod_contDiff j).differentiable one_ne_zero (wQ x t, x))
    (fun x _ ↦ witness_isEntropyFluxCompatibleAt (wQ x t) x)
    hζ_cont (witness_hi_eta t) (witness_hi_div t)

private lemma witness_admissible_zero :
    IsDistributionalEntropyAdmissible wEta wZeta (fun _ _ ↦ 0) wQ Set.univ :=
  isDistributionalEntropyAdmissible_of_classical (d := 1) (nc := 2) (η := wEta) (ζ := wZeta)
    (P := fun _ _ ↦ 0) (q := wQ) isOpen_univ witness_contDiff_eta.contDiffOn
    (fun j ↦ (witness_contDiff_zeta j).contDiffOn) continuousOn_const
    fun p _ ↦ le_of_eq (witness_companion_deriv_eq_zero p.1 p.2)

/-- Joint non-vacuity witness on a genuine non-conservative `2`-component balance law (`A ≠ 1`,
`d = 1`, `nc = 2`, `nd = 2`): simultaneously satisfies `IsBalanceLawOn`, `IsEntropyVarsAt`,
`IsEntropyFluxCompatibleAt`, vanishing `spatialEntropyResidual`, `integral_entropy_balance_box` on
`Set.Icc ![0] ![1]`, and `IsDistributionalEntropyAdmissible` with `P = 0`. -/
theorem witness_joint_nonvacuity (q₀ : Fin 2 → ℝ) (x₀ : Fin 1 → ℝ) (t : ℝ) :
    let A : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ _ ↦ Matrix.diagonal ![2, 3]
    let h : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ q _ ↦ q
    let g : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ _ ↦ 0
    let q : (Fin 1 → ℝ) → ℝ → Fin 2 → ℝ := fun x t ↦ ![(x 0 - 2 * t) ^ 2, (x 0 - 3 * t) ^ 2]
    let η : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun q _ ↦ 2⁻¹ * (q 0 ^ 2 + q 1 ^ 2)
    let β : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun q _ ↦ q
    let ζ : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun _ q _ ↦ q 0 ^ 2 + (3 / 2 : ℝ) * q 1 ^ 2
    A 0 q₀ x₀ ≠ 1 ∧
      IsBalanceLawOn A h g q Set.univ Set.univ ∧
      (∀ q' x', IsEntropyVarsAt η β q' x') ∧
      (∀ q' x', IsEntropyFluxCompatibleAt β A h ζ q' x') ∧
      spatialEntropyResidual β A h ζ q₀ x₀ = 0 ∧
      ((∫ x in Set.Icc (![0] : Fin 1 → ℝ) ![1], deriv (fun τ ↦ η (q x τ) x) t) +
          boxBoundaryEntropyFlux ζ q ![0] ![1] t =
        ∫ x in Set.Icc (![0] : Fin 1 → ℝ) ![1], entropyProduction β A h g ζ (q x t) x) ∧
      IsDistributionalEntropyAdmissible η ζ (fun _ _ ↦ 0) q Set.univ := by
  intro A h g q η β ζ
  have hAne : A 0 q₀ x₀ ≠ 1 := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq; norm_num [A] at h00
  exact ⟨hAne, witness_isBalanceLawOn, witness_isEntropyVarsAt, witness_isEntropyFluxCompatibleAt,
    spatialEntropyResidual_eq_zero_of_autonomous β A (fun _ q' ↦ q')
      (fun _ q' ↦ q' 0 ^ 2 + (3 / 2 : ℝ) * q' 1 ^ 2) q₀ x₀,
    witness_box_balance_eq t, witness_admissible_zero⟩

/-- Strict dissipation witness on the same non-conservative balance law: replacing the production
bound by `P_strict = fun _ _ ↦ 1` preserves `IsDistributionalEntropyAdmissible` and yields a
strict inequality `<` in the box entropy inequality. -/
theorem strict_dissipation_admissible_witness (t : ℝ) :
    let q : (Fin 1 → ℝ) → ℝ → Fin 2 → ℝ := fun x t ↦ ![(x 0 - 2 * t) ^ 2, (x 0 - 3 * t) ^ 2]
    let η : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun q _ ↦ 2⁻¹ * (q 0 ^ 2 + q 1 ^ 2)
    let ζ : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun _ q _ ↦ q 0 ^ 2 + (3 / 2 : ℝ) * q 1 ^ 2
    let P_strict : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    IsDistributionalEntropyAdmissible η ζ P_strict q Set.univ ∧
      (∫ x in Set.Icc (![0] : Fin 1 → ℝ) ![1], deriv (fun τ ↦ η (q x τ) x) t) +
          boxBoundaryEntropyFlux ζ q ![0] ![1] t <
        ∫ x in Set.Icc (![0] : Fin 1 → ℝ) ![1], P_strict (q x t) x := by
  intro q η ζ P_strict; have hjoint := witness_joint_nonvacuity 0 0 t
  refine ⟨fun ψ hψ hsupp hsub hnn ↦ ?_, ?_⟩
  · have hadm0 := hjoint.2.2.2.2.2.2 ψ hψ hsupp hsub hnn
    have h0le : (0 : ℝ) ≤ ∫ p : (Fin 1 → ℝ) × ℝ, P_strict (q p.1 p.2) p.1 * ψ p.1 p.2 := by
      simpa [P_strict] using integral_nonneg fun p : (Fin 1 → ℝ) × ℝ ↦ hnn p.1 p.2
    have hrhs0 : ∫ p : (Fin 1 → ℝ) × ℝ, (0 : ℝ) * ψ p.1 p.2 = 0 := by simp
    dsimp only at hadm0 ⊢; rw [hrhs0] at hadm0; exact hadm0.trans h0le
  · have hbox := hjoint.2.2.2.2.2.1
    have hvol : (∫ _x in Set.Icc (![0] : Fin 1 → ℝ) ![1], (1 : ℝ)) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Real.volume_Icc_pi_toReal (fun i ↦ by fin_cases i; norm_num)]; norm_num
    change (∫ x in Set.Icc (![0] : Fin 1 → ℝ) ![1], deriv (fun τ ↦ η (q x τ) x) t) +
          boxBoundaryEntropyFlux ζ q ![0] ![1] t = _ at hbox
    rw [hbox]; simp [entropyProduction_def, spatialEntropyResidual_def, P_strict, hvol]

/-- Negative sharpness witness: replacing the compatible entropy flux `ζ₀` with `ζ_bad = 0` fails
`IsEntropyFluxCompatibleAt` at `q = ![1, 0]`. -/
theorem not_isEntropyFluxCompatibleAt_witness_neg (x : Fin 1 → ℝ) :
    let β : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun q _ ↦ q
    let A : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ _ ↦ Matrix.diagonal ![2, 3]
    let h : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ q _ ↦ q
    let ζ_bad : Fin 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ _ ↦ 0
    ¬ IsEntropyFluxCompatibleAt β A h ζ_bad ![1, 0] x := by
  intro β A h ζ_bad hcomp; have hc := (hcomp 0).2.2 0
  have hid : fderiv ℝ (fun q' : Fin 2 → ℝ ↦ q') ![1, 0] (Pi.single 0 1) = Pi.single 0 1 := by
    simp [fderiv_fun_id]
  have hzero : fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ![1, 0] (Pi.single 0 1) = 0 := by simp
  rw [hzero, hid] at hc; simp [β, A, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two] at hc

end Witnesses

end

end Papers.arxiv_2110_15920
