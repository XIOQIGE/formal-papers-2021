module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2112_08257.DeltaTransform
public import Papers.arxiv_2112_08257.EulerTransform

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dyson Trigonometric Polynomial, Linearization, and Equidistant Euler Bridge for $\mathcal{F}^D_r$

Noncommutative Dyson trigonometric expansion of $\mathcal{F}^D_r[u](z)$, first-order Fréchet
derivative identifying the linear Fourier transform, cosine-normalized tangent expansion, and
equidistant specialization to $\mathcal{F}^E[u](z)$ in Section 3 of Pavle Saksida, *Discrete
nonlinear Fourier transforms and their inverses*, `arXiv:2112.08257`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Dyson polynomial**: `deltaCosProd`, `deltaOffDiag`, `deltaDysonCoeff`,
  `finRange_reverse_smul_one_add_prod`, `reducedDeltaTransform_eq_Icc_altSum`,
  `reducedDeltaTransform_eq_dyson`.
- **Linearization around zero**: `differentiableAt_dyson_one`, `fderiv_dyson_one_apply`,
  `hasDerivAt_dyson_one_smul`, `hasDerivAt_reducedDeltaTransform_smul`.
- **Normalized tangent expansion & Euler bridge**: `deltaDysonCoeff_div_deltaCosProd`,
  `inv_cos_mul_sinc_eq_tan`, `deltaDysonCoeff_div_deltaCosProd_ofReal`,
  `inv_deltaCosProd_smul_reducedDeltaTransform`, `eulerTransform_eq_equidistant_dyson`.

## Source correspondence

- Section 3, Dyson trigonometric polynomial (, lines 532--566),
  linear Fourier Taylor term (lines 568--579), and step-weighted equidistant Euler specialization
  (lines 582--598).

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Function MeasureTheory Set
open scoped Interval Matrix Real Topology

namespace Papers.arxiv_2112_08257

private lemma finRange_succ_reverse_local (m : ℕ) :
    (List.finRange (m + 1)).reverse =
      Fin.last m :: ((List.finRange m).reverse.map Fin.castSucc) := by
  suffices List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] by
    rw [this, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_reverse]
  refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using h₁)) with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi)]; simp
  · rw [List.getElem_append_right (by simp)]; simp [Fin.last]

/-! ### 5. Dyson Trigonometric Polynomial, Linearization, and Euler Specialization -/

section DysonAndEuler

/-- Cosine product $\mathcal{C}(u) = \prod_{n=0}^{N-1} \cos \|u_n\|$. -/
noncomputable def deltaCosProd {N : ℕ} (u : Fin N → ℂ) : ℝ := ∏ n : Fin N, Real.cos ‖u n‖

/-- Definitional unfolding of `deltaCosProd`. -/
theorem deltaCosProd_def {N : ℕ} (u : Fin N → ℂ) :
    deltaCosProd u = ∏ n : Fin N, Real.cos ‖u n‖ := by rfl

@[simp, grind =] theorem deltaCosProd_zero_len (u : Fin 0 → ℂ) : deltaCosProd u = 1 := by
  simp [deltaCosProd_def]
@[simp, grind =] theorem deltaCosProd_zero_weights {N : ℕ} :
    deltaCosProd (0 : Fin N → ℂ) = 1 := by simp [deltaCosProd_def]
@[simp, grind =] theorem deltaCosProd_snoc {N : ℕ} (u₀ : Fin N → ℂ) (w : ℂ) :
    deltaCosProd (Fin.snoc u₀ w) = deltaCosProd u₀ * Real.cos ‖w‖ := by
  simp [deltaCosProd_def, Fin.prod_univ_castSucc]

/-- Strict positivity of `deltaCosProd u` when `‖u n‖ < π / 2` for all `n`. -/
theorem deltaCosProd_pos {N : ℕ} {u : Fin N → ℂ} (hu : ∀ n, ‖u n‖ < Real.pi / 2) :
    0 < deltaCosProd u :=
  Finset.prod_pos fun n _ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg (u n), Real.pi_pos], hu n⟩

/-- Nonvanishing of `deltaCosProd u` when `‖u n‖ < π / 2` for all `n`. -/
theorem deltaCosProd_ne_zero {N : ℕ} {u : Fin N → ℂ} (hu : ∀ n, ‖u n‖ < Real.pi / 2) :
    deltaCosProd u ≠ 0 := (deltaCosProd_pos hu).ne'

/-- Off-diagonal trigonometric rotation block $\mathcal{U}(w) =
\mathrm{offDiagMatrix}(w\,\mathrm{sinc}\,\|w\|)$. -/
noncomputable def deltaOffDiag (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  offDiagMatrix (w * Real.sinc ‖w‖)

/-- Definitional unfolding of `deltaOffDiag`. -/
theorem deltaOffDiag_def (w : ℂ) : deltaOffDiag w = offDiagMatrix (w * Real.sinc ‖w‖) := by rfl

@[simp, grind =] theorem deltaOffDiag_zero : deltaOffDiag 0 = 0 := by simp [deltaOffDiag_def]
@[simp, grind =] theorem deltaOffDiag_zero_zero (w : ℂ) : deltaOffDiag w 0 0 = 0 := by
  simp [deltaOffDiag_def]
@[simp, grind =] theorem deltaOffDiag_zero_one (w : ℂ) :
    deltaOffDiag w 0 1 = w * Real.sinc ‖w‖ := by simp [deltaOffDiag_def]
@[simp, grind =] theorem deltaOffDiag_one_zero (w : ℂ) :
    deltaOffDiag w 1 0 = -star w * Real.sinc ‖w‖ := by
  simp [deltaOffDiag_def, RCLike.star_def, Complex.conj_ofReal, neg_mul]
@[simp, grind =] theorem deltaOffDiag_one_one (w : ℂ) : deltaOffDiag w 1 1 = 0 := by
  simp [deltaOffDiag_def]

/-- Polar-coordinate representation $\mathcal{U}(r e^{i \varphi}) =
\mathrm{offDiagMatrix}(e^{i \varphi} \sin r)$ for `0 ≤ r`. -/
theorem deltaOffDiag_polar {r φ : ℝ} (hr : 0 ≤ r) :
    deltaOffDiag ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      offDiagMatrix (Complex.exp (Complex.I * φ) * Real.sin r) := by
  have h01 := congrArg (fun M ↦ M 0 1) (rotMatrix_polar (φ := φ) hr)
  simp only [rotMatrix_zero_one, qsuMatrix_zero_one] at h01
  rw [deltaOffDiag_def, h01]

/-- Sign-flipping commutation $E(x, z) \mathcal{U}(w) = \mathcal{U}(w) E(-x, z)$. -/
theorem phaseMatrix_mul_deltaOffDiag (x z : ℝ) (w : ℂ) :
    phaseMatrix x z * deltaOffDiag w = deltaOffDiag w * phaseMatrix (-x) z := by
  rw [deltaOffDiag_def, phaseMatrix_mul_offDiagMatrix_eq_mul_neg]

/-- Additive decomposition $\mathrm{Ad}_{E(-x, z)} R(w) = \cos \|w\| \cdot I +
E(-2x, z) \mathcal{U}(w)$. -/
theorem adPhase_neg_rotMatrix_eq_deltaOffDiag (x z : ℝ) (w : ℂ) :
    adPhase (-x) z (rotMatrix w) =
      (Real.cos ‖w‖ : ℝ) • 1 + phaseMatrix (-2 * x) z * deltaOffDiag w := by
  rw [adPhase_neg_rotMatrix, deltaOffDiag_def]; ext i j; simp [Complex.real_smul]

/-- Ordered trigonometric Dyson coefficient
$\mathcal{V}_f(u) = \bigl(\prod_{m \notin \mathrm{range}(f)} \cos \|u_m\|\bigr)
\prod_{k=d-1}^0 \mathcal{U}(u_{f(k)})$. -/
noncomputable def deltaDysonCoeff {N d : ℕ} (u : Fin N → ℂ) (f : Fin d → Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos ‖u m‖) •
    eulerOrderedOffDiagProd (fun n ↦ u n * Real.sinc ‖u n‖) f

/-- Definitional unfolding of `deltaDysonCoeff`. -/
theorem deltaDysonCoeff_def {N d : ℕ} (u : Fin N → ℂ) (f : Fin d → Fin N) :
    deltaDysonCoeff u f =
      (∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos ‖u m‖) •
        eulerOrderedOffDiagProd (fun n ↦ u n * Real.sinc ‖u n‖) f := by rfl

@[simp, grind =] theorem deltaDysonCoeff_zero {N : ℕ} (u : Fin N → ℂ) (f : Fin 0 → Fin N) :
    deltaDysonCoeff u f = (deltaCosProd u : ℝ) • 1 := by
  simp [deltaDysonCoeff_def, deltaCosProd_def]

/-- Degree-one evaluation
$\mathcal{V}_{[n]}(u) = (\prod_{m \ne n} \cos \|u_m\|) \mathcal{U}(u_n)$. -/
theorem deltaDysonCoeff_singleton {N : ℕ} (u : Fin N → ℂ) (n : Fin N) :
    deltaDysonCoeff u ![n] =
      (∏ m ∈ Finset.univ.erase n, Real.cos ‖u m‖) • deltaOffDiag (u n) := by
  rw [deltaDysonCoeff_def, eulerOrderedOffDiagProd_one, Matrix.cons_val_fin_one, deltaOffDiag_def]
  congr 2; ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact ⟨fun h ↦ (by simpa using h 0 : n ≠ m).symm, fun h k ↦ by fin_cases k; exact h.symm⟩

private lemma filter_last_eq_image_snoc_local (m d : ℕ) :
    (simplexDomain (m + 1) (d + 1)).filter (fun f ↦ f (Fin.last d) = Fin.last m) =
      (simplexDomain m d).image (fun g ↦ Fin.snoc (fun k ↦ (g k).castSucc) (Fin.last m)) := by
  ext f; simp only [Finset.mem_filter, mem_simplexDomain_iff, Finset.mem_image]
  refine ⟨fun ⟨hf, hlast⟩ ↦ ?_, fun ⟨g, hg, hfg⟩ ↦ hfg ▸ ⟨fun a b hab ↦ ?_, Fin.snoc_last _ _⟩⟩
  · refine ⟨fun k ↦ ⟨(f k.castSucc : ℕ), Fin.lt_def.mp (hlast ▸ hf (Fin.castSucc_lt_last k))⟩,
      fun a b hab ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hab), ?_⟩
    ext k; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl <;> simp [hlast]
  · rcases Fin.eq_castSucc_or_eq_last b with ⟨jb, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last a with ⟨ja, rfl⟩ | rfl
    · simpa using hg (Fin.castSucc_lt_castSucc_iff.mp hab)
    · exact absurd hab (not_lt_of_gt (Fin.castSucc_lt_last jb))
    · simp
    · exact absurd rfl hab.ne

private lemma filter_last_ne_image_castSucc_local (m d : ℕ) :
    (simplexDomain (m + 1) (d + 1)).filter (fun f ↦ ¬ f (Fin.last d) = Fin.last m) =
      (simplexDomain m (d + 1)).image (fun g k ↦ (g k).castSucc) := by
  ext f; simp only [Finset.mem_filter, mem_simplexDomain_iff, Finset.mem_image]
  refine ⟨fun ⟨hf, hne⟩ ↦ ?_, fun ⟨g, hg, hfg⟩ ↦ hfg ▸ ⟨fun a b hab ↦
      Fin.castSucc_lt_castSucc_iff.mpr (hg hab), (Fin.castSucc_lt_last _).ne⟩⟩
  have hlast : f (Fin.last d) < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hne
  exact ⟨fun k ↦ ⟨(f k : ℕ), lt_of_le_of_lt (hf.monotone (Fin.le_last k)) hlast⟩,
    fun a b hab ↦ hf hab, by ext k; simp⟩

private lemma filter_avoid_snoc_last {m d : ℕ} (g : Fin d → Fin m) :
    Finset.univ.filter (fun j : Fin (m + 1) ↦ ∀ k : Fin (d + 1),
        (Fin.snoc (fun r ↦ (g r).castSucc) (Fin.last m) : Fin (d + 1) → Fin (m + 1)) k ≠ j) =
      (Finset.univ.filter (fun i : Fin m ↦ ∀ k : Fin d, g k ≠ i)).image Fin.castSucc := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · simp only [Fin.castSucc_inj, exists_eq_right]
    refine ⟨fun h k hgk ↦ h k.castSucc (by simp [hgk]), fun h k ↦ ?_⟩
    rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
    · simpa [Fin.castSucc_inj] using h r
    · simp [(Fin.castSucc_lt_last i).ne']
  · exact ⟨fun h ↦ absurd (Fin.snoc_last _ _) (h (Fin.last d)),
      fun ⟨i, _, hi⟩ ↦ absurd hi (Fin.castSucc_lt_last i).ne⟩

private lemma filter_avoid_castSucc {m d : ℕ} (g : Fin d → Fin m) :
    Finset.univ.filter (fun j : Fin (m + 1) ↦ ∀ k : Fin d, (g k).castSucc ≠ j) =
      insert (Fin.last m)
        ((Finset.univ.filter (fun i : Fin m ↦ ∀ k : Fin d, g k ≠ i)).image Fin.castSucc) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_image]
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
    simp [Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne]

private def dysonTerm {S R : Type*} [CommRing S] [Ring R] [Algebra S R] {m d : ℕ}
    (c : Fin m → S) (M : Fin m → R) (f : Fin d → Fin m) : R :=
  (∏ j ∈ Finset.univ.filter (fun j ↦ ∀ k, f k ≠ j), c j) •
    ((List.finRange d).reverse.map fun k ↦ M (f k)).prod

/-- Noncommutative expansion of $\prod_{n=m-1}^0 (c_n \cdot 1 + M_n)$ over `simplexDomain m d`. -/
theorem finRange_reverse_smul_one_add_prod {S R : Type*} [CommRing S] [Ring R] [Algebra S R] :
    ∀ (m : ℕ) (c : Fin m → S) (M : Fin m → R),
      ((List.finRange m).reverse.map fun n ↦ c n • (1 : R) + M n).prod =
        ∑ d ∈ Finset.range (m + 1), ∑ f ∈ simplexDomain m d,
          (∏ j ∈ Finset.univ.filter (fun j ↦ ∀ k, f k ≠ j), c j) •
            ((List.finRange d).reverse.map fun k ↦ M (f k)).prod
  | 0, _, _ => by simp
  | m + 1, c, M => by
    let c₀ : Fin m → S := fun n ↦ c n.castSucc
    let M₀ : Fin m → R := fun n ↦ M n.castSucc
    have htr1 : Finset.univ.filter (fun _ : Fin (m + 1) ↦ True) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ ↦ trivial
    have htr0 : Finset.univ.filter (fun _ : Fin m ↦ True) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ ↦ trivial
    rw [finRange_succ_reverse_local, List.map_cons, List.prod_cons, List.map_map]
    change (c (Fin.last m) • (1 : R) + M (Fin.last m)) *
      ((List.finRange m).reverse.map fun n ↦ c₀ n • (1 : R) + M₀ n).prod =
      ∑ d ∈ Finset.range (m + 2), ∑ f ∈ simplexDomain (m + 1) d, dysonTerm c M f
    rw [finRange_reverse_smul_one_add_prod m c₀ M₀]
    change (c (Fin.last m) • (1 : R) + M (Fin.last m)) *
      (∑ d ∈ Finset.range (m + 1), ∑ f ∈ simplexDomain m d, dysonTerm c₀ M₀ f) = _
    rw [add_mul, smul_mul_assoc, one_mul, Finset.smul_sum, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_range_succ']
      simp only [dysonTerm, simplexDomain_zero, Finset.sum_singleton, List.finRange_zero,
        List.reverse_nil, List.map_nil, List.prod_nil, IsEmpty.forall_iff, htr1]
    have hp0 : (∑ d ∈ Finset.range (m + 1), c (Fin.last m) •
        ∑ f ∈ simplexDomain m d, dysonTerm c₀ M₀ f) =
        (∑ d ∈ Finset.range (m + 1), ∑ f ∈ simplexDomain m (d + 1),
          c (Fin.last m) • dysonTerm c₀ M₀ f) + (∏ j : Fin (m + 1), c j) • (1 : R) := by
      conv_lhs => rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ _ m, simplexDomain_eq_empty_of_gt (Nat.lt_succ_self m),
        Finset.sum_empty, add_zero]
      simp only [dysonTerm, simplexDomain_zero, Finset.sum_singleton, List.finRange_zero,
        List.reverse_nil, List.map_nil, List.prod_nil, IsEmpty.forall_iff, htr0, smul_smul,
        Finset.smul_sum, c₀]
      rw [Fin.prod_univ_castSucc, mul_comm (c (Fin.last m))]
    have hsplit : ∀ d ∈ Finset.range (m + 1),
        (∑ f ∈ simplexDomain (m + 1) (d + 1), dysonTerm c M f) =
        (∑ g ∈ simplexDomain m d, M (Fin.last m) * dysonTerm c₀ M₀ g) +
        (∑ g ∈ simplexDomain m (d + 1), c (Fin.last m) • dysonTerm c₀ M₀ g) := fun d _ ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not (simplexDomain (m + 1) (d + 1))
        (fun f ↦ f (Fin.last d) = Fin.last m),
        filter_last_eq_image_snoc_local, filter_last_ne_image_castSucc_local]
      congr 1
      · rw [Finset.sum_image (fun g₁ _ g₂ _ heq ↦ funext fun k ↦ Fin.ext <|
          congrArg Fin.val (Fin.castSucc_inj.mp (by simpa using congrFun heq k.castSucc)))]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        simp only [dysonTerm, c₀, M₀]
        rw [filter_avoid_snoc_last, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h),
          finRange_succ_reverse_local, List.map_cons, List.prod_cons, Fin.snoc_last, List.map_map,
          mul_smul_comm]
        congr 3; exact List.map_congr_left fun k _ ↦ by simp
      · rw [Finset.sum_image (fun g₁ _ g₂ _ heq ↦ funext fun k ↦ Fin.ext <|
          congrArg Fin.val (Fin.castSucc_inj.mp (congrFun heq k)))]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hnot : Fin.last m ∉
            (Finset.univ.filter (fun i : Fin m ↦ ∀ k, g k ≠ i)).image Fin.castSucc := by
          simp [(Fin.castSucc_lt_last _).ne]
        simp only [dysonTerm, c₀, M₀, smul_smul]
        rw [filter_avoid_castSucc, Finset.prod_insert hnot,
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
    have hmul : (∑ d ∈ Finset.range (m + 1), M (Fin.last m) *
        ∑ g ∈ simplexDomain m d, dysonTerm c₀ M₀ g) =
        ∑ d ∈ Finset.range (m + 1), ∑ g ∈ simplexDomain m d, M (Fin.last m) * dysonTerm c₀ M₀ g :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    change _ = (∑ d ∈ Finset.range (m + 1),
        ∑ f ∈ simplexDomain (m + 1) (d + 1), dysonTerm c M f) +
      (∏ j : Fin (m + 1), c j) • (1 : R)
    rw [hp0, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hmul]; abel

private lemma orderedPhaseOffDiagProd_eq_altSum {N d : ℕ} (x : Fin N → ℝ) (w : Fin N → ℂ)
    (z : ℝ) (f : Fin d → Fin N) :
    ((List.finRange d).reverse.map fun k ↦
      phaseMatrix (-2 * x (f k)) z * offDiagMatrix (w (f k))).prod =
      phaseMatrix (-2 * altSum (x ∘ f)) z * eulerOrderedOffDiagProd w f := by
  induction d with
  | zero => simp
  | succ d ih =>
    conv_lhs => rw [← Fin.snoc_init_self f]
    conv_rhs => rw [← Fin.snoc_init_self f]
    rw [finRange_succ_reverse_local, List.map_cons, List.prod_cons, Fin.snoc_last, List.map_map,
      eulerOrderedOffDiagProd_snoc]
    have hcomp : ((fun k ↦ phaseMatrix (-2 * x (Fin.snoc (Fin.init f) (f (Fin.last d)) k)) z *
        offDiagMatrix (w (Fin.snoc (Fin.init f) (f (Fin.last d)) k))) ∘ Fin.castSucc) =
      fun k : Fin d ↦ phaseMatrix (-2 * x (Fin.init f k)) z * offDiagMatrix (w (Fin.init f k)) :=
      funext fun k ↦ by simp [Fin.init]
    have hsnoc_x : x ∘ Fin.snoc (Fin.init f) (f (Fin.last d)) =
        Fin.snoc (x ∘ Fin.init f) (x (f (Fin.last d))) := by
      ext k; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl <;> simp [Fin.init]
    rw [hcomp, ih (Fin.init f), hsnoc_x, altSum_snoc]
    rw [mul_assoc _ (offDiagMatrix _), ← mul_assoc (offDiagMatrix _),
      offDiagMatrix_mul_phaseMatrix]
    simp only [mul_assoc]
    rw [← mul_assoc (phaseMatrix (-2 * x (f (Fin.last d))) z), phaseMatrix_mul_phaseMatrix]
    congr 2; ring

/-- Unified alternating-sum trigonometric Dyson expansion of `reducedDeltaTransform x u z`. -/
theorem reducedDeltaTransform_eq_Icc_altSum {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z = (deltaCosProd u : ℝ) • 1 +
      ∑ d ∈ Finset.Icc 1 N, ∑ f ∈ simplexDomain N d,
        phaseMatrix (-2 * altSum (x ∘ f)) z * deltaDysonCoeff u f := by
  have htr : Finset.univ.filter (fun _ : Fin N ↦ True) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ trivial
  rw [reducedDeltaTransform_def, show ((List.finRange N).reverse.map fun n ↦
      adPhase (-x n) z (rotMatrix (u n))) = ((List.finRange N).reverse.map fun n ↦
        (Real.cos ‖u n‖ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          phaseMatrix (-2 * x n) z * deltaOffDiag (u n)) from
    List.map_congr_left fun n _ ↦ adPhase_neg_rotMatrix_eq_deltaOffDiag (x n) z (u n),
    finRange_reverse_smul_one_add_prod N (fun n ↦ Real.cos ‖u n‖)
      (fun n ↦ phaseMatrix (-2 * x n) z * deltaOffDiag (u n)),
    show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  simp only [simplexDomain_zero, Finset.sum_singleton, List.finRange_zero, List.reverse_nil,
    List.map_nil, List.prod_nil, IsEmpty.forall_iff, htr, ← deltaCosProd_def]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [deltaOffDiag_def]
  rw [orderedPhaseOffDiagProd_eq_altSum x (fun n ↦ u n * Real.sinc ‖u n‖) z f, ← mul_smul_comm,
    ← deltaDysonCoeff_def]

/-- Trigonometric Dyson expansion splitting off the $d = 1$ summand from $2 \le d \le N$. -/
theorem reducedDeltaTransform_eq_dyson {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z = (deltaCosProd u : ℝ) • 1 +
      (∑ n : Fin N, phaseMatrix (-2 * x n) z * deltaDysonCoeff u ![n]) +
      ∑ d ∈ Finset.Icc 2 N, ∑ f ∈ simplexDomain N d,
        phaseMatrix (-2 * altSum (x ∘ f)) z * deltaDysonCoeff u f := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [reducedDeltaTransform_zero_len]
  · rw [reducedDeltaTransform_eq_Icc_altSum, show Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), sum_simplexDomain_one, add_assoc]
    congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show (fun _ : Fin 1 ↦ n) = ![n] by ext i; fin_cases i; rfl]; simp

section Linearization
open scoped Matrix.Norms.L2Operator

private noncomputable def offDiagMulExpCLM (y z : ℝ) : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ offDiagMatrix (w * Complex.exp (-2 * Real.pi * Complex.I * y * z))
      map_add' := fun a b ↦ by rw [add_mul, offDiagMatrix_add]
      map_smul' := fun r w ↦ by
        rw [Complex.real_smul, mul_assoc, ← Complex.real_smul, offDiagMatrix_real_smul]; rfl }

private lemma hasFDerivAt_mul_sinc_zero :
    HasFDerivAt (fun w : ℂ ↦ w * Real.sinc ‖w‖) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, zero_mul, sub_zero, ContinuousLinearMap.id_apply]
  rw [show (fun w : ℂ ↦ w * (Real.sinc ‖w‖ : ℂ) - w) = fun w ↦ (Real.sinc ‖w‖ - 1) • w by
    ext w; rw [Complex.real_smul]; push_cast; ring]
  have ho : (fun w : ℂ ↦ Real.sinc ‖w‖ - 1) =o[𝓝 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using ((Real.continuous_sinc.comp continuous_norm).tendsto (0 : ℂ)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [one_smul] using ho.smul_isBigO (Asymptotics.isBigO_refl (fun w : ℂ ↦ w) (𝓝 0))

private lemma hasFDerivAt_smul_of_tendsto_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → ℝ} {g : E → F}
    {L : E →L[ℝ] F} (hc : Tendsto c (𝓝 0) (𝓝 1)) (hg0 : g 0 = 0) (hg : HasFDerivAt g L 0) :
    HasFDerivAt (fun u ↦ c u • g u) L 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hg ⊢
  simp only [zero_add, hg0, smul_zero, sub_zero] at hg ⊢
  rw [show (fun u ↦ c u • g u - L u) = fun u ↦ (c u - 1) • g u + (g u - L u) by
    ext u; rw [sub_smul, one_smul]; abel]
  refine Asymptotics.IsLittleO.add ?_ hg
  have hgO : g =O[𝓝 0] fun u ↦ u := by simpa using hg.isBigO.add (L.isBigO_id (𝓝 0))
  have hc0 : (fun u ↦ c u - 1) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]; simpa using hc.sub (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [one_smul] using hc0.smul_isBigO hgO

private lemma phaseMatrix_neg_two_mul_offDiagMatrix (x z : ℝ) (w : ℂ) :
    phaseMatrix (-2 * x) z * offDiagMatrix w =
      offDiagMatrix (w * Complex.exp (-2 * Real.pi * Complex.I * x * z)) := by
  rw [phaseMatrix_def, offDiagMatrix_def, offDiagMatrix_def, qsuMatrix_mul]
  congr 1; · simp
  simp only [star_zero, mul_zero, add_zero]; rw [mul_comm _ w]; congr 2; push_cast; ring

private lemma hasFDerivAt_dyson_one_aux {N : ℕ} (x : Fin N → ℝ) (z : ℝ) :
    HasFDerivAt
      (fun u : Fin N → ℂ ↦ ∑ n : Fin N, phaseMatrix (-2 * x n) z * deltaDysonCoeff u ![n])
      (∑ n : Fin N, (offDiagMulExpCLM (x n) z).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) n)) 0 := by
  refine HasFDerivAt.fun_sum fun n _ ↦ ?_
  have hterm : (fun u : Fin N → ℂ ↦ phaseMatrix (-2 * x n) z * deltaDysonCoeff u ![n]) =
      fun u : Fin N → ℂ ↦ (∏ m ∈ Finset.univ.erase n, Real.cos ‖u m‖) •
        offDiagMulExpCLM (x n) z (u n * Real.sinc ‖u n‖) := funext fun u ↦ by
    rw [deltaDysonCoeff_singleton, mul_smul_comm, deltaOffDiag_def,
      phaseMatrix_neg_two_mul_offDiagMatrix]; rfl
  have hcont : ∀ s : Finset (Fin N),
      Continuous (fun u : Fin N → ℂ ↦ ∏ m ∈ s, Real.cos ‖u m‖) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert m s hm ih =>
      simp_rw [Finset.prod_insert hm]
      exact (Real.continuous_cos.comp ((continuous_apply m).norm)).mul ih
  let p : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) n
  have hp : HasFDerivAt (fun u : Fin N → ℂ ↦ u n * Real.sinc ‖u n‖) p 0 := by
    have hc := hasFDerivAt_mul_sinc_zero.comp (0 : Fin N → ℂ) p.hasFDerivAt
    rwa [ContinuousLinearMap.id_comp] at hc
  rw [hterm]
  exact hasFDerivAt_smul_of_tendsto_one (by simpa using (hcont (Finset.univ.erase n)).tendsto 0)
    (by simp [offDiagMulExpCLM]) ((offDiagMulExpCLM (x n) z).hasFDerivAt.comp (0 : Fin N → ℂ) hp)

private lemma dyson_one_clm_apply {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    (∑ n : Fin N, (offDiagMulExpCLM (x n) z).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) n)) u =
      offDiagMatrix (fourierAtomic (deltaMeasure x u) z) := by
  have hoff : ∀ s : Finset (Fin N), ∀ g : Fin N → ℂ,
      offDiagMatrix (∑ n ∈ s, g n) = ∑ n ∈ s, offDiagMatrix (g n) := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, offDiagMatrix_add, ih, Finset.sum_insert ha]
  rw [sum_apply, fourierAtomic_deltaMeasure, hoff]; rfl

/-- Fréchet differentiability over `ℝ` at `0` of the $d = 1$ Dyson summand. -/
theorem differentiableAt_dyson_one {N : ℕ} (x : Fin N → ℝ) (z : ℝ) :
    DifferentiableAt ℝ
      (fun u : Fin N → ℂ ↦ ∑ n : Fin N, phaseMatrix (-2 * x n) z * deltaDysonCoeff u ![n]) 0 :=
  (hasFDerivAt_dyson_one_aux x z).differentiableAt

/-- Evaluating the Fréchet derivative at `u = 0` of the $d = 1$ Dyson summand on `u` yields
`offDiagMatrix (fourierAtomic (deltaMeasure x u) z)`. -/
theorem fderiv_dyson_one_apply {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    fderiv ℝ
      (fun v : Fin N → ℂ ↦ ∑ n : Fin N, phaseMatrix (-2 * x n) z * deltaDysonCoeff v ![n]) 0 u =
      offDiagMatrix (fourierAtomic (deltaMeasure x u) z) := by
  rw [(hasFDerivAt_dyson_one_aux x z).fderiv, dyson_one_clm_apply]

/-- Directional derivative along `t ↦ t • u` at `t = 0` of the $d = 1$ Dyson summand. -/
theorem hasDerivAt_dyson_one_smul {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ n : Fin N, phaseMatrix (-2 * x n) z * deltaDysonCoeff (t • u) ![n])
      (offDiagMatrix (fourierAtomic (deltaMeasure x u) z)) 0 := by
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hf : HasFDerivAt
      (fun v : Fin N → ℂ ↦ ∑ n : Fin N, phaseMatrix (-2 * x n) z * deltaDysonCoeff v ![n])
      (∑ n : Fin N, (offDiagMulExpCLM (x n) z).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) n))
      ((0 : ℝ) • u) := by rw [zero_smul]; exact hasFDerivAt_dyson_one_aux x z
  exact (hf.comp_hasDerivAt (0 : ℝ) hsmul).congr_deriv (dyson_one_clm_apply x u z)

/-- Directional derivative along `t ↦ t • u` at `t = 0` of `reducedDeltaTransform x (t • u) z`
equals `offDiagMatrix (fourierAtomic (deltaMeasure x u) z)`. -/
theorem hasDerivAt_reducedDeltaTransform_smul {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ reducedDeltaTransform x (t • u) z)
      (offDiagMatrix (fourierAtomic (deltaMeasure x u) z)) 0 := by
  have hstep : ∀ (y : ℝ) (w : ℂ), HasDerivAt (fun t : ℝ ↦ adPhase (-y) z (rotMatrix (t • w)))
      (offDiagMatrix (w * Complex.exp (-2 * Real.pi * Complex.I * y * z))) 0 := fun y w ↦ by
    have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos ‖t • w‖ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        0 0 := by
      have heq : (fun t : ℝ ↦ Real.cos ‖t • w‖) = fun t : ℝ ↦ Real.cos (t * ‖w‖) := by
        ext t; conv_lhs => rw [norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg w),
          ← abs_mul, Real.cos_abs]
      exact ((heq ▸ ((hasDerivAt_id (0 : ℝ)).mul_const ‖w‖).cos :
        HasDerivAt (fun t : ℝ ↦ Real.cos ‖t • w‖) _ 0).smul_const
          (1 : Matrix (Fin 2) (Fin 2) ℂ)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ ↦ phaseMatrix (-2 * y) z * deltaOffDiag (t • w))
        (offDiagMatrix (w * Complex.exp (-2 * Real.pi * Complex.I * y * z))) 0 :=
      ((hasDerivAt_dyson_one_smul (![y] : Fin 1 → ℝ) (![w] : Fin 1 → ℂ) z).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [deltaDysonCoeff_singleton])).congr_deriv (by simp)
    simp_rw [adPhase_neg_rotMatrix_eq_deltaOffDiag]
    exact (hcos.add h2).congr_deriv (zero_add _)
  induction N with
  | zero =>
    rw [show fourierAtomic (deltaMeasure x u) z = 0 by simp, offDiagMatrix_zero]
    simpa [reducedDeltaTransform_zero_len] using
      hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | succ N ih =>
    have hsnoc : ∀ t : ℝ, t • u = Fin.snoc (t • Fin.init u) (t • u (Fin.last N)) := fun t ↦ by
      ext k; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl <;> simp [Fin.init]
    have heq : (fun t : ℝ ↦ reducedDeltaTransform x (t • u) z) = fun t : ℝ ↦
        adPhase (-x (Fin.last N)) z (rotMatrix (t • u (Fin.last N))) *
          reducedDeltaTransform (Fin.init x) (t • Fin.init u) z := funext fun t ↦ by
      conv_lhs => rw [← Fin.snoc_init_self x, hsnoc t]
      exact reducedDeltaTransform_snoc _ _ _ _ z
    rw [heq]
    have hd := (hstep (x (Fin.last N)) (u (Fin.last N))).mul (ih (Fin.init x) (Fin.init u))
    simp only [zero_smul, rotMatrix_zero, adPhase_one, reducedDeltaTransform_zero_weights,
      mul_one, one_mul] at hd
    refine hd.congr_deriv ?_
    rw [← offDiagMatrix_add]; congr 1
    conv_rhs => rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self u, deltaMeasure_snoc,
      fourierAtomic_add, fourierAtomic_single]
    exact add_comm _ _

end Linearization

private lemma list_prod_real_smul_offDiag {α : Type*} (r : α → ℝ) (v : α → ℂ) :
    ∀ L : List α, (L.map r).prod • (L.map fun k ↦ offDiagMatrix (v k)).prod =
      (L.map fun k ↦ offDiagMatrix ((r k : ℂ) * v k)).prod
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_smul,
      ← mul_smul_comm, list_prod_real_smul_offDiag r v L, ← smul_mul_assoc,
      ← offDiagMatrix_real_smul, List.map_cons, List.prod_cons, Complex.real_smul]

/-- For injective `f` and `‖w n‖ < π / 2`, dividing `deltaDysonCoeff w f` by `deltaCosProd w`
replaces each factor by $(\cos \|w_n\|)^{-1} w_n\,\mathrm{sinc}\,\|w_n\|$. -/
theorem deltaDysonCoeff_div_deltaCosProd {N d : ℕ} {w : Fin N → ℂ}
    (hw : ∀ n, ‖w n‖ < Real.pi / 2) {f : Fin d → Fin N} (hf : Injective f) :
    (deltaCosProd w : ℂ)⁻¹ • deltaDysonCoeff w f = eulerOrderedOffDiagProd
      (fun n ↦ (Real.cos ‖w n‖ : ℂ)⁻¹ * (w n * Real.sinc ‖w n‖)) f := by
  let S : Finset (Fin N) := Finset.univ.image f
  have hcompl : Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m) = Finset.univ \ S := by ext m; simp [S]
  have hprod_split : deltaCosProd w = (∏ k : Fin d, Real.cos ‖w (f k)‖) *
      ∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos ‖w m‖ := by
    rw [deltaCosProd_def, hcompl,
      ← Finset.prod_image (f := fun m ↦ Real.cos ‖w m‖) (fun _ _ _ _ h ↦ hf h), mul_comm]
    exact (Finset.prod_sdiff (Finset.subset_univ S)).symm
  have hrest_ne : (∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos ‖w m‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg (w m), Real.pi_pos], hw m⟩).ne'
  have hratio : (deltaCosProd w)⁻¹ *
      (∏ m ∈ Finset.univ.filter (fun m ↦ ∀ k, f k ≠ m), Real.cos ‖w m‖) =
      (((List.finRange d).reverse).map (fun k ↦ (Real.cos ‖w (f k)‖)⁻¹)).prod := by
    rw [hprod_split, mul_inv, mul_assoc, inv_mul_cancel₀ hrest_ne, mul_one,
      ← Finset.prod_inv_distrib, List.map_reverse, List.prod_reverse, Fin.prod_univ_def]
  rw [show (deltaCosProd w : ℂ)⁻¹ • deltaDysonCoeff w f =
      (deltaCosProd w)⁻¹ • deltaDysonCoeff w f by ext i j; simp [Complex.real_smul],
    deltaDysonCoeff_def, smul_smul, hratio, eulerOrderedOffDiagProd_def,
    eulerOrderedOffDiagProd_def]
  simpa [Complex.ofReal_inv] using
    list_prod_real_smul_offDiag (fun k : Fin d ↦ (Real.cos ‖w (f k)‖)⁻¹)
      (fun k : Fin d ↦ w (f k) * Real.sinc ‖w (f k)‖) (List.finRange d).reverse

/-- Real-argument tangent identity $(\cos |r|)^{-1} (r\,\mathrm{sinc}\,|r|) = \tan r$. -/
theorem inv_cos_mul_sinc_eq_tan (r : ℝ) :
    (Real.cos |r|)⁻¹ * (r * Real.sinc |r|) = Real.tan r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.cos_neg, Real.sinc_of_ne_zero (neg_ne_zero.mpr hlt.ne),
      Real.sin_neg, neg_div_neg_eq, mul_div_cancel₀ _ hlt.ne, Real.tan_eq_sin_div_cos,
      div_eq_inv_mul]
  · simp
  · rw [abs_of_pos hgt, Real.sinc_of_ne_zero hgt.ne', mul_div_cancel₀ _ hgt.ne',
      Real.tan_eq_sin_div_cos, div_eq_inv_mul]

/-- For real weights `v` with `|v n| < π / 2` and injective `f`, dividing `deltaDysonCoeff` by
`deltaCosProd` yields `eulerOrderedOffDiagProd (fun n ↦ Real.tan (v n)) f`. -/
theorem deltaDysonCoeff_div_deltaCosProd_ofReal {N d : ℕ} {v : Fin N → ℝ}
    (hv : ∀ n, |v n| < Real.pi / 2) {f : Fin d → Fin N} (hf : Injective f) :
    (deltaCosProd (fun n ↦ (v n : ℂ)) : ℂ)⁻¹ • deltaDysonCoeff (fun n ↦ (v n : ℂ)) f =
      eulerOrderedOffDiagProd (fun n ↦ (Real.tan (v n) : ℂ)) f := by
  have hw : ∀ n, ‖(v n : ℂ)‖ < Real.pi / 2 := fun n ↦ by simpa [Complex.norm_real] using hv n
  rw [deltaDysonCoeff_div_deltaCosProd hw hf]; congr 1; ext n
  simp only [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_cos_mul_sinc_eq_tan]

/-- Normalized trigonometric Dyson expansion of
`(deltaCosProd w)⁻¹ • reducedDeltaTransform x w z`. -/
theorem inv_deltaCosProd_smul_reducedDeltaTransform {N : ℕ} (x : Fin N → ℝ) {w : Fin N → ℂ}
    (hw : ∀ n, ‖w n‖ < Real.pi / 2) (z : ℝ) :
    (deltaCosProd w : ℂ)⁻¹ • reducedDeltaTransform x w z =
      1 + ∑ d ∈ Finset.Icc 1 N, ∑ f ∈ simplexDomain N d,
        phaseMatrix (-2 * altSum (x ∘ f)) z * eulerOrderedOffDiagProd
          (fun n ↦ (Real.cos ‖w n‖ : ℂ)⁻¹ * (w n * Real.sinc ‖w n‖)) f := by
  have hc_ne : (deltaCosProd w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (deltaCosProd_ne_zero hw)
  have h0 : (deltaCosProd w : ℂ)⁻¹ • ((deltaCosProd w : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      1 := by
    rw [show ((deltaCosProd w : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (deltaCosProd w : ℂ) • 1 by
      ext i j; simp [Complex.real_smul], smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  rw [reducedDeltaTransform_eq_Icc_altSum, smul_add, h0]; congr 1
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [← mul_smul_comm,
    deltaDysonCoeff_div_deltaCosProd hw (mem_simplexDomain_iff.mp hf).injective]

/-- Replacing each tangent factor in the normalized Dyson expansion by its linear term `N⁻¹ * u n`
at equidistant poles `x n = n / N` and discrete frequency `z : ZMod N` recovers
`eulerTransform u z` identically. -/
theorem eulerTransform_eq_equidistant_dyson {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    1 + (∑ d ∈ Finset.Icc 1 N, ∑ f ∈ simplexDomain N d,
      phaseMatrix (-2 * altSum ((fun n : Fin N ↦ (n : ℝ) / (N : ℝ)) ∘ f)) ((z.val : ℕ) : ℝ) *
        eulerOrderedOffDiagProd (fun n ↦ (N : ℂ)⁻¹ * u n) f) =
      eulerTransform u z := by
  rw [eulerTransform_eq_Icc_altSum]; congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst_prod : ∀ L : List (Fin d),
      (L.map (fun _ ↦ (N : ℝ)⁻¹)).prod = ((N : ℝ)⁻¹) ^ L.length := fun L ↦ by simp
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have halt : altSum ((fun n : Fin N ↦ (n : ℝ) / (N : ℝ)) ∘ f) =
      ((altSum (fun k ↦ (f k : ℤ)) : ℤ) : ℝ) / (N : ℝ) := by
    rw [show ((fun n : Fin N ↦ (n : ℝ) / (N : ℝ)) ∘ f) =
        (N : ℝ)⁻¹ • fun k : Fin d ↦ ((f k : ℤ) : ℝ) by ext k; simp [div_eq_inv_mul],
      altSum_smul, altSum_intCast, smul_eq_mul, div_eq_inv_mul]
  have hphase : phaseMatrix (-2 * altSum ((fun n : Fin N ↦ (n : ℝ) / (N : ℝ)) ∘ f))
      ((z.val : ℕ) : ℝ) = eulerPhaseMatrix N (-2 * altSum (fun k ↦ (f k : ℤ))) z := by
    rw [halt, eulerPhaseMatrix_def]; congr 1; push_cast; ring
  have hl := list_prod_real_smul_offDiag (fun _ : Fin d ↦ (N : ℝ)⁻¹) (fun k ↦ u (f k))
    (List.finRange d).reverse
  rw [hconst_prod, List.length_reverse, List.length_finRange] at hl
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast] at hl
  have hprod : eulerOrderedOffDiagProd (fun n ↦ (N : ℂ)⁻¹ * u n) f =
      ((N : ℂ)⁻¹) ^ d • eulerOrderedOffDiagProd u f := by
    rw [eulerOrderedOffDiagProd_def, eulerOrderedOffDiagProd_def, ← hl]
    ext i j; simp [Complex.real_smul]
  rw [hphase, hprod, mul_smul_comm]

end DysonAndEuler


end Papers.arxiv_2112_08257

end
