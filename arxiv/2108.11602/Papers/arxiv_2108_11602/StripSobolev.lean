module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.StripFourier
public import Papers.arxiv_2108_11602.ModeOperators

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Strip Sobolev Spaces, Biot–Savart Velocity Operators, and Classical Bridges

Strip-level $H^1_x$ and $H^1$ spaces and weak partial derivatives on
$L^2(\mathbb{T} \times \mathbb{R}; \mathbb{R})$, bounded non-shear Biot–Savart stream and velocity
operators $\Delta^{-1} \mathbb{P}_{\neq}$, $\nabla \Delta^{-1} \mathbb{P}_{\neq}$,
$\nabla^\perp \Delta^{-1} \mathbb{P}_{\neq}$, countable horizontal-band $L^\infty$ Biot–Savart
estimates, the one-dimensional shear Agmon inequality on `StripL2`, and classical $C^1$/$C^2 \cap
L^2$ bridges to `StripDefs` under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Strip $H^1$ spaces and weak derivatives: `stripModeCLM_neg_eq_modeConj`, `MemStripH1x`,
  `MemStripH1`, `memStripH1x_of_memStripH1`, `memStripH1_zero`, `memStripH1_add`,
  `memStripH1_smul`, `memStripH1_projZeroL2`, `memStripH1_projNonzeroL2`, `memStripH1_projModeL2`,
  `memStripH1_projModeL2_of_memModeH1`, `stripPartialX`, `stripModeCLM_stripPartialX`,
  `norm_stripPartialX_sq`, `stripPartialX_projZeroL2`, `stripPartialX_projModeL2`,
  `norm_stripPartialX_projModeL2`, `stripPartialY`, `stripModeCLM_stripPartialY`,
  `norm_stripPartialY_sq`, `stripGradNormSq`, `stripGradNormSq_eq_tsum`,
  `stripGradNormSq_projModeL2`, `stripGradNormSq_eq_tsum_projModeL2`
- Non-shear Biot–Savart operators: `stripInvLaplacianNonzero`, `stripStreamDx`, `stripStreamDy`,
  `stripVelNonzeroX`, `stripVelNonzeroY`, `stripModeCLM_stripStreamDx`,
  `stripModeCLM_stripStreamDy`, `norm_stripVelNonzero_sq_eq_streamGrad_sq`,
  `mul_sq_norm_stripStreamGrad_projModeL2_le`, `norm_stripStreamGrad_sq_le_projNonzeroL2`
- Bandwise $L^\infty$ Biot–Savart and shear Agmon bounds: `stripPairLinfty`,
  `measurable_stripPairLinfty`, `stripPairLinfty_streamGrad_le_tsum`,
  `stripPairLinfty_streamGrad_projModeL2_ne_top`, `stripPairLinfty_streamGrad_projModeL2_sq_le`,
  `stripPairLinfty_streamGrad_projModeL2_sq_le_of_memModeH1`,
  `eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero`, `eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero`
- Classical $C^1$/$C^2 \cap L^2$ bridges and witnesses: `stripModeCLM_toLp_partialX`,
  `memStripH1_toLp`, `stripPartialX_toLp`, `stripPartialY_toLp`,
  `stripModeCLM_toLp_eq_modeLaplacian`, `stripModeCLM_toLp_eq_invModeLaplacian`,
  `projNonzeroL2_toLp_perpGrad2D_fst_eq_stripVelNonzeroX`,
  `projNonzeroL2_toLp_perpGrad2D_snd_eq_stripVelNonzeroY`, `exists_nontrivial_memStripH1`

## Source correspondence

- Velocity-stream norm identity `(263)` (l. 263) and band elliptic bound `(429)` (l. 429):
  `stripInvLaplacianNonzero`, `stripStreamDx`, `stripStreamDy`, `stripVelNonzeroX`,
  `stripVelNonzeroY`, `norm_stripVelNonzero_sq_eq_streamGrad_sq`,
  `mul_sq_norm_stripStreamGrad_projModeL2_le`, `norm_stripStreamGrad_sq_le_projNonzeroL2`
- Minkowski reduction `\eqref{after minkowski}` and Biot–Savart $L^\infty$ bounds
  `\eqref{prima stima grad psi}`–`\eqref{seconda stima grad psi}` (ll. 409–419):
  `stripPairLinfty`, `stripPairLinfty_streamGrad_le_tsum`,
  `stripPairLinfty_streamGrad_projModeL2_sq_le`,
  `stripPairLinfty_streamGrad_projModeL2_sq_le_of_memModeH1`
- Shear velocity 1D Agmon bound `(610)` (l. 610): `eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero`,
  `eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero`

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Strip $H^1$ Predicates, Weak Partial Derivatives, and Gradient Parseval Identities -/

/-- Conjugate symmetry of horizontal Fourier modes in `ModeL2`: $a_{-j} = \overline{a_j}$. -/
theorem stripModeCLM_neg_eq_modeConj (j : ℤ) (f : StripL2) :
    stripModeCLM (-j) f = modeConj (stripModeCLM j f) :=
  Lp.ext_iff.mpr ((coeFn_stripModeCLM_neg j f).trans (coeFn_modeConj (stripModeCLM j f)).symm)

private lemma stripL2_ext_nonneg_modes {u v : StripL2}
    (h : ∀ k : ℕ, stripModeCLM (k : ℤ) u = stripModeCLM (k : ℤ) v) : u = v :=
  stripL2_ext_modes fun j ↦ by
    rcases le_or_gt 0 j with hj | hj
    · lift j to ℕ using hj; exact h j
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -(k : ℤ) := ⟨(-j).toNat, by omega⟩
      rw [stripModeCLM_neg_eq_modeConj, stripModeCLM_neg_eq_modeConj, h k]

private lemma isConjSymmModes_of_modeConj {b : ℤ → ModeL2}
    (hconj : ∀ j : ℤ, b (-j) = modeConj (b j))
    (hsum : Summable (fun j : ℤ ↦ ‖b j‖ ^ 2)) : IsConjSymmModes b :=
  ⟨fun j ↦ hconj j ▸ coeFn_modeConj (b j), hsum⟩

private lemma real_smul_modeL2 (c : ℝ) (w : ModeL2) : c • w = (c : ℂ) • w :=
  Lp.ext_iff.mpr <| by
    filter_upwards [Lp.coeFn_smul c w, Lp.coeFn_smul (c : ℂ) w] with y h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Horizontal Sobolev $H^1_x$ membership: $\sum_{j \in \mathbb{Z}} j^2 \|a_j\|^2 < \infty$. -/
def MemStripH1x (f : StripL2) : Prop :=
  Summable (fun j : ℤ ↦ (j : ℝ) ^ 2 * ‖stripModeCLM j f‖ ^ 2)
/-- Unfolding equivalence for `MemStripH1x`. -/
@[simp, grind =] lemma memStripH1x_iff {f : StripL2} :
    MemStripH1x f ↔ Summable (fun j : ℤ ↦ (j : ℝ) ^ 2 * ‖stripModeCLM j f‖ ^ 2) := Iff.rfl
/-- Full $H^1(\mathbb{T} \times \mathbb{R})$ membership on `StripL2`. -/
def MemStripH1 (f : StripL2) : Prop :=
  (∀ j : ℤ, MemModeH1 (stripModeCLM j f)) ∧
    Summable (fun j : ℤ ↦ (j : ℝ) ^ 2 * ‖stripModeCLM j f‖ ^ 2 +
      ‖modeDerivY (stripModeCLM j f)‖ ^ 2)
/-- Unfolding equivalence for `MemStripH1`. -/
@[simp, grind =] lemma memStripH1_iff {f : StripL2} :
    MemStripH1 f ↔ (∀ j : ℤ, MemModeH1 (stripModeCLM j f)) ∧
      Summable (fun j : ℤ ↦ (j : ℝ) ^ 2 * ‖stripModeCLM j f‖ ^ 2 +
        ‖modeDerivY (stripModeCLM j f)‖ ^ 2) := Iff.rfl
/-- Full strip $H^1$ regularity implies horizontal $H^1_x$ regularity. -/
theorem memStripH1x_of_memStripH1 {f : StripL2} (hf : MemStripH1 f) : MemStripH1x f :=
  hf.2.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
    le_add_of_nonneg_right (sq_nonneg ‖modeDerivY (stripModeCLM j f)‖)
/-- Vertical mode derivatives of $f \in H^1$ have $\ell^2$-summable norms across $\mathbb{Z}$. -/
theorem summable_norm_modeDerivY_sq_of_memStripH1 {f : StripL2} (hf : MemStripH1 f) :
    Summable (fun j : ℤ ↦ ‖modeDerivY (stripModeCLM j f)‖ ^ 2) :=
  hf.2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦ le_add_of_nonneg_left (by positivity)
/-- The zero element belongs to `MemStripH1x`. -/
theorem memStripH1x_zero : MemStripH1x 0 := by simp [memStripH1x_iff]
/-- Closure of `MemStripH1x` under addition. -/
theorem memStripH1x_add {f g : StripL2} (hf : MemStripH1x f) (hg : MemStripH1x g) :
    MemStripH1x (f + g) :=
  ((hf.add hg).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
    rw [map_add]
    nlinarith [norm_add_sq_le_two_mul (stripModeCLM j f) (stripModeCLM j g), sq_nonneg (j : ℝ)]
/-- Closure of `MemStripH1x` under scalar multiplication. -/
theorem memStripH1x_smul (c : ℝ) {f : StripL2} (hf : MemStripH1x f) : MemStripH1x (c • f) :=
  (hf.mul_left (c ^ 2)).congr fun j ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
/-- Closure of `MemStripH1x` under negation. -/
theorem memStripH1x_neg {f : StripL2} (hf : MemStripH1x f) : MemStripH1x (-f) := by
  simpa using memStripH1x_smul (-1 : ℝ) hf
/-- Closure of `MemStripH1x` under subtraction. -/
theorem memStripH1x_sub {f g : StripL2} (hf : MemStripH1x f) (hg : MemStripH1x g) :
    MemStripH1x (f - g) := sub_eq_add_neg f g ▸ memStripH1x_add hf (memStripH1x_neg hg)
/-- Every shear projection `projZeroL2 f` unconditionally belongs to `MemStripH1x`. -/
theorem memStripH1x_projZeroL2 (f : StripL2) : MemStripH1x (projZeroL2 f) :=
  summable_zero.congr fun j ↦ by
    rw [stripModeCLM_projZeroL2]; split_ifs with hj; · subst hj; simp
    · simp
/-- Non-shear projection preserves and reflects `MemStripH1x`. -/
theorem memStripH1x_projNonzeroL2_iff {f : StripL2} :
    MemStripH1x (projNonzeroL2 f) ↔ MemStripH1x f :=
  summable_congr fun j ↦ by
    rw [stripModeCLM_projNonzeroL2]; split_ifs with hj; · subst hj; simp
    · rfl
/-- Every single Fourier band `projModeL2 k f` unconditionally belongs to `MemStripH1x`. -/
theorem memStripH1x_projModeL2 (k : ℕ) (f : StripL2) : MemStripH1x (projModeL2 k f) :=
  summable_of_ne_finset_zero (s := {(k : ℤ), -(k : ℤ)}) fun j hj ↦ by
    have hjk : j.natAbs ≠ k := fun h ↦ by
      rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp at hj
    simp [stripModeCLM_projModeL2, hjk]
/-- The zero element belongs to `MemStripH1`. -/
theorem memStripH1_zero : MemStripH1 0 := by simp [memStripH1_iff]
/-- Closure of `MemStripH1` under addition. -/
theorem memStripH1_add {f g : StripL2} (hf : MemStripH1 f) (hg : MemStripH1 g) :
    MemStripH1 (f + g) := by
  refine ⟨fun j ↦ by rw [map_add]; exact memModeH1_add (hf.1 j) (hg.1 j), ?_⟩
  refine ((hf.2.add hg.2).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  rw [map_add, modeDerivY_add (hf.1 j) (hg.1 j)]
  have h1 := norm_add_sq_le_two_mul (stripModeCLM j f) (stripModeCLM j g)
  have h2 :=
    norm_add_sq_le_two_mul (modeDerivY (stripModeCLM j f)) (modeDerivY (stripModeCLM j g))
  nlinarith [sq_nonneg (j : ℝ)]
/-- Closure of `MemStripH1` under scalar multiplication. -/
theorem memStripH1_smul (c : ℝ) {f : StripL2} (hf : MemStripH1 f) : MemStripH1 (c • f) := by
  refine ⟨fun j ↦ by rw [map_smul]; exact memModeH1_smul_real c (hf.1 j), ?_⟩
  refine (hf.2.mul_left (c ^ 2)).congr fun j ↦ ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, real_smul_modeL2 c (stripModeCLM j f),
    modeDerivY_smul (c : ℂ) (hf.1 j), norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]; ring
/-- Closure of `MemStripH1` under negation. -/
theorem memStripH1_neg {f : StripL2} (hf : MemStripH1 f) : MemStripH1 (-f) := by
  simpa using memStripH1_smul (-1 : ℝ) hf
/-- Closure of `MemStripH1` under subtraction. -/
theorem memStripH1_sub {f g : StripL2} (hf : MemStripH1 f) (hg : MemStripH1 g) :
    MemStripH1 (f - g) := sub_eq_add_neg f g ▸ memStripH1_add hf (memStripH1_neg hg)
/-- If mode $k$ of $f$ lies in `MemModeH1`, then `projModeL2 k f` lies in `MemStripH1`. -/
theorem memStripH1_projModeL2_of_memModeH1 {k : ℕ} {f : StripL2}
    (hk : MemModeH1 (stripModeCLM (k : ℤ) f)) : MemStripH1 (projModeL2 k f) := by
  refine ⟨fun j ↦ ?_, summable_of_ne_finset_zero (s := {(k : ℤ), -(k : ℤ)}) fun j hj ↦ ?_⟩
  · rw [stripModeCLM_projModeL2]; split_ifs with hjk
    · rcases Int.natAbs_eq_iff.mp hjk with rfl | rfl
      · exact hk
      · rw [stripModeCLM_neg_eq_modeConj]; exact memModeH1_modeConj hk
    · exact memModeH1_zero
  · have hjk : j.natAbs ≠ k := fun h ↦ by
      rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp at hj
    simp [stripModeCLM_projModeL2, hjk]
/-- Closure of `MemStripH1` under single-band projection `projModeL2 k`. -/
theorem memStripH1_projModeL2 (k : ℕ) {f : StripL2} (hf : MemStripH1 f) :
    MemStripH1 (projModeL2 k f) := memStripH1_projModeL2_of_memModeH1 (hf.1 (k : ℤ))
/-- Closure of `MemStripH1` under zero-mode projection `projZeroL2`. -/
theorem memStripH1_projZeroL2 {f : StripL2} (hf : MemStripH1 f) : MemStripH1 (projZeroL2 f) :=
  projModeL2_zero ▸ memStripH1_projModeL2 0 hf
/-- Closure of `MemStripH1` under non-shear projection `projNonzeroL2`. -/
theorem memStripH1_projNonzeroL2 {f : StripL2} (hf : MemStripH1 f) :
    MemStripH1 (projNonzeroL2 f) :=
  projNonzeroL2_def ▸ memStripH1_sub hf (memStripH1_projZeroL2 hf)

/-- Weak horizontal derivative $\partial_x f$ on `StripL2` (`0` outside `MemStripH1x`). -/
def stripPartialX (f : StripL2) : StripL2 :=
  @ite StripL2 (MemStripH1x f) (Classical.propDecidable _)
    (stripOfModes (fun j : ℤ ↦ (Complex.I * (j : ℂ)) • stripModeCLM j f)) 0
/-- Definitional formula for `stripPartialX`. -/
lemma stripPartialX_def (f : StripL2) :
    stripPartialX f = @ite StripL2 (MemStripH1x f) (Classical.propDecidable _)
      (stripOfModes (fun j : ℤ ↦ (Complex.I * (j : ℂ)) • stripModeCLM j f)) 0 := by rfl
/-- Conjugate symmetry and $\ell^2$-summability of $j \mapsto i j a_j$ on `MemStripH1x`. -/
theorem isConjSymmModes_partialX_modes {f : StripL2} (hf : MemStripH1x f) :
    IsConjSymmModes (fun j : ℤ ↦ (Complex.I * (j : ℂ)) • stripModeCLM j f) :=
  isConjSymmModes_of_modeConj
    (fun j ↦ by rw [stripModeCLM_neg_eq_modeConj, modeConj_smul_complex]; congr 1; simp)
    (hf.congr fun j ↦ by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs])
private lemma stripPartialX_eq_stripOfModes {f : StripL2} (hf : MemStripH1x f) :
    stripPartialX f = stripOfModes (fun j : ℤ ↦ (Complex.I * (j : ℂ)) • stripModeCLM j f) := by
  rw [stripPartialX_def]; split_ifs; rfl
/-- Horizontal Fourier modes of `stripPartialX f` for $f \in \mathrm{MemStripH1x}$. -/
theorem stripModeCLM_stripPartialX {f : StripL2} (hf : MemStripH1x f) (j : ℤ) :
    stripModeCLM j (stripPartialX f) = (Complex.I * (j : ℂ)) • stripModeCLM j f := by
  rw [stripPartialX_eq_stripOfModes hf]
  exact stripModeCLM_stripOfModes (isConjSymmModes_partialX_modes hf) j
/-- Parseval identity $\|\partial_x f\|_{L^2}^2 = 2\pi \sum_{j \in \mathbb{Z}} j^2 \|a_j\|^2$. -/
theorem norm_stripPartialX_sq {f : StripL2} (hf : MemStripH1x f) :
    ‖stripPartialX f‖ ^ 2 = 2 * Real.pi * ∑' j : ℤ, (j : ℝ) ^ 2 * ‖stripModeCLM j f‖ ^ 2 := by
  rw [stripPartialX_eq_stripOfModes hf, norm_stripOfModes_sq (isConjSymmModes_partialX_modes hf)]
  congr 1; refine tsum_congr fun j ↦ ?_
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
/-- `stripPartialX` maps `0` to `0`. -/
@[simp, grind =] theorem stripPartialX_zero : stripPartialX 0 = 0 :=
  stripL2_ext_modes fun j ↦ by simp [stripModeCLM_stripPartialX memStripH1x_zero]
/-- Linearity of `stripPartialX` under addition on `MemStripH1x`. -/
theorem stripPartialX_add {f g : StripL2} (hf : MemStripH1x f) (hg : MemStripH1x g) :
    stripPartialX (f + g) = stripPartialX f + stripPartialX g :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialX (memStripH1x_add hf hg), map_add, map_add,
      stripModeCLM_stripPartialX hf, stripModeCLM_stripPartialX hg, smul_add]
/-- Linearity of `stripPartialX` under scalar multiplication on `MemStripH1x`. -/
theorem stripPartialX_smul (c : ℝ) {f : StripL2} (hf : MemStripH1x f) :
    stripPartialX (c • f) = c • stripPartialX f :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialX (memStripH1x_smul c hf), map_smul, map_smul,
      stripModeCLM_stripPartialX hf, real_smul_modeL2 c, real_smul_modeL2 c, smul_comm]
/-- Linearity of `stripPartialX` under negation on `MemStripH1x`. -/
theorem stripPartialX_neg {f : StripL2} (hf : MemStripH1x f) :
    stripPartialX (-f) = -stripPartialX f := by simpa using stripPartialX_smul (-1 : ℝ) hf
/-- Linearity of `stripPartialX` under subtraction on `MemStripH1x`. -/
theorem stripPartialX_sub {f g : StripL2} (hf : MemStripH1x f) (hg : MemStripH1x g) :
    stripPartialX (f - g) = stripPartialX f - stripPartialX g := by
  rw [sub_eq_add_neg, stripPartialX_add hf (memStripH1x_neg hg), stripPartialX_neg hg,
    sub_eq_add_neg]
/-- Horizontal derivative of any shear projection `projZeroL2 f` vanishes. -/
@[simp, grind =] theorem stripPartialX_projZeroL2 (f : StripL2) :
    stripPartialX (projZeroL2 f) = 0 :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialX (memStripH1x_projZeroL2 f), stripModeCLM_projZeroL2, map_zero]
    split_ifs with hj; · subst hj; simp
    · simp
/-- Zero-mode projection of `stripPartialX f` vanishes. -/
@[simp, grind =] theorem projZeroL2_stripPartialX (f : StripL2) :
    projZeroL2 (stripPartialX f) = 0 := by
  by_cases hf : MemStripH1x f
  · exact stripL2_ext_modes fun j ↦ by
      rw [stripModeCLM_projZeroL2, map_zero]; split_ifs with hj
      · subst hj; simp [stripModeCLM_stripPartialX hf]
      · rfl
  · have h0 : stripPartialX f = 0 := by rw [stripPartialX_def]; split_ifs; rfl
    simp [h0]
/-- Non-shear projection absorbs into `stripPartialX` on the right. -/
@[simp, grind =] theorem stripPartialX_projNonzeroL2 (f : StripL2) :
    stripPartialX (projNonzeroL2 f) = stripPartialX f := by
  by_cases hf : MemStripH1x f
  · have hfn : MemStripH1x (projNonzeroL2 f) := memStripH1x_projNonzeroL2_iff.mpr hf
    exact stripL2_ext_modes fun j ↦ by
      rw [stripModeCLM_stripPartialX hfn, stripModeCLM_stripPartialX hf,
        stripModeCLM_projNonzeroL2]
      split_ifs with hj; · subst hj; simp
      · rfl
  · have hfn : ¬ MemStripH1x (projNonzeroL2 f) := mt memStripH1x_projNonzeroL2_iff.mp hf
    rw [stripPartialX_def, stripPartialX_def]; split_ifs; rfl
/-- Non-shear projection absorbs `stripPartialX` on the left. -/
@[simp, grind =] theorem projNonzeroL2_stripPartialX (f : StripL2) :
    projNonzeroL2 (stripPartialX f) = stripPartialX f := by
  rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply, projZeroL2_stripPartialX,
    sub_zero]
/-- Single-band representation of `stripPartialX (projModeL2 k f)` for all $k$ and $f$. -/
theorem stripPartialX_projModeL2 (k : ℕ) (f : StripL2) :
    stripPartialX (projModeL2 k f) =
      embedModePosCLM k ((Complex.I * (k : ℂ)) • stripModeCLM (k : ℤ) f) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · refine stripL2_ext_nonneg_modes fun m ↦ ?_
    rw [stripModeCLM_stripPartialX (memStripH1x_projModeL2 k f), stripModeCLM_projModeL2,
      Int.natAbs_natCast]
    by_cases hmk : m = k
    · subst hmk; simp [stripModeCLM_embedModePosCLM_pos hk]
    · simp [hmk, stripModeCLM_embedModePosCLM_other hk (j := (m : ℤ)) (by simpa using hmk)]
/-- Commutation of `projModeL2 k` with `stripPartialX` on `MemStripH1x`. -/
theorem projModeL2_stripPartialX {f : StripL2} (hf : MemStripH1x f) (k : ℕ) :
    projModeL2 k (stripPartialX f) = stripPartialX (projModeL2 k f) := by
  rw [stripPartialX_projModeL2, projModeL2_def, ContinuousLinearMap.comp_apply,
    stripModeCLM_stripPartialX hf, Int.cast_natCast]
/-- Band derivative norm identity $\|\partial_x (\mathbb{P}_k f)\|_{L^2} = k \|\mathbb{P}_k
f\|_{L^2}$. -/
theorem norm_stripPartialX_projModeL2 (k : ℕ) (f : StripL2) :
    ‖stripPartialX (projModeL2 k f)‖ = (k : ℝ) * ‖projModeL2 k f‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [stripPartialX_projModeL2, norm_embedModePosCLM_sq hk, norm_smul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_natCast, mul_pow, ← mul_assoc,
      mul_comm (4 * Real.pi) ((k : ℝ) ^ 2), mul_assoc, ← norm_projModeL2_sq hk f, mul_pow]

/-- Weak vertical derivative $\partial_y f$ on `StripL2` (`0` outside `MemStripH1`). -/
def stripPartialY (f : StripL2) : StripL2 :=
  @ite StripL2 (MemStripH1 f) (Classical.propDecidable _)
    (stripOfModes (fun j : ℤ ↦ modeDerivY (stripModeCLM j f))) 0
/-- Definitional formula for `stripPartialY`. -/
lemma stripPartialY_def (f : StripL2) :
    stripPartialY f = @ite StripL2 (MemStripH1 f) (Classical.propDecidable _)
      (stripOfModes (fun j : ℤ ↦ modeDerivY (stripModeCLM j f))) 0 := by rfl
/-- Conjugate symmetry and $\ell^2$-summability of $j \mapsto \partial_y a_j$ on `MemStripH1`. -/
theorem isConjSymmModes_partialY_modes {f : StripL2} (hf : MemStripH1 f) :
    IsConjSymmModes (fun j : ℤ ↦ modeDerivY (stripModeCLM j f)) :=
  isConjSymmModes_of_modeConj
    (fun j ↦ by rw [stripModeCLM_neg_eq_modeConj, modeDerivY_modeConj (hf.1 j)])
    (summable_norm_modeDerivY_sq_of_memStripH1 hf)
private lemma stripPartialY_eq_stripOfModes {f : StripL2} (hf : MemStripH1 f) :
    stripPartialY f = stripOfModes (fun j : ℤ ↦ modeDerivY (stripModeCLM j f)) := by
  rw [stripPartialY_def]; split_ifs; rfl
/-- Horizontal Fourier modes of `stripPartialY f` for $f \in \mathrm{MemStripH1}$. -/
theorem stripModeCLM_stripPartialY {f : StripL2} (hf : MemStripH1 f) (j : ℤ) :
    stripModeCLM j (stripPartialY f) = modeDerivY (stripModeCLM j f) := by
  rw [stripPartialY_eq_stripOfModes hf]
  exact stripModeCLM_stripOfModes (isConjSymmModes_partialY_modes hf) j
/-- Parseval identity $\|\partial_y f\|_{L^2}^2 = 2\pi \sum_{j \in \mathbb{Z}} \|\partial_y
a_j\|^2$. -/
theorem norm_stripPartialY_sq {f : StripL2} (hf : MemStripH1 f) :
    ‖stripPartialY f‖ ^ 2 = 2 * Real.pi * ∑' j : ℤ, ‖modeDerivY (stripModeCLM j f)‖ ^ 2 := by
  rw [stripPartialY_eq_stripOfModes hf, norm_stripOfModes_sq (isConjSymmModes_partialY_modes hf)]
/-- `stripPartialY` maps `0` to `0`. -/
@[simp, grind =] theorem stripPartialY_zero : stripPartialY 0 = 0 :=
  stripL2_ext_modes fun j ↦ by simp [stripModeCLM_stripPartialY memStripH1_zero]
/-- Linearity of `stripPartialY` under addition on `MemStripH1`. -/
theorem stripPartialY_add {f g : StripL2} (hf : MemStripH1 f) (hg : MemStripH1 g) :
    stripPartialY (f + g) = stripPartialY f + stripPartialY g :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialY (memStripH1_add hf hg), map_add, map_add,
      modeDerivY_add (hf.1 j) (hg.1 j), stripModeCLM_stripPartialY hf,
      stripModeCLM_stripPartialY hg]
/-- Linearity of `stripPartialY` under scalar multiplication on `MemStripH1`. -/
theorem stripPartialY_smul (c : ℝ) {f : StripL2} (hf : MemStripH1 f) :
    stripPartialY (c • f) = c • stripPartialY f :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialY (memStripH1_smul c hf), map_smul, map_smul,
      stripModeCLM_stripPartialY hf, real_smul_modeL2 c, real_smul_modeL2 c,
      modeDerivY_smul (c : ℂ) (hf.1 j)]
/-- Linearity of `stripPartialY` under negation on `MemStripH1`. -/
theorem stripPartialY_neg {f : StripL2} (hf : MemStripH1 f) :
    stripPartialY (-f) = -stripPartialY f := by simpa using stripPartialY_smul (-1 : ℝ) hf
/-- Linearity of `stripPartialY` under subtraction on `MemStripH1`. -/
theorem stripPartialY_sub {f g : StripL2} (hf : MemStripH1 f) (hg : MemStripH1 g) :
    stripPartialY (f - g) = stripPartialY f - stripPartialY g := by
  rw [sub_eq_add_neg, stripPartialY_add hf (memStripH1_neg hg), stripPartialY_neg hg,
    sub_eq_add_neg]
/-- Commutation of `projModeL2 k` with `stripPartialY` on `MemStripH1`. -/
theorem projModeL2_stripPartialY {f : StripL2} (hf : MemStripH1 f) (k : ℕ) :
    projModeL2 k (stripPartialY f) = stripPartialY (projModeL2 k f) :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projModeL2, stripModeCLM_stripPartialY (memStripH1_projModeL2 k hf),
      stripModeCLM_projModeL2, stripModeCLM_stripPartialY hf]
    split_ifs <;> simp
/-- Commutation of `projZeroL2` with `stripPartialY` on `MemStripH1`. -/
theorem projZeroL2_stripPartialY {f : StripL2} (hf : MemStripH1 f) :
    projZeroL2 (stripPartialY f) = stripPartialY (projZeroL2 f) :=
  projModeL2_zero ▸ projModeL2_stripPartialY hf 0
/-- Commutation of `projNonzeroL2` with `stripPartialY` on `MemStripH1`. -/
theorem projNonzeroL2_stripPartialY {f : StripL2} (hf : MemStripH1 f) :
    projNonzeroL2 (stripPartialY f) = stripPartialY (projNonzeroL2 f) :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projNonzeroL2, stripModeCLM_stripPartialY (memStripH1_projNonzeroL2 hf),
      stripModeCLM_projNonzeroL2, stripModeCLM_stripPartialY hf]
    split_ifs <;> simp

/-- Squared $L^2$ gradient norm $\|\nabla f\|_{L^2}^2 = \|\partial_x f\|_{L^2}^2 + \|\partial_y
f\|_{L^2}^2$ on `StripL2`. -/
def stripGradNormSq (f : StripL2) : ℝ := ‖stripPartialX f‖ ^ 2 + ‖stripPartialY f‖ ^ 2
/-- Definitional formula for `stripGradNormSq`. -/
lemma stripGradNormSq_def (f : StripL2) :
    stripGradNormSq f = ‖stripPartialX f‖ ^ 2 + ‖stripPartialY f‖ ^ 2 := by rfl
/-- Nonnegativity of `stripGradNormSq`. -/
theorem stripGradNormSq_nonneg (f : StripL2) : 0 ≤ stripGradNormSq f := by
  rw [stripGradNormSq_def]; positivity
/-- `stripGradNormSq` vanishes at `0`. -/
@[simp, grind =] theorem stripGradNormSq_zero : stripGradNormSq 0 = 0 := by
  simp [stripGradNormSq_def]
/-- Modewise Parseval expansion of `stripGradNormSq f` for $f \in \mathrm{MemStripH1}$. -/
theorem stripGradNormSq_eq_tsum {f : StripL2} (hf : MemStripH1 f) :
    stripGradNormSq f = 2 * Real.pi * ∑' j : ℤ,
      ((j : ℝ) ^ 2 * ‖stripModeCLM j f‖ ^ 2 + ‖modeDerivY (stripModeCLM j f)‖ ^ 2) := by
  have hx := memStripH1x_of_memStripH1 hf
  have hy := summable_norm_modeDerivY_sq_of_memStripH1 hf
  rw [stripGradNormSq_def, norm_stripPartialX_sq hx, norm_stripPartialY_sq hf, ← mul_add,
    hx.tsum_add hy]
/-- Single-band gradient norm formula $\|\nabla (\mathbb{P}_k f)\|_{L^2}^2 =
4\pi (k^2 \|a_k\|^2 + \|\partial_y a_k\|^2)$ for $k \neq 0$ and $a_k \in H^1(\mathbb{R})$. -/
theorem stripGradNormSq_projModeL2 {k : ℕ} (hk : k ≠ 0) {f : StripL2}
    (hk_h1 : MemModeH1 (stripModeCLM (k : ℤ) f)) :
    stripGradNormSq (projModeL2 k f) =
      4 * Real.pi * ((k : ℝ) ^ 2 * ‖stripModeCLM (k : ℤ) f‖ ^ 2 +
        ‖modeDerivY (stripModeCLM (k : ℤ) f)‖ ^ 2) := by
  have hne : (-(k : ℤ)) ≠ (k : ℤ) := by omega
  let s : Finset ℤ := {(k : ℤ), -(k : ℤ)}
  rw [stripGradNormSq_eq_tsum (memStripH1_projModeL2_of_memModeH1 hk_h1),
    tsum_eq_sum (s := s) fun j hj ↦ by
      have hjk : j.natAbs ≠ k := fun h ↦ by
        rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp [s] at hj
      simp [stripModeCLM_projModeL2, hjk],
    Finset.sum_pair hne.symm]
  have h1 : stripModeCLM (k : ℤ) (projModeL2 k f) = stripModeCLM (k : ℤ) f := by
    simp [stripModeCLM_projModeL2]
  have h2 : stripModeCLM (-(k : ℤ)) (projModeL2 k f) = modeConj (stripModeCLM (k : ℤ) f) := by
    simp [stripModeCLM_projModeL2, stripModeCLM_neg_eq_modeConj]
  rw [h1, h2, norm_modeConj, modeDerivY_modeConj hk_h1, norm_modeConj, Int.cast_neg, neg_sq,
    Int.cast_natCast]; ring
/-- Band orthogonality $\|\nabla f\|_{L^2}^2 = \sum_{k=0}^\infty \|\nabla (\mathbb{P}_k
f)\|_{L^2}^2$. -/
theorem stripGradNormSq_eq_tsum_projModeL2 {f : StripL2} (hf : MemStripH1 f) :
    stripGradNormSq f = ∑' k : ℕ, stripGradNormSq (projModeL2 k f) := by
  have hx := memStripH1x_of_memStripH1 hf
  have hsx : Summable (fun k : ℕ ↦ ‖stripPartialX (projModeL2 k f)‖ ^ 2) := by
    simpa only [projModeL2_stripPartialX hx] using summable_norm_projModeL2_sq (stripPartialX f)
  have hsy : Summable (fun k : ℕ ↦ ‖stripPartialY (projModeL2 k f)‖ ^ 2) := by
    simpa only [projModeL2_stripPartialY hf] using summable_norm_projModeL2_sq (stripPartialY f)
  rw [stripGradNormSq_def, norm_stripL2_sq_eq_tsum_projModeL2 (stripPartialX f),
    norm_stripL2_sq_eq_tsum_projModeL2 (stripPartialY f)]
  simp_rw [projModeL2_stripPartialX hx, projModeL2_stripPartialY hf, ← hsx.tsum_add hsy,
    stripGradNormSq_def]

/-! ### 2. Strip Non-Shear Biot–Savart Stream and Velocity Operators -/

private def mkStripModeMultiplierCLM (T : ℤ → ModeL2 →L[ℂ] ModeL2)
    (hconj : ∀ (j : ℤ) (w : ModeL2), T (-j) (modeConj w) = modeConj (T j w))
    (hbound : ∀ j : ℤ, ‖T j‖ ≤ 1) : StripL2 →L[ℝ] StripL2 :=
  have hle_pt : ∀ (j : ℤ) (f : StripL2), ‖T j (stripModeCLM j f)‖ ^ 2 ≤ ‖stripModeCLM j f‖ ^ 2 :=
    fun j f ↦ pow_le_pow_left₀ (norm_nonneg _) (((T j).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)).trans_eq (one_mul _))) 2
  have hsymm : ∀ f : StripL2, IsConjSymmModes (fun j : ℤ ↦ T j (stripModeCLM j f)) := fun f ↦
    isConjSymmModes_of_modeConj (fun j ↦ by rw [stripModeCLM_neg_eq_modeConj, hconj])
      ((summable_norm_stripModeCLM_sq f).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ hle_pt j f)
  LinearMap.mkContinuous
    { toFun := fun f ↦ stripOfModes (fun j : ℤ ↦ T j (stripModeCLM j f))
      map_add' := fun f g ↦ stripL2_ext_modes fun j ↦ by
        rw [stripModeCLM_stripOfModes (hsymm (f + g)), map_add, map_add, map_add,
          stripModeCLM_stripOfModes (hsymm f), stripModeCLM_stripOfModes (hsymm g)]
      map_smul' := fun c f ↦ stripL2_ext_modes fun j ↦ by
        rw [RingHom.id_apply, stripModeCLM_stripOfModes (hsymm (c • f)),
          (stripModeCLM j).map_smul c f, (stripModeCLM j).map_smul c (stripOfModes _),
          stripModeCLM_stripOfModes (hsymm f), real_smul_modeL2 c, real_smul_modeL2 c,
          (T j).map_smul] }
    1 fun f ↦ by
      change ‖stripOfModes (fun j : ℤ ↦ T j (stripModeCLM j f))‖ ≤ 1 * ‖f‖
      rw [one_mul]; refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg f)).2
      rw [norm_stripOfModes_sq (hsymm f), norm_stripL2_sq_eq_tsum f]
      exact mul_le_mul_of_nonneg_left
        (Summable.tsum_le_tsum (fun j ↦ hle_pt j f) (hsymm f).2 (summable_norm_stripModeCLM_sq f))
        Real.two_pi_pos.le

private lemma stripModeCLM_mkStripModeMultiplierCLM (T : ℤ → ModeL2 →L[ℂ] ModeL2)
    (hconj : ∀ (j : ℤ) (w : ModeL2), T (-j) (modeConj w) = modeConj (T j w))
    (hbound : ∀ j : ℤ, ‖T j‖ ≤ 1) (j : ℤ) (f : StripL2) :
    stripModeCLM j (mkStripModeMultiplierCLM T hconj hbound f) = T j (stripModeCLM j f) :=
  stripModeCLM_stripOfModes (isConjSymmModes_of_modeConj
    (fun m ↦ by rw [stripModeCLM_neg_eq_modeConj, hconj])
    ((summable_norm_stripModeCLM_sq f).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦
      pow_le_pow_left₀ (norm_nonneg _) (((T m).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (hbound m) (norm_nonneg _)).trans_eq (one_mul _))) 2)) j

private lemma one_le_abs_intCast {j : ℤ} (hj : j ≠ 0) : (1 : ℝ) ≤ |(j : ℝ)| := by
  exact_mod_cast Int.one_le_abs hj
private lemma norm_invModeLaplacian_le_one (j : ℤ) : ‖invModeLaplacian j‖ ≤ 1 := by
  by_cases hj : j = 0; · subst hj; simp
  · have := one_le_abs_intCast hj
    exact (norm_invModeLaplacian_le hj).trans
      (inv_le_one_of_one_le₀ (by rw [← sq_abs]; nlinarith))
private lemma norm_modeStreamDx_le_one (j : ℤ) : ‖modeStreamDx j‖ ≤ 1 := by
  by_cases hj : j = 0; · subst hj; simp
  · exact (norm_modeStreamDx_le hj).trans (inv_le_one_of_one_le₀ (one_le_abs_intCast hj))
private lemma norm_modeStreamDy_le_one (j : ℤ) : ‖modeStreamDy j‖ ≤ 1 := by
  by_cases hj : j = 0; · subst hj; simp
  · have := one_le_abs_intCast hj
    exact (norm_modeStreamDy_le hj).trans (inv_le_one_of_one_le₀ (by linarith))

/-- Bounded non-shear inverse Laplacian $\Delta^{-1} \mathbb{P}_{\neq}$ on `StripL2`. -/
def stripInvLaplacianNonzero : StripL2 →L[ℝ] StripL2 :=
  mkStripModeMultiplierCLM invModeLaplacian
    (fun j w ↦ by rw [invModeLaplacian_neg_mode, invModeLaplacian_modeConj])
    norm_invModeLaplacian_le_one
/-- Bounded non-shear horizontal stream derivative $\partial_x \Delta^{-1} \mathbb{P}_{\neq}$ on
`StripL2`. -/
def stripStreamDx : StripL2 →L[ℝ] StripL2 :=
  mkStripModeMultiplierCLM modeStreamDx
    (fun j w ↦ by simpa using modeStreamDx_modeConj (-j) w) norm_modeStreamDx_le_one
/-- Bounded non-shear vertical stream derivative $\partial_y \Delta^{-1} \mathbb{P}_{\neq}$ on
`StripL2`. -/
def stripStreamDy : StripL2 →L[ℝ] StripL2 :=
  mkStripModeMultiplierCLM modeStreamDy
    (fun j w ↦ by rw [modeStreamDy_neg_mode, modeStreamDy_modeConj]) norm_modeStreamDy_le_one
/-- Non-shear horizontal Biot–Savart velocity $\tilde{u}_1 = -\partial_y \Delta^{-1}
\mathbb{P}_{\neq}$. -/
def stripVelNonzeroX : StripL2 →L[ℝ] StripL2 := -stripStreamDy
/-- Non-shear vertical Biot–Savart velocity $\tilde{u}_2 = \partial_x \Delta^{-1}
\mathbb{P}_{\neq}$. -/
def stripVelNonzeroY : StripL2 →L[ℝ] StripL2 := stripStreamDx
/-- Definitional formula for `stripVelNonzeroX`. -/
lemma stripVelNonzeroX_def : stripVelNonzeroX = -stripStreamDy := by rfl
/-- Definitional formula for `stripVelNonzeroY`. -/
lemma stripVelNonzeroY_def : stripVelNonzeroY = stripStreamDx := by rfl
/-- Pointwise operator evaluation for `stripVelNonzeroX`. -/
@[simp, grind =] theorem stripVelNonzeroX_apply (f : StripL2) :
    stripVelNonzeroX f = -stripStreamDy f := by rfl
/-- Pointwise operator evaluation for `stripVelNonzeroY`. -/
@[simp, grind =] theorem stripVelNonzeroY_apply (f : StripL2) :
    stripVelNonzeroY f = stripStreamDx f := by rfl
/-- Horizontal Fourier mode extraction for `stripInvLaplacianNonzero`. -/
@[simp, grind =] theorem stripModeCLM_stripInvLaplacianNonzero (j : ℤ) (f : StripL2) :
    stripModeCLM j (stripInvLaplacianNonzero f) = invModeLaplacian j (stripModeCLM j f) :=
  stripModeCLM_mkStripModeMultiplierCLM _ _ _ j f
/-- Horizontal Fourier mode extraction for `stripStreamDx`. -/
@[simp, grind =] theorem stripModeCLM_stripStreamDx (j : ℤ) (f : StripL2) :
    stripModeCLM j (stripStreamDx f) = modeStreamDx j (stripModeCLM j f) :=
  stripModeCLM_mkStripModeMultiplierCLM _ _ _ j f
/-- Horizontal Fourier mode extraction for `stripStreamDy`. -/
@[simp, grind =] theorem stripModeCLM_stripStreamDy (j : ℤ) (f : StripL2) :
    stripModeCLM j (stripStreamDy f) = modeStreamDy j (stripModeCLM j f) :=
  stripModeCLM_mkStripModeMultiplierCLM _ _ _ j f
/-- Horizontal Fourier mode extraction for `stripVelNonzeroX`. -/
theorem stripModeCLM_stripVelNonzeroX (j : ℤ) (f : StripL2) :
    stripModeCLM j (stripVelNonzeroX f) = -modeStreamDy j (stripModeCLM j f) := by
  rw [stripVelNonzeroX_apply, map_neg, stripModeCLM_stripStreamDy]
/-- Horizontal Fourier mode extraction for `stripVelNonzeroY`. -/
theorem stripModeCLM_stripVelNonzeroY (j : ℤ) (f : StripL2) :
    stripModeCLM j (stripVelNonzeroY f) = modeStreamDx j (stripModeCLM j f) :=
  stripModeCLM_stripStreamDx j f

private lemma nonShearOp_props {L : StripL2 →L[ℝ] StripL2} {T : ℤ → ModeL2 →L[ℂ] ModeL2}
    (hmode : ∀ (j : ℤ) (f : StripL2), stripModeCLM j (L f) = T j (stripModeCLM j f))
    (h0 : T 0 = 0) :
    (∀ f, L (projZeroL2 f) = 0) ∧ (∀ f, projZeroL2 (L f) = 0) ∧
      (∀ f, L (projNonzeroL2 f) = L f) ∧ (∀ f, projNonzeroL2 (L f) = L f) ∧
      (∀ k f, L (projModeL2 k f) = projModeL2 k (L f)) := by
  have hz1 : ∀ f, L (projZeroL2 f) = 0 := fun f ↦ stripL2_ext_modes fun j ↦ by
    rw [hmode, stripModeCLM_projZeroL2, map_zero]; split_ifs with hj
    · subst hj; simp [h0]
    · simp
  have hz2 : ∀ f, projZeroL2 (L f) = 0 := fun f ↦ stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projZeroL2, map_zero]; split_ifs with hj
    · subst hj; simp [hmode, h0]
    · rfl
  refine ⟨hz1, hz2, fun f ↦ by rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply,
    map_sub, hz1, sub_zero], fun f ↦ by rw [projNonzeroL2_def, sub_apply,
    ContinuousLinearMap.id_apply, hz2, sub_zero], fun k f ↦ stripL2_ext_modes fun j ↦ by
    rw [hmode, stripModeCLM_projModeL2, stripModeCLM_projModeL2, hmode]; split_ifs <;> simp⟩

/-- `stripInvLaplacianNonzero` annihilates shear modes `projZeroL2 f`. -/
@[simp, grind =] theorem stripInvLaplacianNonzero_projZeroL2 (f : StripL2) :
    stripInvLaplacianNonzero (projZeroL2 f) = 0 :=
  (nonShearOp_props stripModeCLM_stripInvLaplacianNonzero invModeLaplacian_zero_mode).1 f
/-- `projZeroL2` annihilates `stripInvLaplacianNonzero f`. -/
@[simp, grind =] theorem projZeroL2_stripInvLaplacianNonzero (f : StripL2) :
    projZeroL2 (stripInvLaplacianNonzero f) = 0 :=
  (nonShearOp_props stripModeCLM_stripInvLaplacianNonzero invModeLaplacian_zero_mode).2.1 f
/-- `stripInvLaplacianNonzero` absorbs `projNonzeroL2` on the right. -/
@[simp, grind =] theorem stripInvLaplacianNonzero_projNonzeroL2 (f : StripL2) :
    stripInvLaplacianNonzero (projNonzeroL2 f) = stripInvLaplacianNonzero f :=
  (nonShearOp_props stripModeCLM_stripInvLaplacianNonzero invModeLaplacian_zero_mode).2.2.1 f
/-- `projNonzeroL2` acts as the identity on `stripInvLaplacianNonzero f`. -/
@[simp, grind =] theorem projNonzeroL2_stripInvLaplacianNonzero (f : StripL2) :
    projNonzeroL2 (stripInvLaplacianNonzero f) = stripInvLaplacianNonzero f :=
  (nonShearOp_props stripModeCLM_stripInvLaplacianNonzero invModeLaplacian_zero_mode).2.2.2.1 f
/-- `stripInvLaplacianNonzero` commutes with `projModeL2 k`. -/
theorem stripInvLaplacianNonzero_projModeL2 (k : ℕ) (f : StripL2) :
    stripInvLaplacianNonzero (projModeL2 k f) = projModeL2 k (stripInvLaplacianNonzero f) :=
  (nonShearOp_props stripModeCLM_stripInvLaplacianNonzero invModeLaplacian_zero_mode).2.2.2.2 k f
/-- `stripStreamDx` annihilates shear modes `projZeroL2 f`. -/
@[simp, grind =] theorem stripStreamDx_projZeroL2 (f : StripL2) :
    stripStreamDx (projZeroL2 f) = 0 :=
  (nonShearOp_props stripModeCLM_stripStreamDx modeStreamDx_zero_mode).1 f
/-- `projZeroL2` annihilates `stripStreamDx f`. -/
@[simp, grind =] theorem projZeroL2_stripStreamDx (f : StripL2) :
    projZeroL2 (stripStreamDx f) = 0 :=
  (nonShearOp_props stripModeCLM_stripStreamDx modeStreamDx_zero_mode).2.1 f
/-- `stripStreamDx` absorbs `projNonzeroL2` on the right. -/
@[simp, grind =] theorem stripStreamDx_projNonzeroL2 (f : StripL2) :
    stripStreamDx (projNonzeroL2 f) = stripStreamDx f :=
  (nonShearOp_props stripModeCLM_stripStreamDx modeStreamDx_zero_mode).2.2.1 f
/-- `projNonzeroL2` acts as the identity on `stripStreamDx f`. -/
@[simp, grind =] theorem projNonzeroL2_stripStreamDx (f : StripL2) :
    projNonzeroL2 (stripStreamDx f) = stripStreamDx f :=
  (nonShearOp_props stripModeCLM_stripStreamDx modeStreamDx_zero_mode).2.2.2.1 f
/-- `stripStreamDx` commutes with `projModeL2 k`. -/
theorem stripStreamDx_projModeL2 (k : ℕ) (f : StripL2) :
    stripStreamDx (projModeL2 k f) = projModeL2 k (stripStreamDx f) :=
  (nonShearOp_props stripModeCLM_stripStreamDx modeStreamDx_zero_mode).2.2.2.2 k f
/-- Single-band embedding formula for `stripStreamDx (projModeL2 k f)`. -/
theorem stripStreamDx_projModeL2_eq_embedModePosCLM (k : ℕ) (f : StripL2) :
    stripStreamDx (projModeL2 k f) =
      embedModePosCLM k (modeStreamDx (k : ℤ) (stripModeCLM (k : ℤ) f)) := by
  rw [stripStreamDx_projModeL2, projModeL2_def, ContinuousLinearMap.comp_apply,
    stripModeCLM_stripStreamDx]
/-- `stripStreamDy` annihilates shear modes `projZeroL2 f`. -/
@[simp, grind =] theorem stripStreamDy_projZeroL2 (f : StripL2) :
    stripStreamDy (projZeroL2 f) = 0 :=
  (nonShearOp_props stripModeCLM_stripStreamDy modeStreamDy_zero_mode).1 f
/-- `projZeroL2` annihilates `stripStreamDy f`. -/
@[simp, grind =] theorem projZeroL2_stripStreamDy (f : StripL2) :
    projZeroL2 (stripStreamDy f) = 0 :=
  (nonShearOp_props stripModeCLM_stripStreamDy modeStreamDy_zero_mode).2.1 f
/-- `stripStreamDy` absorbs `projNonzeroL2` on the right. -/
@[simp, grind =] theorem stripStreamDy_projNonzeroL2 (f : StripL2) :
    stripStreamDy (projNonzeroL2 f) = stripStreamDy f :=
  (nonShearOp_props stripModeCLM_stripStreamDy modeStreamDy_zero_mode).2.2.1 f
/-- `projNonzeroL2` acts as the identity on `stripStreamDy f`. -/
@[simp, grind =] theorem projNonzeroL2_stripStreamDy (f : StripL2) :
    projNonzeroL2 (stripStreamDy f) = stripStreamDy f :=
  (nonShearOp_props stripModeCLM_stripStreamDy modeStreamDy_zero_mode).2.2.2.1 f
/-- `stripStreamDy` commutes with `projModeL2 k`. -/
theorem stripStreamDy_projModeL2 (k : ℕ) (f : StripL2) :
    stripStreamDy (projModeL2 k f) = projModeL2 k (stripStreamDy f) :=
  (nonShearOp_props stripModeCLM_stripStreamDy modeStreamDy_zero_mode).2.2.2.2 k f
/-- Single-band embedding formula for `stripStreamDy (projModeL2 k f)`. -/
theorem stripStreamDy_projModeL2_eq_embedModePosCLM (k : ℕ) (f : StripL2) :
    stripStreamDy (projModeL2 k f) =
      embedModePosCLM k (modeStreamDy (k : ℤ) (stripModeCLM (k : ℤ) f)) := by
  rw [stripStreamDy_projModeL2, projModeL2_def, ContinuousLinearMap.comp_apply,
    stripModeCLM_stripStreamDy]

/-- Elliptic $H^1$ regularity: `stripInvLaplacianNonzero f` lies in `MemStripH1` for every $f$. -/
theorem memStripH1_stripInvLaplacianNonzero (f : StripL2) :
    MemStripH1 (stripInvLaplacianNonzero f) := by
  refine ⟨fun j ↦ ?_, (summable_norm_stripModeCLM_sq f).of_nonneg_of_le (fun _ ↦ by positivity)
    fun j ↦ ?_⟩
  · rw [stripModeCLM_stripInvLaplacianNonzero]; by_cases hj : j = 0
    · subst hj; simp
    · exact memModeH1_of_memModeH2 (memModeH2_invModeLaplacian hj _)
  · rw [stripModeCLM_stripInvLaplacianNonzero]; by_cases hj : j = 0
    · subst hj; simp
    · rw [modeDerivY_invModeLaplacian_eq_modeStreamDy hj]
      have hdx : (j : ℝ) ^ 2 * ‖invModeLaplacian j (stripModeCLM j f)‖ ^ 2 =
          ‖modeStreamDx j (stripModeCLM j f)‖ ^ 2 := by
        change _ = ‖(Complex.I * (j : ℂ)) • invModeLaplacian j (stripModeCLM j f)‖ ^ 2
        rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, sq_abs]
      have h1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
        have := one_le_abs_intCast hj; rw [← sq_abs]; nlinarith
      rw [hdx]
      exact (le_mul_of_one_le_left (by positivity) h1).trans (norm_modeStreamGrad_sq_le hj _)
/-- Consistency $\partial_x (\Delta^{-1} \mathbb{P}_{\neq} f) = \mathrm{stripStreamDx}\;f$. -/
theorem stripPartialX_stripInvLaplacianNonzero (f : StripL2) :
    stripPartialX (stripInvLaplacianNonzero f) = stripStreamDx f :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialX
      (memStripH1x_of_memStripH1 (memStripH1_stripInvLaplacianNonzero f)),
      stripModeCLM_stripInvLaplacianNonzero, stripModeCLM_stripStreamDx]; rfl
/-- Consistency $\partial_y (\Delta^{-1} \mathbb{P}_{\neq} f) = \mathrm{stripStreamDy}\;f$. -/
theorem stripPartialY_stripInvLaplacianNonzero (f : StripL2) :
    stripPartialY (stripInvLaplacianNonzero f) = stripStreamDy f :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialY (memStripH1_stripInvLaplacianNonzero f),
      stripModeCLM_stripInvLaplacianNonzero, stripModeCLM_stripStreamDy]
    by_cases hj : j = 0; · subst hj; simp
    · exact modeDerivY_invModeLaplacian_eq_modeStreamDy hj _
/-- Squared $L^2$ norm identity between non-shear Biot–Savart velocity and stream gradient. -/
theorem norm_stripVelNonzero_sq_eq_streamGrad_sq (f : StripL2) :
    ‖stripVelNonzeroX f‖ ^ 2 + ‖stripVelNonzeroY f‖ ^ 2 =
      ‖stripStreamDx f‖ ^ 2 + ‖stripStreamDy f‖ ^ 2 := by
  rw [stripVelNonzeroX_apply, stripVelNonzeroY_apply, norm_neg, add_comm]
/-- Exact bandwise stream-gradient squared $L^2$ norm for $k \neq 0$. -/
theorem norm_stripStreamGrad_projModeL2_sq {k : ℕ} (hk : k ≠ 0) (f : StripL2) :
    ‖stripStreamDx (projModeL2 k f)‖ ^ 2 + ‖stripStreamDy (projModeL2 k f)‖ ^ 2 =
      4 * Real.pi * (‖modeStreamDx (k : ℤ) (stripModeCLM (k : ℤ) f)‖ ^ 2 +
        ‖modeStreamDy (k : ℤ) (stripModeCLM (k : ℤ) f)‖ ^ 2) := by
  rw [stripStreamDx_projModeL2_eq_embedModePosCLM, stripStreamDy_projModeL2_eq_embedModePosCLM,
    norm_embedModePosCLM_sq hk, norm_embedModePosCLM_sq hk, mul_add]
/-- Bandwise elliptic Biot–Savart $L^2$ inequality on horizontal mode $k$. -/
theorem mul_sq_norm_stripStreamGrad_projModeL2_le (k : ℕ) (f : StripL2) :
    (k : ℝ) ^ 2 * (‖stripStreamDx (projModeL2 k f)‖ ^ 2 + ‖stripStreamDy (projModeL2 k f)‖ ^ 2) ≤
      ‖projModeL2 k f‖ ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [norm_stripStreamGrad_projModeL2_sq hk f, norm_projModeL2_sq hk f,
      show (k : ℝ) ^ 2 * (4 * Real.pi * (‖modeStreamDx (k : ℤ) (stripModeCLM (k : ℤ) f)‖ ^ 2 +
          ‖modeStreamDy (k : ℤ) (stripModeCLM (k : ℤ) f)‖ ^ 2)) =
        4 * Real.pi * (((k : ℤ) : ℝ) ^ 2 * (‖modeStreamDx (k : ℤ) (stripModeCLM (k : ℤ) f)‖ ^ 2 +
          ‖modeStreamDy (k : ℤ) (stripModeCLM (k : ℤ) f)‖ ^ 2)) by push_cast; ring]
    exact mul_le_mul_of_nonneg_left
      (norm_modeStreamGrad_sq_le (Int.natCast_ne_zero.mpr hk) _) (by positivity)
/-- `stripStreamDx f` belongs to `MemStripH1x` for every $f \in \mathrm{StripL2}$. -/
theorem memStripH1x_stripStreamDx (f : StripL2) : MemStripH1x (stripStreamDx f) :=
  (summable_norm_stripModeCLM_sq f).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
    rw [stripModeCLM_stripStreamDx]; by_cases hj : j = 0; · subst hj; simp
    · exact (le_add_of_nonneg_right (by positivity : 0 ≤ (j : ℝ) ^ 2 *
        ‖modeStreamDy j (stripModeCLM j f)‖ ^ 2)).trans
        ((mul_add _ _ _).symm.le.trans (norm_modeStreamGrad_sq_le hj _))
/-- `stripStreamDy f` belongs to `MemStripH1x` for every $f \in \mathrm{StripL2}$. -/
theorem memStripH1x_stripStreamDy (f : StripL2) : MemStripH1x (stripStreamDy f) :=
  (summable_norm_stripModeCLM_sq f).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
    rw [stripModeCLM_stripStreamDy]; by_cases hj : j = 0; · subst hj; simp
    · exact (le_add_of_nonneg_left (by positivity : 0 ≤ (j : ℝ) ^ 2 *
        ‖modeStreamDx j (stripModeCLM j f)‖ ^ 2)).trans
        ((mul_add _ _ _).symm.le.trans (norm_modeStreamGrad_sq_le hj _))
/-- Non-shear Poincaré and elliptic Biot–Savart inequalities
$\|\nabla \Delta^{-1} \mathbb{P}_{\neq} f\|^2 \le
\|\partial_x \nabla \Delta^{-1} \mathbb{P}_{\neq} f\|^2 \le \|\mathbb{P}_{\neq} f\|^2$. -/
theorem norm_stripStreamGrad_sq_le_partialX_le_projNonzeroL2 (f : StripL2) :
    ‖stripStreamDx f‖ ^ 2 + ‖stripStreamDy f‖ ^ 2 ≤
      ‖stripPartialX (stripStreamDx f)‖ ^ 2 + ‖stripPartialX (stripStreamDy f)‖ ^ 2 ∧
    ‖stripPartialX (stripStreamDx f)‖ ^ 2 + ‖stripPartialX (stripStreamDy f)‖ ^ 2 ≤
      ‖projNonzeroL2 f‖ ^ 2 := by
  have htsum (g : StripL2) (hg : projNonzeroL2 g = g) :
      ‖g‖ ^ 2 = ∑' k : ℕ, ‖projModeL2 (k + 1) g‖ ^ 2 ∧
        Summable (fun k : ℕ ↦ ‖projModeL2 (k + 1) g‖ ^ 2) :=
    ⟨by rw [← hg, norm_projNonzeroL2_sq_eq_tsum_projModeL2_succ, hg],
      (summable_norm_projModeL2_sq g).comp_injective (add_left_injective 1)⟩
  obtain ⟨hx_eq, hsx⟩ := htsum _ (projNonzeroL2_stripStreamDx f)
  obtain ⟨hy_eq, hsy⟩ := htsum _ (projNonzeroL2_stripStreamDy f)
  obtain ⟨hpx_eq, hspx⟩ := htsum _ (projNonzeroL2_stripPartialX (stripStreamDx f))
  obtain ⟨hpy_eq, hspy⟩ := htsum _ (projNonzeroL2_stripPartialX (stripStreamDy f))
  have hterm (k : ℕ) : ‖projModeL2 (k + 1) (stripPartialX (stripStreamDx f))‖ ^ 2 +
      ‖projModeL2 (k + 1) (stripPartialX (stripStreamDy f))‖ ^ 2 =
      ((k + 1 : ℕ) : ℝ) ^ 2 * (‖stripStreamDx (projModeL2 (k + 1) f)‖ ^ 2 +
        ‖stripStreamDy (projModeL2 (k + 1) f)‖ ^ 2) := by
    rw [projModeL2_stripPartialX (memStripH1x_stripStreamDx f),
      projModeL2_stripPartialX (memStripH1x_stripStreamDy f), norm_stripPartialX_projModeL2,
      norm_stripPartialX_projModeL2, ← stripStreamDx_projModeL2, ← stripStreamDy_projModeL2]; ring
  rw [hx_eq, hy_eq, ← hsx.tsum_add hsy, hpx_eq, hpy_eq, ← hspx.tsum_add hspy,
    norm_projNonzeroL2_sq_eq_tsum_projModeL2_succ f]
  refine ⟨Summable.tsum_le_tsum (fun k ↦ ?_) (hsx.add hsy) (hspx.add hspy),
    Summable.tsum_le_tsum (fun k ↦ ?_) (hspx.add hspy)
      ((summable_norm_projModeL2_sq f).comp_injective (add_left_injective 1))⟩
  · rw [hterm k, ← stripStreamDx_projModeL2, ← stripStreamDy_projModeL2]
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  · rw [hterm k]; exact mul_sq_norm_stripStreamGrad_projModeL2_le (k + 1) f
/-- Global strip elliptic bound $\|\nabla \Delta^{-1} \mathbb{P}_{\neq} f\|^2 \le
\|\mathbb{P}_{\neq} f\|^2$. -/
theorem norm_stripStreamGrad_sq_le_projNonzeroL2 (f : StripL2) :
    ‖stripStreamDx f‖ ^ 2 + ‖stripStreamDy f‖ ^ 2 ≤ ‖projNonzeroL2 f‖ ^ 2 :=
  (norm_stripStreamGrad_sq_le_partialX_le_projNonzeroL2 f).1.trans
    (norm_stripStreamGrad_sq_le_partialX_le_projNonzeroL2 f).2

/-! ### 3. Bandwise $L^\infty$ Biot–Savart Bounds and 1D Shear Agmon Inequality -/

/-- Essential supremum $L^\infty(\mathbb{T} \times \mathbb{R})$ norm of $\sqrt{u_1^2 + u_2^2}$. -/
def stripPairLinfty (u₁ u₂ : StripL2) : ℝ≥0∞ :=
  eLpNorm (fun z : PeriodicStrip ↦ Real.sqrt (u₁ z ^ 2 + u₂ z ^ 2)) ⊤ volume
/-- Definitional formula for `stripPairLinfty`. -/
lemma stripPairLinfty_def (u₁ u₂ : StripL2) :
    stripPairLinfty u₁ u₂ =
      eLpNorm (fun z : PeriodicStrip ↦ Real.sqrt (u₁ z ^ 2 + u₂ z ^ 2)) ⊤ volume := by rfl
/-- Borel measurability of $(u_1, u_2) \mapsto \mathrm{stripPairLinfty}\;u_1\;u_2$. -/
theorem measurable_stripPairLinfty :
    Measurable (fun p : StripL2 × StripL2 ↦ stripPairLinfty p.1 p.2) :=
  measurable_eLpNorm_pair_top
/-- Symmetry of `stripPairLinfty` in its two arguments. -/
theorem stripPairLinfty_comm (u₁ u₂ : StripL2) :
    stripPairLinfty u₁ u₂ = stripPairLinfty u₂ u₁ := by simp_rw [stripPairLinfty_def, add_comm]
/-- Negating the first component preserves `stripPairLinfty`. -/
@[simp, grind =] theorem stripPairLinfty_neg_left (u₁ u₂ : StripL2) :
    stripPairLinfty (-u₁) u₂ = stripPairLinfty u₁ u₂ := by
  rw [stripPairLinfty_def, stripPairLinfty_def]; refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_neg u₁] with z hz; rw [hz, Pi.neg_apply, neg_sq]
/-- Pointwise Euclidean $L^\infty$ norm equality $\|\tilde{u}\|_{L^\infty} = \|\nabla \Delta^{-1}
\mathbb{P}_{\neq} f\|_{L^\infty}$. -/
theorem stripPairLinfty_stripVelNonzero (f : StripL2) :
    stripPairLinfty (stripVelNonzeroX f) (stripVelNonzeroY f) =
      stripPairLinfty (stripStreamDx f) (stripStreamDy f) := by
  rw [stripVelNonzeroX_apply, stripVelNonzeroY_apply, stripPairLinfty_neg_left,
    stripPairLinfty_comm]
/-- Countable horizontal-band $L^\infty$ triangle inequality for the non-shear stream gradient. -/
theorem stripPairLinfty_streamGrad_le_tsum (f : StripL2) :
    stripPairLinfty (stripStreamDx f) (stripStreamDy f) ≤
      ∑' k : ℕ, stripPairLinfty
        (stripStreamDx (projModeL2 (k + 1) f)) (stripStreamDy (projModeL2 (k + 1) f)) := by
  have h1 : HasSum (fun k : ℕ ↦ stripStreamDx (projModeL2 (k + 1) f)) (stripStreamDx f) := by
    simpa only [stripStreamDx_projNonzeroL2] using stripStreamDx.hasSum (hasSum_projModeL2_succ f)
  have h2 : HasSum (fun k : ℕ ↦ stripStreamDy (projModeL2 (k + 1) f)) (stripStreamDy f) := by
    simpa only [stripStreamDy_projNonzeroL2] using stripStreamDy.hasSum (hasSum_projModeL2_succ f)
  exact eLpNorm_pair_top_le_tsum_of_hasSum h1 h2

private lemma ae_strip_of_ae_real {P : ℝ → Prop} (h : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∀ᵐ z : PeriodicStrip ∂(volume : Measure PeriodicStrip), P z.2 := by
  rw [Measure.volume_eq_prod]
  exact (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd).eventually h

private lemma abs_re_mul_fourier_le (m : ℤ) (w : ℂ) (x : Torus2Pi) :
    |(w * fourier m x).re| ≤ ‖w‖ :=
  (Complex.abs_re_le_norm _).trans_eq <| by rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

private lemma stripPairLinfty_embedModePosCLM_le {k : ℕ} (hk : k ≠ 0) (c₁ c₂ : ModeL2) :
    stripPairLinfty (embedModePosCLM k c₁) (embedModePosCLM k c₂) ≤
      2 * eLpNorm (fun y : ℝ ↦ Real.sqrt (‖c₁ y‖ ^ 2 + ‖c₂ y‖ ^ 2)) ⊤ volume := by
  let g : ℝ → ℝ := fun y ↦ Real.sqrt (‖c₁ y‖ ^ 2 + ‖c₂ y‖ ^ 2)
  have hg_meas : AEStronglyMeasurable g volume := Real.continuous_sqrt.comp_aestronglyMeasurable
    (((Lp.aestronglyMeasurable c₁).norm.pow 2).add ((Lp.aestronglyMeasurable c₂).norm.pow 2))
  have hp_meas : AEStronglyMeasurable
      (fun z : PeriodicStrip ↦ Real.sqrt (embedModePosCLM k c₁ z ^ 2 +
        embedModePosCLM k c₂ z ^ 2)) volume :=
    Continuous.comp_aestronglyMeasurable (g := fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2))
      (by fun_prop) ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _))
  rw [stripPairLinfty_def, eLpNorm_exponent_top hp_meas, eLpNorm_exponent_top hg_meas]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [coeFn_embedModePosCLM hk c₁, coeFn_embedModePosCLM hk c₂,
    ae_strip_of_ae_real (ae_le_eLpNormEssSup (f := g) (μ := volume))] with z hz1 hz2 hzg
  have hre (c : ℂ) : (2 * (c * fourier (k : ℤ) z.1).re) ^ 2 ≤ 4 * ‖c‖ ^ 2 := by
    rw [mul_pow, ← sq_abs ((c * fourier (k : ℤ) z.1).re)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_re_mul_fourier_le (k : ℤ) c z.1) 2]
  have hpt : Real.sqrt (embedModePosCLM k c₁ z ^ 2 + embedModePosCLM k c₂ z ^ 2) ≤ 2 * g z.2 := by
    rw [hz1, hz2]
    calc Real.sqrt ((2 * (c₁ z.2 * fourier (k : ℤ) z.1).re) ^ 2 +
            (2 * (c₂ z.2 * fourier (k : ℤ) z.1).re) ^ 2)
        ≤ Real.sqrt (4 * (‖c₁ z.2‖ ^ 2 + ‖c₂ z.2‖ ^ 2)) :=
          Real.sqrt_le_sqrt (by linarith [hre (c₁ z.2), hre (c₂ z.2)])
      _ = 2 * g z.2 := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]
  calc ‖Real.sqrt (embedModePosCLM k c₁ z ^ 2 + embedModePosCLM k c₂ z ^ 2)‖ₑ
      = ENNReal.ofReal (Real.sqrt (embedModePosCLM k c₁ z ^ 2 + embedModePosCLM k c₂ z ^ 2)) := by
          rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * g z.2) := ENNReal.ofReal_le_ofReal hpt
    _ = 2 * ‖g z.2‖ₑ := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    _ ≤ 2 * eLpNormEssSup g volume := by gcongr

/-- Finiteness of the band stream-gradient $L^\infty$ norm for $k \neq 0$. -/
theorem stripPairLinfty_streamGrad_projModeL2_ne_top {k : ℕ} (hk : k ≠ 0) (f : StripL2) :
    stripPairLinfty (stripStreamDx (projModeL2 k f)) (stripStreamDy (projModeL2 k f)) ≠ ⊤ := by
  rw [stripStreamDx_projModeL2_eq_embedModePosCLM, stripStreamDy_projModeL2_eq_embedModePosCLM]
  exact ((stripPairLinfty_embedModePosCLM_le hk _ _).trans_lt (ENNReal.mul_lt_top (by simp)
    (eLpNorm_top_modeStreamGrad_ne_top (Int.natCast_ne_zero.mpr hk) _).lt_top)).ne

private lemma stripPairLinfty_streamGrad_projModeL2_toReal_sq_le {k : ℕ} (hk : k ≠ 0)
    (f : StripL2) :
    (stripPairLinfty (stripStreamDx (projModeL2 k f))
        (stripStreamDy (projModeL2 k f))).toReal ^ 2 ≤
      4 * (eLpNorm (fun y : ℝ ↦ Real.sqrt
        (‖modeStreamDx (k : ℤ) (stripModeCLM (k : ℤ) f) y‖ ^ 2 +
          ‖modeStreamDy (k : ℤ) (stripModeCLM (k : ℤ) f) y‖ ^ 2)) ⊤ volume).toReal ^ 2 := by
  have hfin := eLpNorm_top_modeStreamGrad_ne_top (Int.natCast_ne_zero.mpr hk)
    (stripModeCLM (k : ℤ) f)
  have hle : (stripPairLinfty (stripStreamDx (projModeL2 k f))
      (stripStreamDy (projModeL2 k f))).toReal ≤
      2 * (eLpNorm (fun y : ℝ ↦ Real.sqrt
        (‖modeStreamDx (k : ℤ) (stripModeCLM (k : ℤ) f) y‖ ^ 2 +
          ‖modeStreamDy (k : ℤ) (stripModeCLM (k : ℤ) f) y‖ ^ 2)) ⊤ volume).toReal := by
    rw [stripStreamDx_projModeL2_eq_embedModePosCLM, stripStreamDy_projModeL2_eq_embedModePosCLM]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin)
      (stripPairLinfty_embedModePosCLM_le hk _ _)).trans_eq (by simp [ENNReal.toReal_mul])
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2).trans_eq (by ring)

/-- First horizontal-band Biot–Savart $L^\infty$ bound ($k \neq 0$). -/
theorem stripPairLinfty_streamGrad_projModeL2_sq_le {k : ℕ} (hk : k ≠ 0) (f : StripL2) :
    (stripPairLinfty (stripStreamDx (projModeL2 k f))
        (stripStreamDy (projModeL2 k f))).toReal ^ 2 ≤
      (2 / Real.pi) * Real.sqrt (‖stripStreamDx (projModeL2 k f)‖ ^ 2 +
        ‖stripStreamDy (projModeL2 k f)‖ ^ 2) * ‖projModeL2 k f‖ := by
  set a := stripModeCLM (k : ℤ) f
  have hsq : (stripPairLinfty (stripStreamDx (projModeL2 k f))
      (stripStreamDy (projModeL2 k f))).toReal ^ 2 ≤
      8 * Real.sqrt (‖modeStreamDx (k : ℤ) a‖ ^ 2 + ‖modeStreamDy (k : ℤ) a‖ ^ 2) * ‖a‖ :=
    ((stripPairLinfty_streamGrad_projModeL2_toReal_sq_le hk f).trans
      (mul_le_mul_of_nonneg_left
        (eLpNorm_top_modeStreamGrad_sq_le (Int.natCast_ne_zero.mpr hk) a) (by norm_num))).trans_eq
      (by ring)
  have hnorm_f : ‖projModeL2 k f‖ = Real.sqrt (4 * Real.pi) * ‖a‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (projModeL2 k f)), norm_projModeL2_sq hk f,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg a)]
  exact hsq.trans_eq <| by
    rw [norm_stripStreamGrad_projModeL2_sq hk f, Real.sqrt_mul (by positivity), hnorm_f]
    calc 8 * Real.sqrt (‖modeStreamDx (k : ℤ) a‖ ^ 2 + ‖modeStreamDy (k : ℤ) a‖ ^ 2) * ‖a‖
        = (2 / Real.pi) * (Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi)) *
            Real.sqrt (‖modeStreamDx (k : ℤ) a‖ ^ 2 + ‖modeStreamDy (k : ℤ) a‖ ^ 2) * ‖a‖ := by
          rw [Real.mul_self_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']; ring
      _ = _ := by ring

/-- Second horizontal-band Biot–Savart $L^\infty$ bound ($k \neq 0$,
$a_k \in H^1(\mathbb{R})$). -/
theorem stripPairLinfty_streamGrad_projModeL2_sq_le_of_memModeH1 {k : ℕ} (hk : k ≠ 0)
    {f : StripL2} (hk_h1 : MemModeH1 (stripModeCLM (k : ℤ) f)) :
    (stripPairLinfty (stripStreamDx (projModeL2 k f))
        (stripStreamDy (projModeL2 k f))).toReal ^ 2 ≤
      (2 / Real.pi) * (‖stripStreamDx (projModeL2 k f)‖ ^ 2 +
        ‖stripStreamDy (projModeL2 k f)‖ ^ 2) ^ ((3 : ℝ) / 4) *
        (stripGradNormSq (projModeL2 k f)) ^ ((1 : ℝ) / 4) := by
  set a := stripModeCLM (k : ℤ) f
  set A : ℝ := ‖modeStreamDx (k : ℤ) a‖ ^ 2 + ‖modeStreamDy (k : ℤ) a‖ ^ 2
  set B : ℝ := (k : ℝ) ^ 2 * ‖a‖ ^ 2 + ‖modeDerivY a‖ ^ 2
  have hmode := eLpNorm_top_modeStreamGrad_sq_le_of_memModeH1 (Int.natCast_ne_zero.mpr hk) hk_h1
  rw [Int.cast_natCast] at hmode
  have hsq : (stripPairLinfty (stripStreamDx (projModeL2 k f))
      (stripStreamDy (projModeL2 k f))).toReal ^ 2 ≤
      8 * A ^ ((3 : ℝ) / 4) * B ^ ((1 : ℝ) / 4) :=
    ((stripPairLinfty_streamGrad_projModeL2_toReal_sq_le hk f).trans
      (mul_le_mul_of_nonneg_left hmode (by norm_num))).trans_eq (by ring)
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hpow : (4 * Real.pi) ^ ((3 : ℝ) / 4) * (4 * Real.pi) ^ ((1 : ℝ) / 4) = 4 * Real.pi := by
    rw [← Real.rpow_add h4pi]; norm_num
  exact hsq.trans_eq <| by
    rw [norm_stripStreamGrad_projModeL2_sq hk f, stripGradNormSq_projModeL2 hk hk_h1,
      Real.mul_rpow h4pi.le (by positivity : 0 ≤ A),
      Real.mul_rpow h4pi.le (by positivity : 0 ≤ B)]
    calc 8 * A ^ ((3 : ℝ) / 4) * B ^ ((1 : ℝ) / 4)
        = (2 / Real.pi) * ((4 * Real.pi) ^ ((3 : ℝ) / 4) * (4 * Real.pi) ^ ((1 : ℝ) / 4)) *
            A ^ ((3 : ℝ) / 4) * B ^ ((1 : ℝ) / 4) := by
          rw [hpow]; field_simp [Real.pi_pos.ne']; ring
      _ = _ := by ring

private lemma eLpNorm_embedModeZeroCLM_top_le (a : ModeL2) :
    eLpNorm (embedModeZeroCLM a) ⊤ volume ≤ eLpNorm a ⊤ volume := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [coeFn_embedModeZeroCLM a,
    ae_strip_of_ae_real (ae_le_eLpNormEssSup (f := (a : ℝ → ℂ)) (μ := volume))] with z hz hza
  calc ‖embedModeZeroCLM a z‖ₑ
      = ENNReal.ofReal ‖(a z.2).re‖ := by rw [hz, ofReal_norm]
    _ ≤ ENNReal.ofReal ‖a z.2‖ :=
        ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
    _ = ‖a z.2‖ₑ := by rw [ofReal_norm]
    _ ≤ eLpNormEssSup a volume := hza

/-- Essential boundedness ($L^\infty$) of any shear field $u_s \in H^1$ with $\mathbb{P}_{\neq}
u_s = 0$. -/
theorem eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero {u_s : StripL2}
    (hus : projNonzeroL2 u_s = 0) (hH1 : MemStripH1 u_s) : eLpNorm u_s ⊤ volume ≠ ⊤ := by
  have heq : u_s = embedModeZeroCLM (stripModeCLM 0 u_s) := by
    have h := projZeroL2_add_projNonzeroL2 u_s
    rw [hus, add_zero, projZeroL2_def, ContinuousLinearMap.comp_apply] at h; exact h.symm
  rw [heq]
  exact ((eLpNorm_embedModeZeroCLM_top_le _).trans_lt
    (eLpNorm_top_ne_top_of_memModeH1 (hH1.1 0)).lt_top).ne

/-- **1D Shear Agmon inequality on `StripL2`**: for $u_s \in H^1$ with
$\mathbb{P}_{\neq} u_s = 0$, $\|u_s\|_{L^\infty}^2 \le (2\pi)^{-1} \|u_s\|_{L^2} \|\partial_y
u_s\|_{L^2}$. -/
theorem eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero {u_s : StripL2}
    (hus : projNonzeroL2 u_s = 0) (hH1 : MemStripH1 u_s) :
    (eLpNorm u_s ⊤ volume).toReal ^ 2 ≤ (2 * Real.pi)⁻¹ * ‖u_s‖ * ‖stripPartialY u_s‖ := by
  set a₀ := stripModeCLM 0 u_s
  have hus_eq : projZeroL2 u_s = u_s := by
    have h := projZeroL2_add_projNonzeroL2 u_s; rwa [hus, add_zero] at h
  have hle_top : (eLpNorm u_s ⊤ volume).toReal ≤ (eLpNorm a₀ ⊤ volume).toReal := by
    conv_lhs => rw [← hus_eq, projZeroL2_def, ContinuousLinearMap.comp_apply]
    exact ENNReal.toReal_mono (eLpNorm_top_ne_top_of_memModeH1 (hH1.1 0))
      (eLpNorm_embedModeZeroCLM_top_le a₀)
  have hu_norm : ‖u_s‖ = Real.sqrt (2 * Real.pi) * ‖a₀‖ := by
    rw [← hus_eq, ← Real.sqrt_sq (norm_nonneg (projZeroL2 u_s)), norm_projZeroL2_sq u_s,
      Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg a₀)]
  have hdy_norm : ‖stripPartialY u_s‖ = Real.sqrt (2 * Real.pi) * ‖modeDerivY a₀‖ := by
    have hsq : ‖stripPartialY u_s‖ ^ 2 = 2 * Real.pi * ‖modeDerivY a₀‖ ^ 2 := by
      rw [← hus_eq, norm_stripPartialY_sq (hus_eq.symm ▸ hH1),
        tsum_eq_single 0 fun j hj ↦ by simp [stripModeCLM_projZeroL2, hj],
        stripModeCLM_projZeroL2]; simp [a₀]
    rw [← Real.sqrt_sq (norm_nonneg (stripPartialY u_s)), hsq,
      Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
  calc (eLpNorm u_s ⊤ volume).toReal ^ 2
      ≤ (eLpNorm a₀ ⊤ volume).toReal ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hle_top 2
    _ ≤ ‖a₀‖ * ‖modeDerivY a₀‖ := eLpNorm_top_sq_le_norm_mul_modeDerivY (hH1.1 0)
    _ = (2 * Real.pi)⁻¹ * ‖u_s‖ * ‖stripPartialY u_s‖ := by
        rw [hu_norm, hdy_norm]
        calc ‖a₀‖ * ‖modeDerivY a₀‖
            = (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                ‖a₀‖ * ‖modeDerivY a₀‖ := by
              rw [Real.mul_self_sqrt Real.two_pi_pos.le, inv_mul_cancel₀ Real.two_pi_pos.ne',
                one_mul]
          _ = _ := by ring

/-! ### 4. Classical $C^1$/$C^2 \cap L^2$ Bridges to `StripDefs` and Non-Vacuity Witnesses -/

private lemma ae_stripModeCLM_toLp {g : PeriodicStrip → ℝ}
    (hg : MemLp g 2 (volume : Measure PeriodicStrip)) (j : ℤ) :
    (stripModeCLM j (hg.toLp g) : ℝ → ℂ) =ᵐ[volume] xFourierCoeff (fun p ↦ (g p : ℂ)) j := by
  let u : PeriodicStrip → ℝ := hg.toLp g
  have h : u =ᵐ[volume] g := hg.coeFn_toLp
  rw [Measure.volume_eq_prod] at h
  have hslice : ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure Torus2Pi),
      u (x, y) = g (x, y) :=
    Measure.ae_ae_of_ae_prod
      ((QuasiMeasurePreserving.tendsto_ae Measure.measurePreserving_swap.quasiMeasurePreserving)
        |>.eventually h)
  filter_upwards [coeFn_stripModeCLM j (hg.toLp g), hslice] with y hy hx
  rw [hy, xFourierCoeff_eq_integral, xFourierCoeff_eq_integral]
  exact congrArg _ (integral_congr_ae (hx.mono fun x hxy ↦ by dsimp only [u] at hxy ⊢; rw [hxy]))

private lemma hasDerivAt_parametric_two_pi_complex {G : ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), G s x)
      (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun s : ℝ ↦ G s x) s₀) s₀ := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (x₀ := s₀) Filter.univ_mem (a := (0 : ℝ)) (b := 2 * Real.pi) hG.contDiffOn
  have hcont_d : Continuous (fun x : ℝ ↦ deriv (fun s : ℝ ↦ G s x) s₀) := by
    have heq : (fun x : ℝ ↦ deriv (fun s : ℝ ↦ G s x) s₀) =
        fun x : ℝ ↦ fderiv ℝ (Function.uncurry G) (s₀, x) (1, 0) := funext fun x ↦ by
      have hi : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) s₀ :=
        (hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ x)
      exact ((hG.differentiable one_ne_zero (s₀, x)).hasFDerivAt.comp_hasDerivAt s₀ hi).deriv
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℂ (1, 0)).continuous.comp
      ((hG.fderiv_right (m := 0) (by simp)).continuous.comp
        (continuous_const.prodMk continuous_id))
  have hc : Continuous (fun x : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ G s x) s₀) := by
    rw [show (fun x : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ G s x) s₀) = fun x : ℝ ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (fun s : ℝ ↦ G s x) s₀)
      from funext fun _ ↦ ContinuousLinearMap.ext_ring (one_mul _).symm]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1).continuous.comp hcont_d
  have hd := hfd.hasDerivAt
  rwa [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ContinuousLinearMap.integral_apply hc.integrableOn_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hd

section ClassicalC1Bridge
variable {f : PeriodicStrip → ℝ}

/-- Classical $C^1 \cap L^2$ horizontal-mode differentiation identity. -/
theorem stripModeCLM_toLp_partialX (hf_cd : ContDiff ℝ 1 (liftStrip f))
    (hf : MemLp f 2 (volume : Measure PeriodicStrip))
    (hfx : MemLp (partialX f) 2 (volume : Measure PeriodicStrip)) (j : ℤ) :
    stripModeCLM j (hfx.toLp (partialX f)) =
      (Complex.I * (j : ℂ)) • stripModeCLM j (hf.toLp f) := by
  rw [Lp.ext_iff]
  filter_upwards [ae_stripModeCLM_toLp hfx j,
    Lp.coeFn_smul (Complex.I * (j : ℂ)) (stripModeCLM j (hf.toLp f)),
    ae_stripModeCLM_toLp hf j] with y h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, xFourierCoeff_eq_intervalIntegral,
    xFourierCoeff_eq_intervalIntegral]
  let u : ℝ → ℂ := fun x ↦ (f ((x : Torus2Pi), y) : ℂ)
  let u' : ℝ → ℂ := fun x ↦ (partialX f ((x : Torus2Pi), y) : ℂ)
  let v : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (j : ℂ) * (x : ℂ))
  let v' : ℝ → ℂ := fun x ↦ (-Complex.I * (j : ℂ)) * v x
  have hfx_cd : ContDiff ℝ 1 (fun x : ℝ ↦ f ((x : Torus2Pi), y)) :=
    hf_cd.comp (contDiff_id.prodMk contDiff_const)
  have hu_d : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have hd := (hfx_cd.differentiable one_ne_zero x).hasDerivAt
    rw [← partialX_coe f x y] at hd; exact hd.ofReal_comp
  have hv_d : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    simpa [v, v', mul_comm] using
      (((hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * (j : ℂ))).cexp)
  have hu_c : Continuous u := Complex.continuous_ofReal.comp hfx_cd.continuous
  have hu'_c : Continuous u' := Complex.continuous_ofReal.comp <| by
    simpa only [funext fun x ↦ partialX_coe f x y] using hfx_cd.continuous_deriv le_rfl
  have hv_c : Continuous v := by fun_prop
  have hc1 : Continuous (fun x : ℝ ↦ u' x * v x) := hu'_c.mul hv_c
  have hc2 : Continuous (fun x : ℝ ↦ u x * v' x) := hu_c.mul (continuous_const.mul hv_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hu_d x).mul (hv_d x)) ((hc1.add hc2).intervalIntegrable 0 (2 * Real.pi))
  simp only [Pi.mul_apply] at hftc
  have hper : u (2 * Real.pi) * v (2 * Real.pi) - u 0 * v 0 = 0 := by
    have hv2 : v (2 * Real.pi) = v 0 := by
      dsimp only [v]
      rw [show -Complex.I * (j : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]; simp
    have hu2 : u (2 * Real.pi) = u 0 := by simp [u]
    rw [hu2, hv2, sub_self]
  rw [hper, intervalIntegral.integral_add (hc1.intervalIntegrable 0 (2 * Real.pi))
    (hc2.intervalIntegrable 0 (2 * Real.pi))] at hftc
  have hmul : (∫ x in (0 : ℝ)..(2 * Real.pi), u x * v' x) =
      (-Complex.I * (j : ℂ)) * ∫ x in (0 : ℝ)..(2 * Real.pi), u x * v x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [v']; ring
  rw [hmul] at hftc
  have hibp : (∫ x in (0 : ℝ)..(2 * Real.pi), u' x * v x) =
      (Complex.I * (j : ℂ)) * ∫ x in (0 : ℝ)..(2 * Real.pi), u x * v x := by
    linear_combination hftc
  dsimp only [u, u', v] at hibp; rw [hibp]; ring

private lemma memModeH1_and_modeDerivY_stripModeCLM_toLp (hf_cd : ContDiff ℝ 1 (liftStrip f))
    (hf : MemLp f 2 (volume : Measure PeriodicStrip))
    (hfy : MemLp (partialY f) 2 (volume : Measure PeriodicStrip)) (j : ℤ) :
    MemModeH1 (stripModeCLM j (hf.toLp f)) ∧
      modeDerivY (stripModeCLM j (hf.toLp f)) = stripModeCLM j (hfy.toLp (partialY f)) := by
  rw [memModeH1_iff_weakDeriv]; intro φ
  let A : ℝ → ℂ := xFourierCoeff (fun p ↦ (f p : ℂ)) j
  let B : ℝ → ℂ := xFourierCoeff (fun p ↦ (partialY f p : ℂ)) j
  have hA_ae := ae_stripModeCLM_toLp hf j
  have hB_ae := ae_stripModeCLM_toLp hfy j
  have hA_d : ∀ y : ℝ, HasDerivAt A (B y) y := fun y₀ ↦ by
    let G : ℝ → ℝ → ℂ := fun y x ↦
      Complex.ofReal (liftStrip f (x, y)) * Complex.exp (-Complex.I * (j : ℂ) * Complex.ofReal x)
    have hG : ContDiff ℝ 1 (Function.uncurry G) :=
      (Complex.ofRealCLM.contDiff.comp (hf_cd.comp (contDiff_snd.prodMk contDiff_fst))).mul
        (Complex.contDiff_exp.comp (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
    have hslice_d : ∀ x : ℝ, deriv (fun y : ℝ ↦ G y x) y₀ =
        Complex.ofReal (partialY f ((x : Torus2Pi), y₀)) *
          Complex.exp (-Complex.I * (j : ℂ) * Complex.ofReal x) := fun x ↦ by
      have hy : HasDerivAt (fun y : ℝ ↦ f ((x : Torus2Pi), y))
          (partialY f ((x : Torus2Pi), y₀)) y₀ :=
        ((hf_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
          one_ne_zero y₀).hasDerivAt
      exact (hy.ofReal_comp.mul_const _).deriv
    have hpar :=
      (hasDerivAt_parametric_two_pi_complex hG y₀).const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
    have hA_eq : A = fun y ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi), G y x :=
      funext fun y ↦ xFourierCoeff_eq_intervalIntegral (fun p ↦ (f p : ℂ)) j y
    have hB_eq : B y₀ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun y ↦ G y x) y₀ := by
      rw [show B y₀ = _ from xFourierCoeff_eq_intervalIntegral (fun p ↦ (partialY f p : ℂ)) j y₀]
      simp only [hslice_d]
    rwa [← hA_eq, ← hB_eq] at hpar
  let u : ℝ → ℂ := fun y ↦ starRingEnd ℂ (A y)
  let u' : ℝ → ℂ := fun y ↦ starRingEnd ℂ (B y)
  let v : ℝ → ℂ := fun y ↦ φ y
  let v' : ℝ → ℂ := fun y ↦ deriv φ y
  have hu_m : MemLp u 2 volume := (Lp.memLp (modeConj (stripModeCLM j (hf.toLp f)))).ae_eq
    ((coeFn_modeConj _).trans (hA_ae.mono fun y hy ↦ by dsimp only [u]; rw [hy]))
  have hu'_m : MemLp u' 2 volume :=
    (Lp.memLp (modeConj (stripModeCLM j (hfy.toLp (partialY f))))).ae_eq
      ((coeFn_modeConj _).trans (hB_ae.mono fun y hy ↦ by dsimp only [u']; rw [hy]))
  have hv_m : MemLp v 2 volume := φ.memLp 2 volume
  have hv'_m : MemLp v' 2 volume := (SchwartzMap.derivCLM ℂ ℂ φ).memLp 2 volume
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y (hA_d y))
    (fun y _ ↦ φ.hasDerivAt y)
    (hu_m.integrable_mul hv'_m) (hu'_m.integrable_mul hv_m) (hu_m.integrable_mul hv_m)
  rw [modeDerivY_schwartz φ, L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans (hibp.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hA_ae, (SchwartzMap.derivCLM ℂ ℂ φ).coeFn_toLp 2 volume] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl
  · filter_upwards [hB_ae, φ.coeFn_toLp 2 volume] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl

/-- Classical $C^1 \cap H^1$ bridge: `hf.toLp f` belongs to `MemStripH1`. -/
theorem memStripH1_toLp (hf_cd : ContDiff ℝ 1 (liftStrip f))
    (hf : MemLp f 2 (volume : Measure PeriodicStrip))
    (hfx : MemLp (partialX f) 2 (volume : Measure PeriodicStrip))
    (hfy : MemLp (partialY f) 2 (volume : Measure PeriodicStrip)) :
    MemStripH1 (hf.toLp f) := by
  refine ⟨fun j ↦ (memModeH1_and_modeDerivY_stripModeCLM_toLp hf_cd hf hfy j).1, ?_⟩
  refine ((summable_norm_stripModeCLM_sq (hfx.toLp (partialX f))).add
    (summable_norm_stripModeCLM_sq (hfy.toLp (partialY f)))).congr fun j ↦ ?_
  rw [stripModeCLM_toLp_partialX hf_cd hf hfx j, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow, sq_abs,
    (memModeH1_and_modeDerivY_stripModeCLM_toLp hf_cd hf hfy j).2]
/-- Classical $C^1 \cap L^2$ bridge for `stripPartialX`. -/
theorem stripPartialX_toLp (hf_cd : ContDiff ℝ 1 (liftStrip f))
    (hf : MemLp f 2 (volume : Measure PeriodicStrip))
    (hfx : MemLp (partialX f) 2 (volume : Measure PeriodicStrip)) :
    stripPartialX (hf.toLp f) = hfx.toLp (partialX f) := by
  have hx : MemStripH1x (hf.toLp f) :=
    (summable_norm_stripModeCLM_sq (hfx.toLp (partialX f))).congr fun j ↦ by
      rw [stripModeCLM_toLp_partialX hf_cd hf hfx j, norm_smul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast, mul_pow, sq_abs]
  exact stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialX hx j, stripModeCLM_toLp_partialX hf_cd hf hfx j]
/-- Classical $C^1 \cap H^1$ bridge for `stripPartialY`. -/
theorem stripPartialY_toLp (hf_cd : ContDiff ℝ 1 (liftStrip f))
    (hf : MemLp f 2 (volume : Measure PeriodicStrip))
    (hfx : MemLp (partialX f) 2 (volume : Measure PeriodicStrip))
    (hfy : MemLp (partialY f) 2 (volume : Measure PeriodicStrip)) :
    stripPartialY (hf.toLp f) = hfy.toLp (partialY f) :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_stripPartialY (memStripH1_toLp hf_cd hf hfx hfy) j,
      (memModeH1_and_modeDerivY_stripModeCLM_toLp hf_cd hf hfy j).2]

end ClassicalC1Bridge

section ClassicalC2Bridge
variable {ψ ω : PeriodicStrip → ℝ} (hψ_cd : ContDiff ℝ 2 (liftStrip ψ))
variable (hlap : ∀ z : PeriodicStrip, laplacian2D ψ z = ω z)
variable (hψ : MemLp ψ 2 (volume : Measure PeriodicStrip))
variable (hψx : MemLp (partialX ψ) 2 (volume : Measure PeriodicStrip))
variable (hψy : MemLp (partialY ψ) 2 (volume : Measure PeriodicStrip))
variable (hψxx : MemLp (partialX (partialX ψ)) 2 (volume : Measure PeriodicStrip))
variable (hψyy : MemLp (partialY (partialY ψ)) 2 (volume : Measure PeriodicStrip))
variable (hω : MemLp ω 2 (volume : Measure PeriodicStrip))
include hψ_cd hlap hψ hψx hψy hψxx hψyy hω

private lemma memModeH2_and_modeLaplacian_toLp (j : ℤ) :
    MemModeH2 (stripModeCLM j (hψ.toLp ψ)) ∧
      stripModeCLM j (hω.toLp ω) = modeLaplacian j (stripModeCLM j (hψ.toLp ψ)) := by
  have hψ1 : ContDiff ℝ 1 (liftStrip ψ) := hψ_cd.of_le one_le_two
  have hψx1 : ContDiff ℝ 1 (liftStrip (partialX ψ)) := contDiff_liftStrip_partialX (m := 1) hψ_cd
  have hψy1 : ContDiff ℝ 1 (liftStrip (partialY ψ)) := contDiff_liftStrip_partialY (m := 1) hψ_cd
  obtain ⟨hH1, hdy1⟩ := memModeH1_and_modeDerivY_stripModeCLM_toLp hψ1 hψ hψy j
  obtain ⟨hH1_y, hdy2⟩ := memModeH1_and_modeDerivY_stripModeCLM_toLp hψy1 hψy hψyy j
  have hH2 : MemModeH2 (stripModeCLM j (hψ.toLp ψ)) :=
    memModeH2_iff_memModeH1_modeDerivY.mpr ⟨hH1, hdy1 ▸ hH1_y⟩
  have hω_eq : hω.toLp ω =
      hψxx.toLp (partialX (partialX ψ)) + hψyy.toLp (partialY (partialY ψ)) :=
    Lp.ext_iff.mpr <| by
      filter_upwards [hω.coeFn_toLp,
        Lp.coeFn_add (hψxx.toLp (partialX (partialX ψ))) (hψyy.toLp (partialY (partialY ψ))),
        hψxx.coeFn_toLp, hψyy.coeFn_toLp] with z hw hadd hxx hyy
      rw [hw, hadd, Pi.add_apply, hxx, hyy, ← hlap z, laplacian2D_def]
  refine ⟨hH2, ?_⟩
  rw [hω_eq, map_add, stripModeCLM_toLp_partialX hψx1 hψx hψxx j,
    stripModeCLM_toLp_partialX hψ1 hψ hψx j, smul_smul, modeLaplacian_def,
    modeDerivY2_eq_modeDerivY_modeDerivY hH2, hdy1, hdy2,
    show (Complex.I * (j : ℂ)) * (Complex.I * (j : ℂ)) = -((j : ℂ) ^ 2) by
      rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, sq]]

/-- Classical $C^2 \cap L^2$ Poisson mode bridge: $\hat{\omega}_j = \Delta_j \hat{\psi}_j$. -/
theorem stripModeCLM_toLp_eq_modeLaplacian (j : ℤ) :
    stripModeCLM j (hω.toLp ω) = modeLaplacian j (stripModeCLM j (hψ.toLp ψ)) :=
  (memModeH2_and_modeLaplacian_toLp hψ_cd hlap hψ hψx hψy hψxx hψyy hω j).2
/-- Classical $C^2 \cap L^2$ inverse-Laplacian mode bridge for $j \neq 0$. -/
theorem stripModeCLM_toLp_eq_invModeLaplacian {j : ℤ} (hj : j ≠ 0) :
    stripModeCLM j (hψ.toLp ψ) = invModeLaplacian j (stripModeCLM j (hω.toLp ω)) := by
  obtain ⟨hH2, hmode⟩ := memModeH2_and_modeLaplacian_toLp hψ_cd hlap hψ hψx hψy hψxx hψyy hω j
  rw [hmode, invModeLaplacian_modeLaplacian hj hH2]
/-- Classical $C^2 \cap L^2$ non-shear stream-function bridge:
$\mathbb{P}_{\neq} \psi = \Delta^{-1} \mathbb{P}_{\neq} \omega$ in `StripL2`. -/
theorem projNonzeroL2_toLp_eq_stripInvLaplacianNonzero :
    projNonzeroL2 (hψ.toLp ψ) = stripInvLaplacianNonzero (hω.toLp ω) :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projNonzeroL2, stripModeCLM_stripInvLaplacianNonzero]
    split_ifs with hj; · subst hj; simp
    · exact stripModeCLM_toLp_eq_invModeLaplacian hψ_cd hlap hψ hψx hψy hψxx hψyy hω hj
/-- Classical $C^2 \cap L^2$ horizontal Biot–Savart velocity bridge:
$\mathbb{P}_{\neq} ((\nabla^\perp \psi)_1) = \mathrm{stripVelNonzeroX}\;\omega$ in `StripL2`. -/
theorem projNonzeroL2_toLp_perpGrad2D_fst_eq_stripVelNonzeroX
    (hvx : MemLp (fun z ↦ (perpGrad2D ψ z).1) 2 (volume : Measure PeriodicStrip)) :
    projNonzeroL2 (hvx.toLp (fun z ↦ (perpGrad2D ψ z).1)) = stripVelNonzeroX (hω.toLp ω) := by
  have hvx_eq : hvx.toLp (fun z ↦ (perpGrad2D ψ z).1) = -hψy.toLp (partialY ψ) :=
    Lp.ext_iff.mpr <| by
      filter_upwards [hvx.coeFn_toLp, Lp.coeFn_neg (hψy.toLp (partialY ψ)),
        hψy.coeFn_toLp] with z h1 h2 h3
      rw [h1, h2, Pi.neg_apply, h3, perpGrad2D_fst]
  rw [hvx_eq, map_neg, stripVelNonzeroX_apply, neg_inj]
  refine stripL2_ext_modes fun j ↦ ?_
  rw [stripModeCLM_projNonzeroL2, stripModeCLM_stripStreamDy]
  split_ifs with hj; · subst hj; simp
  · rw [← (memModeH1_and_modeDerivY_stripModeCLM_toLp (hψ_cd.of_le one_le_two) hψ hψy j).2,
      stripModeCLM_toLp_eq_invModeLaplacian hψ_cd hlap hψ hψx hψy hψxx hψyy hω hj,
      modeDerivY_invModeLaplacian_eq_modeStreamDy hj]
/-- Classical $C^2 \cap L^2$ vertical Biot–Savart velocity bridge:
$\mathbb{P}_{\neq} ((\nabla^\perp \psi)_2) = \mathrm{stripVelNonzeroY}\;\omega$ in `StripL2`. -/
theorem projNonzeroL2_toLp_perpGrad2D_snd_eq_stripVelNonzeroY
    (hvy : MemLp (fun z ↦ (perpGrad2D ψ z).2) 2 (volume : Measure PeriodicStrip)) :
    projNonzeroL2 (hvy.toLp (fun z ↦ (perpGrad2D ψ z).2)) = stripVelNonzeroY (hω.toLp ω) := by
  have hvy_eq : hvy.toLp (fun z ↦ (perpGrad2D ψ z).2) = hψx.toLp (partialX ψ) :=
    Lp.ext_iff.mpr <| by
      filter_upwards [hvy.coeFn_toLp, hψx.coeFn_toLp] with z h1 h2; rw [h1, h2, perpGrad2D_snd]
  rw [hvy_eq, stripVelNonzeroY_apply]
  refine stripL2_ext_modes fun j ↦ ?_
  rw [stripModeCLM_projNonzeroL2, stripModeCLM_stripStreamDx]
  split_ifs with hj; · subst hj; simp
  · rw [stripModeCLM_toLp_partialX (hψ_cd.of_le one_le_two) hψ hψx j,
      stripModeCLM_toLp_eq_invModeLaplacian hψ_cd hlap hψ hψx hψy hψxx hψyy hω hj]; rfl

end ClassicalC2Bridge

/-- Non-vacuity and non-tautology witnesses for `MemStripH1` on `StripL2`. -/
theorem exists_nontrivial_memStripH1 :
    (∃ f : StripL2, projNonzeroL2 f ≠ 0 ∧ MemStripH1 f) ∧ ∃ g : StripL2, ¬ MemStripH1 g := by
  refine ⟨⟨embedModePosCLM 1 modeGaussian, fun h0 ↦ modeGaussian_ne_zero ?_, ?_⟩, ?_⟩
  · have h1 := congrArg (stripModeCLM 1) h0
    rw [map_zero, stripModeCLM_projNonzeroL2] at h1
    simp only [one_ne_zero, ↓reduceIte] at h1
    rwa [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      stripModeCLM_embedModePosCLM_pos one_ne_zero modeGaussian] at h1
  · have hproj :
        projModeL2 1 (embedModePosCLM 1 modeGaussian) = embedModePosCLM 1 modeGaussian := by
      rw [projModeL2_def, ContinuousLinearMap.comp_apply,
        stripModeCLM_embedModePosCLM_pos one_ne_zero]
    rw [← hproj]; refine memStripH1_projModeL2_of_memModeH1 ?_
    rw [stripModeCLM_embedModePosCLM_pos one_ne_zero]
    exact memModeH1_of_memModeH2 memModeH2_modeGaussian
  · obtain ⟨w, hw⟩ := exists_not_memModeH1
    refine ⟨embedModePosCLM 1 w, fun hH1 ↦ hw ?_⟩
    simpa only [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      stripModeCLM_embedModePosCLM_pos one_ne_zero w] using hH1.1 1

end Papers.arxiv_2108_11602
