module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CirculantTGM

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.Instances.Matrix

/-!
# Coarse Symbol Preservation for Block-Circulant V-Cycle Multigrid (Lemma 4.6)

Formalization of Lemma 4.6 (`\label{lemma:properties_f_hat_f}`, Section 4.2, lines 1152–1260)
of Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `coarseSymbol_isHermitian`, `coarseSymbol_posSemidef`: Hermiticity and positive
  semidefiniteness of the coarse symbol $\hat{\mathbf{f}}$.
* `satisfiesSingleZeroSymbol_coarseSymbol`: Items 3–4 (`SatisfiesSingleZeroSymbol` preservation at
  $2\theta_0$ with nullvector $q_0$).
* `exists_coarseSymbol_quadratic_zero`: sharp two-sided quadratic zero preservation
  ($2 - 2\cos(\theta - 2\theta_0)$ bounds) for trigonometric polynomial symbols.
* `exists_counterexample_lemma_properties_f_hat_f_sign`: concrete `d = 1` witness to the real
  $(\lambda^{(1)})^2$ sign discrepancy in the source proof (`file.tex` line 1250).

## Formalization notes

* Lemma 4.6 (`\label{lemma:properties_f_hat_f}`, lines 1164–1171 & 1248–1256): writes
  $(\lambda^{(1)})^2$ in real arithmetic on line 1250; for `f(θ) = 2 - 2 cos θ` and
  `p(θ) = I * (1 + exp(I * θ))`, `μ₁ = 2 * I` gives `(1/2) * μ₁² + (1/2) * 4 * 1 = 0`, whereas
  the actual coarse-to-fine ratio converges to `|μ₁|² / 2 + 2 = 4`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Lemma 4.6 (`\label{lemma:properties_f_hat_f}`): Coarse Symbol Preservation -/

section LemmaFourSix
private lemma periodic_coarseSymbol {d : ℕ} {f p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : Function.Periodic f (2 * Real.pi)) (hp : Function.Periodic p (2 * Real.pi)) :
    Function.Periodic (coarseSymbol f p) (2 * Real.pi) := fun θ ↦ by
  have hhalf : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  have hhalf_pi : θ / 2 + Real.pi + Real.pi = θ / 2 + 2 * Real.pi := by ring
  rw [coarseSymbol_def, coarseSymbol_def, hhalf, hhalf_pi, hf (θ / 2), hp (θ / 2), add_comm]

private lemma continuous_coarseSymbol {d : ℕ} {f p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : Continuous f) (hp : Continuous p) : Continuous (coarseSymbol f p) := by
  rw [show coarseSymbol f p = fun θ ↦ (2⁻¹ : ℂ) •
      ((p (θ / 2))ᴴ * f (θ / 2) * p (θ / 2) +
        (p (θ / 2 + Real.pi))ᴴ * f (θ / 2 + Real.pi) * p (θ / 2 + Real.pi)) from
    funext (coarseSymbol_def f p)]
  have h1 : Continuous fun θ : ℝ ↦ (p (θ / 2))ᴴ * f (θ / 2) * p (θ / 2) :=
    ((hp.comp (continuous_id.div_const 2)).matrix_conjTranspose.matrix_mul
      (hf.comp (continuous_id.div_const 2))).matrix_mul (hp.comp (continuous_id.div_const 2))
  have h2 : Continuous fun θ : ℝ ↦
      (p (θ / 2 + Real.pi))ᴴ * f (θ / 2 + Real.pi) * p (θ / 2 + Real.pi) :=
    ((hp.comp ((continuous_id.div_const 2).add continuous_const)).matrix_conjTranspose.matrix_mul
      (hf.comp ((continuous_id.div_const 2).add continuous_const))).matrix_mul
      (hp.comp ((continuous_id.div_const 2).add continuous_const))
  exact (continuous_const : Continuous fun _ : ℝ ↦ (2⁻¹ : ℂ)).smul (h1.add h2)

/-- **Lemma 4.6, Item 1 (`\label{lemma:properties_f_hat_f}`)**: if `f θ` is Hermitian for every `θ`,
then `coarseSymbol f p θ` is Hermitian for every `θ` (and preserves `IsTrigPolySymbol` by
`IsTrigPolySymbol.coarseSymbol`). -/
theorem coarseSymbol_isHermitian {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : ∀ θ : ℝ, (f θ).IsHermitian) (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    (coarseSymbol f p θ).IsHermitian := by
  have hterm : ∀ t : ℝ, ((p t)ᴴ * f t * p t).IsHermitian := fun t ↦ by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hf t).eq,
      Matrix.mul_assoc]
  rw [coarseSymbol_def]
  have hsum : ((p (θ / 2))ᴴ * f (θ / 2) * p (θ / 2) +
      (p (θ / 2 + Real.pi))ᴴ * f (θ / 2 + Real.pi) * p (θ / 2 + Real.pi)).IsHermitian :=
    (hterm (θ / 2)).add (hterm (θ / 2 + Real.pi))
  rw [IsHermitian, conjTranspose_smul, Complex.star_def,
    show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.conj_ofReal, hsum.eq]

/-- **Lemma 4.6, Item 2 (`\label{lemma:properties_f_hat_f}`)**: if `f θ` is positive semidefinite
for every `θ`, then `coarseSymbol f p θ` is positive semidefinite for every `θ`. -/
theorem coarseSymbol_posSemidef {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : ∀ θ : ℝ, (f θ).PosSemidef) (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    (coarseSymbol f p θ).PosSemidef := by
  rw [coarseSymbol_def, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  exact (((hf (θ / 2)).conjTranspose_mul_mul_same (p (θ / 2))).add
    ((hf (θ / 2 + Real.pi)).conjTranspose_mul_mul_same (p (θ / 2 + Real.pi)))).smul
    (RCLike.nonneg_iff.mpr ⟨by norm_num, by simp⟩)

private lemma re_dotProduct_coarseSymbol {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) (v : Fin d → ℂ) :
    RCLike.re (star v ⬝ᵥ coarseSymbol f p θ *ᵥ v) =
      2⁻¹ * RCLike.re (star (p (θ / 2) *ᵥ v) ⬝ᵥ (f (θ / 2) *ᵥ (p (θ / 2) *ᵥ v))) +
      2⁻¹ * RCLike.re (star (p (θ / 2 + Real.pi) *ᵥ v) ⬝ᵥ
        (f (θ / 2 + Real.pi) *ᵥ (p (θ / 2 + Real.pi) *ᵥ v))) := by
  have hterm : ∀ (A M : Matrix (Fin d) (Fin d) ℂ),
      star v ⬝ᵥ ((Mᴴ * A * M) *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (A *ᵥ (M *ᵥ v)) := fun A M ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have hre2 : ∀ z : ℂ, RCLike.re ((2⁻¹ : ℂ) * z) = 2⁻¹ * RCLike.re z := fun z ↦ by
    change ((2⁻¹ : ℂ) * z).re = 2⁻¹ * z.re; simp
  rw [coarseSymbol_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    hterm, hterm, smul_eq_mul, hre2, map_add, mul_add]

private lemma re_dotProduct_symbolGram {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ)
    (v : Fin d → ℂ) :
    RCLike.re (star v ⬝ᵥ (symbolGram p θ *ᵥ v)) =
      ‖WithLp.toLp 2 (p θ *ᵥ v)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ v)‖ ^ 2 := by
  have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (p θ *ᵥ v)
  have h2 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (p (θ + Real.pi) *ᵥ v)
  rw [hermitianNormSq_def, one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at h1 h2
  rw [symbolGram_def, add_mulVec, dotProduct_add, map_add, h1, h2]

/-- **Lemma 4.6, Items 3–4 (`\label{lemma:properties_f_hat_f}`)**: under
`SatisfiesSingleZeroSymbol f θ₀ q₀`, Condition `(i)` (`SatisfiesSymbolConditionI p`), and
hypotheses `(a)` `p θ₀ *ᵥ q₀ = μ₁ • q₀` (`μ₁ ≠ 0`) and `(b)` `p (θ₀ + Real.pi) *ᵥ q₀ = 0`,
the coarse symbol `coarseSymbol f p` satisfies `SatisfiesSingleZeroSymbol` at `2 * θ₀` with the
same unit nullvector `q₀`. -/
theorem satisfiesSingleZeroSymbol_coarseSymbol {d : ℕ} {f p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {θ₀ : ℝ} {q₀ : Fin d → ℂ} (hf : SatisfiesSingleZeroSymbol f θ₀ q₀)
    (hp : SatisfiesSymbolConditionI p) (hp_cont : Continuous p)
    (hp_per : Function.Periodic p (2 * Real.pi)) {μ₁ : ℂ} (hμ₁ : μ₁ ≠ 0)
    (hpa : p θ₀ *ᵥ q₀ = μ₁ • q₀) (hpb : p (θ₀ + Real.pi) *ᵥ q₀ = 0) :
    SatisfiesSingleZeroSymbol (coarseSymbol f p) (2 * θ₀) q₀ := by
  have hf' := (satisfiesSingleZeroSymbol_iff f θ₀ q₀).mp hf
  rcases hf' with ⟨hf_per, hf_cont, hf_psd, hq₀_norm, hfq₀, hf_ker, hf_pd⟩
  rw [satisfiesSingleZeroSymbol_iff]
  refine ⟨periodic_coarseSymbol hf_per hp_per, continuous_coarseSymbol hf_cont hp_cont,
    coarseSymbol_posSemidef hf_psd p, hq₀_norm, ?_, ?_, ?_⟩
  · -- Item 3: `coarseSymbol f p (2 * θ₀) *ᵥ q₀ = 0`
    rw [coarseSymbol_def, show 2 * θ₀ / 2 = θ₀ by ring, smul_mulVec, add_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, hpa, mulVec_smul, hfq₀, smul_zero, mulVec_zero,
      ← mulVec_mulVec, ← mulVec_mulVec, hpb, mulVec_zero, mulVec_zero, add_zero, smul_zero]
  · -- Simplicity of zero kernel at `2 * θ₀`
    intro v hv
    have hre0 : RCLike.re (star v ⬝ᵥ coarseSymbol f p (2 * θ₀) *ᵥ v) = 0 := by
      rw [hv, dotProduct_zero, map_zero]
    rw [re_dotProduct_coarseSymbol, show 2 * θ₀ / 2 = θ₀ by ring] at hre0
    have h0_nn : 0 ≤ RCLike.re (star (p θ₀ *ᵥ v) ⬝ᵥ (f θ₀ *ᵥ (p θ₀ *ᵥ v))) :=
      (hf_psd θ₀).re_dotProduct_nonneg _
    have hpi_nn : 0 ≤ RCLike.re
        (star (p (θ₀ + Real.pi) *ᵥ v) ⬝ᵥ (f (θ₀ + Real.pi) *ᵥ (p (θ₀ + Real.pi) *ᵥ v))) :=
      (hf_psd (θ₀ + Real.pi)).re_dotProduct_nonneg _
    have hpi_pd : (f (θ₀ + Real.pi)).PosDef := hf_pd (θ₀ + Real.pi) fun m hm ↦ by
      have hhalf : ((2 * m - 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
      have h2m1 : ((2 * m - 1 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp hhalf).resolve_right Real.pi_ne_zero
      have hint : 2 * m - 1 = 0 := by exact_mod_cast h2m1
      omega
    have hpi_re0 : RCLike.re (star (p (θ₀ + Real.pi) *ᵥ v) ⬝ᵥ
        (f (θ₀ + Real.pi) *ᵥ (p (θ₀ + Real.pi) *ᵥ v))) = 0 := by linarith
    have hpv_pi : p (θ₀ + Real.pi) *ᵥ v = 0 := by
      by_contra hne
      exact absurd hpi_re0 (hpi_pd.re_dotProduct_pos hne).ne'
    have h0_re0 : RCLike.re (star (p θ₀ *ᵥ v) ⬝ᵥ (f θ₀ *ᵥ (p θ₀ *ᵥ v))) = 0 := by linarith
    have hf_pv : f θ₀ *ᵥ (p θ₀ *ᵥ v) = 0 := by
      let S := CFC.sqrt (f θ₀)
      have hS_herm : S.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (f θ₀))).isHermitian
      have hS_sq : S * S = f θ₀ := CFC.sqrt_mul_sqrt_self (f θ₀) (hf_psd θ₀).nonneg
      have hSw0 : ‖WithLp.toLp 2 (S *ᵥ (p θ₀ *ᵥ v))‖ ^ 2 = 0 := by
        have hre_sq : RCLike.re (star (S *ᵥ (p θ₀ *ᵥ v)) ⬝ᵥ (S *ᵥ (p θ₀ *ᵥ v))) = 0 := by
          have hid : star (S *ᵥ (p θ₀ *ᵥ v)) ⬝ᵥ (S *ᵥ (p θ₀ *ᵥ v)) =
              star (p θ₀ *ᵥ v) ⬝ᵥ (f θ₀ *ᵥ (p θ₀ *ᵥ v)) := by
            rw [star_mulVec, hS_herm.eq, ← dotProduct_mulVec, mulVec_mulVec, hS_sq]
          rwa [hid]
        have heq : RCLike.re (star (S *ᵥ (p θ₀ *ᵥ v)) ⬝ᵥ (S *ᵥ (p θ₀ *ᵥ v))) =
            ‖WithLp.toLp 2 (S *ᵥ (p θ₀ *ᵥ v))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [dotProduct, Pi.star_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
            RCLike.re_to_complex, Complex.ofReal_re]
        linarith
      have hSw : S *ᵥ (p θ₀ *ᵥ v) = 0 :=
        (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hSw0))
      rw [← hS_sq, ← mulVec_mulVec, hSw, mulVec_zero]
    rcases hf_ker (p θ₀ *ᵥ v) hf_pv with ⟨c, hc⟩
    have hdiff_ker : p θ₀ *ᵥ (v - (c / μ₁) • q₀) = 0 ∧
        p (θ₀ + Real.pi) *ᵥ (v - (c / μ₁) • q₀) = 0 := by
      refine ⟨?_, ?_⟩
      · rw [mulVec_sub, mulVec_smul, hc, hpa, smul_smul, div_mul_cancel₀ c hμ₁, sub_self]
      · rw [mulVec_sub, mulVec_smul, hpv_pi, hpb, smul_zero, sub_zero]
    have hgram_zero : symbolGram p θ₀ *ᵥ (v - (c / μ₁) • q₀) = 0 := by
      rw [symbolGram_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hdiff_ker.1, hdiff_ker.2,
        mulVec_zero, mulVec_zero, add_zero]
    have hdiff0 : v - (c / μ₁) • q₀ = 0 :=
      ((satisfiesSymbolConditionI_iff p).mp hp θ₀).mulVec_injective
        (hgram_zero.trans (mulVec_zero _).symm)
    exact ⟨c / μ₁, sub_eq_zero.mp hdiff0⟩
  · -- Item 4: strict `PosDef` for `θ ∉ 2 * θ₀ + 2πℤ`
    intro θ hθ
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨coarseSymbol_isHermitian (fun t ↦ (hf_psd t).isHermitian) p θ, fun v hv ↦ ?_⟩
    rw [RCLike.pos_iff]
    refine ⟨?_,
      (coarseSymbol_isHermitian (fun t ↦ (hf_psd t).isHermitian) p θ).im_star_dotProduct_mulVec_self
        v⟩
    rw [re_dotProduct_coarseSymbol]
    have hf1 : (f (θ / 2)).PosDef := hf_pd (θ / 2) fun m hm ↦ hθ (2 * m) (by push_cast; linarith)
    have hf2 : (f (θ / 2 + Real.pi)).PosDef :=
      hf_pd (θ / 2 + Real.pi) fun m hm ↦ hθ (2 * m - 1) (by push_cast; linarith)
    have hgram_pos := ((satisfiesSymbolConditionI_iff p).mp hp (θ / 2)).re_dotProduct_pos hv
    have hre_g : RCLike.re (star v ⬝ᵥ symbolGram p (θ / 2) *ᵥ v) =
        ‖WithLp.toLp 2 (p (θ / 2) *ᵥ v)‖ ^ 2 +
          ‖WithLp.toLp 2 (p (θ / 2 + Real.pi) *ᵥ v)‖ ^ 2 :=
      re_dotProduct_symbolGram p (θ / 2) v
    by_cases h1 : p (θ / 2) *ᵥ v ≠ 0
    · have hp1 := hf1.re_dotProduct_pos h1
      have hp2 := hf2.posSemidef.re_dotProduct_nonneg (p (θ / 2 + Real.pi) *ᵥ v)
      linarith
    · push Not at h1
      have h2 : p (θ / 2 + Real.pi) *ᵥ v ≠ 0 := fun h20 ↦ by
        rw [h1, h20, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hre_g
        linarith
      have hp1 := hf1.posSemidef.re_dotProduct_nonneg (p (θ / 2) *ᵥ v)
      have hp2 := hf2.re_dotProduct_pos h2
      linarith

private lemma one_sub_cos_nat_mul_le (n : ℕ) (φ : ℝ) :
    1 - Real.cos ((n : ℝ) * φ) ≤ (n : ℝ) ^ 2 * (1 - Real.cos φ) := by
  have h1m : 1 - Real.cos ((n : ℝ) * φ) = 2 * Real.sin ((n : ℝ) * (φ / 2)) ^ 2 := by
    have h := Real.cos_two_mul ((n : ℝ) * (φ / 2))
    rw [show 2 * ((n : ℝ) * (φ / 2)) = (n : ℝ) * φ by ring] at h
    linarith [Real.sin_sq_add_cos_sq ((n : ℝ) * (φ / 2))]
  have h11 : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
    have h := Real.cos_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have hsin_le : ∀ m : ℕ, |Real.sin ((m : ℝ) * (φ / 2))| ≤ (m : ℝ) * |Real.sin (φ / 2)| := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
        have heq : ((k + 1 : ℕ) : ℝ) * (φ / 2) = (k : ℝ) * (φ / 2) + φ / 2 := by push_cast; ring
        rw [heq, Real.sin_add]
        calc |Real.sin ((k : ℝ) * (φ / 2)) * Real.cos (φ / 2) +
                Real.cos ((k : ℝ) * (φ / 2)) * Real.sin (φ / 2)|
            ≤ |Real.sin ((k : ℝ) * (φ / 2)) * Real.cos (φ / 2)| +
                |Real.cos ((k : ℝ) * (φ / 2)) * Real.sin (φ / 2)| := abs_add_le _ _
          _ ≤ |Real.sin ((k : ℝ) * (φ / 2))| * 1 + 1 * |Real.sin (φ / 2)| := by
                rw [abs_mul, abs_mul]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
          _ ≤ (k : ℝ) * |Real.sin (φ / 2)| + |Real.sin (φ / 2)| := by linarith
          _ = ((k + 1 : ℕ) : ℝ) * |Real.sin (φ / 2)| := by push_cast; ring
  have hsq : Real.sin ((n : ℝ) * (φ / 2)) ^ 2 ≤ (n : ℝ) ^ 2 * Real.sin (φ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin ((n : ℝ) * (φ / 2))), ← sq_abs (Real.sin (φ / 2)), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsin_le n) 2
  rw [h1m, h11]; linarith

private lemma one_sub_cos_int_mul_le (k : ℤ) (φ : ℝ) :
    1 - Real.cos ((k : ℝ) * φ) ≤ (k.natAbs : ℝ) ^ 2 * (1 - Real.cos φ) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using one_sub_cos_nat_mul_le n φ
  · simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Int.natAbs_neg,
      Int.natAbs_natCast]
    exact one_sub_cos_nat_mul_le n φ

private lemma abs_sin_int_mul_sub_le (k : ℤ) (φ : ℝ) :
    |Real.sin ((k : ℝ) * φ) - (k : ℝ) * Real.sin φ| ≤
      ((k.natAbs : ℝ) ^ 3 + (k.natAbs : ℝ)) * (1 - Real.cos φ) := by
  have hnat : ∀ n : ℕ, |Real.sin ((n : ℝ) * φ) - (n : ℝ) * Real.sin φ| ≤
      ((n : ℝ) ^ 3 + (n : ℝ)) * (1 - Real.cos φ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
        have heq : ((m + 1 : ℕ) : ℝ) * φ = (m : ℝ) * φ + φ := by push_cast; ring
        have hid : Real.sin ((m : ℝ) * φ + φ) - ((m + 1 : ℕ) : ℝ) * Real.sin φ =
            (Real.sin ((m : ℝ) * φ) - (m : ℝ) * Real.sin φ) * Real.cos φ -
              (m : ℝ) * Real.sin φ * (1 - Real.cos φ) -
              Real.sin φ * (1 - Real.cos ((m : ℝ) * φ)) := by
          rw [Real.sin_add]; push_cast; ring
        have ht1 : |(Real.sin ((m : ℝ) * φ) - (m : ℝ) * Real.sin φ) * Real.cos φ| ≤
            ((m : ℝ) ^ 3 + (m : ℝ)) * (1 - Real.cos φ) := by
          rw [abs_mul]
          have hcos_nn : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
          exact (mul_le_mul ih (Real.abs_cos_le_one φ) (abs_nonneg _)
            (by positivity)).trans_eq
            (mul_one _)
        have ht2 : |(m : ℝ) * Real.sin φ * (1 - Real.cos φ)| ≤ (m : ℝ) * (1 - Real.cos φ) := by
          have hcos_nn : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg hcos_nn]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (Nat.cast_nonneg m) (Real.abs_sin_le_one φ)) hcos_nn
        have ht3 : |Real.sin φ * (1 - Real.cos ((m : ℝ) * φ))| ≤
            (m : ℝ) ^ 2 * (1 - Real.cos φ) := by
          have hcos_nn : 0 ≤ 1 - Real.cos ((m : ℝ) * φ) := sub_nonneg.mpr (Real.cos_le_one _)
          rw [abs_mul, abs_of_nonneg hcos_nn]
          exact (mul_le_of_le_one_left hcos_nn (Real.abs_sin_le_one φ)).trans
            (one_sub_cos_nat_mul_le m φ)
        have htri : |Real.sin ((m : ℝ) * φ + φ) - ((m + 1 : ℕ) : ℝ) * Real.sin φ| ≤
            |(Real.sin ((m : ℝ) * φ) - (m : ℝ) * Real.sin φ) * Real.cos φ| +
              |(m : ℝ) * Real.sin φ * (1 - Real.cos φ)| +
              |Real.sin φ * (1 - Real.cos ((m : ℝ) * φ))| := by
          rw [hid]
          exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
        rw [heq]
        have hcos_nn : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
        have hpoly : ((m : ℝ) ^ 3 + (m : ℝ) + (m : ℝ) + (m : ℝ) ^ 2) * (1 - Real.cos φ) ≤
            (((m + 1 : ℕ) : ℝ) ^ 3 + ((m + 1 : ℕ) : ℝ)) * (1 - Real.cos φ) := by
          refine mul_le_mul_of_nonneg_right ?_ hcos_nn
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg, Int.natAbs_neg,
      Int.natAbs_natCast]
    rw [show -Real.sin ((n : ℝ) * φ) - -((n : ℝ) * Real.sin φ) =
      -(Real.sin ((n : ℝ) * φ) - (n : ℝ) * Real.sin φ) by ring, abs_neg]
    exact hnat n

private lemma nonneg_trigPoly_quadratic_bound_at_zero {S : Finset ℤ} {a : ℤ → ℂ}
    (θ₀ : ℝ) (hnn : ∀ θ : ℝ, 0 ≤ (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k).re)
    (h0 : (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k).re = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ,
      (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k).re ≤
        C * (2 - 2 * Real.cos (θ - θ₀)) := by
  let g : ℝ → ℝ := fun θ ↦ (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k).re
  let b : ℤ → ℂ := fun k ↦ Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k
  let C : ℝ := ∑ k ∈ S, ‖b k‖ * ((k.natAbs : ℝ) ^ 3 + (k.natAbs : ℝ) ^ 2 + (k.natAbs : ℝ))
  have hg_hasDeriv : HasDerivAt g
      (∑ k ∈ S, (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k).re)
      θ₀ := by
    let G : ℝ → ℂ := fun θ ↦ ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k
    have hterm : ∀ k : ℤ, HasDerivAt
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k)
        (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k) θ₀ := by
      intro k
      have hlin : HasDerivAt (fun θ : ℝ ↦ Complex.I * (k : ℂ) * (θ : ℂ))
          (Complex.I * (k : ℂ)) θ₀ := by
        simpa [mul_one] using
          ((ContinuousLinearMap.hasFDerivAt Complex.ofRealCLM).hasDerivAt.const_mul
            (Complex.I * (k : ℂ)))
      convert (hlin.cexp.mul_const (a k)) using 1; ring
    have hG : HasDerivAt G
        (∑ k ∈ S, Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k)
        θ₀ := HasDerivAt.fun_sum fun k _ ↦ hterm k
    convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ₀ hG using 1
    · ext θ; simp [g, G, Complex.re_sum]
    · simp
  have hderiv0 : (∑ k ∈ S,
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k).re) = 0 := by
    have hmin : IsLocalMin g θ₀ := by
      rw [IsLocalMin, IsMinFilter]
      exact Filter.Eventually.of_forall fun θ ↦ by
        change g θ₀ ≤ g θ; dsimp only [g]; linarith [hnn θ]
    exact IsLocalMin.hasDerivAt_eq_zero hmin hg_hasDeriv
  have hderiv_sin : ∑ k ∈ S, (k : ℝ) * (b k).im = 0 := by
    have hre_term : ∀ k : ℤ,
        (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k).re =
          -((k : ℝ) * (b k).im) := fun k ↦ by
      dsimp only [b]
      rw [show Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k =
        Complex.I * ((k : ℝ) : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ)) * a k) by
          push_cast; ring]
      simp [Complex.mul_re]
    simp_rw [hre_term, Finset.sum_neg_distrib, neg_eq_zero] at hderiv0
    exact hderiv0
  have hb0_sum : ∑ k ∈ S, (b k).re = 0 := by
    simpa [b, Complex.re_sum] using h0
  refine ⟨C, Finset.sum_nonneg fun k _ ↦ by positivity, fun θ ↦ ?_⟩
  set φ : ℝ := θ - θ₀
  have hshift : (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k).re =
      ∑ k ∈ S, (Real.cos ((k : ℝ) * φ) * (b k).re - Real.sin ((k : ℝ) * φ) * (b k).im) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k =
        Complex.exp (((k : ℝ) * φ : ℝ) * Complex.I) * b k := by
      dsimp only [b]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; dsimp only [φ]; push_cast; ring
    rw [hfac, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.add_re,
      Complex.mul_re, Complex.add_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hexact : (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k).re =
      ∑ k ∈ S, ((Real.cos ((k : ℝ) * φ) - 1) * (b k).re -
        (Real.sin ((k : ℝ) * φ) - (k : ℝ) * Real.sin φ) * (b k).im) := by
    rw [hshift]
    have hcomb : ∑ k ∈ S, ((Real.cos ((k : ℝ) * φ) - 1) * (b k).re -
        (Real.sin ((k : ℝ) * φ) - (k : ℝ) * Real.sin φ) * (b k).im) =
        (∑ k ∈ S, (Real.cos ((k : ℝ) * φ) * (b k).re - Real.sin ((k : ℝ) * φ) * (b k).im)) -
          (∑ k ∈ S, (b k).re) + Real.sin φ * (∑ k ∈ S, (k : ℝ) * (b k).im) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomb, hb0_sum, hderiv_sin, sub_zero, mul_zero, add_zero]
  rw [hexact]
  have hcos_nn : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
  calc ∑ k ∈ S, ((Real.cos ((k : ℝ) * φ) - 1) * (b k).re -
          (Real.sin ((k : ℝ) * φ) - (k : ℝ) * Real.sin φ) * (b k).im)
      ≤ ∑ k ∈ S, (|(Real.cos ((k : ℝ) * φ) - 1) * (b k).re| +
          |(Real.sin ((k : ℝ) * φ) - (k : ℝ) * Real.sin φ) * (b k).im|) :=
          Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans (abs_sub _ _)
    _ ≤ ∑ k ∈ S, (‖b k‖ * ((k.natAbs : ℝ) ^ 3 + (k.natAbs : ℝ) ^ 2 + (k.natAbs : ℝ))) *
          (2 - 2 * Real.cos φ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hre_le : |(b k).re| ≤ ‖b k‖ := Complex.abs_re_le_norm (b k)
        have him_le : |(b k).im| ≤ ‖b k‖ := Complex.abs_im_le_norm (b k)
        have hcos_abs : |Real.cos ((k : ℝ) * φ) - 1| = 1 - Real.cos ((k : ℝ) * φ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        rw [abs_mul, abs_mul, hcos_abs]
        have h1 : (1 - Real.cos ((k : ℝ) * φ)) * |(b k).re| ≤
            ((k.natAbs : ℝ) ^ 2 * (1 - Real.cos φ)) * ‖b k‖ :=
          mul_le_mul (one_sub_cos_int_mul_le k φ) hre_le (abs_nonneg _) (by positivity)
        have h2 : |Real.sin ((k : ℝ) * φ) - (k : ℝ) * Real.sin φ| * |(b k).im| ≤
            (((k.natAbs : ℝ) ^ 3 + (k.natAbs : ℝ)) * (1 - Real.cos φ)) * ‖b k‖ :=
          mul_le_mul (abs_sin_int_mul_sub_le k φ) him_le (abs_nonneg _) (by positivity)
        have h3 : (1 - Real.cos ((k : ℝ) * φ)) * |(b k).re| +
              |Real.sin ((k : ℝ) * φ) - (k : ℝ) * Real.sin φ| * |(b k).im| ≤
            ((k.natAbs : ℝ) ^ 2 * (1 - Real.cos φ) +
              ((k.natAbs : ℝ) ^ 3 + (k.natAbs : ℝ)) * (1 - Real.cos φ)) * ‖b k‖ := by linarith
        calc (1 - Real.cos ((k : ℝ) * φ)) * |(b k).re| +
              |Real.sin ((k : ℝ) * φ) - (k : ℝ) * Real.sin φ| * |(b k).im|
            ≤ ((k.natAbs : ℝ) ^ 2 * (1 - Real.cos φ) +
                ((k.natAbs : ℝ) ^ 3 + (k.natAbs : ℝ)) * (1 - Real.cos φ)) * ‖b k‖ := h3
          _ = ‖b k‖ * ((k.natAbs : ℝ) ^ 3 + (k.natAbs : ℝ) ^ 2 + (k.natAbs : ℝ)) *
                (1 - Real.cos φ) := by ring
          _ ≤ ‖b k‖ * ((k.natAbs : ℝ) ^ 3 + (k.natAbs : ℝ) ^ 2 + (k.natAbs : ℝ)) *
                (2 - 2 * Real.cos φ) := by
              refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C * (2 - 2 * Real.cos (θ - θ₀)) := (Finset.sum_mul _ _ _).symm

/-- **Repaired Lemma 4.6, Item 5 (`exists_coarseSymbol_quadratic_zero`)**: if `f` is a trigonometric
polynomial satisfying `SatisfiesSingleZeroSymbol f θ₀ q₀` with quadratic lower bound
`c₁ * (2 - 2 * cos (θ - θ₀)) ≤ minHermitianEigenvalue (f θ)` (`0 < c₁`), and `p` is a
trigonometric polynomial satisfying Condition `(i)`, `p θ₀ *ᵥ q₀ = μ₁ • q₀` (`μ₁ ≠ 0`), and
`p (θ₀ + π) *ᵥ q₀ = 0`, then `coarseSymbol f p` inherits a two-sided quadratic zero at `2 * θ₀`
(`0 < c' ≤ C'` with `c' (2 - 2 cos(θ - 2θ₀)) ≤ λ_min(coarseSymbol f p θ) ≤ C' (2 - 2 cos(θ - 2θ₀))`
for all `θ : ℝ`). -/
theorem exists_coarseSymbol_quadratic_zero {d : ℕ} [NeZero d]
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hf_trig : IsTrigPolySymbol f) (hf : SatisfiesSingleZeroSymbol f θ₀ q₀)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hf_quad_lo : ∀ θ : ℝ, c₁ * (2 - 2 * Real.cos (θ - θ₀)) ≤ minHermitianEigenvalue (f θ))
    (hp_trig : IsTrigPolySymbol p) (hp : SatisfiesSymbolConditionI p)
    {μ₁ : ℂ} (hμ₁ : μ₁ ≠ 0) (hpa : p θ₀ *ᵥ q₀ = μ₁ • q₀)
    (hpb : p (θ₀ + Real.pi) *ᵥ q₀ = 0) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 ≤ C' ∧
      ∀ θ : ℝ, c' * (2 - 2 * Real.cos (θ - 2 * θ₀)) ≤
          minHermitianEigenvalue (coarseSymbol f p θ) ∧
        minHermitianEigenvalue (coarseSymbol f p θ) ≤
          C' * (2 - 2 * Real.cos (θ - 2 * θ₀)) := by
  have hcf := satisfiesSingleZeroSymbol_coarseSymbol hf hp hp_trig.continuous hp_trig.periodic
    hμ₁ hpa hpb
  have hf' := (satisfiesSingleZeroSymbol_iff f θ₀ q₀).mp hf
  rcases hf' with ⟨hf_per, hf_cont, hf_psd, hq₀_norm, hfq₀, _, hf_pd⟩
  have hcf_trig : IsTrigPolySymbol (coarseSymbol f p) := hf_trig.coarseSymbol hp_trig
  have hcf_psd : ∀ θ : ℝ, (coarseSymbol f p θ).PosSemidef := coarseSymbol_posSemidef hf_psd p
  -- Upper quadratic bound on `minHermitianEigenvalue (coarseSymbol f p θ)` by testing Rayleigh
  -- quotient against `q₀` on the nonnegative trig polynomial `g(θ) = Re (q₀ᴴ f_hat(θ) q₀)`.
  have hupper : ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ θ : ℝ, minHermitianEigenvalue (coarseSymbol f p θ) ≤
        C' * (2 - 2 * Real.cos (θ - 2 * θ₀)) := by
    rcases (isTrigPolySymbol_iff _).mp hcf_trig with ⟨S, c, hcfc⟩
    let a : ℤ → ℂ := fun k ↦ star q₀ ⬝ᵥ (c k *ᵥ q₀)
    have hsum_eq : ∀ θ : ℝ, (star q₀ ⬝ᵥ (coarseSymbol f p θ *ᵥ q₀)).re =
        (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k).re := fun θ ↦ by
      rw [hcfc θ]
      have hvec : (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • c k) *ᵥ q₀ =
          ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • (c k *ᵥ q₀) := by
        rw [Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun k _ ↦ Matrix.smul_mulVec _ _ _
      rw [hvec, dotProduct_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
    have hnn_g : ∀ θ : ℝ,
        0 ≤ (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * a k).re := fun θ ↦ by
      rw [← hsum_eq]; exact (hcf_psd θ).re_dotProduct_nonneg q₀
    have h0_g : (∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * ((2 * θ₀ : ℝ) : ℂ)) * a k).re =
        0 := by
      rw [← hsum_eq]
      have h0q : coarseSymbol f p (2 * θ₀) *ᵥ q₀ = 0 :=
        ((satisfiesSingleZeroSymbol_iff _ _ _).mp hcf).2.2.2.2.1
      rw [h0q, dotProduct_zero, Complex.zero_re]
    rcases nonneg_trigPoly_quadratic_bound_at_zero (2 * θ₀) hnn_g h0_g with ⟨C', hC'_nn, hC'_bd⟩
    refine ⟨C', hC'_nn, fun θ ↦ ?_⟩
    have hq_norm1 : ‖WithLp.toLp 2 q₀‖ ^ 2 = 1 := by rw [hq₀_norm, one_pow]
    have hray := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct
      ((hcf_psd θ).isHermitian) q₀
    rw [hq_norm1, mul_one] at hray
    change minHermitianEigenvalue (coarseSymbol f p θ) ≤
      (star q₀ ⬝ᵥ (coarseSymbol f p θ *ᵥ q₀)).re at hray
    rw [hsum_eq θ] at hray
    exact hray.trans (hC'_bd θ)
  -- Lower quadratic bound: reduce `θ - 2θ₀` to `[-π, π]` so `f(θ/2 + π)` is compactly `PosDef`
  -- (`≥ μ_f > 0`), `f(θ/2) ≥ c₁ Δ(θ/2 - θ₀) I`, and `symbolGram p (θ/2) ≥ μ_g I`, while
  -- `2 - 2 cos(2x) ≤ 4 (2 - 2 cos x)`.
  have hgram_cont : Continuous (symbolGram p) := by
    rw [show symbolGram p = fun t ↦ (p t)ᴴ * p t + (p (t + Real.pi))ᴴ * p (t + Real.pi) from
      funext (symbolGram_def p)]
    exact (hp_trig.continuous.matrix_conjTranspose.matrix_mul hp_trig.continuous).add
      ((hp_trig.shift Real.pi).continuous.matrix_conjTranspose.matrix_mul
        (hp_trig.shift Real.pi).continuous)
  obtain ⟨t_g, -, ht_g⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    (continuous_minHermitianEigenvalue hgram_cont (isHermitian_symbolGram p)).continuousOn
  set μ_g : ℝ := minHermitianEigenvalue (symbolGram p t_g)
  have hμ_g_pos : 0 < μ_g :=
    minHermitianEigenvalue_pos ((satisfiesSymbolConditionI_iff p).mp hp t_g)
  have hμ_g_le : ∀ t : ℝ, μ_g ≤ minHermitianEigenvalue (symbolGram p t) := fun t ↦ by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    let t_red : ℝ := t - (m : ℝ) * (2 * Real.pi)
    have hmem : t_red ∈ Set.Icc 0 (2 * Real.pi) := by
      refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _)), sub_le_iff_le_add'.mpr ?_⟩
      linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]
    have hper_g : symbolGram p t = symbolGram p t_red := by
      rw [show t = t_red + (m : ℝ) * (2 * Real.pi) by dsimp only [t_red]; ring]
      rw [symbolGram_def, symbolGram_def, hp_trig.periodic.int_mul m t_red,
        show t_red + (m : ℝ) * (2 * Real.pi) + Real.pi =
          (t_red + Real.pi) + (m : ℝ) * (2 * Real.pi) by ring,
        hp_trig.periodic.int_mul m (t_red + Real.pi)]
    rw [hper_g]; exact ht_g hmem
  let K_fpi : Set ℝ := Set.Icc (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2)
  obtain ⟨t_f, ht_f_mem, ht_f⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith [Real.pi_pos] : θ₀ + Real.pi / 2 ≤ θ₀ + 3 * Real.pi / 2))
    (continuous_minHermitianEigenvalue hf_cont fun t ↦ (hf_psd t).isHermitian).continuousOn
  set μ_f : ℝ := minHermitianEigenvalue (f t_f)
  have hμ_f_pos : 0 < μ_f := by
    refine minHermitianEigenvalue_pos (hf_pd t_f fun m hm ↦ ?_)
    have hmem := Set.mem_Icc.mp ht_f_mem
    have hpi := Real.pi_pos
    rcases lt_or_ge m 1 with hm0 | hm1
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega : m < 0 + 1)
      nlinarith
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
  let c' : ℝ := 8⁻¹ * min c₁ (4⁻¹ * μ_f) * μ_g
  have hc'_pos : 0 < c' := by positivity
  have hlower : ∀ θ : ℝ, c' * (2 - 2 * Real.cos (θ - 2 * θ₀)) ≤
      minHermitianEigenvalue (coarseSymbol f p θ) := fun θ ↦ by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := ⌊(θ - (2 * θ₀ - Real.pi)) / (2 * Real.pi)⌋
    let θ_red : ℝ := θ - (m : ℝ) * (2 * Real.pi)
    have hper_cs : coarseSymbol f p θ = coarseSymbol f p θ_red := by
      rw [show θ = θ_red + (m : ℝ) * (2 * Real.pi) by dsimp only [θ_red]; ring]
      exact (periodic_coarseSymbol hf_per hp_trig.periodic).int_mul m θ_red
    have hcos_eq : Real.cos (θ - 2 * θ₀) = Real.cos (θ_red - 2 * θ₀) := by
      rw [show θ - 2 * θ₀ = (θ_red - 2 * θ₀) + (m : ℝ) * (2 * Real.pi) by
        dsimp only [θ_red]; ring]
      exact Real.cos_periodic.int_mul m (θ_red - 2 * θ₀)
    rw [hper_cs, hcos_eq]
    have hlo_red : 2 * θ₀ - Real.pi ≤ θ_red := by
      have h := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ - (2 * θ₀ - Real.pi)) / (2 * Real.pi)))
      dsimp only [θ_red, m]; linarith
    have hhi_red : θ_red ≤ 2 * θ₀ + Real.pi := by
      have h := (div_lt_iff₀ h2pi).mp
        (Int.lt_floor_add_one ((θ - (2 * θ₀ - Real.pi)) / (2 * Real.pi)))
      dsimp only [θ_red, m]; linarith
    have hmem_pi : θ_red / 2 + Real.pi ∈ K_fpi := ⟨by linarith, by linarith⟩
    have hfpi_eig : μ_f ≤ minHermitianEigenvalue (f (θ_red / 2 + Real.pi)) := ht_f hmem_pi
    obtain ⟨v, hv1, -, hv_ray⟩ :=
      exists_unit_eigenvector_minHermitianEigenvalue ((hcf_psd θ_red).isHermitian)
    rw [← hv_ray, re_dotProduct_coarseSymbol]
    set Δ₁ : ℝ := 2 - 2 * Real.cos (θ_red / 2 - θ₀)
    have hΔ₁_nn : 0 ≤ Δ₁ := by dsimp only [Δ₁]; linarith [Real.cos_le_one (θ_red / 2 - θ₀)]
    have hΔ₁_le4 : Δ₁ ≤ 4 := by dsimp only [Δ₁]; linarith [Real.neg_one_le_cos (θ_red / 2 - θ₀)]
    have hcos_double : 2 - 2 * Real.cos (θ_red - 2 * θ₀) ≤ 4 * Δ₁ := by
      have hid : Real.cos (θ_red - 2 * θ₀) = 2 * Real.cos (θ_red / 2 - θ₀) ^ 2 - 1 := by
        rw [show θ_red - 2 * θ₀ = 2 * (θ_red / 2 - θ₀) by ring, Real.cos_two_mul]
      dsimp only [Δ₁]; rw [hid]
      nlinarith [sq_nonneg (1 - Real.cos (θ_red / 2 - θ₀)), Real.cos_le_one (θ_red / 2 - θ₀)]
    have ht1 : c₁ * Δ₁ * ‖WithLp.toLp 2 (p (θ_red / 2) *ᵥ v)‖ ^ 2 ≤
        RCLike.re (star (p (θ_red / 2) *ᵥ v) ⬝ᵥ (f (θ_red / 2) *ᵥ (p (θ_red / 2) *ᵥ v))) := by
      have h1 := mul_le_mul_of_nonneg_right (hf_quad_lo (θ_red / 2))
        (sq_nonneg ‖WithLp.toLp 2 (p (θ_red / 2) *ᵥ v)‖)
      exact h1.trans (minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct
        (hf_psd (θ_red / 2)).isHermitian _)
    have ht2 : (4⁻¹ * μ_f) * Δ₁ * ‖WithLp.toLp 2 (p (θ_red / 2 + Real.pi) *ᵥ v)‖ ^ 2 ≤
        RCLike.re (star (p (θ_red / 2 + Real.pi) *ᵥ v) ⬝ᵥ
          (f (θ_red / 2 + Real.pi) *ᵥ (p (θ_red / 2 + Real.pi) *ᵥ v))) := by
      have hΔ : (4⁻¹ * μ_f) * Δ₁ ≤ μ_f := by nlinarith [hμ_f_pos.le]
      have h1 := mul_le_mul_of_nonneg_right (hΔ.trans hfpi_eig)
        (sq_nonneg ‖WithLp.toLp 2 (p (θ_red / 2 + Real.pi) *ᵥ v)‖)
      exact h1.trans (minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct
        (hf_psd (θ_red / 2 + Real.pi)).isHermitian _)
    have hsum_gram : μ_g ≤ ‖WithLp.toLp 2 (p (θ_red / 2) *ᵥ v)‖ ^ 2 +
        ‖WithLp.toLp 2 (p (θ_red / 2 + Real.pi) *ᵥ v)‖ ^ 2 := by
      have hray_g := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct
        (isHermitian_symbolGram p (θ_red / 2)) v
      rw [hv1, one_pow, mul_one, re_dotProduct_symbolGram] at hray_g
      exact (hμ_g_le (θ_red / 2)).trans hray_g
    set m₁ : ℝ := min c₁ (4⁻¹ * μ_f)
    have hm₁_pos : 0 < m₁ := lt_min hc₁ (by positivity)
    have hmin_ge : m₁ * Δ₁ * μ_g ≤
        RCLike.re (star (p (θ_red / 2) *ᵥ v) ⬝ᵥ (f (θ_red / 2) *ᵥ (p (θ_red / 2) *ᵥ v))) +
        RCLike.re (star (p (θ_red / 2 + Real.pi) *ᵥ v) ⬝ᵥ
          (f (θ_red / 2 + Real.pi) *ᵥ (p (θ_red / 2 + Real.pi) *ᵥ v))) := by
      have h1 : m₁ * Δ₁ * ‖WithLp.toLp 2 (p (θ_red / 2) *ᵥ v)‖ ^ 2 ≤
          c₁ * Δ₁ * ‖WithLp.toLp 2 (p (θ_red / 2) *ᵥ v)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ₁_nn)
          (sq_nonneg _)
      have h2 : m₁ * Δ₁ * ‖WithLp.toLp 2 (p (θ_red / 2 + Real.pi) *ᵥ v)‖ ^ 2 ≤
          (4⁻¹ * μ_f) * Δ₁ * ‖WithLp.toLp 2 (p (θ_red / 2 + Real.pi) *ᵥ v)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ₁_nn)
          (sq_nonneg _)
      have h3 : m₁ * Δ₁ * μ_g ≤ m₁ * Δ₁ * (‖WithLp.toLp 2 (p (θ_red / 2) *ᵥ v)‖ ^ 2 +
          ‖WithLp.toLp 2 (p (θ_red / 2 + Real.pi) *ᵥ v)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_gram (mul_nonneg hm₁_pos.le hΔ₁_nn)
      linarith
    have hc'_eq : c' * (2 - 2 * Real.cos (θ_red - 2 * θ₀)) ≤ 2⁻¹ * (m₁ * Δ₁ * μ_g) := by
      have h4 := mul_le_mul_of_nonneg_left hcos_double (by positivity : 0 ≤ 8⁻¹ * m₁ * μ_g)
      dsimp only [c', m₁] at h4 ⊢
      linarith
    linarith
  rcases hupper with ⟨C', hC'_nn, hupper⟩
  exact ⟨c', C', hc'_pos, hC'_nn, fun θ ↦ ⟨hlower θ, hupper θ⟩⟩

/-- **Witness to the real `(λ^{(1)})²` sign discrepancy in Lemma 4.6 proof (`file.tex` line 1250)**:
on `d = 1`, `θ₀ = 0`, `q₀ = ![1]`, `f θ = ![![2 - 2 * Real.cos θ]]`, and
`p θ = ![![Complex.I * (1 + Complex.exp (Complex.I * (θ : ℂ)))]]`, every hypothesis of Lemma 4.6
and `\eqref{eq:condition_for_order_zero}` holds with `μ₁ = 2 * Complex.I ≠ 0`, yet the literal
expression `(1 / 2) * μ₁ ^ 2 + (1 / 2) * (star q₀ ⬝ᵥ f (0 + π) *ᵥ q₀) * 1 = 0`, whereas the
actual ratio `coarseSymbol f p (2 * θ) 0 0 / f θ 0 0` converges to `4 ≠ 0` (`|μ₁|² / 2 + 2 = 4`).
-/
theorem exists_counterexample_lemma_properties_f_hat_f_sign :
    let q₀ : Fin 1 → ℂ := fun _ ↦ 1
    let f : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun θ ↦ !![((2 - 2 * Real.cos θ : ℝ) : ℂ)]
    let p : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun θ ↦ !![Complex.I * (1 + Complex.exp (Complex.I * (θ : ℂ)))]
    let μ₁ : ℂ := 2 * Complex.I
    SatisfiesSingleZeroSymbol f 0 q₀ ∧ SatisfiesSymbolConditionI p ∧
      p 0 *ᵥ q₀ = μ₁ • q₀ ∧ p (0 + Real.pi) *ᵥ q₀ = 0 ∧
      (1 / 2 : ℂ) * μ₁ ^ 2 + (1 / 2 : ℂ) * (star q₀ ⬝ᵥ (f (0 + Real.pi) *ᵥ q₀)) * 1 = 0 ∧
      Filter.Tendsto (fun θ : ℝ ↦ (coarseSymbol f p (2 * θ) 0 0).re / (f θ 0 0).re)
        (𝓝[≠] 0) (𝓝 4) := by
  dsimp only
  let q₀ : Fin 1 → ℂ := fun _ ↦ 1
  let f : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun θ ↦ !![((2 - 2 * Real.cos θ : ℝ) : ℂ)]
  let p : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
    fun θ ↦ !![Complex.I * (1 + Complex.exp (Complex.I * (θ : ℂ)))]
  let μ₁ : ℂ := 2 * Complex.I
  have hcos_ge : ∀ θ : ℝ, 0 ≤ 2 - 2 * Real.cos θ := fun θ ↦ by linarith [Real.cos_le_one θ]
  have hf_single : SatisfiesSingleZeroSymbol f 0 q₀ := by
    rw [satisfiesSingleZeroSymbol_iff]
    refine ⟨fun θ ↦ ?_, ?_, fun θ ↦ ?_, ?_, ?_, ?_, fun θ hθ ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j
      dsimp only [f]; rw [Real.cos_add_two_pi]
    · refine continuous_matrix fun i j ↦ ?_; fin_cases i; fin_cases j
      exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_const.mul Real.continuous_cos))
    · rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext i j; fin_cases i; fin_cases j
        change star ((2 - 2 * Real.cos θ : ℝ) : ℂ) = ((2 - 2 * Real.cos θ : ℝ) : ℂ)
        exact Complex.conj_ofReal _
      · have hre_val : star v ⬝ᵥ (f θ *ᵥ v) =
            (((2 - 2 * Real.cos θ) * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, mulVec, Fin.sum_univ_one, Fin.isValue, of_apply,
            Matrix.cons_val_fin_one, Pi.star_apply, f, Complex.star_def]
          rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            mul_comm]
        rw [hre_val]
        exact RCLike.nonneg_iff.mpr
          ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re]
              exact mul_nonneg (hcos_ge θ) (sq_nonneg _),
            by rw [RCLike.im_to_complex, Complex.ofReal_im]⟩
    · rw [EuclideanSpace.norm_eq]
      simp [q₀]
    · ext i; fin_cases i; simp [f, q₀, mulVec, dotProduct]
    · intro v hv
      refine ⟨v 0, funext fun i ↦ ?_⟩
      fin_cases i; simp [q₀]
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv ↦ ?_⟩
      · ext i j; fin_cases i; fin_cases j
        change star ((2 - 2 * Real.cos θ : ℝ) : ℂ) = ((2 - 2 * Real.cos θ : ℝ) : ℂ)
        exact Complex.conj_ofReal _
      · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
        have h2cos : 0 < 2 - 2 * Real.cos θ := by
          refine lt_of_le_of_ne (hcos_ge θ) fun h0 ↦ ?_
          obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff θ).mp (by linarith)
          exact hθ m (by linarith)
        have hre_val : star v ⬝ᵥ (f θ *ᵥ v) =
            (((2 - 2 * Real.cos θ) * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, mulVec, Fin.sum_univ_one, Fin.isValue, of_apply,
            Matrix.cons_val_fin_one, Pi.star_apply, f, Complex.star_def]
          rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            mul_comm]
        rw [hre_val]
        exact RCLike.pos_iff.mpr
          ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re]
              exact mul_pos h2cos (sq_pos_of_pos (norm_pos_iff.mpr hv0)),
            by rw [RCLike.im_to_complex, Complex.ofReal_im]⟩
  have hp_gram : SatisfiesSymbolConditionI p := by
    rw [satisfiesSymbolConditionI_iff]
    intro θ
    rw [posDef_iff_dotProduct_mulVec]
    have hHerm : (symbolGram p θ).IsHermitian := isHermitian_symbolGram p θ
    refine ⟨hHerm, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    have hre_g : RCLike.re (star v ⬝ᵥ (symbolGram p θ *ᵥ v)) =
        (4 : ℝ) * ‖v 0‖ ^ 2 := by
      rw [re_dotProduct_symbolGram, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one, Fin.sum_univ_one]
      have hnorm1 : ∀ t : ℝ, ‖(p t *ᵥ v) 0‖ ^ 2 = (2 + 2 * Real.cos t) * ‖v 0‖ ^ 2 := fun t ↦ by
        simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, p, of_apply,
          Matrix.cons_val_fin_one, norm_mul, mul_pow, Complex.norm_I, one_mul]
        have hsq : ‖1 + Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = 2 + 2 * Real.cos t := by
          rw [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I, Complex.sq_norm,
            Complex.normSq_apply]
          simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im,
            Complex.ofReal_im, Complex.mul_im, mul_one, zero_add]
          linarith [Real.sin_sq_add_cos_sq t]
        rw [hsq]
      rw [hnorm1 θ, hnorm1 (θ + Real.pi), Real.cos_add_pi]; ring
    exact RCLike.pos_iff.mpr ⟨by rw [hre_g]; positivity, hHerm.im_star_dotProduct_mulVec_self v⟩
  have hpa : p 0 *ᵥ q₀ = μ₁ • q₀ := by
    ext i; fin_cases i; simp [p, q₀, μ₁, mulVec, dotProduct]; ring
  have hpb : p (0 + Real.pi) *ᵥ q₀ = 0 := by
    ext i; fin_cases i
    simp [p, q₀, mulVec, dotProduct, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  have hbad_formula :
      (1 / 2 : ℂ) * μ₁ ^ 2 + (1 / 2 : ℂ) * (star q₀ ⬝ᵥ (f (0 + Real.pi) *ᵥ q₀)) * 1 = 0 := by
    have hfpi : star q₀ ⬝ᵥ (f (0 + Real.pi) *ᵥ q₀) = 4 := by
      simp [f, q₀, mulVec, dotProduct]; norm_num
    rw [hfpi]; dsimp only [μ₁]
    linear_combination 2 * Complex.I_sq
  have hratio_eq : ∀ θ : ℝ, (∀ m : ℤ, θ ≠ (m : ℝ) * (2 * Real.pi)) →
      (coarseSymbol f p (2 * θ) 0 0).re / (f θ 0 0).re = 2 + 2 * Real.cos θ := fun θ hθ ↦ by
    have hnorm_p : ∀ t : ℝ, ‖1 + Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = 2 + 2 * Real.cos t :=
      fun t ↦ by
        rw [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I, Complex.sq_norm,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im,
          Complex.ofReal_im, Complex.mul_im, mul_one, zero_add]
        linarith [Real.sin_sq_add_cos_sq t]
    have hcs_re : (coarseSymbol f p (2 * θ) 0 0).re =
        2⁻¹ * ((2 + 2 * Real.cos θ) * (2 - 2 * Real.cos θ) +
          (2 - 2 * Real.cos θ) * (2 + 2 * Real.cos θ)) := by
      rw [coarseSymbol_apply, show 2 * θ / 2 = θ by ring]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, conjTranspose_apply, p, f,
        of_apply, Matrix.cons_val_fin_one]
      have hterm : ∀ t : ℝ,
          ((star (Complex.I * (1 + Complex.exp (Complex.I * (t : ℂ)))) *
            ((2 - 2 * Real.cos t : ℝ) : ℂ)) *
            (Complex.I * (1 + Complex.exp (Complex.I * (t : ℂ))))).re =
            (2 + 2 * Real.cos t) * (2 - 2 * Real.cos t) := fun t ↦ by
        set z : ℂ := Complex.I * (1 + Complex.exp (Complex.I * (t : ℂ)))
        have hz : star z * z = ((2 + 2 * Real.cos t : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_mul, Complex.norm_I,
            one_mul, hnorm_p t]
        have hid : (star z * ((2 - 2 * Real.cos t : ℝ) : ℂ)) * z =
            (((2 + 2 * Real.cos t) * (2 - 2 * Real.cos t) : ℝ) : ℂ) := by
          rw [mul_right_comm, hz, ← Complex.ofReal_mul]
        rw [hid, Complex.ofReal_re]
      have hre2 : ∀ w : ℂ, (2⁻¹ * w).re = 2⁻¹ * w.re := fun w ↦ by
        rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre2, Complex.add_re, hterm θ, hterm (θ + Real.pi), Real.cos_add_pi]
      ring
    have hf_re : (f θ 0 0).re = 2 - 2 * Real.cos θ := by
      change (((2 - 2 * Real.cos θ : ℝ) : ℂ)).re = _; exact Complex.ofReal_re _
    have h2cos_ne : 2 - 2 * Real.cos θ ≠ 0 := fun h0 ↦ by
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff θ).mp (by linarith)
      exact hθ m (by linarith)
    rw [hcs_re, hf_re,
      show 2⁻¹ * ((2 + 2 * Real.cos θ) * (2 - 2 * Real.cos θ) +
        (2 - 2 * Real.cos θ) * (2 + 2 * Real.cos θ)) =
        (2 + 2 * Real.cos θ) * (2 - 2 * Real.cos θ) by ring,
      mul_div_cancel_right₀ _ h2cos_ne]
  have htend : Filter.Tendsto (fun θ : ℝ ↦ (coarseSymbol f p (2 * θ) 0 0).re / (f θ 0 0).re)
      (𝓝[≠] 0) (𝓝 4) := by
    have hcos_tend : Filter.Tendsto (fun θ : ℝ ↦ 2 + 2 * Real.cos θ) (𝓝[≠] 0) (𝓝 4) := by
      have hcont : Continuous fun θ : ℝ ↦ 2 + 2 * Real.cos θ := by fun_prop
      have h4 : (2 + 2 * Real.cos 0 : ℝ) = 4 := by simp; norm_num
      exact h4 ▸ hcont.continuousWithinAt.tendsto
    refine hcos_tend.congr' ?_
    have hev : {0}ᶜ ∩ Set.Ioo (-Real.pi) Real.pi ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem_nhdsWithin {0}ᶜ (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
    filter_upwards [hev] with θ ⟨hθ_ne, hθ_ioo⟩
    refine (hratio_eq θ fun m hm ↦ ?_).symm
    have hpi := Real.pi_pos
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hθ_ioo.1]
    · simp only [Int.cast_zero, zero_mul] at hm; exact hθ_ne hm
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
      nlinarith [hθ_ioo.2]
  exact ⟨hf_single, hp_gram, hpa, hpb, hbad_formula, htend⟩

end LemmaFourSix

end Papers.arxiv_2101_06434
