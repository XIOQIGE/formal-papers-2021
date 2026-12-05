module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.VariationalDerivative

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Partial Majorants, $R(c)$, $K_p(c)$, and Direct Variational Duality

Formalizes the core definitions of Section 2 and the Section 4
(L2722–2822) direct variational proof of John J. F. Fournier and
Dean Vrecko, *"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`, 2021-12-24):

* `IsPartialMajorant`, `IsFullMajorant`, `IsMinimalPartialMajorant`,
* existence and uniqueness of minimal partial majorants in $L^p$ (`1 < p`), and norm comparison
  with minimal full majorants (L1291–1328),
* `RSet` and `Kp` (`\eqref{eq:Kp(c)}`),
* `corollary_th_classical_direct`: direct Section 4 variational proof of Corollary
  `\ref{th:classical}` via `conjReflect` and `hasDerivAt_eLpNorm_rpow_add_smul_fourier`.

## Source correspondence

* Section 2 (L1267–1408)
* Section 4 (L2722–2822)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

/-! ### 1. Partial Majorants, Full Majorants, and Minimal Partial Majorants -/

section PartialDefs

/-- An integrable function `F` is a *partial majorant* of `\check c` if `\hat F(n) ≥ |c(n)|`
(and real) at every index `n` where `c n ≠ 0` (L1267–1272). -/
def IsPartialMajorant {T : ℝ} [Fact (0 < T)] (c : ℤ → ℂ) (F : AddCircle T → ℂ) : Prop :=
  Integrable F AddCircle.haarAddCircle ∧
    ∀ n : ℤ, c n ≠ 0 → (fourierCoeff F n).im = 0 ∧ ‖c n‖ ≤ (fourierCoeff F n).re

@[simp, grind =]
theorem isPartialMajorant_iff {T : ℝ} [Fact (0 < T)] (c : ℤ → ℂ) (F : AddCircle T → ℂ) :
    IsPartialMajorant c F ↔ Integrable F AddCircle.haarAddCircle ∧
      ∀ n : ℤ, c n ≠ 0 → (fourierCoeff F n).im = 0 ∧ ‖c n‖ ≤ (fourierCoeff F n).re :=
  Iff.rfl

/-- `F` is a *full majorant* of `\check c` if it partially majorizes `c` and `\hat F ≥ 0` off
the support of `c` as well (L1275–1277). -/
def IsFullMajorant {T : ℝ} [Fact (0 < T)] (c : ℤ → ℂ) (F : AddCircle T → ℂ) : Prop :=
  Integrable F AddCircle.haarAddCircle ∧
    ∀ n : ℤ, (fourierCoeff F n).im = 0 ∧ ‖c n‖ ≤ (fourierCoeff F n).re

@[simp, grind =]
theorem isFullMajorant_iff {T : ℝ} [Fact (0 < T)] (c : ℤ → ℂ) (F : AddCircle T → ℂ) :
    IsFullMajorant c F ↔ Integrable F AddCircle.haarAddCircle ∧
      ∀ n : ℤ, (fourierCoeff F n).im = 0 ∧ ‖c n‖ ≤ (fourierCoeff F n).re :=
  Iff.rfl

/-- `F` is a minimal $L^p$ partial majorant of `\check c` (`1 < p`). -/
def IsMinimalPartialMajorant {T : ℝ} [Fact (0 < T)] (p : ℝ) (c : ℤ → ℂ)
    (F : AddCircle T → ℂ) : Prop :=
  IsPartialMajorant c F ∧ MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
    ∀ E : AddCircle T → ℂ, IsPartialMajorant c E →
      MemLp E (ENNReal.ofReal p) AddCircle.haarAddCircle →
      eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle

@[simp, grind =]
theorem isMinimalPartialMajorant_iff {T : ℝ} [Fact (0 < T)] (p : ℝ) (c : ℤ → ℂ)
    (F : AddCircle T → ℂ) :
    IsMinimalPartialMajorant p c F ↔
      IsPartialMajorant c F ∧ MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
        ∀ E : AddCircle T → ℂ, IsPartialMajorant c E →
          MemLp E (ENNReal.ofReal p) AddCircle.haarAddCircle →
          eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
            eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle :=
  Iff.rfl

/-- The set $R(c)$ of trigonometric polynomials $g$ with nonnegative Fourier coefficients vanishing
off the support of $c$ and normalized by $\sum_n |c(n)|\hat g(n) = 1$
(L1375–1393). -/
def RSet (T : ℝ) [Fact (0 < T)] (c : ℤ → ℂ) : Set (AddCircle T → ℂ) :=
  {g : AddCircle T → ℂ | IsTrigPoly g ∧ HasNonnegFourierCoeff g ∧
    (∀ n : ℤ, c n = 0 → fourierCoeff g n = 0) ∧
    (∑' n : ℤ, ‖c n‖ * (fourierCoeff g n).re) = 1}

/-- The infimum $K_p(c) = \inf\{\|g\|_{p'} : g \in R(c)\}$ (`\eqref{eq:Kp(c)}`, L1399–1407). -/
noncomputable def Kp (T : ℝ) [Fact (0 < T)] (p : ℝ) (c : ℤ → ℂ) : ℝ :=
  sInf ((fun g : AddCircle T → ℂ ↦
    (eLpNorm g (ENNReal.ofReal (p / (p - 1))) AddCircle.haarAddCircle).toReal) '' RSet T c)

variable {T : ℝ} [Fact (0 < T)]

theorem holderConjugate_dualExponent {p : ℝ} (hp : 1 < p) :
    Real.HolderConjugate p (p / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨?_, hp0, div_pos hp0 hp1⟩
  rw [inv_one]
  field_simp
  ring

theorem IsFullMajorant.isPartialMajorant {c : ℤ → ℂ} {F : AddCircle T → ℂ}
    (h : IsFullMajorant c F) : IsPartialMajorant c F :=
  ⟨h.1, fun n _ ↦ h.2 n⟩

theorem isFullMajorant_fourierCoeff_iff {f F : AddCircle T → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) :
    IsFullMajorant (fourierCoeff f) F ↔ AddCircle.IsFourierMajorant f F := by
  simp [isFullMajorant_iff, AddCircle.isFourierMajorant_iff, hf]

theorem IsPartialMajorant.congr_ae {c : ℤ → ℂ} {F F' : AddCircle T → ℂ}
    (h : IsPartialMajorant c F) (hae : F =ᵐ[AddCircle.haarAddCircle] F') :
    IsPartialMajorant c F' := by
  refine ⟨h.1.congr hae, fun n hn ↦ ?_⟩
  rw [← fourierCoeff_congr_ae hae]
  exact h.2 n hn

theorem IsPartialMajorant.conjReflect {c : ℤ → ℂ} {F : AddCircle T → ℂ}
    (h : IsPartialMajorant c F) : IsPartialMajorant c (conjReflect F) := by
  refine ⟨integrable_conjReflect h.1, fun n hn ↦ ?_⟩
  rw [fourierCoeff_conjReflect, Complex.conj_im, Complex.conj_re, (h.2 n hn).1, neg_zero]
  exact ⟨rfl, (h.2 n hn).2⟩

theorem IsMinimalPartialMajorant.congr_ae {p : ℝ} {c : ℤ → ℂ} {F F' : AddCircle T → ℂ}
    (h : IsMinimalPartialMajorant p c F) (hae : F =ᵐ[AddCircle.haarAddCircle] F') :
    IsMinimalPartialMajorant p c F' := by
  refine ⟨h.1.congr_ae hae, h.2.1.ae_eq hae, fun E hE hmE ↦ ?_⟩
  rw [← eLpNorm_congr_ae hae]
  exact h.2.2 E hE hmE

theorem IsMinimalPartialMajorant.conjReflect {p : ℝ} {c : ℤ → ℂ} {F : AddCircle T → ℂ}
    (h : IsMinimalPartialMajorant p c F) : IsMinimalPartialMajorant p c (conjReflect F) := by
  refine ⟨h.1.conjReflect, memLp_conjReflect h.2.1, fun E hE hmE ↦ ?_⟩
  rw [eLpNorm_conjReflect h.2.1.aestronglyMeasurable]
  exact h.2.2 E hE hmE

/-- Closedness of `{E : Lp ℂ p haar | IsPartialMajorant c E}` for `1 ≤ p`. -/
theorem isClosed_isPartialMajorant_lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (c : ℤ → ℂ) :
    IsClosed {E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) | IsPartialMajorant c E} := by
  have heq : {E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) | IsPartialMajorant c E} =
      ⋂ n : ℤ, if c n = 0 then Set.univ else
        ({E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) | (fourierCoeff (⇑E) n).im = 0} ∩
          {E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) | ‖c n‖ ≤ (fourierCoeff (⇑E) n).re}) := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isPartialMajorant_iff]
    constructor
    · intro h n
      by_cases hn : c n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact h.2 n hn
    · intro h
      refine ⟨(Lp.memLp E).integrable hp.out, fun n hn ↦ ?_⟩
      have h1 := h n
      simpa [hn] using h1
  rw [heq]
  refine isClosed_iInter fun n ↦ ?_
  by_cases hn : c n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact IsClosed.inter
      (isClosed_eq (Complex.continuous_im.comp (continuous_fourierCoeff_lp n)) continuous_const)
      (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_fourierCoeff_lp n)))

/-- Convexity of `{E : Lp ℂ p haar | IsPartialMajorant c E}` for `1 ≤ p`. -/
theorem convex_isPartialMajorant_lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (c : ℤ → ℂ) :
    Convex ℝ {E : Lp ℂ p (AddCircle.haarAddCircle (T := T)) | IsPartialMajorant c E} := by
  intro E₁ hE₁ E₂ hE₂ a b ha hb hab
  refine ⟨(Lp.memLp (a • E₁ + b • E₂)).integrable hp.out, fun n hn ↦ ?_⟩
  have hlin : fourierCoeff (⇑(a • E₁ + b • E₂)) n =
      (a : ℂ) * fourierCoeff (⇑E₁) n + (b : ℂ) * fourierCoeff (⇑E₂) n := by
    have hae : ⇑(a • E₁ + b • E₂) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ (a : ℂ) * E₁ x + (b : ℂ) * E₂ x := by
      filter_upwards [Lp.coeFn_add (a • E₁) (b • E₂), Lp.coeFn_smul a E₁,
        Lp.coeFn_smul b E₂] with x hadd hsa hsb
      rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply,
        Complex.real_smul, Complex.real_smul]
    rw [fourierCoeff_congr_ae hae]
    have h1 := ((Lp.memLp E₁).integrable hp.out).const_mul (a : ℂ)
    have h2 := ((Lp.memLp E₂).integrable hp.out).const_mul (b : ℂ)
    rw [show (fun x ↦ (a : ℂ) * E₁ x + (b : ℂ) * E₂ x) =
        (fun x ↦ (a : ℂ) * E₁ x) + (fun x ↦ (b : ℂ) * E₂ x) from rfl,
      fourierCoeff.add h1 h2, Pi.add_apply, fourierCoeff.const_mul, fourierCoeff.const_mul]
  have him₁ := (hE₁.2 n hn).1
  have him₂ := (hE₂.2 n hn).1
  have hre₁ := (hE₁.2 n hn).2
  have hre₂ := (hE₂.2 n hn).2
  simp only [hlin, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.mul_re, him₁, him₂, zero_mul, sub_zero, add_zero, mul_zero]
  have hmul₁ := mul_le_mul_of_nonneg_left hre₁ ha
  have hmul₂ := mul_le_mul_of_nonneg_left hre₂ hb
  have hsum : a * ‖c n‖ + b * ‖c n‖ = ‖c n‖ := by rw [← add_mul, hab, one_mul]
  exact ⟨trivial, by linarith⟩

/-- Existence and a.e.-uniqueness of the minimal $L^p$ partial majorant (`1 < p`, L1291–1314). -/
theorem existsUnique_minimalPartialMajorant {p : ℝ} (hp : 1 < p) {c : ℤ → ℂ}
    {E₀ : AddCircle T → ℂ} (hE₀ : IsPartialMajorant c E₀)
    (hmE₀ : MemLp E₀ (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    ∃ F : AddCircle T → ℂ, IsMinimalPartialMajorant p c F ∧
      ∀ F' : AddCircle T → ℂ, IsMinimalPartialMajorant p c F' →
        F' =ᵐ[AddCircle.haarAddCircle] F := by
  have hp1_enn : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  have hp_le : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1_enn.le⟩
  have : UniformConvexSpace (Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := T))) :=
    MeasureTheory.Lp.uniformConvexSpace hp1_enn ENNReal.ofReal_ne_top
  let S : Set (Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle (T := T))) :=
    {E | IsPartialMajorant c E}
  have hE₀_mem : hmE₀.toLp E₀ ∈ S := hE₀.congr_ae hmE₀.coeFn_toLp.symm
  obtain ⟨FLp, ⟨hFLp_mem, hFLp_min⟩, hFLp_uniq⟩ :=
    existsUnique_minimal_norm_of_isClosed_of_convex ⟨hmE₀.toLp E₀, hE₀_mem⟩
      (isClosed_isPartialMajorant_lp c) (convex_isPartialMajorant_lp c)
  refine ⟨⇑FLp, ?_, fun F' hF' ↦ ?_⟩
  · refine ⟨hFLp_mem, Lp.memLp FLp, fun E hE hmE ↦ ?_⟩
    have hELp_mem : hmE.toLp E ∈ S := hE.congr_ae hmE.coeFn_toLp.symm
    have hnorm := hFLp_min (hmE.toLp E) hELp_mem
    rw [Lp.norm_def, Lp.norm_def] at hnorm
    have hle := (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top FLp)
      (Lp.eLpNorm_ne_top (hmE.toLp E))).mp hnorm
    simpa only [eLpNorm_congr_ae hmE.coeFn_toLp] using hle
  · have hF'Lp_mem : hF'.2.1.toLp F' ∈ S := hF'.1.congr_ae hF'.2.1.coeFn_toLp.symm
    have hF'Lp_min : ∀ y ∈ S, ‖hF'.2.1.toLp F'‖ ≤ ‖y‖ := fun y hy ↦ by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hF'.2.1.coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top y) (hF'.2.2 (⇑y) hy (Lp.memLp y))
    have heq_lp : hF'.2.1.toLp F' = FLp := hFLp_uniq (hF'.2.1.toLp F') ⟨hF'Lp_mem, hF'Lp_min⟩
    exact hF'.2.1.coeFn_toLp.symm.trans (by rw [heq_lp])

/-- Minimal partial majorant norm does not exceed the minimal full majorant norm (L1319–1328). -/
theorem eLpNorm_minimalPartialMajorant_le_fullMajorant {p : ℝ} {c : ℤ → ℂ}
    {F_part F_full : AddCircle T → ℂ} (hpart : IsMinimalPartialMajorant p c F_part)
    (hfull : IsFullMajorant c F_full)
    (hmfull : MemLp F_full (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    eLpNorm F_part (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      eLpNorm F_full (ENNReal.ofReal p) AddCircle.haarAddCircle :=
  hpart.2.2 F_full hfull.isPartialMajorant hmfull

end PartialDefs

/-! ### 2. Direct Section 4 Variational Proof of Corollary `\ref{th:classical}` -/

section DirectVariational

variable {T : ℝ} [Fact (0 < T)]

/-- Direct Section 4 variational proof of **Corollary `\ref{th:classical}`**
(L2722–2822), using `conjReflect` and
`hasDerivAt_eLpNorm_rpow_add_smul_fourier` directly on the minimal $L^p$ partial majorant `F`
without invoking `RSet`, `Kp`, or `lemma_th_norm`. -/
theorem corollary_th_classical_direct {p : ℝ} (hp : 1 < p) {c : ℤ → ℂ} {F : AddCircle T → ℂ}
    (hF : IsMinimalPartialMajorant p c F) :
    let G := LpPowDual p F
    HasNonnegFourierCoeff G ∧
      (∀ n : ℤ, c n = 0 → fourierCoeff G n = 0) ∧
      (∀ n : ℤ, c n ≠ 0 → ‖c n‖ < (fourierCoeff F n).re → fourierCoeff G n = 0) := by
  intro G
  let q := p / (p - 1)
  have hpq : Real.HolderConjugate p q := holderConjugate_dualExponent hp
  have hq1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hF_conj : IsMinimalPartialMajorant p c (conjReflect F) := hF.conjReflect
  have hae_F : conjReflect F =ᵐ[AddCircle.haarAddCircle] F :=
    (existsUnique_minimalPartialMajorant hp hF.1 hF.2.1).choose_spec.2 (conjReflect F) hF_conj
      |>.trans ((existsUnique_minimalPartialMajorant hp hF.1 hF.2.1).choose_spec.2 F hF).symm
  have hG_real : ∀ n : ℤ, (fourierCoeff G n).im = 0 := fun n ↦ by
    have hae_G : conjReflect G =ᵐ[AddCircle.haarAddCircle] G := by
      simpa [G, LpPowDual_conjReflect] using LpPowDual_congr_ae hae_F
    exact (forall_im_fourierCoeff_eq_zero_iff_conjReflect_ae_eq
      ((memLp_LpPowDual hpq hF.2.1).integrable hq1_le)).mpr hae_G n
  have hcoeff_add : ∀ (n : ℤ) (r : ℝ) (k : ℤ),
      fourierCoeff (fun x ↦ F x + (r : ℂ) * fourier n x) k =
        fourierCoeff F k + if k = n then (r : ℂ) else 0 := fun n r k ↦ by
    have h1 : Integrable F AddCircle.haarAddCircle := hF.1.1
    have h2 : Integrable (fun x : AddCircle T ↦ (r : ℂ) * fourier n x) AddCircle.haarAddCircle :=
      (continuous_const.mul (fourier n).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [show (fun x ↦ F x + (r : ℂ) * fourier n x) = F + fun x ↦ (r : ℂ) * fourier n x from rfl,
      fourierCoeff.add h1 h2, Pi.add_apply, fourierCoeff.const_mul, fourierCoeff_fourier,
      Pi.single_apply]
    split_ifs <;> simp
  have hmin_at : ∀ n : ℤ, ∀ r : ℝ,
      IsPartialMajorant c (fun x ↦ F x + (r : ℂ) * fourier n x) →
      (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p ≤
        (eLpNorm (fun x ↦ F x + (r : ℂ) * fourier n x) (ENNReal.ofReal p)
          AddCircle.haarAddCircle).toReal ^ p := fun n r hr_part ↦ by
    have hm_r : MemLp (fun x ↦ F x + (r : ℂ) * fourier n x) (ENNReal.ofReal p)
        AddCircle.haarAddCircle :=
      hF.2.1.add ((continuous_const.mul (fourier n).continuous).memLp_top_of_hasCompactSupport
        (.of_compactSpace _) _ |>.mono_exponent le_top)
    have hle := hF.2.2 _ hr_part hm_r
    have hle_r := ENNReal.toReal_mono hm_r.eLpNorm_ne_top hle
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg hle_r hpq.pos.le
  have hpart_add : ∀ n : ℤ, ∀ r : ℝ,
      (c n = 0 ∨ (0 ≤ r ∨ ‖c n‖ ≤ (fourierCoeff F n).re + r)) →
      IsPartialMajorant c (fun x ↦ F x + (r : ℂ) * fourier n x) := fun n r hcond ↦ by
    refine ⟨hF.1.1.add ((continuous_const.mul (fourier n).continuous)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)), fun k hk ↦ ?_⟩
    rw [hcoeff_add n r k]
    by_cases hkn : k = n
    · subst hkn
      have him := (hF.1.2 k hk).1
      have hre := (hF.1.2 k hk).2
      simp only [↓reduceIte, Complex.add_im, Complex.ofReal_im, him, add_zero, Complex.add_re,
        Complex.ofReal_re]
      refine ⟨trivial, ?_⟩
      rcases hcond with hc0 | hr0 | hbig
      · exact absurd hc0 hk
      · linarith
      · exact hbig
    · simp only [hkn, ↓reduceIte, add_zero]
      exact hF.1.2 k hk
  refine ⟨fun n ↦ ⟨hG_real n, ?_⟩, fun n hn ↦ ?_, fun n hn hlt ↦ ?_⟩
  · by_cases hcn : c n = 0
    · let Φ : ℝ → ℝ := fun r ↦ (eLpNorm (fun x ↦ F x + (r : ℂ) * fourier n x)
        (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p
      have hderiv := hasDerivAt_eLpNorm_rpow_add_smul_fourier hpq hF.2.1 n
      have hloc : IsLocalMin Φ 0 := Filter.Eventually.of_forall fun r ↦ by
        simpa [Φ] using hmin_at n r (hpart_add n r (Or.inl hcn))
      have h0 : p * (fourierCoeff G n).re = 0 := hloc.hasDerivAt_eq_zero hderiv
      have hre0 : (fourierCoeff G n).re = 0 := (mul_eq_zero.mp h0).resolve_left hpq.pos.ne'
      exact hre0.ge
    · let Φ : ℝ → ℝ := fun r ↦ (eLpNorm (fun x ↦ F x + (r : ℂ) * fourier n x)
        (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p
      have hderiv := hasDerivAt_eLpNorm_rpow_add_smul_fourier hpq hF.2.1 n
      have hslope_nn : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ slope Φ 0 r := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr0 : 0 < r := Set.mem_Ioi.mp hr
        have hle := hmin_at n r (hpart_add n r (Or.inr (Or.inl hr0.le)))
        rw [slope_def_field, sub_zero]
        have hΦ0 : Φ 0 = (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p := by
          simp [Φ]
        rw [hΦ0]
        exact div_nonneg (sub_nonneg.mpr hle) hr0.le
      have htend := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
      have hre_nn : 0 ≤ p * (fourierCoeff G n).re :=
        ge_of_tendsto (by simpa [Φ, slope_fun_def] using htend) hslope_nn
      exact (mul_nonneg_iff_of_pos_left hpq.pos).mp hre_nn
  · let Φ : ℝ → ℝ := fun r ↦ (eLpNorm (fun x ↦ F x + (r : ℂ) * fourier n x)
      (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p
    have hderiv := hasDerivAt_eLpNorm_rpow_add_smul_fourier hpq hF.2.1 n
    have hloc : IsLocalMin Φ 0 := Filter.Eventually.of_forall fun r ↦ by
      simpa [Φ] using hmin_at n r (hpart_add n r (Or.inl hn))
    have h0 : p * (fourierCoeff G n).re = 0 := hloc.hasDerivAt_eq_zero hderiv
    have hre0 : (fourierCoeff G n).re = 0 := (mul_eq_zero.mp h0).resolve_left hpq.pos.ne'
    exact Complex.ext hre0 (hG_real n)
  · let Φ : ℝ → ℝ := fun r ↦ (eLpNorm (fun x ↦ F x + (r : ℂ) * fourier n x)
      (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p
    have hderiv := hasDerivAt_eLpNorm_rpow_add_smul_fourier hpq hF.2.1 n
    have hloc : IsLocalMin Φ 0 := by
      have hgap : 0 < (fourierCoeff F n).re - ‖c n‖ := sub_pos.mpr hlt
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hgap] with r hr
      have hr_abs : |r| < (fourierCoeff F n).re - ‖c n‖ := by simpa [mem_ball_zero_iff] using hr
      have hge_r : ‖c n‖ ≤ (fourierCoeff F n).re + r := by linarith [(abs_lt.mp hr_abs).1]
      simpa [Φ] using hmin_at n r (hpart_add n r (Or.inr (Or.inr hge_r)))
    have h0 : p * (fourierCoeff G n).re = 0 := hloc.hasDerivAt_eq_zero hderiv
    have hre0 : (fourierCoeff G n).re = 0 := (mul_eq_zero.mp h0).resolve_left hpq.pos.ne'
    exact Complex.ext hre0 (hG_real n)

end DirectVariational

end Papers.arxiv_2112_13799
