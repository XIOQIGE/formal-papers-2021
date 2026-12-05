module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daebeom Choi and Seewoo Lee,
   "Non-archimedean Sendov's Conjecture", arXiv:2106.11155 (v2),
   https://arxiv.org/abs/2106.11155 (DOI: 10.1134/S2070046622010058). Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Henselian
public import TauCeti.Analysis.Convex.Sequence.SlopeData.Compressed
public import TauCeti.NumberTheory.NewtonPolygon.Slopes

import PaperLib.NumberTheory.NewtonPolygon.Resultant
import PaperLib.RingTheory.Henselian.Valuation
import TauCeti.NumberTheory.NewtonPolygon.Roots
import TauCeti.RingTheory.Henselian.Quotient

/-!
# Newton Polygons over Henselian Valued Fields and Real Logarithmic Valuations

This module develops the valuation-theoretic and Newton-polygon foundations needed for the
non-archimedean Sendov conjecture under standard Lean axioms:

1. **Unique extension of real additive valuations over Henselian fields (`AddValuation`)**:
   when `(AddValuation.toValuation v).valuationSubring` is Henselian,
   `v : AddValuation K (WithTop ℝ)` admits a unique extension `v.henselianExtension L` to any
   algebraic extension `L / K`.
2. **Compressed Newton polygon segments and root-valuation counting (`Polynomial`)**:
   every nonzero polynomial `f : K[X]` has a unique `TauCeti.FiniteCompressedSlopeData ℝ`
   presentation `f.compressedNewtonPolygon v hf`, with strictly increasing segment slopes and
   positive integer horizontal lengths matching the multiplicities of `f.newtonSlopes v`. This
   yields the split/algebraically-closed Newton polygon root-counting theorem and the full
   Henselian version over `AlgebraicClosure K`.
3. **Canonical logarithmic valuations for ultrametric norms (`NormedField`, `PadicAlgCl`)**:
   `Papers.arxiv_2106_11155.NormedField.logbAddValuation K b hb` (`1 < b`),
   `Papers.arxiv_2106_11155.NormedField.logAddValuation K`, and
   `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation p` satisfy exact norm recovery and
   unit-ball correspondences.
4. **Concrete intended-domain witnesses (`Padic`)**:
   the valuation subring of `Papers.arxiv_2106_11155.NormedField.logbAddValuation ℚ_[p] b hb` is
   Henselian (isomorphic to `ℤ_[p]`), and the Eisenstein quadratic `X ^ 2 - C (p : ℚ_[p])` has `2`
   roots of valuation `1 / 2` in `AlgebraicClosure ℚ_[p]` while having `0` roots in `ℚ_[p]`.

## Main declarations

* `Papers.arxiv_2106_11155.AddValuation.existsUnique_extension_of_henselian`,
  `Papers.arxiv_2106_11155.AddValuation.henselianExtension`,
  `Papers.arxiv_2106_11155.AddValuation.henselianExtension_def`,
  `Papers.arxiv_2106_11155.AddValuation.henselianExtension_algebraMap`,
  `Papers.arxiv_2106_11155.AddValuation.eq_henselianExtension`,
  `Papers.arxiv_2106_11155.AddValuation.eq_henselianExtension_iff`: unique real additive valuation
  extension over Henselian valued fields.
* `Papers.arxiv_2106_11155.Polynomial.existsUnique_compressedSlopeData_heights_eq_newtonPolygon`,
  `Papers.arxiv_2106_11155.Polynomial.compressedNewtonPolygon`,
  `Papers.arxiv_2106_11155.Polynomial.compressedNewtonPolygon_def`,
  `Papers.arxiv_2106_11155.Polynomial.heights_compressedNewtonPolygon`,
  `Papers.arxiv_2106_11155.Polynomial.strictMono_segmentSlope_compressedNewtonPolygon`,
  `Papers.arxiv_2106_11155.Polynomial.count_newtonSlopes_segmentSlope`: normalized compressed
  Newton polygon segments.
* `Papers.arxiv_2106_11155.Polynomial.card_roots_addValuation_eq_segmentLength_of_splits`,
  `Papers.arxiv_2106_11155.Polynomial.card_roots_addValuation_eq_segmentLength`,
  `Papers.arxiv_2106_11155.Polynomial.card_roots_eq_segmentLength_of_henselian_of_splits`,
  `Papers.arxiv_2106_11155.Polynomial.card_roots_eq_segmentLength_of_henselian`,
  `Papers.arxiv_2106_11155.Polynomial.card_roots_algebraicClosure_eq_segmentLength_of_henselian`:
  root-valuation counts by segment slopes and lengths.
* `Papers.arxiv_2106_11155.NormedField.logbAddValuation`,
  `Papers.arxiv_2106_11155.NormedField.logbAddValuation_def`,
  `Papers.arxiv_2106_11155.NormedField.logbAddValuation_apply_zero`,
  `Papers.arxiv_2106_11155.NormedField.logbAddValuation_apply_of_ne_zero`,
  `Papers.arxiv_2106_11155.NormedField.untop₀_logbAddValuation`,
  `Papers.arxiv_2106_11155.NormedField.norm_eq_rpow_logbAddValuation`,
  `Papers.arxiv_2106_11155.NormedField.logbAddValuation_nonneg_iff`,
  `Papers.arxiv_2106_11155.NormedField.logbAddValuation_eq_zero_iff`,
  `Papers.arxiv_2106_11155.NormedField.logbAddValuation_pos_iff`,
  `Papers.arxiv_2106_11155.NormedField.logbAddValuation_le_logbAddValuation_iff`,
  `Papers.arxiv_2106_11155.NormedField.logbAddValuation_lt_logbAddValuation_iff`,
  `Papers.arxiv_2106_11155.NormedField.logAddValuation`,
  `Papers.arxiv_2106_11155.NormedField.logAddValuation_def`,
  `Papers.arxiv_2106_11155.NormedField.norm_eq_rpow_logAddValuation`: logarithmic additive
  valuations for ultrametric normed fields.
* `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation`,
  `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation_def`,
  `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation_p`,
  `Papers.arxiv_2106_11155.PadicAlgCl.norm_eq_rpow_padicAddValuation`,
  `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation_algebraMap`: canonical `p`-adic additive
  valuation on `PadicAlgCl p`.
* `Papers.arxiv_2106_11155.Padic.henselianLocalRing_valuationSubring_logbAddValuation`,
  `Papers.arxiv_2106_11155.Padic.eisenstein_quadratic_roots_witness`: Henselian valuation ring and
  Eisenstein quadratic witnesses over `ℚ_[p]`.

## Paper correspondence

* `main.tex`:
  - Line 159 (`v_K` corresponding to `|·|`):
    `Papers.arxiv_2106_11155.NormedField.logbAddValuation`,
    `Papers.arxiv_2106_11155.NormedField.logAddValuation`,
    `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation`.
  - Proposition 2 (lines 166–171):
    `Papers.arxiv_2106_11155.Polynomial.compressedNewtonPolygon`,
    `Papers.arxiv_2106_11155.Polynomial.strictMono_segmentSlope_compressedNewtonPolygon`,
    `Papers.arxiv_2106_11155.Polynomial.card_roots_addValuation_eq_segmentLength_of_splits`,
    `Papers.arxiv_2106_11155.Polynomial.card_roots_addValuation_eq_segmentLength`,
    `Papers.arxiv_2106_11155.Polynomial.card_roots_eq_segmentLength_of_henselian_of_splits`,
    `Papers.arxiv_2106_11155.Polynomial.card_roots_eq_segmentLength_of_henselian`,
    `Papers.arxiv_2106_11155.Polynomial.card_roots_algebraicClosure_eq_segmentLength_of_henselian`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_11155

open _root_.Polynomial
open TauCeti

/-! ### 1. Unique Real Additive Valuation Extension over Henselian Valued Fields -/

namespace AddValuation

section Comap

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem comap_valuationSubring_eq {v : AddValuation K (WithTop ℝ)}
    {w : AddValuation L (WithTop ℝ)} (hw : ∀ x : K, w (algebraMap K L x) = v x) :
    (AddValuation.toValuation w).valuationSubring.comap (algebraMap K L) =
      (AddValuation.toValuation v).valuationSubring := by
  ext x
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
    Valuation.mem_valuationSubring_iff]
  change (0 : WithTop ℝ) ≤ w (algebraMap K L x) ↔ (0 : WithTop ℝ) ≤ v x
  rw [hw x]

end Comap

section HenselianExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

private theorem exists_pow_addValuation_eq_algebraMap (w : AddValuation L (WithTop ℝ))
    {z : L} (hz : z ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c : K, c ≠ 0 ∧ w (z ^ k) = w (algebraMap K L c) := by
  set P := minpoly K z
  have hP0 : P.coeff 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
    rcases (minpoly.irreducible (Algebra.IsIntegral.isIntegral z)).isUnit_or_isUnit hQ with
        hu | hu
    · exact Polynomial.not_isUnit_X hu
    · obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
      have hae := minpoly.aeval K z
      rw [show minpoly K z = P from rfl, hQ, _root_.map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, mul_eq_zero] at hae
      exact hz (hae.resolve_right fun hc0 ↦ hc.ne_zero ((_root_.map_eq_zero _).mp hc0))
  have hsum0 : AddValuation.toValuation w
      (∑ i ∈ P.support, algebraMap K L (P.coeff i) * z ^ i) = 0 := by
    have hae := minpoly.aeval K z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hae
    rw [hae, Valuation.map_zero]
  have h0_ne : AddValuation.toValuation w (algebraMap K L (P.coeff 0) * z ^ 0) ≠ 0 :=
    ((AddValuation.toValuation w).ne_zero_iff).mpr
      (by simpa using fun h ↦ hP0 ((_root_.map_eq_zero (algebraMap K L)).mp h))
  obtain ⟨m, hm_mem, n, hn_mem, hne, -, -, heq⟩ :=
    (AddValuation.toValuation w).exists_map_eq_of_map_sum_eq_zero
      (Polynomial.mem_support_iff.mpr hP0) h0_ne hsum0
  have hstep : ∀ {i j : ℕ}, j < i → P.coeff i ≠ 0 → P.coeff j ≠ 0 →
      w (algebraMap K L (P.coeff i) * z ^ i) = w (algebraMap K L (P.coeff j) * z ^ j) →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ c : K, c ≠ 0 ∧ w (z ^ k) = w (algebraMap K L c) := by
    intro i j hij hci hcj hval
    refine ⟨i - j, by omega, P.coeff j / P.coeff i, div_ne_zero hcj hci, ?_⟩
    have hzj_top : w (z ^ j) ≠ ⊤ := w.ne_top_iff.mpr (pow_ne_zero j hz)
    have hci_top : w (algebraMap K L (P.coeff i)) ≠ ⊤ :=
      w.ne_top_iff.mpr fun h ↦ hci ((_root_.map_eq_zero _).mp h)
    have hcj_top : w (algebraMap K L (P.coeff j)) ≠ ⊤ :=
      w.ne_top_iff.mpr fun h ↦ hcj ((_root_.map_eq_zero _).mp h)
    have hzk_top : w (z ^ (i - j)) ≠ ⊤ := w.ne_top_iff.mpr (pow_ne_zero (i - j) hz)
    obtain ⟨rzk, hrzk⟩ := WithTop.ne_top_iff_exists.mp hzk_top
    obtain ⟨rzj, hrzj⟩ := WithTop.ne_top_iff_exists.mp hzj_top
    obtain ⟨rci, hrci⟩ := WithTop.ne_top_iff_exists.mp hci_top
    obtain ⟨rcj, hrcj⟩ := WithTop.ne_top_iff_exists.mp hcj_top
    have hmul_eq : w (algebraMap K L (P.coeff i)) + w (z ^ (i - j)) + w (z ^ j) =
        w (algebraMap K L (P.coeff j)) + w (z ^ j) := by
      calc w (algebraMap K L (P.coeff i)) + w (z ^ (i - j)) + w (z ^ j)
          = w (algebraMap K L (P.coeff i) * (z ^ (i - j) * z ^ j)) := by
              rw [w.map_mul, w.map_mul, add_assoc]
        _ = w (algebraMap K L (P.coeff i) * z ^ i) := by
              rw [← pow_add, Nat.sub_add_cancel hij.le]
        _ = w (algebraMap K L (P.coeff j) * z ^ j) := hval
        _ = w (algebraMap K L (P.coeff j)) + w (z ^ j) := w.map_mul _ _
    rw [← hrci, ← hrzk, ← hrzj, ← hrcj, ← WithTop.coe_add, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul_eq
    rw [_root_.map_div₀, w.map_div, ← hrzk, ← hrcj, ← hrci,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_eq_coe]
    linarith
  have heq' : w (algebraMap K L (P.coeff m) * z ^ m) =
      w (algebraMap K L (P.coeff n) * z ^ n) := heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep hlt (Polynomial.mem_support_iff.mp hn_mem)
      (Polynomial.mem_support_iff.mp hm_mem) heq'.symm
  · exact hstep hgt (Polynomial.mem_support_iff.mp hm_mem)
      (Polynomial.mem_support_iff.mp hn_mem) heq'

private theorem eq_of_restrict_eq_of_henselian {v : AddValuation K (WithTop ℝ)}
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring]
    {w₁ w₂ : AddValuation L (WithTop ℝ)}
    (hw₁ : ∀ x : K, w₁ (algebraMap K L x) = v x)
    (hw₂ : ∀ x : K, w₂ (algebraMap K L x) = v x) : w₁ = w₂ := by
  have hsub := ValuationSubring.eq_of_comap_eq (AddValuation.toValuation v).valuationSubring
    (comap_valuationSubring_eq hw₁) (comap_valuationSubring_eq hw₂)
  have hnonneg : ∀ u : L, (0 : WithTop ℝ) ≤ w₁ u ↔ (0 : WithTop ℝ) ≤ w₂ u := fun u ↦ by
    have hmem := SetLike.ext_iff.mp hsub u
    rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff] at hmem
    exact hmem
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [w₁.map_zero, w₂.map_zero]
  obtain ⟨k, hk, c, hc, hzc⟩ := exists_pow_addValuation_eq_algebraMap (K := K) w₁ hz
  obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp (w₁.ne_top_iff.mpr hz)
  obtain ⟨r₂, hr₂⟩ := WithTop.ne_top_iff_exists.mp (w₂.ne_top_iff.mpr hz)
  obtain ⟨rc, hrc⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hc)
  have hle₁ : (0 : WithTop ℝ) ≤ w₁ (z ^ k / algebraMap K L c) := by
    rw [w₁.map_div, hzc, hw₁, ← hrc, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self,
      WithTop.coe_zero]
  have hle₂ : (0 : WithTop ℝ) ≤ w₁ (algebraMap K L c / z ^ k) := by
    rw [w₁.map_div, hzc, hw₁, ← hrc, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self,
      WithTop.coe_zero]
  have hle₁' := (hnonneg (z ^ k / algebraMap K L c)).mp hle₁
  have hle₂' := (hnonneg (algebraMap K L c / z ^ k)).mp hle₂
  rw [w₂.map_div, hw₂] at hle₁' hle₂'
  rw [w₁.map_pow, hw₁, ← hr₁, ← hrc, ← WithTop.coe_nsmul, nsmul_eq_mul,
    WithTop.coe_eq_coe] at hzc
  rw [w₂.map_pow, ← hr₂, ← hrc, ← WithTop.coe_nsmul, nsmul_eq_mul,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero, WithTop.coe_le_coe] at hle₁'
  rw [w₂.map_pow, ← hr₂, ← hrc, ← WithTop.coe_nsmul, nsmul_eq_mul,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero, WithTop.coe_le_coe] at hle₂'
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have heq_mul : (k : ℝ) * r₁ = (k : ℝ) * r₂ := by linarith
  have heq_r : r₁ = r₂ := mul_left_cancel₀ hk_pos.ne' heq_mul
  rw [← hr₁, ← hr₂, heq_r]

/-- Every real additive valuation `v` on a field `K` whose valuation subring is Henselian admits a
unique real additive valuation extension to any algebraic field extension `L / K`. -/
theorem existsUnique_extension_of_henselian (v : AddValuation K (WithTop ℝ))
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring] :
    ∃! w : AddValuation L (WithTop ℝ), ∀ x : K, w (algebraMap K L x) = v x := by
  obtain ⟨w, hw⟩ := AddValuation.exists_extension_of_isAlgebraic (L := L) v
  exact ⟨w, hw, fun w' hw' ↦ eq_of_restrict_eq_of_henselian hw' hw⟩

variable (L) in
/-- The unique extension of a real additive valuation `v : AddValuation K (WithTop ℝ)` to an
algebraic extension `L / K` when `(AddValuation.toValuation v).valuationSubring` is Henselian. -/
@[expose] noncomputable def henselianExtension (v : AddValuation K (WithTop ℝ))
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring] :
    AddValuation L (WithTop ℝ) :=
  (existsUnique_extension_of_henselian (L := L) v).choose

/-- Definitional unfolding lemma for
`Papers.arxiv_2106_11155.AddValuation.henselianExtension`. -/
theorem henselianExtension_def (v : AddValuation K (WithTop ℝ))
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring] :
    henselianExtension L v = (existsUnique_extension_of_henselian (L := L) v).choose := rfl

/-- The unique Henselian extension `henselianExtension L v` restricts to `v` on `K`. -/
@[simp, grind =]
theorem henselianExtension_algebraMap (v : AddValuation K (WithTop ℝ))
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring] (x : K) :
    henselianExtension L v (algebraMap K L x) = v x :=
  (existsUnique_extension_of_henselian (L := L) v).choose_spec.1 x

/-- Any real additive valuation on an algebraic extension `L / K` restricting to `v` on `K` equals
`henselianExtension L v` when the valuation subring of `v` is Henselian. -/
theorem eq_henselianExtension {v : AddValuation K (WithTop ℝ)}
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring]
    {w : AddValuation L (WithTop ℝ)} (hw : ∀ x : K, w (algebraMap K L x) = v x) :
    w = henselianExtension L v :=
  (existsUnique_extension_of_henselian (L := L) v).choose_spec.2 w hw

/-- A real additive valuation on `L` equals `henselianExtension L v` iff it restricts to `v` on
`K`. -/
theorem eq_henselianExtension_iff {v : AddValuation K (WithTop ℝ)}
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring]
    {w : AddValuation L (WithTop ℝ)} :
    w = henselianExtension L v ↔ ∀ x : K, w (algebraMap K L x) = v x :=
  ⟨fun h x ↦ h ▸ henselianExtension_algebraMap v x, eq_henselianExtension⟩

end HenselianExtension

end AddValuation

/-! ### 2. Compressed Newton Polygon Segments and Root-Valuation Counting -/

namespace Polynomial

section CompressedNewtonPolygon

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

/-- Every nonzero polynomial `f : K[X]` has a unique normalized compressed slope presentation
representing `f.newtonPolygon v`. -/
theorem existsUnique_compressedSlopeData_heights_eq_newtonPolygon {f : K[X]} (hf : f ≠ 0) :
    ∃! d : TauCeti.FiniteCompressedSlopeData ℝ, d.heights = f.newtonPolygon v := by
  have hne : f.newtonPolygon v ≠ ⊤ :=
    newtonPolygon_ne_top_of_ne_zero (fun _ ↦ v.top_iff.mp) hf
  obtain ⟨d₀, hd₀⟩ := (exists_finiteSlopeData_heights_eq_iff f v).mpr hne
  refine ⟨d₀.compress, by dsimp only; rw [TauCeti.FiniteSlopeData.heights_compress, hd₀],
    fun d' hd' ↦ ?_⟩
  exact TauCeti.FiniteCompressedSlopeData.heights_injective
    (hd'.trans (by rw [TauCeti.FiniteSlopeData.heights_compress, hd₀]))

/-- The unique normalized compressed slope data representing the Newton polygon of a nonzero
polynomial `f : K[X]` with respect to `v : AddValuation K (WithTop ℝ)`. -/
@[expose] noncomputable def compressedNewtonPolygon (f : K[X]) (v : AddValuation K (WithTop ℝ))
    (hf : f ≠ 0) : TauCeti.FiniteCompressedSlopeData ℝ :=
  (existsUnique_compressedSlopeData_heights_eq_newtonPolygon (f := f) v hf).choose

/-- Definitional unfolding lemma for
`Papers.arxiv_2106_11155.Polynomial.compressedNewtonPolygon`. -/
theorem compressedNewtonPolygon_def (f : K[X]) (hf : f ≠ 0) :
    compressedNewtonPolygon f v hf =
      (existsUnique_compressedSlopeData_heights_eq_newtonPolygon (f := f) v hf).choose := rfl

/-- The height sequence of `compressedNewtonPolygon f v hf` equals `f.newtonPolygon v`. -/
@[simp, grind =]
theorem heights_compressedNewtonPolygon {f : K[X]} (hf : f ≠ 0) :
    (compressedNewtonPolygon f v hf).heights = f.newtonPolygon v :=
  (existsUnique_compressedSlopeData_heights_eq_newtonPolygon v hf).choose_spec.1

/-- Distinct compressed Newton polygon segments have strictly increasing slopes. -/
theorem strictMono_segmentSlope_compressedNewtonPolygon {f : K[X]} (hf : f ≠ 0) :
    StrictMono (compressedNewtonPolygon f v hf).segmentSlope :=
  (compressedNewtonPolygon f v hf).strictMono_segmentSlope

/-- The multiplicity of the `k`-th compressed Newton polygon slope in `f.newtonSlopes v` equals
its positive horizontal length `(compressedNewtonPolygon f v hf).segmentLength k`. -/
theorem count_newtonSlopes_segmentSlope {f : K[X]} (hf : f ≠ 0)
    (k : Fin (compressedNewtonPolygon f v hf).segmentCount) :
    (f.newtonSlopes v).count ((compressedNewtonPolygon f v hf).segmentSlope k) =
      ((compressedNewtonPolygon f v hf).segmentLength k : ℕ) := by
  let d := compressedNewtonPolygon f v hf
  have hd : d.expand.heights = f.newtonPolygon v :=
    d.heights_def.symm.trans (heights_compressedNewtonPolygon v hf)
  rw [newtonSlopes_eq_slopeMultiset hd, TauCeti.FiniteCompressedSlopeData.slopeMultiset_expand,
    Finsupp.count_toMultiset, TauCeti.FiniteCompressedSlopeData.coe_segmentLength]

/-- For a split nonzero polynomial `f : K[X]`, each compressed Newton polygon segment of slope
`μ_k` and horizontal length `λ_k` accounts for exactly `λ_k` roots `α : K` of `f` (counted with
multiplicity) satisfying `v α = -μ_k`. -/
theorem card_roots_addValuation_eq_segmentLength_of_splits {f : K[X]} (hf : f ≠ 0)
    (hsplit : f.Splits) (k : Fin (compressedNewtonPolygon f v hf).segmentCount) :
    (f.roots.filter fun α ↦
        v α = ((-(compressedNewtonPolygon f v hf).segmentSlope k : ℝ) : WithTop ℝ)).card =
      ((compressedNewtonPolygon f v hf).segmentLength k : ℕ) := by
  have hne : f.newtonPolygon v ≠ ⊤ :=
    newtonPolygon_ne_top_of_ne_zero (fun _ ↦ v.top_iff.mp) hf
  obtain ⟨l, u, hface⟩ :=
    exists_isFiniteFace_newtonPolygon hne ((compressedNewtonPolygon f v hf).segmentSlope k)
  rw [card_filter_roots_addValuation_eq (fun _ ↦ v.top_iff.mp) hsplit hface,
    ← count_newtonSlopes_of_isFiniteFace hface, count_newtonSlopes_segmentSlope]

/-- Over an algebraically closed field `K`, each compressed Newton polygon segment of slope `μ_k`
and horizontal length `λ_k` of a nonzero polynomial `f : K[X]` accounts for exactly `λ_k` roots
`α : K` of `f` satisfying `v α = -μ_k`. -/
theorem card_roots_addValuation_eq_segmentLength [IsAlgClosed K] {f : K[X]} (hf : f ≠ 0)
    (k : Fin (compressedNewtonPolygon f v hf).segmentCount) :
    (f.roots.filter fun α ↦
        v α = ((-(compressedNewtonPolygon f v hf).segmentSlope k : ℝ) : WithTop ℝ)).card =
      ((compressedNewtonPolygon f v hf).segmentLength k : ℕ) :=
  card_roots_addValuation_eq_segmentLength_of_splits v hf (IsAlgClosed.splits f) k

/-- Over a field `K` whose valuation subring `(AddValuation.toValuation v).valuationSubring` is
Henselian, for any algebraic extension `L / K` over which `f.map (algebraMap K L)` splits, each
compressed Newton polygon segment of slope `μ_k` and horizontal length `λ_k` of a nonzero polynomial
`f : K[X]` accounts for exactly `λ_k` roots of `f` in `L` (counted with multiplicity) having
valuation `-μ_k` under `AddValuation.henselianExtension L v`. -/
theorem card_roots_eq_segmentLength_of_henselian_of_splits
    {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring]
    {f : K[X]} (hf : f ≠ 0) (hsplit : (f.map (algebraMap K L)).Splits)
    (k : Fin (compressedNewtonPolygon f v hf).segmentCount) :
    ((f.map (algebraMap K L)).roots.filter fun α ↦
        AddValuation.henselianExtension L v α =
          ((-(compressedNewtonPolygon f v hf).segmentSlope k : ℝ) : WithTop ℝ)).card =
      ((compressedNewtonPolygon f v hf).segmentLength k : ℕ) := by
  let w := AddValuation.henselianExtension L v
  let φ := algebraMap K L
  have hne : f.newtonPolygon v ≠ ⊤ :=
    newtonPolygon_ne_top_of_ne_zero (fun _ ↦ v.top_iff.mp) hf
  obtain ⟨l, u, hface⟩ :=
    exists_isFiniteFace_newtonPolygon hne ((compressedNewtonPolygon f v hf).segmentSlope k)
  have hfaceL : TauCeti.IsFiniteFace ((f.map φ).newtonPolygon w)
      ((compressedNewtonPolygon f v hf).segmentSlope k) l u := by
    rwa [newtonPolygon_map f v φ (AddValuation.henselianExtension_algebraMap v)]
  rw [card_filter_roots_addValuation_eq (fun _ ↦ w.top_iff.mp) hsplit hfaceL,
    ← count_newtonSlopes_of_isFiniteFace hface, count_newtonSlopes_segmentSlope]

/-- Over a field `K` whose valuation subring `(AddValuation.toValuation v).valuationSubring` is
Henselian, for any algebraically closed algebraic extension `L / K` (e.g., `AlgebraicClosure K` or
`PadicAlgCl p` over `ℚ_[p]`), each compressed Newton polygon segment of slope `μ_k` and horizontal
length `λ_k` of a nonzero polynomial `f : K[X]` accounts for exactly `λ_k` roots of `f` in `L`
having valuation `-μ_k` under `AddValuation.henselianExtension L v`. -/
theorem card_roots_eq_segmentLength_of_henselian
    {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring]
    {f : K[X]} (hf : f ≠ 0) (k : Fin (compressedNewtonPolygon f v hf).segmentCount) :
    ((f.map (algebraMap K L)).roots.filter fun α ↦
        AddValuation.henselianExtension L v α =
          ((-(compressedNewtonPolygon f v hf).segmentSlope k : ℝ) : WithTop ℝ)).card =
      ((compressedNewtonPolygon f v hf).segmentLength k : ℕ) :=
  card_roots_eq_segmentLength_of_henselian_of_splits v hf (IsAlgClosed.splits (f.map _)) k

/-- Over a field `K` whose valuation subring `(AddValuation.toValuation v).valuationSubring` is
Henselian, each compressed Newton polygon segment of slope `μ_k` and horizontal length `λ_k` of a
nonzero polynomial `f : K[X]` accounts for exactly `λ_k` roots of `f` in `AlgebraicClosure K`
(counted with multiplicity) having valuation `-μ_k` under
`AddValuation.henselianExtension (AlgebraicClosure K) v`. -/
theorem card_roots_algebraicClosure_eq_segmentLength_of_henselian
    [HenselianLocalRing (AddValuation.toValuation v).valuationSubring]
    {f : K[X]} (hf : f ≠ 0) (k : Fin (compressedNewtonPolygon f v hf).segmentCount) :
    ((f.map (algebraMap K (AlgebraicClosure K))).roots.filter fun α ↦
        AddValuation.henselianExtension (AlgebraicClosure K) v α =
          ((-(compressedNewtonPolygon f v hf).segmentSlope k : ℝ) : WithTop ℝ)).card =
      ((compressedNewtonPolygon f v hf).segmentLength k : ℕ) :=
  card_roots_eq_segmentLength_of_henselian v hf k

end CompressedNewtonPolygon

end Polynomial

/-! ### 3. Canonical Real Additive Valuations Associated to Ultrametric Norms -/

namespace NormedField

section LogbAddValuation

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- The real additive valuation `v(x) = -log_b ‖x‖` (`v(0) = ⊤`) associated to an ultrametric
norm on `K` with base `b > 1`. -/
@[expose] noncomputable def logbAddValuation (b : ℝ) (hb : 1 < b) : AddValuation K (WithTop ℝ) := by
  classical
  exact AddValuation.of
    (fun x : K ↦ if x = 0 then (⊤ : WithTop ℝ) else ((-Real.logb b ‖x‖ : ℝ) : WithTop ℝ))
    (by simp)
    (by simp)
    (fun x y ↦ by
      rcases eq_or_ne (x + y) 0 with hxy | hxy
      · simp [hxy]
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      simp only [hx, hy, hxy, ↓reduceIte]
      have hmax := IsUltrametricDist.norm_add_le_max x y
      have hpos_xy : 0 < ‖x + y‖ := norm_pos_iff.mpr hxy
      rcases le_max_iff.mp hmax with hle | hle
      · refine (min_le_left _ _).trans (WithTop.coe_le_coe.mpr ?_)
        exact neg_le_neg (Real.logb_le_logb_of_le hb hpos_xy hle)
      · refine (min_le_right _ _).trans (WithTop.coe_le_coe.mpr ?_)
        exact neg_le_neg (Real.logb_le_logb_of_le hb hpos_xy hle))
    (fun x y ↦ by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [hx, hy, hxy, ↓reduceIte, norm_mul,
        Real.logb_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), neg_add,
        ← WithTop.coe_add])

variable {K}

/-- Definitional unfolding lemma for `Papers.arxiv_2106_11155.NormedField.logbAddValuation`. -/
theorem logbAddValuation_def {b : ℝ} {hb : 1 < b} (x : K) :
    logbAddValuation K b hb x = by
      classical
      exact if x = 0 then (⊤ : WithTop ℝ) else ((-Real.logb b ‖x‖ : ℝ) : WithTop ℝ) := rfl

/-- The logarithmic additive valuation of `0` is `⊤`. -/
theorem logbAddValuation_apply_zero {b : ℝ} {hb : 1 < b} :
    logbAddValuation K b hb 0 = ⊤ :=
  (logbAddValuation K b hb).map_zero

/-- On nonzero elements, `logbAddValuation K b hb x` equals `-Real.logb b ‖x‖`. -/
theorem logbAddValuation_apply_of_ne_zero {b : ℝ} {hb : 1 < b} {x : K} (hx : x ≠ 0) :
    logbAddValuation K b hb x = ((-Real.logb b ‖x‖ : ℝ) : WithTop ℝ) := by
  rw [logbAddValuation_def]
  classical
  exact ite_eq_right hx

/-- Across all elements of `K` (including `0`, where `Real.logb b 0 = 0`), the finite value
`untop₀` of `logbAddValuation K b hb x` equals `-Real.logb b ‖x‖`. -/
theorem untop₀_logbAddValuation {b : ℝ} {hb : 1 < b} (x : K) :
    (logbAddValuation K b hb x).untop₀ = -Real.logb b ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [logbAddValuation_apply_of_ne_zero hx, WithTop.untop₀_coe]

/-- Norm recovery from `Papers.arxiv_2106_11155.NormedField.logbAddValuation`:
`‖x‖ = b ^ (-(logbAddValuation K b hb x).untop₀)` for every nonzero `x : K`. -/
theorem norm_eq_rpow_logbAddValuation {b : ℝ} {hb : 1 < b} (x : K) (hx : x ≠ 0) :
    ‖x‖ = b ^ (-(logbAddValuation K b hb x).untop₀) := by
  rw [untop₀_logbAddValuation x, neg_neg,
    Real.rpow_logb (zero_lt_one.trans hb) hb.ne' (norm_pos_iff.mpr hx)]

/-- An element of `K` has nonnegative `logbAddValuation` iff it lies in the closed unit ball
`‖x‖ ≤ 1`. -/
@[simp, grind =]
theorem logbAddValuation_nonneg_iff {b : ℝ} {hb : 1 < b} {x : K} :
    0 ≤ logbAddValuation K b hb x ↔ ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [logbAddValuation_apply_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_le_coe,
      Right.nonneg_neg_iff]
    exact Real.logb_nonpos_iff hb (norm_pos_iff.mpr hx)

/-- An element of `K` has zero `logbAddValuation` iff it lies on the unit sphere `‖x‖ = 1`. -/
@[simp, grind =]
theorem logbAddValuation_eq_zero_iff {b : ℝ} {hb : 1 < b} {x : K} :
    logbAddValuation K b hb x = 0 ↔ ‖x‖ = 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [logbAddValuation_apply_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_eq_coe,
      neg_eq_zero]
    exact ⟨fun h ↦ Real.eq_one_of_pos_of_logb_eq_zero hb (norm_pos_iff.mpr hx) h,
      fun h ↦ by rw [h, Real.logb_one]⟩

/-- An element of `K` has positive `logbAddValuation` iff it lies in the open unit ball
`‖x‖ < 1`. -/
@[simp, grind =]
theorem logbAddValuation_pos_iff {b : ℝ} {hb : 1 < b} {x : K} :
    0 < logbAddValuation K b hb x ↔ ‖x‖ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [logbAddValuation_apply_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_lt_coe,
      Right.neg_pos_iff]
    exact Real.logb_neg_iff hb (norm_pos_iff.mpr hx)

/-- `Papers.arxiv_2106_11155.NormedField.logbAddValuation` reverses the order of the norm. -/
theorem logbAddValuation_le_logbAddValuation_iff {b : ℝ} {hb : 1 < b} {x y : K} :
    logbAddValuation K b hb x ≤ logbAddValuation K b hb y ↔ ‖y‖ ≤ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [(norm_nonneg y).ge_iff_eq']
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [logbAddValuation_apply_of_ne_zero hx, logbAddValuation_apply_of_ne_zero hy,
    WithTop.coe_le_coe, neg_le_neg_iff,
    Real.logb_le_logb hb (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

/-- `Papers.arxiv_2106_11155.NormedField.logbAddValuation` strictly reverses the order of the
norm. -/
theorem logbAddValuation_lt_logbAddValuation_iff {b : ℝ} {hb : 1 < b} {x y : K} :
    logbAddValuation K b hb x < logbAddValuation K b hb y ↔ ‖y‖ < ‖x‖ := by
  rw [lt_iff_not_ge, logbAddValuation_le_logbAddValuation_iff, not_le]

variable (K) in
/-- The natural-logarithm additive valuation `v(x) = -log ‖x‖` on an ultrametric normed field. -/
@[expose] noncomputable def logAddValuation : AddValuation K (WithTop ℝ) :=
  logbAddValuation K (Real.exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one)

/-- Definitional unfolding lemma for `Papers.arxiv_2106_11155.NormedField.logAddValuation`. -/
theorem logAddValuation_def :
    logAddValuation K =
      logbAddValuation K (Real.exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one) := rfl

/-- Norm recovery from `Papers.arxiv_2106_11155.NormedField.logAddValuation`:
`‖x‖ = Real.exp (-(logAddValuation K x).untop₀)` for every nonzero `x : K`. -/
theorem norm_eq_rpow_logAddValuation (x : K) (hx : x ≠ 0) :
    ‖x‖ = Real.exp (-(logAddValuation K x).untop₀) := by
  rw [logAddValuation_def, norm_eq_rpow_logbAddValuation x hx, Real.exp_one_rpow]

end LogbAddValuation

end NormedField

namespace PadicAlgCl

section AddValuation

variable (p : ℕ) [Fact p.Prime]

/-- The canonical real `p`-adic additive valuation on `PadicAlgCl p`, normalized by
`padicAddValuation p p = 1`. -/
@[expose] noncomputable def padicAddValuation : AddValuation (PadicAlgCl p) (WithTop ℝ) :=
  NormedField.logbAddValuation (PadicAlgCl p) p (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

/-- Definitional unfolding lemma for `Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation`. -/
theorem padicAddValuation_def :
    padicAddValuation p =
      NormedField.logbAddValuation (PadicAlgCl p) p
        (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt) := rfl

/-- The prime `p` has valuation `1` under
`Papers.arxiv_2106_11155.PadicAlgCl.padicAddValuation p`. -/
@[simp, grind =]
theorem padicAddValuation_p : padicAddValuation p (p : PadicAlgCl p) = 1 := by
  have hp_gt : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_ne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnorm : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  rw [padicAddValuation_def, NormedField.logbAddValuation_apply_of_ne_zero hp_ne, hnorm,
    Real.logb_inv, Real.logb_self_eq_one hp_gt, neg_neg, WithTop.coe_one]

variable {p}

/-- Norm recovery on `PadicAlgCl p`: `‖x‖ = p ^ (-(padicAddValuation p x).untop₀)` for `x ≠ 0`. -/
theorem norm_eq_rpow_padicAddValuation (x : PadicAlgCl p) (hx : x ≠ 0) :
    ‖x‖ = (p : ℝ) ^ (-(padicAddValuation p x).untop₀) :=
  NormedField.norm_eq_rpow_logbAddValuation x hx

/-- `PadicAlgCl.padicAddValuation p` restricts along `ℚ_[p] → PadicAlgCl p` to
`NormedField.logbAddValuation ℚ_[p] p _`. -/
theorem padicAddValuation_algebraMap (x : ℚ_[p]) :
    padicAddValuation p (algebraMap ℚ_[p] (PadicAlgCl p) x) =
      NormedField.logbAddValuation ℚ_[p] p (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : algebraMap ℚ_[p] (PadicAlgCl p) x ≠ 0 :=
    fun h ↦ hx ((map_eq_zero (algebraMap ℚ_[p] (PadicAlgCl p))).mp h)
  rw [padicAddValuation_def, NormedField.logbAddValuation_apply_of_ne_zero hx',
    NormedField.logbAddValuation_apply_of_ne_zero hx, norm_algebraMap']

end AddValuation

end PadicAlgCl

/-! ### 4. Concrete Intended-Domain Witnesses over `ℚ_[p]` -/

namespace Padic

section Witnesses

variable {p : ℕ} [Fact p.Prime]

/-- The valuation subring of `NormedField.logbAddValuation ℚ_[p] b hb` (`1 < b`) is isomorphic to
`ℤ_[p]`, hence is a Henselian local ring. -/
scoped instance henselianLocalRing_valuationSubring_logbAddValuation {b : ℝ} (hb : 1 < b) :
    HenselianLocalRing
      (AddValuation.toValuation (NormedField.logbAddValuation ℚ_[p] b hb)).valuationSubring := by
  let O := (AddValuation.toValuation (NormedField.logbAddValuation ℚ_[p] b hb)).valuationSubring
  have hmem_iff : ∀ x : ℚ_[p], x ∈ O ↔ ‖x‖ ≤ 1 := fun x ↦ by
    rw [Valuation.mem_valuationSubring_iff]
    change (0 : WithTop ℝ) ≤ NormedField.logbAddValuation ℚ_[p] b hb x ↔ ‖x‖ ≤ 1
    exact NormedField.logbAddValuation_nonneg_iff
  let e : ℤ_[p] ≃+* O :=
    { toFun := fun z ↦ ⟨(z : ℚ_[p]), (hmem_iff (z : ℚ_[p])).mpr (PadicInt.norm_le_one z)⟩
      invFun := fun z ↦ Padic.lift (z : ℚ_[p]) ((hmem_iff (z : ℚ_[p])).mp z.2)
      left_inv := fun z ↦ PadicInt.ext rfl
      right_inv := fun z ↦ Subtype.ext rfl
      map_mul' := fun x y ↦ Subtype.ext (PadicInt.coe_mul x y)
      map_add' := fun x y ↦ Subtype.ext (PadicInt.coe_add x y) }
  have : HenselianLocalRing ℤ_[p] := TauCeti.IsAdicComplete.henselianLocalRing ℤ_[p]
  exact e.toRingHom.henselianLocalRing_of_surjective e.surjective

/-- Concrete non-split witness over `ℚ_[p]`: the Eisenstein polynomial `X ^ 2 - C (p : ℚ_[p])`
has a single compressed Newton polygon segment of slope `-1 / 2` and length `2`, yielding `2` roots
of valuation `1 / 2` in `AlgebraicClosure ℚ_[p]` under both the unique Henselian extension and
`PadicAlgCl.padicAddValuation p`, while having `0` roots in `ℚ_[p]` itself. -/
theorem eisenstein_quadratic_roots_witness :
    let hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    let v := NormedField.logbAddValuation ℚ_[p] p hp
    let f : (ℚ_[p])[X] := X ^ 2 - C (p : ℚ_[p])
    ∃ (hf : f ≠ 0),
      (Polynomial.compressedNewtonPolygon f v hf).segmentCount = 1 ∧
      (∀ k : Fin (Polynomial.compressedNewtonPolygon f v hf).segmentCount,
        (Polynomial.compressedNewtonPolygon f v hf).segmentSlope k = -(1 / 2 : ℝ) ∧
        ((Polynomial.compressedNewtonPolygon f v hf).segmentLength k : ℕ) = 2) ∧
      ((f.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))).roots.filter fun α ↦
          AddValuation.henselianExtension (AlgebraicClosure ℚ_[p]) v α =
            ((1 / 2 : ℝ) : WithTop ℝ)).card = 2 ∧
      ((f.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter fun α ↦
          PadicAlgCl.padicAddValuation p α = ((1 / 2 : ℝ) : WithTop ℝ)).card = 2 ∧
      f.roots = 0 := by
  intro hp v f
  have hf_monic : f.Monic := monic_X_pow_sub_C (p : ℚ_[p]) (by decide : 2 ≠ 0)
  have hf : f ≠ 0 := hf_monic.ne_zero
  have hf_deg : f.natDegree = 2 := by dsimp only [f]; exact natDegree_X_pow_sub_C _
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hv_p : v (p : ℚ_[p]) = 1 := by
    rw [show v = NormedField.logbAddValuation ℚ_[p] p hp from rfl,
      NormedField.logbAddValuation_apply_of_ne_zero hp_ne, Padic.norm_p,
      Real.logb_inv, Real.logb_self_eq_one hp, neg_neg, WithTop.coe_one]
  have hf_slopes : f.newtonSlopes v = Multiset.replicate 2 (-(1 / 2 : ℝ)) := by
    have hlead : v f.leadingCoeff = 0 := by rw [hf_monic.leadingCoeff, v.map_one]
    have h0 : v (f.coeff 0) = 1 := by simp [f, hv_p]
    have hmem : ∀ n, 0 < n → n < f.natDegree → 1 ≤ v (f.coeff n) := fun n hn0 hn2 ↦ by
      have hn1 : n = 1 := by omega
      subst hn1
      simp [f]
    simpa [hf_deg, one_div] using newtonSlopes_eq_replicate_of_eisenstein hlead h0 hmem
  let d := Polynomial.compressedNewtonPolygon f v hf
  have hd_expand : d.expand.heights = f.newtonPolygon v :=
    d.heights_def.symm.trans (Polynomial.heights_compressedNewtonPolygon v hf)
  have hd_mult : d.lengths.toMultiset = Multiset.replicate 2 (-(1 / 2 : ℝ)) := by
    rw [← TauCeti.FiniteCompressedSlopeData.slopeMultiset_expand,
      ← newtonSlopes_eq_slopeMultiset hd_expand, hf_slopes]
  have hd_supp : d.lengths.support = {-(1 / 2 : ℝ)} := by
    ext x
    rw [Finsupp.mem_support_iff, ← Finsupp.count_toMultiset, hd_mult, Multiset.count_replicate,
      Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hne
      exact hx (ite_eq_right fun h ↦ hne h.symm)
    · rintro rfl
      simp
  have hd_count : d.segmentCount = 1 := by
    rw [TauCeti.FiniteCompressedSlopeData.segmentCount_def, hd_supp, Finset.card_singleton]
  have hd_seg : ∀ k : Fin d.segmentCount,
      d.segmentSlope k = -(1 / 2 : ℝ) ∧ (d.segmentLength k : ℕ) = 2 := fun k ↦ by
    have hk_mem : d.segmentSlope k ∈ ({-(1 / 2 : ℝ)} : Finset ℝ) :=
      hd_supp ▸ d.segmentSlope_mem_support k
    have hslope : d.segmentSlope k = -(1 / 2 : ℝ) := Finset.mem_singleton.mp hk_mem
    have hlen : (d.segmentLength k : ℕ) = 2 := by
      rw [TauCeti.FiniteCompressedSlopeData.coe_segmentLength, hslope, ← Finsupp.count_toMultiset,
        hd_mult, Multiset.count_replicate, ite_eq_left rfl]
    exact ⟨hslope, hlen⟩
  have hcard_ac : ((f.map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))).roots.filter fun α ↦
      AddValuation.henselianExtension (AlgebraicClosure ℚ_[p]) v α =
        ((1 / 2 : ℝ) : WithTop ℝ)).card = 2 := by
    let k0 : Fin d.segmentCount := ⟨0, hd_count ▸ zero_lt_one⟩
    have hprop := Polynomial.card_roots_algebraicClosure_eq_segmentLength_of_henselian v hf k0
    obtain ⟨hs0, hl0⟩ := hd_seg k0
    simpa [d, hs0, hl0] using hprop
  have hw_eq : PadicAlgCl.padicAddValuation p =
      AddValuation.henselianExtension (AlgebraicClosure ℚ_[p]) v :=
    AddValuation.eq_henselianExtension (L := AlgebraicClosure ℚ_[p]) (v := v)
      PadicAlgCl.padicAddValuation_algebraMap
  have hcard_padicAlgCl : ((f.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.filter fun α ↦
      PadicAlgCl.padicAddValuation p α = ((1 / 2 : ℝ) : WithTop ℝ)).card = 2 := by
    simpa only [hw_eq] using hcard_ac
  have hroots_empty : f.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro α hα
    have hroot : α ^ 2 = (p : ℚ_[p]) := by
      have hev := (mem_roots hf).mp hα
      simpa [f, sub_eq_zero] using hev
    have hval := congrArg Padic.valuation hroot
    rw [Padic.valuation_pow, Padic.valuation_p] at hval
    omega
  exact ⟨hf, hd_count, hd_seg, hcard_ac, hcard_padicAlgCl, hroots_empty⟩

end Witnesses

end Padic

end Papers.arxiv_2106_11155
