module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Joaquim Ortega-Cerdà,
   "Marcinkiewicz-Zygmund inequalities for polynomials in Fock space", arXiv:2109.11825,
   https://arxiv.org/abs/2109.11825, DOI: https://doi.org/10.1007/s00209-022-03087-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11825.FockPolynomials
public import Papers.arxiv_2109_11825.WeakLimit

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.CriticalDensity
import PaperLib.Analysis.SeipSamplingInterpolation.SquareLatticeInterpolation
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation

/-!
# Uniform Interpolation Families for Polynomials in Fock Space

Formalization of Section 6 (and the dual introduction theorem) of Karlheinz Gröchenig and Joaquim
Ortega-Cerdà (*Marcinkiewicz-Zygmund Inequalities for Polynomials in Fock Space*,
`arXiv:2109.11825`) in `namespace Papers.arxiv_2109_11825`, relating uniform interpolating
families for `fockPolySubspace n` to interpolating sets for `Complex.BargmannFockSpace Real.pi`:

1. **Definitions, finite-dimensional bounds, and witnesses**: `IsUniformInterpolatingFamily`,
   `IsUniformInterpolatingRieszFamily`, uniform Riesz-to-interpolation transfer, finite-set lower
   Riesz bound, Gram-matrix quadratic form identity, automatic finiteness and cardinality bound
   `S.ncard ≤ n + 1`, and positive/negative witnesses.
2. **Truncating interpolating sets (`mzint` / `tmintro2(i)`) and cardinality (`mzintcount`)**:
   truncating any Fock interpolating set to disks `π * ρ n ^ 2 = n - √n * (√(2 * log n) + τ)`
   yields a uniform interpolating Riesz family for sufficiently large `τ > 0`, giving uniform
   interpolating (Riesz) families of cardinality at least `(1 - ε) * (n + 1)` for every `ε > 0`.
3. **Weak limits (`mztoint` / `tmintro2(ii)`)**: strong `BargmannFockSpace Real.pi` convergence of
   normalized polynomial kernels `κ_{φ k, u k} → κ_μ` along `u k → μ`, `φ k → ∞`, and transfer of
   uniform `M`-interpolation to every subsequential (or full) weak limit.

## Main declarations

Inside `namespace Papers.arxiv_2109_11825`:

- `IsUniformInterpolatingFamily`, `IsUniformInterpolatingRieszFamily`,
  `IsUniformInterpolatingRieszFamily.isUniformInterpolatingFamily`,
  `lower_riesz_bound_of_isInterpolatingSet_fockPolySubspace`,
  `finite_and_ncard_le_succ_of_isInterpolatingSet_fockPolySubspace`,
  `norm_sum_smul_normKerFun_sq_eq_gram`, `isUniformInterpolatingRieszFamily_singleton_zero`,
  `isUniformInterpolatingFamily_singleton_zero`, `not_isUniformInterpolatingFamily_intCast`,
  `not_isUniformInterpolatingRieszFamily_intCast`
- `exists_tau_isUniformInterpolatingRieszFamily_of_isInterpolatingSet`,
  `exists_tau_isUniformInterpolatingRieszFamily_sqrt_of_isInterpolatingSet`,
  `exists_tau_isUniformInterpolatingFamily_of_isInterpolatingSet`,
  `exists_tau_isUniformInterpolatingFamily_sqrt_of_isInterpolatingSet`,
  `exists_isUniformInterpolatingRieszFamily_ncard_ge`,
  `exists_isUniformInterpolatingFamily_ncard_ge`
- `tendsto_norm_fockNormKernel_sub_normKerFun_fockPolySubspace`,
  `isInterpolatingSet_of_isUniformInterpolatingFamily_of_isSubseqWeakLimit`,
  `isInterpolatingSet_of_isUniformInterpolatingFamily_of_isWeakLimit`,
  `isInterpolatingSet_of_isUniformInterpolatingRieszFamily_of_isSubseqWeakLimit`,
  `isInterpolatingSet_of_isUniformInterpolatingRieszFamily_of_isWeakLimit`

## Source correspondence

From `mz-fock-final.tex` (Section 1, lines 155–183; Section 6,
lines 1304–1543), inside `namespace Papers.arxiv_2109_11825`:

- ``: `IsUniformInterpolatingFamily`, `IsUniformInterpolatingRieszFamily`,
  `IsUniformInterpolatingRieszFamily.isUniformInterpolatingFamily`,
  `lower_riesz_bound_of_isInterpolatingSet_fockPolySubspace`,
  `finite_and_ncard_le_succ_of_isInterpolatingSet_fockPolySubspace`,
  `norm_sum_smul_normKerFun_sq_eq_gram`.
- ``, `` (i):
  `exists_tau_isUniformInterpolatingRieszFamily_of_isInterpolatingSet`,
  `exists_tau_isUniformInterpolatingRieszFamily_sqrt_of_isInterpolatingSet`,
  `exists_tau_isUniformInterpolatingFamily_of_isInterpolatingSet`,
  `exists_tau_isUniformInterpolatingFamily_sqrt_of_isInterpolatingSet`.
- ``: `exists_isUniformInterpolatingRieszFamily_ncard_ge`,
  `exists_isUniformInterpolatingFamily_ncard_ge`.
- ``, `` (ii):
  `tendsto_norm_fockNormKernel_sub_normKerFun_fockPolySubspace`,
  `isInterpolatingSet_of_isUniformInterpolatingFamily_of_isSubseqWeakLimit`,
  `isInterpolatingSet_of_isUniformInterpolatingFamily_of_isWeakLimit`,
  `isInterpolatingSet_of_isUniformInterpolatingRieszFamily_of_isSubseqWeakLimit`,
  `isInterpolatingSet_of_isUniformInterpolatingRieszFamily_of_isWeakLimit`.

## Formalization Notes

1. Lines 1338–1344: the dual interpolation norm bound for lower Riesz bound `A` in `\eqref{eq:re2}`
   is `‖p‖² ≤ A⁻¹ ‖a‖₂²` (`M = (√A)⁻¹`), not `A ‖a‖₂²`.
2. Lines 1379–1380: combining upper Riesz bound `B` and perturbation `A / 4` via the triangle
   inequality gives upper bound `(√B + √A / 2) ^ 2`, rather than `B + A / 4`.
3. Line 1413: `x ≤ n - √n τ_n²` is a typo for `x ≤ n - √n τ_n` (line 1416), and `\epsilon > 0` in
   `` (i) and `` (lines 171, 1356) is unused.
4. Lines 1486–1488: the displayed lower Riesz inequality omits the square on the norms, and the
   Bessel upper bound for the weak limit is left implicit; here uniform discreteness is deduced
   from the two-point lower Riesz bound and fed to `isBesselFamily_fockNormKernel_tfae`.
-/

public noncomputable section

namespace Papers.arxiv_2109_11825

open Complex
open Filter Metric Set Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate lp

/-! ### 1. Uniform Interpolating Families, Finite-Dimensional Bounds, and Witnesses -/

/-- A sequence `Λ : ℕ → Set ℂ` is a uniform `M`-interpolating family for `fockPolySubspace n` if
`Λ n` is an `M`-interpolating set for `fockPolySubspace n` for all sufficiently large `n`. -/
def IsUniformInterpolatingFamily (Λ : ℕ → Set ℂ) (M : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, RKHS.IsInterpolatingSet (fockPolySubspace n) (Λ n) M

/-- Definitional equation for `Papers.arxiv_2109_11825.IsUniformInterpolatingFamily`. -/
theorem isUniformInterpolatingFamily_def (Λ : ℕ → Set ℂ) (M : ℝ) :
    IsUniformInterpolatingFamily Λ M =
      (∃ n₀ : ℕ, ∀ n ≥ n₀, RKHS.IsInterpolatingSet (fockPolySubspace n) (Λ n) M) := by rfl

/-- Characterization of `Papers.arxiv_2109_11825.IsUniformInterpolatingFamily`. -/
@[simp, grind =] theorem isUniformInterpolatingFamily_iff {Λ : ℕ → Set ℂ} {M : ℝ} :
    IsUniformInterpolatingFamily Λ M ↔
      ∃ n₀ : ℕ, ∀ n ≥ n₀, RKHS.IsInterpolatingSet (fockPolySubspace n) (Λ n) M := by rfl

/-- A sequence `Λ : ℕ → Set ℂ` is a uniform `(A, B)`-interpolating Riesz family for
`fockPolySubspace n` if `(RKHS.normKerFun (fockPolySubspace n) x)_{x ∈ Λ n}` is an `(A, B)`-Riesz
sequence for all sufficiently large `n`. -/
def IsUniformInterpolatingRieszFamily (Λ : ℕ → Set ℂ) (A B : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀,
    InnerProductSpace.IsRieszSequence ℂ
      (fun x : Λ n ↦ RKHS.normKerFun (fockPolySubspace n) x) A B

/-- Definitional equation for `Papers.arxiv_2109_11825.IsUniformInterpolatingRieszFamily`. -/
theorem isUniformInterpolatingRieszFamily_def (Λ : ℕ → Set ℂ) (A B : ℝ) :
    IsUniformInterpolatingRieszFamily Λ A B = (∃ n₀ : ℕ, ∀ n ≥ n₀,
      InnerProductSpace.IsRieszSequence ℂ
        (fun x : Λ n ↦ RKHS.normKerFun (fockPolySubspace n) x) A B) := by rfl

/-- Characterization of `Papers.arxiv_2109_11825.IsUniformInterpolatingRieszFamily`. -/
@[simp, grind =] theorem isUniformInterpolatingRieszFamily_iff {Λ : ℕ → Set ℂ} {A B : ℝ} :
    IsUniformInterpolatingRieszFamily Λ A B ↔ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      InnerProductSpace.IsRieszSequence ℂ
        (fun x : Λ n ↦ RKHS.normKerFun (fockPolySubspace n) x) A B := by rfl

/-- Every uniform `(A, B)`-interpolating Riesz family is a uniform `(√A)⁻¹`-interpolating family. -/
theorem IsUniformInterpolatingRieszFamily.isUniformInterpolatingFamily
    {Λ : ℕ → Set ℂ} {A B : ℝ} (h : IsUniformInterpolatingRieszFamily Λ A B) :
    IsUniformInterpolatingFamily Λ (Real.sqrt A)⁻¹ := by
  obtain ⟨n₀, hn₀⟩ := isUniformInterpolatingRieszFamily_iff.mp h
  refine isUniformInterpolatingFamily_iff.mpr ⟨n₀, fun n hn ↦ ?_⟩
  have hr := hn₀ n hn
  have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
  have hMinv : ((Real.sqrt A)⁻¹)⁻¹ ^ 2 = A := by rw [inv_inv, Real.sq_sqrt hA.le]
  refine (RKHS.isInterpolatingSet_iff_isRieszSequence
    (fun x _ ↦ scalarKer_fockPolySubspace_ne_zero n x) hr.isBesselFamily
    (inv_pos.mpr (Real.sqrt_pos.mpr hA))
    (hMinv.trans_le (InnerProductSpace.isRieszSequence_iff.mp hr).2.1)).mpr ?_
  rwa [hMinv]

private lemma lp_sum_single_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℂ) (x : ι) :
    ((∑ y ∈ s, lp.single 2 y (b y) : lp (fun _ : ι ↦ ℂ) 2) : ι → ℂ) x =
      if x ∈ s then b x else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, lp.coeFn_add, Pi.add_apply, lp.coeFn_single, ih]
    by_cases hxa : x = a <;> simp [hxa, hat]

/-- Finite-set lower Riesz bound for an `M`-interpolating subset `S` of `fockPolySubspace n`: for
every finite `F ⊆ S` and coefficients `a : F → ℂ`,
`M⁻¹ ^ 2 * ∑ x : F, ‖a x‖ ^ 2 ≤ ‖∑ x : F, a x • RKHS.normKerFun (fockPolySubspace n) x‖ ^ 2`. -/
theorem lower_riesz_bound_of_isInterpolatingSet_fockPolySubspace
    {n : ℕ} {S : Set ℂ} {M : ℝ} (hI : RKHS.IsInterpolatingSet (fockPolySubspace n) S M)
    {F : Finset ℂ} (hF : (F : Set ℂ) ⊆ S) (a : F → ℂ) :
    M⁻¹ ^ 2 * ∑ x : F, ‖a x‖ ^ 2 ≤
      ‖∑ x : F, a x • RKHS.normKerFun (fockPolySubspace n) (x : ℂ)‖ ^ 2 := by
  classical
  obtain ⟨hM, _, hint⟩ := RKHS.isInterpolatingSet_iff.mp hI
  let emb : F ↪ S :=
    ⟨fun x ↦ ⟨x.1, hF x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℂ) h)⟩
  let sS : Finset S := Finset.univ.map emb
  let b : S → ℂ := fun y ↦ if hy : (y : ℂ) ∈ F then a ⟨y.1, hy⟩ else 0
  have hb_emb : ∀ x : F, b (emb x) = a x := fun x ↦ dite_eq_left x.2
  let c : lp (fun _ : S ↦ ℂ) 2 := ∑ y ∈ sS, lp.single 2 y (b y)
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hc_norm : ‖c‖ ^ 2 = ∑ x : F, ‖a x‖ ^ 2 := by
    have hn := lp.norm_sum_single (E := fun _ : S ↦ ℂ) (p := 2) (by rw [h2]; positivity) b sS
    rw [h2] at hn; simp_rw [Real.rpow_two] at hn
    rw [show c = ∑ y ∈ sS, lp.single 2 y (b y) from rfl, hn, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hb_emb x]
  have hc_apply : ∀ x : F, (c : S → ℂ) (emb x) = a x := fun x ↦ by
    rw [lp_sum_single_apply, ite_eq_left (Finset.mem_map_of_mem emb (Finset.mem_univ x)), hb_emb x]
  obtain ⟨p, hp_eq, hp_norm⟩ := hint c
  set w : fockPolySubspace n := ∑ x : F, a x • RKHS.normKerFun (fockPolySubspace n) (x : ℂ)
  have hinner : ⟪w, p⟫_ℂ = ((∑ x : F, ‖a x‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [w]; rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpx : p (x : ℂ) / (‖RKHS.scalarKer (fockPolySubspace n) (x : ℂ)‖ : ℂ) = a x := by
      have h := (hp_eq (emb x)).trans (hc_apply x)
      change p (x : ℂ) / (RCLike.ofReal ‖RKHS.scalarKer (fockPolySubspace n) (x : ℂ)‖) = a x at h
      rwa [RCLike.ofReal_eq_complex_ofReal] at h
    rw [inner_smul_left, RKHS.inner_normKerFun_left, RCLike.ofReal_eq_complex_ofReal, hpx,
      Complex.conj_mul', Complex.ofReal_pow]
  by_cases hc0 : ‖c‖ = 0
  · rw [← hc_norm, hc0, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
  have hcs : ‖c‖ ^ 2 ≤ ‖w‖ * (M * ‖c‖) :=
    calc ‖c‖ ^ 2 = (⟪w, p⟫_ℂ).re := by rw [hinner, Complex.ofReal_re, hc_norm]
      _ ≤ ‖⟪w, p⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖w‖ * ‖p‖ := norm_inner_le_norm w p
      _ ≤ ‖w‖ * (M * ‖c‖) := mul_le_mul_of_nonneg_left hp_norm (norm_nonneg w)
  have hlin : ‖c‖ ≤ M * ‖w‖ :=
    le_of_mul_le_mul_right (by linarith [sq ‖c‖] : ‖c‖ * ‖c‖ ≤ (M * ‖w‖) * ‖c‖) hc_pos
  have hsq : ‖c‖ ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2 :=
    (pow_le_pow_left₀ hc_pos.le hlin 2).trans_eq (mul_pow M ‖w‖ 2)
  rw [← hc_norm, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hM)]; linarith

/-- Automatic finiteness and sharp cardinality bound: every interpolating subset `S` of
`fockPolySubspace n` is finite and satisfies `S.ncard ≤ n + 1`. -/
theorem finite_and_ncard_le_succ_of_isInterpolatingSet_fockPolySubspace
    {n : ℕ} {S : Set ℂ} {M : ℝ} (hI : RKHS.IsInterpolatingSet (fockPolySubspace n) S M) :
    S.Finite ∧ S.ncard ≤ n + 1 := by
  have hM : 0 < M := (RKHS.isInterpolatingSet_iff.mp hI).1
  have hcard : ∀ F : Finset ℂ, (F : Set ℂ) ⊆ S → F.card ≤ n + 1 := fun F hF ↦ by
    have hli : LinearIndependent ℂ
        (fun x : F ↦ RKHS.normKerFun (fockPolySubspace n) (x : ℂ)) := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have hlow := lower_riesz_bound_of_isInterpolatingSet_fockPolySubspace hI hF a
      rw [ha, norm_zero, zero_pow two_ne_zero] at hlow
      have hsum0 : ∑ x : F, ‖a x‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hlow (by positivity))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact fun x ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (hsum0 ▸ Finset.single_le_sum (f := fun y : F ↦ ‖a y‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)) (sq_nonneg _)))
    exact (Fintype.card_coe F).symm.trans_le
      (hli.fintype_card_le_finrank.trans_eq (finrank_fockPolySubspace n))
  have hfin : S.Finite := by_contra fun hinf ↦
    let ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
    by have := hcard F hFS; omega
  exact ⟨hfin, (Set.ncard_eq_toFinset_card S hfin).trans_le (hcard hfin.toFinset (by simp))⟩

/-- Gram-matrix quadratic form identity for finite linear combinations of normalized polynomial
reproducing kernels in `fockPolySubspace n`. -/
theorem norm_sum_smul_normKerFun_sq_eq_gram (n : ℕ) (F : Finset ℂ) (a : F → ℂ) :
    ‖∑ x : F, a x • RKHS.normKerFun (fockPolySubspace n) (x : ℂ)‖ ^ 2 =
      (∑ x : F, ∑ y : F, starRingEnd ℂ (a x) * a y *
        ⟪RKHS.normKerFun (fockPolySubspace n) (x : ℂ),
          RKHS.normKerFun (fockPolySubspace n) (y : ℂ)⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re, sum_inner]
  refine congrArg Complex.re (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [inner_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [inner_smul_left, inner_smul_right]; ring

/-- Positive witness: the constant singleton family `fun _ ↦ {0}` is a uniform `(1, 1)`-Riesz
interpolating family for `fockPolySubspace n`. -/
theorem isUniformInterpolatingRieszFamily_singleton_zero :
    IsUniformInterpolatingRieszFamily (fun _ ↦ {(0 : ℂ)}) 1 1 :=
  isUniformInterpolatingRieszFamily_iff.mpr ⟨0, fun n _ ↦ Orthonormal.isRieszSequence
    ⟨fun x ↦ RKHS.norm_normKerFun (scalarKer_fockPolySubspace_ne_zero n (x : ℂ)),
     fun x y hxy ↦ absurd (Subtype.ext ((Set.mem_singleton_iff.mp x.2).trans
       (Set.mem_singleton_iff.mp y.2).symm)) hxy⟩⟩

/-- Positive witness: the constant singleton family `fun _ ↦ {0}` is a uniform `1`-interpolating
family for `fockPolySubspace n`. -/
theorem isUniformInterpolatingFamily_singleton_zero :
    IsUniformInterpolatingFamily (fun _ ↦ {(0 : ℂ)}) 1 := by
  simpa using isUniformInterpolatingRieszFamily_singleton_zero.isUniformInterpolatingFamily

/-- Negative witness: the constant infinite family `fun _ ↦ ℤ` (embedded in `ℂ`) is not a uniform
`M`-interpolating family for any `M : ℝ`. -/
theorem not_isUniformInterpolatingFamily_intCast (M : ℝ) :
    ¬ IsUniformInterpolatingFamily (fun _ ↦ Set.range (Int.cast : ℤ → ℂ)) M := fun h ↦
  let ⟨n₀, hn₀⟩ := isUniformInterpolatingFamily_iff.mp h
  Set.infinite_range_of_injective Int.cast_injective
    (finite_and_ncard_le_succ_of_isInterpolatingSet_fockPolySubspace (hn₀ n₀ le_rfl)).1

/-- Negative witness: the constant infinite family `fun _ ↦ ℤ` (embedded in `ℂ`) is not a uniform
`(A, B)`-interpolating Riesz family for any `A, B : ℝ`. -/
theorem not_isUniformInterpolatingRieszFamily_intCast (A B : ℝ) :
    ¬ IsUniformInterpolatingRieszFamily (fun _ ↦ Set.range (Int.cast : ℤ → ℂ)) A B :=
  fun h ↦ not_isUniformInterpolatingFamily_intCast (Real.sqrt A)⁻¹ h.isUniformInterpolatingFamily

/-! ### 2. Truncating Interpolating Sets (`mzint`) and Cardinality (`mzintcount`) -/

private lemma eventually_sqrt_mul_sqrt_two_log_add_le (τ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ) ≤ c * (n : ℝ) := by
  let a : ℝ := c ^ 2 / 16
  have ha : 0 < a := by positivity
  have hsqrt_top : Tendsto (fun n : ℕ ↦ (c / 2) * Real.sqrt n) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hc) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsqrt_top.eventually_ge_atTop τ,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (|Real.log a| / a)] with
    n hn1 hτ hlog_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_le : Real.log (n : ℝ) ≤ (c ^ 2 / 8) * (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos ha hn_pos)
    rw [Real.log_mul ha.ne' hn_pos.ne'] at h1
    have h3 : |Real.log a| ≤ a * (n : ℝ) := by rwa [div_le_iff₀ ha, mul_comm] at hlog_bound
    have h2 : -Real.log a ≤ a * (n : ℝ) := by linarith [neg_le_abs (Real.log a)]
    dsimp only [a] at h1 h2 ⊢; linarith
  have hsqrt_log : Real.sqrt (2 * Real.log n) ≤ (c / 2) * Real.sqrt n :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hn_pos.le]; linarith⟩
  exact (mul_le_mul_of_nonneg_left (by linarith : Real.sqrt (2 * Real.log n) + τ ≤ c * Real.sqrt n)
    (Real.sqrt_nonneg _)).trans_eq (by rw [mul_left_comm, ← sq, Real.sq_sqrt hn_pos.le])

private lemma tendsto_radius_atTop {τ : ℝ} {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n in atTop, 0 ≤ ρ n ∧
      Real.pi * ρ n ^ 2 = (n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ)) :
    Tendsto ρ atTop atTop := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp <| by
      simpa [div_eq_inv_mul] using Tendsto.const_mul_atTop (show (0 : ℝ) < (2 * Real.pi)⁻¹ by
        positivity) (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop_mono' atTop ?_ hsqrt_top
  filter_upwards [hρ, eventually_sqrt_mul_sqrt_two_log_add_le τ (show (0 : ℝ) < 1 / 2 by norm_num)]
    with n ⟨hρ_nn, hρ_eq⟩ hbound
  exact (Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).mpr (by linarith))).trans_eq
    (Real.sqrt_sq hρ_nn)

private lemma eventually_canonical_radius_spec (τ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let r := Real.sqrt (((n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ)) / Real.pi)
      0 ≤ r ∧ Real.pi * r ^ 2 = (n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ) := by
  filter_upwards [eventually_sqrt_mul_sqrt_two_log_add_le τ (show (0 : ℝ) < 1 / 2 by norm_num)]
    with n hbound
  have hnn : 0 ≤ ((n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ)) / Real.pi :=
    div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) Real.pi_pos.le
  exact ⟨Real.sqrt_nonneg _, by rw [Real.sq_sqrt hnn, mul_div_cancel₀ _ Real.pi_pos.ne']⟩

private lemma norm_fockNormKernel_sub_coe_normKerFun_sq_le (n : ℕ) (z : ℂ) :
    ‖fockNormKernel Real.pi z -
        (RKHS.normKerFun (fockPolySubspace n) z : BargmannFockSpace Real.pi)‖ ^ 2 ≤
      2 * (1 - Real.upperIncompleteGamma (n + 1 : ℕ) (Real.pi * ‖z‖ ^ 2) / (n.factorial : ℝ)) := by
  have h2 : ‖(RKHS.normKerFun (fockPolySubspace n) z : BargmannFockSpace Real.pi)‖ = 1 :=
    (Submodule.norm_coe _).trans (RKHS.norm_normKerFun (scalarKer_fockPolySubspace_ne_zero n z))
  set q : ℝ := ‖RKHS.scalarKer (fockPolySubspace n) z‖ / Real.exp (Real.pi / 2 * ‖z‖ ^ 2)
  have hq_exp : q ^ 2 = ‖RKHS.scalarKer (fockPolySubspace n) z‖ ^ 2 /
      Real.exp (Real.pi * ‖z‖ ^ 2) := by
    dsimp only [q]
    rw [div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show 2 * (Real.pi / 2 * ‖z‖ ^ 2) = Real.pi * ‖z‖ ^ 2 by ring]
  have hnorm_eq : ‖fockNormKernel Real.pi z -
      (RKHS.normKerFun (fockPolySubspace n) z : BargmannFockSpace Real.pi)‖ ^ 2 = 2 * (1 - q) := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_fockNormKernel z, h2,
      inner_fockNormKernel_coe_normKerFun_fockPolySubspace_self, RCLike.re_eq_complex_re,
      Complex.ofReal_re]
    dsimp only [q]; ring
  have hq_sq : q ^ 2 =
      Real.upperIncompleteGamma (n + 1 : ℕ) (Real.pi * ‖z‖ ^ 2) / (n.factorial : ℝ) := by
    rw [hq_exp, norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_upperIncompleteGamma_div,
      mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have hq_le1 : q ≤ 1 := (sq_le_sq₀ (by dsimp only [q]; positivity) zero_le_one).mp <| by
    rw [one_pow, hq_exp, div_le_one (Real.exp_pos _)]
    exact norm_scalarKer_fockPolySubspace_sq_le_exp n z
  rw [hnorm_eq, ← hq_sq]; nlinarith [show 0 ≤ q by dsimp only [q]; positivity]

private lemma norm_sum_fockNormKernel_sub_coe_normKerFun_sq_le
    {n : ℕ} (hn1 : 1 ≤ n) {τ r A : ℝ} (hτ_pos : 0 < τ)
    (hexp_τ : 4 * Real.exp (-τ ^ 2 / 2) ≤ A / 4)
    (hr_eq : Real.pi * r ^ 2 = (n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ))
    {Λ : Set ℂ} (s : Finset ↥(Λ ∩ Metric.closedBall (0 : ℂ) r))
    (hscard : (s.card : ℝ) ≤ 2 * (n : ℝ)) (c : ↥(Λ ∩ Metric.closedBall (0 : ℂ) r) → ℂ) :
    ‖(∑ x ∈ s, c x • fockNormKernel Real.pi (x : ℂ)) -
      (∑ x ∈ s, c x • (RKHS.normKerFun (fockPolySubspace n) (x : ℂ) :
        BargmannFockSpace Real.pi))‖ ^ 2 ≤ (A / 4) * ∑ x ∈ s, ‖c x‖ ^ 2 := by
  set τn : ℝ := Real.sqrt (2 * Real.log n) + τ
  have hτn_nn : 0 ≤ τn := by positivity
  have herr_pt : ∀ x ∈ s, ‖fockNormKernel Real.pi (x : ℂ) -
      (RKHS.normKerFun (fockPolySubspace n) (x : ℂ) : BargmannFockSpace Real.pi)‖ ^ 2 ≤
      2 * Real.exp (-τn ^ 2 / 2) := fun x _ ↦ by
    have hx_norm : ‖(x : ℂ)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using x.2.2
    have hx_sq : Real.pi * ‖(x : ℂ)‖ ^ 2 ≤ (n : ℝ) - Real.sqrt n * τn :=
      hr_eq ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_norm 2) Real.pi_pos.le
    have hmono : Real.upperIncompleteGamma (n + 1 : ℕ) ((n : ℝ) - Real.sqrt n * τn) /
          (n.factorial : ℝ) ≤
        Real.upperIncompleteGamma (n + 1 : ℕ) (Real.pi * ‖(x : ℂ)‖ ^ 2) / (n.factorial : ℝ) := by
      rw [← regularizedUpperGamma_nat_succ_eq_div, ← regularizedUpperGamma_nat_succ_eq_div]
      exact Real.antitone_regularizedUpperGamma ((n + 1 : ℕ) : ℝ) hx_sq
    linarith [norm_fockNormKernel_sub_coe_normKerFun_sq_le n (x : ℂ),
      one_sub_upperIncompleteGamma_div_factorial_le_exp n hτn_nn]
  have hsub : (∑ x ∈ s, c x • fockNormKernel Real.pi (x : ℂ)) -
      (∑ x ∈ s, c x • (RKHS.normKerFun (fockPolySubspace n) (x : ℂ) :
        BargmannFockSpace Real.pi)) =
      ∑ x ∈ s, c x • (fockNormKernel Real.pi (x : ℂ) -
        (RKHS.normKerFun (fockPolySubspace n) (x : ℂ) : BargmannFockSpace Real.pi)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  have hcs : ‖∑ x ∈ s, c x • (fockNormKernel Real.pi (x : ℂ) -
      (RKHS.normKerFun (fockPolySubspace n) (x : ℂ) : BargmannFockSpace Real.pi))‖ ^ 2 ≤
      (∑ x ∈ s, ‖c x‖ ^ 2) * ∑ x ∈ s, ‖fockNormKernel Real.pi (x : ℂ) -
        (RKHS.normKerFun (fockPolySubspace n) (x : ℂ) : BargmannFockSpace Real.pi)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le s _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ norm_smul _ _)) 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq s _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hτn_sq : 2 * Real.log (n : ℝ) + τ ^ 2 ≤ τn ^ 2 := by
    have : 0 ≤ 2 * Real.sqrt (2 * Real.log n) * τ := by positivity
    dsimp only [τn]; nlinarith [Real.sq_sqrt (mul_nonneg zero_le_two hlog_nn)]
  have hexp_n : (n : ℝ) * Real.exp (-τn ^ 2 / 2) ≤ Real.exp (-τ ^ 2 / 2) :=
    calc (n : ℝ) * Real.exp (-τn ^ 2 / 2)
        ≤ (n : ℝ) * Real.exp (-(2 * Real.log (n : ℝ) + τ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hn_pos.le
      _ = (n : ℝ) * (Real.exp (-Real.log (n : ℝ)) * Real.exp (-τ ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-τ ^ 2 / 2) := by
          rw [Real.exp_neg, Real.exp_log hn_pos, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hsum_err : ∑ x ∈ s, ‖fockNormKernel Real.pi (x : ℂ) -
      (RKHS.normKerFun (fockPolySubspace n) (x : ℂ) : BargmannFockSpace Real.pi)‖ ^ 2 ≤
      A / 4 :=
    calc _ ≤ ∑ _x ∈ s, 2 * Real.exp (-τn ^ 2 / 2) := Finset.sum_le_sum herr_pt
      _ = (s.card : ℝ) * (2 * Real.exp (-τn ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * (2 * Real.exp (-τn ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hscard (by positivity)
      _ = 4 * ((n : ℝ) * Real.exp (-τn ^ 2 / 2)) := by ring
      _ ≤ 4 * Real.exp (-τ ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp_n (by norm_num)
      _ ≤ A / 4 := hexp_τ
  rw [hsub]
  exact (hcs.trans (mul_le_mul_of_nonneg_left hsum_err
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq (mul_comm _ _)

/-- Uniform interpolating Riesz family from a Fock interpolating set: if `Λ ⊆ ℂ` is an
interpolating set for `BargmannFockSpace Real.pi`, then there exist Riesz bounds `0 < A ≤ B` and
`τ₀ > 0` such that for every `τ ≥ τ₀` and every radius sequence `ρ : ℕ → ℝ` eventually satisfying
`0 ≤ ρ n` and `π * ρ n ^ 2 = n - √n * (√(2 * log n) + τ)`, the truncations
`Λ ∩ Metric.closedBall 0 (ρ n)` form a uniform `(A / 4, (√B + √A / 2) ^ 2)`-interpolating Riesz
family for `fockPolySubspace n`. -/
theorem exists_tau_isUniformInterpolatingRieszFamily_of_isInterpolatingSet
    {Λ : Set ℂ} {M : ℝ} (hI : RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λ M) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∀ ρ : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 ≤ ρ n ∧
        Real.pi * ρ n ^ 2 = (n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ)) →
      IsUniformInterpolatingRieszFamily
        (fun n ↦ Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)) (A / 4)
        ((Real.sqrt B + Real.sqrt A / 2) ^ 2) := by
  classical
  obtain ⟨A, B, hr⟩ :=
    (exists_isInterpolatingSet_bargmannFock_iff_exists_isRieszSequence Λ).mp ⟨M, hI⟩
  have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
  have hAB : A ≤ B := (InnerProductSpace.isRieszSequence_iff.mp hr).2.1
  have hB : 0 < B := hA.trans_le hAB
  have hB_cnt := hasBoundedDiskCounts_of_isInterpolatingSet_bargmannFock hI
  have hdens : upperBeurlingDensity Λ ≤ 1 := by
    simpa [div_self Real.pi_pos.ne'] using
      upperBeurlingDensity_le_div_pi_of_isInterpolatingSet_bargmannFock hI
  let τ₀ : ℝ := Real.sqrt (max 1 (2 * Real.log (16 / A)))
  have hτ₀_pos : 0 < τ₀ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨A, B, hA, hAB, τ₀, hτ₀_pos, fun τ hτ ρ hρ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ₀_pos.trans_le hτ
  have hexp_τ : 4 * Real.exp (-τ ^ 2 / 2) ≤ A / 4 := by
    have hsq : max 1 (2 * Real.log (16 / A)) ≤ τ ^ 2 := by
      have h1 := pow_le_pow_left₀ hτ₀_pos.le hτ 2
      rwa [Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))] at h1
    have hlog : 2 * Real.log (16 / A) ≤ τ ^ 2 := (le_max_right _ _).trans hsq
    have hexp : Real.exp (-τ ^ 2 / 2) ≤ A / 16 :=
      (Real.exp_le_exp.mpr (by linarith : -τ ^ 2 / 2 ≤ -Real.log (16 / A))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hA.ne'])
    linarith
  have hρ_top := tendsto_radius_atTop hρ
  have hev_max : ∀ᶠ r : ℝ in atTop, (maxDiskCount Λ r : ℝ) / (Real.pi * r ^ 2) < 2 :=
    eventually_lt_of_limsup_lt (by rw [← upperBeurlingDensity_def]; linarith)
      hB_cnt.isBoundedUnder_le_maxDiskCount_ratio
  have hev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < ρ n ∧
      Real.pi * ρ n ^ 2 = (n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ) ∧
      (maxDiskCount Λ (ρ n) : ℝ) / (Real.pi * ρ n ^ 2) < 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hρ_top.eventually_gt_atTop (0 : ℝ), hρ,
      hρ_top.eventually hev_max] with n hn1 hρp ⟨_, hρeq⟩ hmax using ⟨hn1, hρp, hρeq, hmax⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev_n
  refine isUniformInterpolatingRieszFamily_iff.mpr ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hρ_pos, hρ_eq, hmax_n⟩ := hn₀ n hn
  have hA4_le : A / 4 ≤ (Real.sqrt B + Real.sqrt A / 2) ^ 2 :=
    (show A / 4 = (Real.sqrt A / 2) ^ 2 by rw [div_pow, Real.sq_sqrt hA.le]; norm_num).trans_le
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_nonneg B]) 2)
  refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨by positivity, hA4_le, fun s c ↦ ?_⟩
  have hfin_n : (Λ ∩ closedBall (0 : ℂ) (ρ n)).Finite := hB_cnt.finite_inter_closedBall 0 (ρ n)
  have hscard_le : (s.card : ℝ) ≤ 2 * (n : ℝ) := by
    have hpi_le_n : Real.pi * ρ n ^ 2 ≤ (n : ℝ) := by
      have : 0 ≤ Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ) :=
        mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hτ_pos.le)
      linarith
    have hcard_le : (s.card : ℝ) ≤ (maxDiskCount Λ (ρ n) : ℝ) := by
      have hsub : s.image Subtype.val ⊆ hfin_n.toFinset := fun z hz ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact hfin_n.mem_toFinset.mpr x.2
      have h1 : s.card ≤ (Λ ∩ closedBall (0 : ℂ) (ρ n)).ncard := by
        rw [Set.ncard_eq_toFinset_card _ hfin_n,
          ← Finset.card_image_of_injective s Subtype.val_injective]
        exact Finset.card_le_card hsub
      exact Nat.cast_le.mpr (h1.trans (ncard_le_maxDiskCount hB_cnt hρ_pos 0))
    linarith [(div_lt_iff₀ (by positivity : 0 < Real.pi * ρ n ^ 2)).mp hmax_n]
  set S : ℝ := ∑ x ∈ s, ‖c x‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set u : BargmannFockSpace Real.pi := ∑ x ∈ s, c x • fockNormKernel Real.pi (x : ℂ)
  set v : BargmannFockSpace Real.pi :=
    ∑ x ∈ s, c x • (RKHS.normKerFun (fockPolySubspace n) (x : ℂ) : BargmannFockSpace Real.pi)
  have hv_norm : ‖∑ x ∈ s, c x • RKHS.normKerFun (fockPolySubspace n) (x : ℂ)‖ = ‖v‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sum]
    exact congrArg norm (Finset.sum_congr rfl fun _ _ ↦ Submodule.coe_smul_of_tower _ _)
  let emb : ↥(Λ ∩ closedBall (0 : ℂ) (ρ n)) ↪ ↥Λ :=
    ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥Λ → ℂ) h)⟩
  let c' : ↥Λ → ℂ := fun y ↦
    if hy : (y : ℂ) ∈ closedBall (0 : ℂ) (ρ n) then c ⟨y.1, y.2, hy⟩ else 0
  have hc'_emb : ∀ x : ↥(Λ ∩ closedBall (0 : ℂ) (ρ n)), c' (emb x) = c x :=
    fun x ↦ dite_eq_left x.2.2
  have hu_bounds : A * S ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ B * S := by
    have hriesz := (InnerProductSpace.isRieszSequence_iff_finset.mp hr).2.2 (s.map emb) c'
    have hsum1 : ∑ y ∈ s.map emb, ‖c' y‖ ^ 2 = S := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hc'_emb x]
    have hsum2 : ∑ y ∈ s.map emb, c' y • fockNormKernel Real.pi (y : ℂ) = u := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hc'_emb x]; rfl
    rwa [hsum1, hsum2] at hriesz
  have hdiff_sq : ‖u - v‖ ^ 2 ≤ (A / 4) * S :=
    norm_sum_fockNormKernel_sub_coe_normKerFun_sq_le hn1 hτ_pos hexp_τ hρ_eq s hscard_le c
  have hu_low : Real.sqrt A * Real.sqrt S ≤ ‖u‖ :=
    (Real.sqrt_le_sqrt hu_bounds.1).trans_eq (Real.sqrt_sq (norm_nonneg u)) |>.trans_eq'
      (Real.sqrt_mul hA.le S)
  have hu_upp : ‖u‖ ≤ Real.sqrt B * Real.sqrt S := by
    rw [← Real.sqrt_mul hB.le, ← Real.sqrt_sq (norm_nonneg u)]; exact Real.sqrt_le_sqrt hu_bounds.2
  have hdiff_lin : ‖u - v‖ ≤ (Real.sqrt A / 2) * Real.sqrt S :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hdiff_sq.trans_eq (by
      rw [mul_pow, div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hS_nn]; norm_num))
  rw [hv_norm]
  refine ⟨?_, ?_⟩
  · have htri : ‖u‖ - ‖u - v‖ ≤ ‖v‖ := by simpa [sub_sub_cancel] using norm_sub_norm_le u (u - v)
    have hsq := pow_le_pow_left₀ (by positivity)
      (by linarith : (Real.sqrt A / 2) * Real.sqrt S ≤ ‖v‖) 2
    rwa [mul_pow, div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hS_nn,
      show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  · have htri : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by simpa [sub_sub_cancel] using norm_sub_le u (u - v)
    have hsq := pow_le_pow_left₀ (norm_nonneg v)
      (by linarith : ‖v‖ ≤ (Real.sqrt B + Real.sqrt A / 2) * Real.sqrt S) 2
    rwa [mul_pow, Real.sq_sqrt hS_nn] at hsq

/-- Specialization of `exists_tau_isUniformInterpolatingRieszFamily_of_isInterpolatingSet` to the
explicit square-root radius `ρ n = √((n - √n * (√(2 * log n) + τ)) / π)`. -/
theorem exists_tau_isUniformInterpolatingRieszFamily_sqrt_of_isInterpolatingSet
    {Λ : Set ℂ} {M : ℝ} (hI : RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λ M) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∃ τ₀ > 0, ∀ τ ≥ τ₀,
      IsUniformInterpolatingRieszFamily
        (fun n ↦ Λ ∩ Metric.closedBall (0 : ℂ)
          (Real.sqrt (((n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ)) / Real.pi)))
        (A / 4) ((Real.sqrt B + Real.sqrt A / 2) ^ 2) := by
  obtain ⟨A, B, hA, hAB, τ₀, hτ₀, hmain⟩ :=
    exists_tau_isUniformInterpolatingRieszFamily_of_isInterpolatingSet hI
  exact ⟨A, B, hA, hAB, τ₀, hτ₀, fun τ hτ ↦ hmain τ hτ _ (eventually_canonical_radius_spec τ)⟩

/-- Uniform interpolating family from a Fock interpolating set: if `Λ ⊆ ℂ` is an interpolating
set for `BargmannFockSpace Real.pi`, then there exist `M' > 0` and `τ₀ > 0` such that for every
`τ ≥ τ₀` and radius sequence `ρ` eventually satisfying `0 ≤ ρ n` and
`π * ρ n ^ 2 = n - √n * (√(2 * log n) + τ)`, the truncations `Λ ∩ Metric.closedBall 0 (ρ n)` form
a uniform `M'`-interpolating family. -/
theorem exists_tau_isUniformInterpolatingFamily_of_isInterpolatingSet
    {Λ : Set ℂ} {M : ℝ} (hI : RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λ M) :
    ∃ M' > 0, ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∀ ρ : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 ≤ ρ n ∧
        Real.pi * ρ n ^ 2 = (n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ)) →
      IsUniformInterpolatingFamily (fun n ↦ Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)) M' := by
  obtain ⟨A, _, hA, _, τ₀, hτ₀, hmain⟩ :=
    exists_tau_isUniformInterpolatingRieszFamily_of_isInterpolatingSet hI
  exact ⟨(Real.sqrt (A / 4))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)), τ₀, hτ₀,
    fun τ hτ ρ hρ ↦ (hmain τ hτ ρ hρ).isUniformInterpolatingFamily⟩

/-- Specialization of `exists_tau_isUniformInterpolatingFamily_of_isInterpolatingSet` to the
explicit square-root radius `ρ n = √((n - √n * (√(2 * log n) + τ)) / π)`. -/
theorem exists_tau_isUniformInterpolatingFamily_sqrt_of_isInterpolatingSet
    {Λ : Set ℂ} {M : ℝ} (hI : RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λ M) :
    ∃ M' > 0, ∃ τ₀ > 0, ∀ τ ≥ τ₀,
      IsUniformInterpolatingFamily
        (fun n ↦ Λ ∩ Metric.closedBall (0 : ℂ)
          (Real.sqrt (((n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ)) / Real.pi)))
        M' := by
  obtain ⟨M', hM', τ₀, hτ₀, hmain⟩ :=
    exists_tau_isUniformInterpolatingFamily_of_isInterpolatingSet hI
  exact ⟨M', hM', τ₀, hτ₀, fun τ hτ ↦ hmain τ hτ _ (eventually_canonical_radius_spec τ)⟩

/-- For every `ε > 0`, there exists a uniform interpolating Riesz family `(Λ n)` for
`fockPolySubspace n` whose sets are all finite and satisfy `(1 - ε) * (n + 1) ≤ (Λ n).ncard` for
every `n : ℕ`. -/
theorem exists_isUniformInterpolatingRieszFamily_ncard_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (Λ : ℕ → Set ℂ) (A B : ℝ),
      IsUniformInterpolatingRieszFamily Λ A B ∧
      ∀ n : ℕ, (Λ n).Finite ∧ (1 - ε) * ((n : ℝ) + 1) ≤ ((Λ n).ncard : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · exact ⟨fun _ ↦ {(0 : ℂ)}, 1, 1, isUniformInterpolatingRieszFamily_singleton_zero, fun n ↦
      ⟨Set.finite_singleton 0,
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (Nat.cast_nonneg _)⟩⟩
  push Not at hε1
  let d : ℝ := 1 - ε / 2
  have hd_lt : d < Real.pi / Real.pi := by rw [div_self Real.pi_pos.ne']; dsimp only [d]; linarith
  obtain ⟨Γ, _, hUD, hlow, _, ⟨M, hI⟩⟩ :=
    exists_uniformlyDiscrete_isInterpolatingSet_bargmannFock_of_lt_density (α := Real.pi)
      (by dsimp only [d]; linarith) hd_lt
  have hB_cnt : HasBoundedDiskCounts Γ := hUD.hasBoundedDiskCounts
  obtain ⟨A, B, _, _, τ₀, _, hmain⟩ :=
    exists_tau_isUniformInterpolatingRieszFamily_sqrt_of_isInterpolatingSet hI
  let ρ : ℕ → ℝ := fun n ↦
    Real.sqrt (((n : ℝ) - Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ₀)) / Real.pi)
  let Λ₀ : ℕ → Set ℂ := fun n ↦ Γ ∩ Metric.closedBall (0 : ℂ) (ρ n)
  let d' : ℝ := 1 - 3 * ε / 4
  have hd'_lt : d' < lowerBeurlingDensity Γ := by rw [hlow]; dsimp only [d, d']; linarith
  have hev_min : ∀ᶠ r : ℝ in atTop, d' < (minDiskCount Γ r : ℝ) / (Real.pi * r ^ 2) :=
    eventually_lt_of_lt_liminf (by rwa [← lowerBeurlingDensity_def])
      (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio Γ)
  have hρ_spec := eventually_canonical_radius_spec τ₀
  have hρ_top := tendsto_radius_atTop hρ_spec
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (show ∀ᶠ n : ℕ in atTop,
      (Λ₀ n).Finite ∧ (1 - ε) * ((n : ℝ) + 1) ≤ ((Λ₀ n).ncard : ℝ) from by
    filter_upwards [hρ_top.eventually_gt_atTop (0 : ℝ), hρ_spec, hρ_top.eventually hev_min,
      eventually_sqrt_mul_sqrt_two_log_add_le τ₀ (show (0 : ℝ) < ε / 8 by positivity),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8 / ε)] with
      n hρ_pos ⟨_, hρ_eq⟩ hmin hlog_n hn_ge
    refine ⟨hB_cnt.finite_inter_closedBall 0 (ρ n), ?_⟩
    have h1 := (lt_div_iff₀ (by positivity : 0 < Real.pi * ρ n ^ 2)).mp hmin
    have h2 : (minDiskCount Γ (ρ n) : ℝ) ≤ ((Λ₀ n).ncard : ℝ) :=
      Nat.cast_le.mpr (minDiskCount_le_ncard Γ (ρ n) 0)
    have h3 : (1 - ε) ≤ (ε / 8) * (n : ℝ) := by linarith [(div_le_iff₀ hε).mp hn_ge]
    have h4 : d' * (Real.sqrt n * (Real.sqrt (2 * Real.log n) + τ₀)) ≤ (ε / 8) * (n : ℝ) :=
      (mul_le_mul (by dsimp only [d']; linarith) hlog_n (by positivity) zero_le_one).trans_eq
        (one_mul _)
    exact (show (1 - ε) * ((n : ℝ) + 1) ≤ d' * (Real.pi * ρ n ^ 2) by
      rw [hρ_eq, mul_sub]; dsimp only [d'] at h4 ⊢; linarith).trans (h1.le.trans h2))
  let Λ : ℕ → Set ℂ := fun n ↦
    if n < n₁ then (Nat.cast : ℕ → ℂ) '' ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) else Λ₀ n
  refine ⟨Λ, A / 4, (Real.sqrt B + Real.sqrt A / 2) ^ 2, ?_, fun n ↦ ?_⟩
  · obtain ⟨n₂, hn₂⟩ := isUniformInterpolatingRieszFamily_iff.mp (hmain τ₀ le_rfl)
    refine isUniformInterpolatingRieszFamily_iff.mpr ⟨max n₁ n₂, fun n hn ↦ ?_⟩
    have hnot : ¬ n < n₁ := Nat.not_lt.mpr (le_trans (le_max_left _ _) hn)
    have hΛ_eq : Λ n = Λ₀ n := by simp only [Λ, ite_eq_right hnot]
    rw [hΛ_eq]
    exact hn₂ n (le_trans (le_max_right _ _) hn)
  · by_cases hlt : n < n₁
    · simp only [Λ, ite_eq_left hlt]
      refine ⟨(Finset.finite_toSet _).image _, ?_⟩
      have hcard : (((Nat.cast : ℕ → ℂ) ''
          ((Finset.range (n + 1) : Finset ℕ) : Set ℕ)).ncard : ℝ) = (n : ℝ) + 1 := by
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
          Finset.card_range, Nat.cast_add, Nat.cast_one]
      rw [hcard]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    · simp only [Λ, ite_eq_right hlt]
      exact hn₁ n (Nat.not_lt.mp hlt)

/-- For every `ε > 0`, there exists a uniform `M`-interpolating family `(Λ n)` for
`fockPolySubspace n` whose sets are all finite and satisfy `(1 - ε) * (n + 1) ≤ (Λ n).ncard` for
every `n : ℕ`. -/
theorem exists_isUniformInterpolatingFamily_ncard_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (Λ : ℕ → Set ℂ) (M : ℝ),
      IsUniformInterpolatingFamily Λ M ∧
      ∀ n : ℕ, (Λ n).Finite ∧ (1 - ε) * ((n : ℝ) + 1) ≤ ((Λ n).ncard : ℝ) := by
  obtain ⟨Λ, A, _, hR, hcard⟩ := exists_isUniformInterpolatingRieszFamily_ncard_ge hε
  exact ⟨Λ, (Real.sqrt A)⁻¹, hR.isUniformInterpolatingFamily, hcard⟩

/-! ### 3. Kernel Convergence and Weak Limits (`mztoint` / `tmintro2(ii)`) -/

private lemma tendsto_complexUpperIncompleteGammaNat_div_atTop
    {u : ℕ → ℂ} {μ : ℂ} (hu : Tendsto u atTop (𝓝 μ))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k ↦
        complexUpperIncompleteGammaNat (φ k) ((Real.pi : ℂ) * μ * starRingEnd ℂ (u k)) /
          ((φ k).factorial : ℂ)) atTop (𝓝 1) := by
  have hdiag : Tendsto (fun k ↦
      complexUpperIncompleteGammaNat (φ k) ((Real.pi * ‖μ‖ ^ 2 : ℝ) : ℂ) /
        ((φ k).factorial : ℂ)) atTop (𝓝 1) := by
    refine ((Complex.continuous_ofReal.tendsto 1).comp
      ((tendsto_upperIncompleteGamma_div_factorial_atTop (x := Real.pi * ‖μ‖ ^ 2)
        (by positivity)).comp hφ)).congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [complexUpperIncompleteGammaNat_ofReal (φ k) (by positivity), Complex.ofReal_div,
      Complex.ofReal_natCast]
  obtain ⟨C, _, n₀, hn₀⟩ :=
    exists_norm_complexUpperIncompleteGammaNat_div_sub_le (ε := 1 / 2) (τ := 1)
      (by norm_num) zero_le_one
  have hdiff_zero : Tendsto (fun k ↦
      ‖complexUpperIncompleteGammaNat (φ k) ((Real.pi : ℂ) * μ * starRingEnd ℂ (u k)) /
          ((φ k).factorial : ℂ) -
        complexUpperIncompleteGammaNat (φ k) ((Real.pi * ‖μ‖ ^ 2 : ℝ) : ℂ) /
          ((φ k).factorial : ℂ)‖) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun k ↦ C * Real.exp (-((1 / 2 : ℝ) ^ 2 * ((φ k : ℕ) : ℝ) / 4)))
        atTop (𝓝 0) := by
      have hpos : Tendsto (fun k ↦ ((1 / 2 : ℝ) ^ 2 / 4) * ((φ k : ℕ) : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hφ)
      have h1 : Tendsto (fun k ↦ -((1 / 2 : ℝ) ^ 2 * ((φ k : ℕ) : ℝ) / 4)) atTop atBot := by
        simpa [Function.comp_def, neg_mul, mul_div_assoc, mul_comm, mul_left_comm] using
          tendsto_neg_atTop_atBot.comp hpos
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
    filter_upwards [hφ.eventually_ge_atTop n₀,
      (tendsto_natCast_atTop_atTop.comp hφ).eventually_gt_atTop (2 * (Real.pi * ‖μ‖ ^ 2)),
      (Metric.tendsto_nhds.mp hu) 1 zero_lt_one] with k hk_n0 hk_big hk_dist
    dsimp only [Function.comp_def] at hk_big
    rw [dist_eq_norm, norm_sub_rev] at hk_dist
    exact hn₀ (φ k) hk_n0 μ (u k) (by linarith) hk_dist.le
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero).add hdiag

private lemma tendsto_inner_fockNormKernel_coe_normKerFun_fockPolySubspace
    {u : ℕ → ℂ} {μ : ℂ} (hu : Tendsto u atTop (𝓝 μ))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k ↦ ⟪fockNormKernel Real.pi μ,
        (RKHS.normKerFun (fockPolySubspace (φ k)) (u k) : BargmannFockSpace Real.pi)⟫_ℂ)
      atTop (𝓝 1) := by
  have hfactor1 : Tendsto (fun k ↦
      Complex.exp ((Real.pi : ℂ) * μ * starRingEnd ℂ (u k)) /
        (((Real.exp (Real.pi / 2 * ‖μ‖ ^ 2) * Real.exp (Real.pi / 2 * ‖u k‖ ^ 2)) : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have hnum := ((by fun_prop : Continuous fun w : ℂ ↦
      Complex.exp ((Real.pi : ℂ) * μ * starRingEnd ℂ w)).tendsto μ).comp hu
    have hden := ((by fun_prop : Continuous fun w : ℂ ↦
      (((Real.exp (Real.pi / 2 * ‖μ‖ ^ 2) * Real.exp (Real.pi / 2 * ‖w‖ ^ 2)) : ℝ) :
        ℂ)).tendsto μ).comp hu
    have hne : (((Real.exp (Real.pi / 2 * ‖μ‖ ^ 2) *
        Real.exp (Real.pi / 2 * ‖μ‖ ^ 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have hlim_eq : Complex.exp ((Real.pi : ℂ) * μ * starRingEnd ℂ μ) =
        (((Real.exp (Real.pi / 2 * ‖μ‖ ^ 2) * Real.exp (Real.pi / 2 * ‖μ‖ ^ 2)) : ℝ) : ℂ) := by
      rw [← Real.exp_add, show Real.pi / 2 * ‖μ‖ ^ 2 + Real.pi / 2 * ‖μ‖ ^ 2 = Real.pi * ‖μ‖ ^ 2
        by ring, Complex.ofReal_exp]
      congr 1; rw [mul_assoc, mul_comm μ, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
    have hdiv := hnum.div hden hne
    rw [hlim_eq, div_self hne] at hdiv; exact hdiv
  have hfactor3 : Tendsto (fun k ↦
      ((Real.sqrt (Real.upperIncompleteGamma (φ k + 1 : ℕ) (Real.pi * ‖u k‖ ^ 2) /
          ((φ k).factorial : ℝ)) : ℝ) : ℂ)) atTop (𝓝 1) := by
    let R : ℝ := Real.pi * (‖μ‖ + 1) ^ 2
    have hmem : ∀ᶠ k in atTop, Real.pi * ‖u k‖ ^ 2 ∈ Set.Icc 0 R := by
      filter_upwards [(Metric.tendsto_nhds.mp hu) 1 zero_lt_one] with k hk
      have h1 : ‖u k - μ‖ < 1 := by simpa [dist_eq_norm] using hk
      exact ⟨by positivity, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (by linarith [norm_sub_norm_le (u k) μ]) 2) Real.pi_pos.le⟩
    have hgamma_real : Tendsto (fun k ↦
        Real.upperIncompleteGamma (φ k + 1 : ℕ) (Real.pi * ‖u k‖ ^ 2) / ((φ k).factorial : ℝ))
        atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((hφ.eventually (Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_upperIncompleteGamma_div_factorial R) ε hε)).and hmem)
      exact ⟨N, fun k hk ↦ by rw [dist_comm]; exact (hN k hk).1 _ (hN k hk).2⟩
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hgamma_real
    rw [Real.sqrt_one] at hsqrt
    have hcomp := (Complex.continuous_ofReal.tendsto 1).comp hsqrt
    rwa [Complex.ofReal_one] at hcomp
  have hcomb := (hfactor1.mul (tendsto_complexUpperIncompleteGammaNat_div_atTop hu hφ)).div
    hfactor3 one_ne_zero
  rw [mul_one, div_one] at hcomb
  refine hcomb.congr fun k ↦ ?_
  dsimp only [Pi.div_apply, Pi.mul_apply]
  rw [inner_fockNormKernel_coe_normKerFun_fockPolySubspace,
    fockPolyKernelVal_eq_exp_mul_complexUpperIncompleteGammaNat]
  have hker_eq : ‖RKHS.scalarKer (fockPolySubspace (φ k)) (u k)‖ =
      Real.exp (Real.pi / 2 * ‖u k‖ ^ 2) *
        Real.sqrt (Real.upperIncompleteGamma (φ k + 1 : ℕ) (Real.pi * ‖u k‖ ^ 2) /
          ((φ k).factorial : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      norm_scalarKer_fockPolySubspace_sq_eq_exp_mul_upperIncompleteGamma_div,
      Real.sqrt_mul (Real.exp_pos _).le,
      show Real.pi * ‖u k‖ ^ 2 = (Real.pi / 2 * ‖u k‖ ^ 2) + (Real.pi / 2 * ‖u k‖ ^ 2) by ring,
      Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [hker_eq, Complex.ofReal_mul, Complex.ofReal_mul]
  have hs : ((Real.sqrt (Real.upperIncompleteGamma (φ k + 1 : ℕ) (Real.pi * ‖u k‖ ^ 2) /
      ((φ k).factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
    have hnz := norm_ne_zero_iff.mpr (scalarKer_fockPolySubspace_ne_zero (φ k) (u k))
    rw [hker_eq, Complex.ofReal_eq_zero.mp h0, mul_zero] at hnz; exact hnz rfl
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne', hs]

/-- Strong `BargmannFockSpace Real.pi` convergence of normalized polynomial reproducing kernels:
if `u k → μ` in `ℂ` and `φ k → ∞` in `ℕ`, then
`‖fockNormKernel Real.pi μ - RKHS.normKerFun (fockPolySubspace (φ k)) (u k)‖ → 0`. -/
theorem tendsto_norm_fockNormKernel_sub_normKerFun_fockPolySubspace
    {u : ℕ → ℂ} {μ : ℂ} (hu : Tendsto u atTop (𝓝 μ))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k ↦ ‖fockNormKernel Real.pi μ -
        (RKHS.normKerFun (fockPolySubspace (φ k)) (u k) : BargmannFockSpace Real.pi)‖)
      atTop (𝓝 0) := by
  have hre : Tendsto (fun k ↦ RCLike.re ⟪fockNormKernel Real.pi μ,
      (RKHS.normKerFun (fockPolySubspace (φ k)) (u k) : BargmannFockSpace Real.pi)⟫_ℂ)
      atTop (𝓝 1) :=
    (Complex.continuous_re.tendsto 1).comp
      (tendsto_inner_fockNormKernel_coe_normKerFun_fockPolySubspace hu hφ)
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hre.const_mul 2)).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [show (1 : ℝ) - 2 * 1 + 1 = 0 by norm_num] at h2
  have hsq_tend : Tendsto (fun k ↦ ‖fockNormKernel Real.pi μ -
      (RKHS.normKerFun (fockPolySubspace (φ k)) (u k) : BargmannFockSpace Real.pi)‖ ^ 2)
      atTop (𝓝 0) := h2.congr fun k ↦ by
    rw [norm_sub_sq (𝕜 := ℂ), norm_fockNormKernel μ, (Submodule.norm_coe _).trans
      (RKHS.norm_normKerFun (scalarKer_fockPolySubspace_ne_zero _ _)), one_pow]
  have hnorm_tend := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  rw [Real.sqrt_zero] at hnorm_tend
  exact hnorm_tend.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

private lemma lower_riesz_bound_of_isUniformInterpolatingFamily_of_isWeakLimit
    {Λseq : ℕ → Set ℂ} {M : ℝ} (hU : IsUniformInterpolatingFamily Λseq M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Λ : Set ℂ} (hw : IsWeakLimit (Λseq ∘ φ) Λ)
    {F : Finset ℂ} (hF : (F : Set ℂ) ⊆ Λ) (a : F → ℂ) :
    M⁻¹ ^ 2 * ∑ x : F, ‖a x‖ ^ 2 ≤ ‖∑ x : F, a x • fockNormKernel Real.pi (x : ℂ)‖ ^ 2 := by
  classical
  obtain ⟨n₀, hn₀⟩ := isUniformInterpolatingFamily_iff.mp hU
  obtain ⟨u, hu_ev, hu_lim⟩ := hw.exists_tendsto_injective_on_finset F hF
  have hvec : ∀ x : F, Tendsto (fun k ↦
      a x • (RKHS.normKerFun (fockPolySubspace (φ k)) (u x k) : BargmannFockSpace Real.pi))
      atTop (𝓝 (a x • fockNormKernel Real.pi (x : ℂ))) := fun x ↦
    (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      (tendsto_norm_fockNormKernel_sub_normKerFun_fockPolySubspace (hu_lim x)
        hφ.tendsto_atTop).congr fun _ ↦ norm_sub_rev _ _).const_smul (a x)
  have hsum_tend : Tendsto (fun k ↦
      ‖∑ x : F, a x •
        (RKHS.normKerFun (fockPolySubspace (φ k)) (u x k) : BargmannFockSpace Real.pi)‖ ^ 2)
      atTop (𝓝 (‖∑ x : F, a x • fockNormKernel Real.pi (x : ℂ)‖ ^ 2)) :=
    ((tendsto_finsetSum Finset.univ fun x _ ↦ hvec x).norm).pow 2
  refine ge_of_tendsto hsum_tend ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop n₀, hu_ev] with k hk_n0 ⟨hmem_k, hinj_k⟩
  let Fk : Finset ℂ := Finset.univ.image (fun x : F ↦ u x k)
  have hFk_sub : (Fk : Set ℂ) ⊆ Λseq (φ k) := fun z hz ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact hmem_k x
  let fMap : F → Fk := fun x ↦ ⟨u x k, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let e : F ≃ Fk := Equiv.ofBijective fMap
    ⟨fun _ _ h ↦ hinj_k (congrArg (Subtype.val : Fk → ℂ) h), fun y ↦ by
      obtain ⟨x, _, hxu⟩ := Finset.mem_image.mp y.2; exact ⟨x, Subtype.ext hxu⟩⟩
  have hlow := lower_riesz_bound_of_isInterpolatingSet_fockPolySubspace
    (hn₀ (φ k) hk_n0) hFk_sub (fun y : Fk ↦ a (e.symm y))
  have hsum_a : ∑ y : Fk, ‖a (e.symm y)‖ ^ 2 = ∑ x : F, ‖a x‖ ^ 2 :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hsum_v : ‖∑ y : Fk, a (e.symm y) • RKHS.normKerFun (fockPolySubspace (φ k)) (y : ℂ)‖ =
      ‖∑ x : F, a x •
        (RKHS.normKerFun (fockPolySubspace (φ k)) (u x k) : BargmannFockSpace Real.pi)‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sum]
    refine congrArg norm ?_
    calc ∑ y : Fk, ((a (e.symm y) • RKHS.normKerFun (fockPolySubspace (φ k)) (y : ℂ) :
            fockPolySubspace (φ k)) : BargmannFockSpace Real.pi)
        = ∑ x : F, ((a x • RKHS.normKerFun (fockPolySubspace (φ k)) (u x k) :
            fockPolySubspace (φ k)) : BargmannFockSpace Real.pi) :=
          Fintype.sum_equiv e.symm _ _ fun y ↦ by
            rw [show u (e.symm y) k = (y : ℂ) from congrArg (Subtype.val : Fk → ℂ)
              (e.apply_symm_apply y)]
      _ = ∑ x : F, a x •
            (RKHS.normKerFun (fockPolySubspace (φ k)) (u x k) : BargmannFockSpace Real.pi) :=
          Finset.sum_congr rfl fun _ _ ↦ Submodule.coe_smul_of_tower _ _
  rwa [hsum_a, hsum_v] at hlow

private lemma exp_neg_pi_mul_norm_sub_sq_le_of_lower_riesz {Λ : Set ℂ} {M : ℝ} (hM : 0 < M)
    (hlow : ∀ (F : Finset ℂ), (F : Set ℂ) ⊆ Λ → ∀ a : F → ℂ,
      M⁻¹ ^ 2 * ∑ x : F, ‖a x‖ ^ 2 ≤ ‖∑ x : F, a x • fockNormKernel Real.pi (x : ℂ)‖ ^ 2)
    {x y : ℂ} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    Real.exp (-Real.pi * ‖x - y‖ ^ 2) ≤ 1 - M⁻¹ ^ 2 := by
  classical
  let F : Finset ℂ := {x, y}
  have hF : (F : Set ℂ) ⊆ Λ := fun z hz ↦
    (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim (· ▸ hx) fun h ↦
      (Finset.mem_singleton.mp h) ▸ hy
  set vx : BargmannFockSpace Real.pi := fockNormKernel Real.pi x
  set vy : BargmannFockSpace Real.pi := fockNormKernel Real.pi y
  set z : ℂ := ⟪vy, vx⟫_ℂ
  let a : F → ℂ := fun t ↦ if (t : ℂ) = x then 1 else -z
  let fx : F := ⟨x, Finset.mem_insert_self x {y}⟩
  let fy : F := ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
  have hfxy : fx ≠ fy := fun h ↦ hxy (congrArg (Subtype.val : F → ℂ) h)
  have huniv : (Finset.univ : Finset F) = {fx, fy} := by
    ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Finset.mem_insert.mp t.2).imp Subtype.ext fun h ↦ Subtype.ext (Finset.mem_singleton.mp h)
  have ha_sum : ∑ t : F, ‖a t‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
    rw [huniv, Finset.sum_pair hfxy]; simp [a, fx, fy, hxy.symm]
  have hv_sum : ∑ t : F, a t • fockNormKernel Real.pi (t : ℂ) = vx - z • vy := by
    rw [huniv, Finset.sum_pair hfxy]; simp [a, fx, fy, vx, vy, hxy.symm, sub_eq_add_neg]
  have hnorm_res : ‖vx - z • vy‖ ^ 2 = 1 - ‖⟪vx, vy⟫_ℂ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_fockNormKernel x, norm_smul, norm_fockNormKernel y, mul_one,
      inner_smul_right]
    have hzz : z * ⟪vx, vy⟫_ℂ = ((‖⟪vx, vy⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [z]; rw [← inner_conj_symm, Complex.conj_mul', Complex.ofReal_pow]
    rw [hzz, RCLike.re_eq_complex_re, Complex.ofReal_re, norm_inner_symm vy vx]; ring
  have hineq := hlow F hF a
  rw [ha_sum, hv_sum, hnorm_res, show ‖⟪vx, vy⟫_ℂ‖ ^ 2 = Real.exp (-Real.pi * ‖x - y‖ ^ 2) by
    dsimp only [vx, vy]; rw [norm_inner_fockNormKernel, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1; ring] at hineq
  have h1 : M⁻¹ ^ 2 ≤ M⁻¹ ^ 2 * (1 + ‖z‖ ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖z‖])
  linarith

/-- Subsequential weak limits of uniform interpolating families are Fock interpolating sets:
every subsequential weak limit `Λ` of a uniform `M`-interpolating family `(Λseq n)` for
`fockPolySubspace n` is an `M`-interpolating set for `BargmannFockSpace Real.pi`. -/
theorem isInterpolatingSet_of_isUniformInterpolatingFamily_of_isSubseqWeakLimit
    {Λseq : ℕ → Set ℂ} {M : ℝ} (hU : IsUniformInterpolatingFamily Λseq M)
    {Λ : Set ℂ} (hw : IsSubseqWeakLimit Λseq Λ) :
    RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λ M := by
  classical
  obtain ⟨n₀, hn₀⟩ := isUniformInterpolatingFamily_iff.mp hU
  have hM : 0 < M := (RKHS.isInterpolatingSet_iff.mp (hn₀ n₀ le_rfl)).1
  obtain ⟨φ, hφ, hweak⟩ := isSubseqWeakLimit_iff.mp hw
  have hlow : ∀ (F : Finset ℂ), (F : Set ℂ) ⊆ Λ → ∀ a : F → ℂ,
      M⁻¹ ^ 2 * ∑ x : F, ‖a x‖ ^ 2 ≤ ‖∑ x : F, a x • fockNormKernel Real.pi (x : ℂ)‖ ^ 2 :=
    fun F hF a ↦ lower_riesz_bound_of_isUniformInterpolatingFamily_of_isWeakLimit hU hφ hweak hF a
  have hUD : Metric.IsUniformlyDiscrete Λ := by
    by_cases hsub : Λ.Subsingleton
    · exact Metric.IsUniformlyDiscrete.of_subsingleton hsub
    · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Set.not_subsingleton_iff.mp hsub
      have h1m_pos : 0 < 1 - M⁻¹ ^ 2 := lt_of_lt_of_le (Real.exp_pos _)
        (exp_neg_pi_mul_norm_sub_sq_le_of_lower_riesz hM hlow hx₀ hy₀ hxy₀)
      have hlog_neg : Real.log (1 - M⁻¹ ^ 2) < 0 :=
        Real.log_neg h1m_pos (by linarith [show 0 < M⁻¹ ^ 2 by positivity])
      refine Metric.isUniformlyDiscrete_iff.mpr
        ⟨Real.sqrt ((-Real.log (1 - M⁻¹ ^ 2)) / Real.pi),
          Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hlog_neg) Real.pi_pos),
          fun x hx y hy hxy ↦ ?_⟩
      have hlog_le := Real.log_le_log (Real.exp_pos _)
        (exp_neg_pi_mul_norm_sub_sq_le_of_lower_riesz hM hlow hx hy hxy)
      rw [Real.log_exp] at hlog_le
      rw [dist_eq_norm]
      exact (Real.sqrt_le_sqrt ((div_le_iff₀ Real.pi_pos).mpr (by linarith))).trans_eq
        (Real.sqrt_sq (norm_nonneg _))
  obtain ⟨B₀, hB₀⟩ := ((isBesselFamily_fockNormKernel_tfae (α := Real.pi) Λ).out 3 1).mp
    hUD.hasBoundedDiskCounts
  let B : ℝ := max B₀ (M⁻¹ ^ 2)
  have hB : InnerProductSpace.IsBesselFamily ℂ (fun x : Λ ↦ fockNormKernel Real.pi x) B :=
    hB₀.mono (le_max_left _ _)
  have hMB : M⁻¹ ^ 2 ≤ B := le_max_right _ _
  have hr : InnerProductSpace.IsRieszSequence ℂ (fun x : Λ ↦ fockNormKernel Real.pi x)
      (M⁻¹ ^ 2) B := by
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨by positivity, hMB, fun s c ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · let F : Finset ℂ := s.image Subtype.val
      have hF : (F : Set ℂ) ⊆ Λ := fun z hz ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact x.2
      have hlowF := hlow F hF (fun y : F ↦ c ⟨y.1, hF y.2⟩)
      have hbij : ∀ {E : Type} [AddCommMonoid E] (g : Λ → E),
          ∑ y : F, g ⟨y.1, hF y.2⟩ = ∑ x ∈ s, g x := fun g ↦
        Finset.sum_bij (fun y _ ↦ (⟨y.1, hF y.2⟩ : Λ)) (fun y _ ↦ by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
          exact (Subtype.ext hxy : x = ⟨y.1, hF y.2⟩) ▸ hx)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Λ → ℂ) h))
          (fun x hx ↦ ⟨⟨x.1, Finset.mem_image_of_mem _ hx⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          fun _ _ ↦ rfl
      rwa [hbij (fun x ↦ ‖c x‖ ^ 2), hbij (fun x ↦ c x • fockNormKernel Real.pi (x : ℂ))] at hlowF
    · let v : lp (fun _ : Λ ↦ ℂ) 2 := ∑ x ∈ s, lp.single 2 x (c x)
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have hv_norm : ‖v‖ ^ 2 = ∑ x ∈ s, ‖c x‖ ^ 2 := by
        have hn := lp.norm_sum_single (E := fun _ : Λ ↦ ℂ) (p := 2) (by rw [h2]; positivity) c s
        rw [h2] at hn; simp_rw [Real.rpow_two] at hn; exact hn
      rw [← hB.synthesisCLM_sum_single s c, ← hv_norm]
      calc ‖hB.synthesisCLM v‖ ^ 2
          ≤ (‖hB.synthesisCLM‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hB.synthesisCLM.le_opNorm v) 2
        _ ≤ (Real.sqrt B * ‖v‖) ^ 2 := by gcongr; exact hB.norm_synthesisCLM_le
        _ = B * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.nonneg]
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace Real.pi) (x : ℂ)) =
      fun x : Λ ↦ fockNormKernel Real.pi x := funext fun x ↦ normKerFun_bargmannFockSpace Real.pi x
  exact (RKHS.isInterpolatingSet_iff_isRieszSequence
    (fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero Real.pi z) (by rwa [hfun]) hM hMB).mpr
    (by rwa [hfun])

/-- Weak limits of uniform interpolating families are Fock interpolating sets: every weak limit
`Λ` of a uniform `M`-interpolating family `(Λseq n)` for `fockPolySubspace n` is an
`M`-interpolating set for `BargmannFockSpace Real.pi`. -/
theorem isInterpolatingSet_of_isUniformInterpolatingFamily_of_isWeakLimit
    {Λseq : ℕ → Set ℂ} {M : ℝ} (hU : IsUniformInterpolatingFamily Λseq M)
    {Λ : Set ℂ} (hw : IsWeakLimit Λseq Λ) :
    RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λ M :=
  isInterpolatingSet_of_isUniformInterpolatingFamily_of_isSubseqWeakLimit hU hw.isSubseqWeakLimit

/-- Subsequential weak limits of uniform interpolating Riesz families: every subsequential weak
limit `Λ` of a uniform `(A, B)`-interpolating Riesz family `(Λseq n)` for `fockPolySubspace n` is
a `(√A)⁻¹`-interpolating set for `BargmannFockSpace Real.pi`. -/
theorem isInterpolatingSet_of_isUniformInterpolatingRieszFamily_of_isSubseqWeakLimit
    {Λseq : ℕ → Set ℂ} {A B : ℝ} (hU : IsUniformInterpolatingRieszFamily Λseq A B)
    {Λ : Set ℂ} (hw : IsSubseqWeakLimit Λseq Λ) :
    RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λ (Real.sqrt A)⁻¹ :=
  isInterpolatingSet_of_isUniformInterpolatingFamily_of_isSubseqWeakLimit
    hU.isUniformInterpolatingFamily hw

/-- Weak limits of uniform interpolating Riesz families: every weak limit `Λ` of a uniform
`(A, B)`-interpolating Riesz family `(Λseq n)` for `fockPolySubspace n` is a `(√A)⁻¹`-interpolating
set for `BargmannFockSpace Real.pi`. -/
theorem isInterpolatingSet_of_isUniformInterpolatingRieszFamily_of_isWeakLimit
    {Λseq : ℕ → Set ℂ} {A B : ℝ} (hU : IsUniformInterpolatingRieszFamily Λseq A B)
    {Λ : Set ℂ} (hw : IsWeakLimit Λseq Λ) :
    RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λ (Real.sqrt A)⁻¹ :=
  isInterpolatingSet_of_isUniformInterpolatingFamily_of_isWeakLimit
    hU.isUniformInterpolatingFamily hw

end Papers.arxiv_2109_11825
