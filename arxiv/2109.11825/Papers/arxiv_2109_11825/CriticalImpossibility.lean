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

public import Papers.arxiv_2109_11825.SamplingToMZ
public import Papers.arxiv_2109_11825.WeakLimit

import PaperLib.Analysis.SeipSamplingInterpolation.CriticalDensity
import PaperLib.Analysis.SeipSamplingInterpolation.SeipWallstenNecessity
import Papers.arxiv_2109_11825.MZToSampling
import Papers.arxiv_2109_11825.UniformInterpolation

/-!
# Impossibility of Critically Sized Marcinkiewicz–Zygmund Families

This module formalizes the final Proposition of Section 6 of Karlheinz Gröchenig and Joaquim
Ortega-Cerdà (*Marcinkiewicz-Zygmund Inequalities for Polynomials in Fock Space*,
`arXiv:2109.11825`) in `namespace Papers.arxiv_2109_11825`, showing that no
Marcinkiewicz–Zygmund family `(Λ n)` for `fockPolySubspace n` can satisfy `#(Λ n) = n + 1` (even
eventually):

1. **Seip's impossibility theorem (`[seip92, Lemma 6.2]`)**: no planar set `Λ ⊆ ℂ` can be
   simultaneously sampling and interpolating for `BargmannFockSpace α` (`α > 0`), and equivalently
   no family `(fockNormKernel α x)_{x ∈ Λ}` is a Riesz basis of `BargmannFockSpace α`.
2. **Finite-dimensional `(n + 1)`-point sampling–interpolation duality**: any `(A, B)`-sampling
   set `S` for `fockPolySubspace n` of minimal cardinality `S.ncard = n + 1` is automatically a
   `(√A)⁻¹`-interpolating set for `fockPolySubspace n`, and its normalized reproducing kernels form
   an `(A, B)`-Riesz sequence.
3. **Weak compactness of Marcinkiewicz–Zygmund families**: every Marcinkiewicz–Zygmund family
   admits a subsequential weak limit via the local closed-disk count bound of Lemma `distr` (ii)
   and diagonal extraction.
4. **Impossibility of critical-cardinality Marcinkiewicz–Zygmund families and fixed-degree
   sharpness**: no Marcinkiewicz–Zygmund family can eventually satisfy `(Λ n).ncard = n + 1`,
   contrasted with the fixed-degree witness `{(0 : ℂ)}` in `fockPolySubspace 0`.

## Main declarations

Inside `namespace Papers.arxiv_2109_11825`:

- `no_sampling_and_interpolating_bargmannFock`, `no_isRieszBasis_fockNormKernel`
- `isInterpolatingSet_of_isSamplingSet_of_ncard_eq_succ`,
  `isRieszSequence_normKerFun_of_isSamplingSet_of_ncard_eq_succ`
- `exists_isSubseqWeakLimit_of_isMZFamily`
- `not_isMZFamily_of_eventually_ncard_eq_succ`, `not_exists_isMZFamily_ncard_eq_succ`,
  `isSamplingSet_and_isInterpolatingSet_fockPolySubspace_zero_singleton`

## Source correspondence

From `mz-fock-final.tex` (Section 6, lines 1545–1557), inside
`namespace Papers.arxiv_2109_11825`:

- Seip's nonexistence of simultaneous sampling-and-interpolating sets (`[seip92, Lemma 6.2]`,
  lines 1555–1556): `no_sampling_and_interpolating_bargmannFock`, `no_isRieszBasis_fockNormKernel`.
- Finite-dimensional duality at critical cardinality `#Λ_n = n + 1` (lines 1550–1551):
  `isInterpolatingSet_of_isSamplingSet_of_ncard_eq_succ`,
  `isRieszSequence_normKerFun_of_isSamplingSet_of_ncard_eq_succ`.
- Existence of a subsequential weak limit of any Marcinkiewicz–Zygmund family (line 1553):
  `exists_isSubseqWeakLimit_of_isMZFamily`.
- Section 6 final Proposition (lines 1545–1557):
  `not_isMZFamily_of_eventually_ncard_eq_succ`, `not_exists_isMZFamily_ncard_eq_succ`.

## Formalization Notes

- In `mz-fock-final.tex` (lines 1550–1551), the proof states that an `(n + 1)`-point sampling set
  is interpolating "with the same constants for interpolation as for sampling"; specifically, an
  `(A, B)`-sampling set of cardinality `n + 1` has normalized kernels forming an `(A, B)`-Riesz
  sequence and hence is `(√A)⁻¹`-interpolating (matching the discrepancy noted in
  `Papers.arxiv_2109_11825.UniformInterpolation` for lines 1338–1344).
-/

public noncomputable section

namespace Papers.arxiv_2109_11825

open Complex
open Filter Metric Set InnerProductSpace
open scoped Real ComplexConjugate lp

/-! ### 1. Impossibility of Simultaneous Sampling and Interpolation in Bargmann–Fock Space -/

/-- No planar set `Λ ⊆ ℂ` is simultaneously a sampling set and an interpolating set for
`BargmannFockSpace α` (`α > 0`). -/
theorem no_sampling_and_interpolating_bargmannFock {α : ℝ} [Fact (0 < α)] (Λ : Set ℂ) :
    ¬ ((∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B) ∧
      (∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M)) := by
  rintro ⟨⟨A, B, hs⟩, ⟨M, hi⟩⟩
  have hlow : α / Real.pi < lowerBeurlingDensity Λ :=
    div_pi_lt_lowerBeurlingDensity_of_isSamplingSet_bargmannFock hs
  have hmid : lowerBeurlingDensity Λ ≤ upperBeurlingDensity Λ :=
    lowerBeurlingDensity_le_upperBeurlingDensity
      (hasBoundedDiskCounts_of_isSamplingSet_bargmannFock hs)
  have hupp : upperBeurlingDensity Λ ≤ α / Real.pi :=
    upperBeurlingDensity_le_div_pi_of_isInterpolatingSet_bargmannFock hi
  linarith

/-- For any `α > 0` and `Λ ⊆ ℂ`, the normalized reproducing kernels `(fockNormKernel α x)_{x ∈ Λ}`
never form a Riesz basis of `BargmannFockSpace α`. -/
theorem no_isRieszBasis_fockNormKernel {α : ℝ} [Fact (0 < α)] (Λ : Set ℂ) :
    ¬ ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun x : Λ ↦ fockNormKernel α x) A B :=
  fun h ↦ no_sampling_and_interpolating_bargmannFock Λ
    ((exists_isRieszBasis_fockNormKernel_iff_sampling_and_interpolating Λ).mp h)

/-! ### 2. Finite-Dimensional `(n + 1)`-Point Sampling–Interpolation Duality -/

/-- Critical-cardinality sampling implies interpolation on `fockPolySubspace n`: if `S ⊆ ℂ`
is an `(A, B)`-sampling set for `fockPolySubspace n` with `S.ncard = n + 1`, then `S` is a
`(√A)⁻¹`-interpolating set for `fockPolySubspace n`. -/
theorem isInterpolatingSet_of_isSamplingSet_of_ncard_eq_succ {n : ℕ} {S : Set ℂ} {A B : ℝ}
    (hs : RKHS.IsSamplingSet (fockPolySubspace n) S A B) (hcard : S.ncard = n + 1) :
    RKHS.IsInterpolatingSet (fockPolySubspace n) S (Real.sqrt A)⁻¹ := by
  classical
  have hfin : S.Finite := finite_of_isSamplingSet_fockPolySubspace hs
  let _ : Fintype S := hfin.fintype
  have hf : InnerProductSpace.IsHilbertFrame ℂ
      (fun x : S ↦ RKHS.normKerFun (fockPolySubspace n) x) A B :=
    (RKHS.isSamplingSet_iff_isHilbertFrame (fun x _ ↦ scalarKer_fockPolySubspace_ne_zero n x)).mp hs
  obtain ⟨hA, _, hbound⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  let ev : fockPolySubspace n →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun p x ↦ ⟪RKHS.normKerFun (fockPolySubspace n) (x : ℂ), p⟫_ℂ
      map_add' := fun p q ↦ funext fun x ↦ inner_add_right _ p q
      map_smul' := fun c p ↦ funext fun x ↦ inner_smul_right _ p c }
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun p hp ↦
    hf.eq_zero_of_forall_inner_eq_zero fun x ↦ congrFun hp x
  have hrank : Module.finrank ℂ (fockPolySubspace n) = Module.finrank ℂ (S → ℂ) := by
    rw [finrank_fockPolySubspace, Module.finrank_pi, ← Nat.card_eq_fintype_card, ← hcard]
    rfl
  have hev_surj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hev_inj
  refine RKHS.isInterpolatingSet_iff.mpr
    ⟨inv_pos.mpr (Real.sqrt_pos.mpr hA), fun x _ ↦ scalarKer_fockPolySubspace_ne_zero n x,
      fun c ↦ ?_⟩
  obtain ⟨p, hp⟩ := hev_surj (c : S → ℂ)
  have hp_eq : ∀ x : S, (p : ℂ → ℂ) x /
      (‖RKHS.scalarKer (fockPolySubspace n) (x : ℂ)‖ : ℂ) = c x := fun x ↦ by
    have hx := congrFun hp x
    dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk] at hx
    rwa [RKHS.inner_normKerFun_left, RCLike.ofReal_eq_complex_ofReal] at hx
  have hanal : hf.isBesselFamily.analysisCLM p = c := by
    ext x; rw [IsBesselFamily.analysisCLM_apply]; exact congrFun hp x
  have hsq : A * ‖p‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    rw [← hanal, hf.isBesselFamily.norm_analysisCLM_apply_sq]
    exact (hbound p).2.1
  have hnorm : ‖p‖ ≤ (Real.sqrt A)⁻¹ * ‖c‖ :=
    (sq_le_sq₀ (norm_nonneg p) (by positivity)).mp <| by
      rw [mul_pow, inv_pow, Real.sq_sqrt hA.le]
      exact (le_inv_mul_iff₀ hA).mpr hsq
  exact ⟨p, fun x ↦ by
    simpa only [RCLike.ofReal_eq_complex_ofReal] using hp_eq x, hnorm⟩

/-- Critical-cardinality sampling implies Riesz sequence on `fockPolySubspace n`: if `S ⊆ ℂ`
is an `(A, B)`-sampling set for `fockPolySubspace n` with `S.ncard = n + 1`, then its normalized
reproducing kernels `(RKHS.normKerFun (fockPolySubspace n) x)_{x ∈ S}` form an `(A, B)`-Riesz
sequence in `fockPolySubspace n`. -/
theorem isRieszSequence_normKerFun_of_isSamplingSet_of_ncard_eq_succ {n : ℕ} {S : Set ℂ} {A B : ℝ}
    (hs : RKHS.IsSamplingSet (fockPolySubspace n) S A B) (hcard : S.ncard = n + 1) :
    InnerProductSpace.IsRieszSequence ℂ
      (fun x : S ↦ RKHS.normKerFun (fockPolySubspace n) x) A B := by
  have hf : InnerProductSpace.IsHilbertFrame ℂ
      (fun x : S ↦ RKHS.normKerFun (fockPolySubspace n) x) A B :=
    (RKHS.isSamplingSet_iff_isHilbertFrame (fun x _ ↦ scalarKer_fockPolySubspace_ne_zero n x)).mp hs
  obtain ⟨hA, hAB, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  have hMinv : ((Real.sqrt A)⁻¹)⁻¹ ^ 2 = A := by rw [inv_inv, Real.sq_sqrt hA.le]
  have hr := (RKHS.isInterpolatingSet_iff_isRieszSequence
    (fun x _ ↦ scalarKer_fockPolySubspace_ne_zero n x) hf.isBesselFamily
    (inv_pos.mpr (Real.sqrt_pos.mpr hA)) (hMinv.trans_le hAB)).mp
    (isInterpolatingSet_of_isSamplingSet_of_ncard_eq_succ hs hcard)
  rwa [hMinv] at hr

/-! ### 3. Weak Compactness of Marcinkiewicz–Zygmund Families -/

/-- Weak compactness of Marcinkiewicz–Zygmund families: every `(A, B)`-Marcinkiewicz–Zygmund
family `Λ : ℕ → Set ℂ` admits a subsequential weak limit `Λlim : Set ℂ`. -/
theorem exists_isSubseqWeakLimit_of_isMZFamily {Λ : ℕ → Set ℂ} {A B : ℝ}
    (hMZ : IsMZFamily Λ A B) : ∃ Λlim : Set ℂ, IsSubseqWeakLimit Λ Λlim := by
  refine exists_isSubseqWeakLimit_of_locally_bdd_ncard fun m ↦ ?_
  let ρ : ℝ := (m + 1 : ℝ)
  have hρ : 0 < ρ := by positivity
  obtain ⟨n₀, hn₀⟩ := ncard_inter_closedBall_le_of_isMZFamily hMZ (ε := 1 / 2) (ρ := ρ)
    (by norm_num) (by norm_num) hρ
  refine ⟨⌊4 * B * Real.exp (Real.pi * ρ ^ 2)⌋₊, max n₀ ⌈2 * Real.pi * ρ ^ 2⌉₊, fun n hn ↦ ?_⟩
  let σ : ℝ := Real.sqrt ((n : ℝ) * (1 - 1 / 2) / Real.pi)
  have hσ_eq : Real.pi * σ ^ 2 = (n : ℝ) * (1 - 1 / 2) := by
    dsimp only [σ]
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by norm_num)) Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne']
  have hρ_le_σ : ρ ≤ σ := by
    have hn_ge : 2 * Real.pi * ρ ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    exact (Real.le_sqrt hρ.le (by positivity)).mpr ((le_div_iff₀ Real.pi_pos).mpr (by linarith))
  obtain ⟨hfin, hcard⟩ := hn₀ n (le_trans (le_max_left _ _) hn) σ (Real.sqrt_nonneg _) hσ_eq 0
    (Metric.closedBall_subset_closedBall hρ_le_σ)
  exact ⟨hfin, Nat.le_floor hcard⟩

/-! ### 4. Impossibility of Critical-Cardinality MZ Families and Fixed-Degree Sharpness -/

/-- No Marcinkiewicz–Zygmund family `(Λ n)` for `fockPolySubspace n` can eventually satisfy
`(Λ n).ncard = n + 1`. -/
theorem not_isMZFamily_of_eventually_ncard_eq_succ {Λ : ℕ → Set ℂ} {A B : ℝ}
    (hMZ : IsMZFamily Λ A B) (hcard : ∀ᶠ n in Filter.atTop, (Λ n).ncard = n + 1) : False := by
  obtain ⟨Λlim, hw⟩ := exists_isSubseqWeakLimit_of_isMZFamily hMZ
  have hsamp : ∃ A' B' : ℝ, RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λlim A' B' :=
    exists_isSamplingSet_of_isMZFamily_of_isSubseqWeakLimit hMZ hw
  obtain ⟨n₁, hn₁⟩ := isMZFamily_iff.mp hMZ
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp hcard
  have hU : IsUniformInterpolatingFamily Λ (Real.sqrt A)⁻¹ :=
    isUniformInterpolatingFamily_iff.mpr ⟨max n₁ n₂, fun n hn ↦
      isInterpolatingSet_of_isSamplingSet_of_ncard_eq_succ
        (hn₁ n (le_trans (le_max_left _ _) hn)) (hn₂ n (le_trans (le_max_right _ _) hn))⟩
  have hint : RKHS.IsInterpolatingSet (BargmannFockSpace Real.pi) Λlim (Real.sqrt A)⁻¹ :=
    isInterpolatingSet_of_isUniformInterpolatingFamily_of_isSubseqWeakLimit hU hw
  exact no_sampling_and_interpolating_bargmannFock Λlim ⟨hsamp, (Real.sqrt A)⁻¹, hint⟩

/-- There is no Marcinkiewicz–Zygmund family `(Λ n)` for `fockPolySubspace n` satisfying
`(Λ n).ncard = n + 1` for all `n : ℕ`. -/
theorem not_exists_isMZFamily_ncard_eq_succ :
    ¬ ∃ (Λ : ℕ → Set ℂ) (A B : ℝ), IsMZFamily Λ A B ∧ ∀ n : ℕ, (Λ n).ncard = n + 1 := by
  rintro ⟨Λ, A, B, hMZ, hcard⟩
  exact not_isMZFamily_of_eventually_ncard_eq_succ hMZ (Filter.Eventually.of_forall hcard)

/-- **Fixed-degree sharpness witness**: for degree `n = 0`, the single-point set `{(0 : ℂ)}` has
cardinality `0 + 1` and is simultaneously a `(1, 1)`-sampling set and a `1`-interpolating set for
`fockPolySubspace 0`, showing that the impossibility in `not_exists_isMZFamily_ncard_eq_succ` is
strictly an asymptotic (uniform-bound) phenomenon. -/
theorem isSamplingSet_and_isInterpolatingSet_fockPolySubspace_zero_singleton :
    RKHS.IsSamplingSet (fockPolySubspace 0) {(0 : ℂ)} 1 1 ∧
      RKHS.IsInterpolatingSet (fockPolySubspace 0) {(0 : ℂ)} 1 ∧
      ({(0 : ℂ)} : Set ℂ).ncard = 0 + 1 := by
  have hs : RKHS.IsSamplingSet (fockPolySubspace 0) {(0 : ℂ)} 1 1 := by
    refine RKHS.isSamplingSet_iff.mpr
      ⟨zero_lt_one, le_rfl, fun x _ ↦ scalarKer_fockPolySubspace_ne_zero 0 x, fun p ↦ ?_⟩
    have htsum : (∑' x : ({(0 : ℂ)} : Set ℂ),
        ‖(p : ℂ → ℂ) x‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace 0) x‖ ^ 2) = ‖p‖ ^ 2 := by
      let _ : Unique ({(0 : ℂ)} : Set ℂ) := Set.uniqueSingleton (0 : ℂ)
      rw [tsum_fintype, Fintype.sum_unique]
      change ‖(p : ℂ → ℂ) 0‖ ^ 2 / ‖RKHS.scalarKer (fockPolySubspace 0) 0‖ ^ 2 = ‖p‖ ^ 2
      have hk0 : ‖RKHS.scalarKer (fockPolySubspace 0) 0‖ ^ 2 = 1 := by
        rw [norm_scalarKer_fockPolySubspace_sq]; simp
      rw [hk0, div_one]
      let b := fockPolyBasis 0
      have hp_eq : p = ⟪b 0, p⟫_ℂ • b 0 := by
        simpa [Fin.sum_univ_one] using (b.sum_repr' p).symm
      have hp_norm : ‖p‖ = ‖⟪b 0, p⟫_ℂ‖ := by
        conv_lhs => rw [hp_eq]
        rw [norm_smul, b.orthonormal.1 0, mul_one]
      have hp_eval : (p : ℂ → ℂ) 0 = ⟪b 0, p⟫_ℂ := by
        conv_lhs => rw [hp_eq]
        rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, ← RKHS.coe_coe (fockPolySubspace 0)]
        simp [b, coe_fockPolyBasis_apply, fockMonomial_apply]
      rw [hp_eval, hp_norm]
    exact ⟨Summable.of_finite, by linarith, by linarith⟩
  have hcard : ({(0 : ℂ)} : Set ℂ).ncard = 0 + 1 := by simp
  refine ⟨hs, ?_, hcard⟩
  simpa using isInterpolatingSet_of_isSamplingSet_of_ncard_eq_succ hs hcard

end Papers.arxiv_2109_11825
