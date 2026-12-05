module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Bottazzi, Mikhail G. Katz,
   "Infinitesimals via Cauchy sequences: Refining the classical equivalence", arXiv:2106.00229
   (v1), https://arxiv.org/abs/2106.00229, DOI: https://doi.org/10.1515/math-2021-0048. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2106_00229.InfinitesimalIdeal

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Continuous Extensions on $[0, 1]^*$ and Infinitesimal Differentiation via Cauchy Sequences

This module formalizes Section 3 (differentiation part) of Bottazzi–Katz (`arXiv:2106.00229`),
developing continuous extensions on $[0, 1]^*$ and derivatives on $[0, 1]$ and $\mathbb{R}$ as
shadows of infinitesimal difference quotients in $D_U = C / \!\sim_U$ and
$\mathbb{R}^{\mathbb{N}} / U$:

1. **Continuous Functions on $[0, 1]$ and $[0, 1]^*$ via Cauchy Sequences**:
   Closure of `[0, 1]` under `cauchyLimRingHom`, composition `compContinuousOnUnitCauchy` of
   continuous functions on `[0, 1]` with `[0, 1]`-valued Cauchy sequences, agreement with the
   nonstandard extension `Filter.Germ.map f` on `U.starSet (Set.Icc 0 1)`, commutation with
   `shadowRingHom`, and quotient congruence on `CauchyUltrafilterQuot U`.
2. **Infinitesimal Perturbations and Derivatives as Shadows**:
   Characterization of `U.monadSet 0` via `0 < ArchimedeanClass.mk`, membership and perturbation
   criteria on `U.starSet (Set.Icc 0 1)`
   (`mem_unitIcc_of_add_mem_starSet_of_archimedeanClassMk_pos`,
   `mem_starSet_unitIcc_of_mem_Ioo_of_archimedeanClassMk_pos`,
   `exists_infinitesimal_add_mem_starSet_unitIcc_iff`), `hyperrealDiffQuotient`, standard-part and
   shadow formulas for `HasDerivWithinAt`, `DifferentiableWithinAt`, `HasDerivAt`, and
   `DifferentiableAt`, and the Cauchy difference-quotient sequence `cauchyDiffQuotientSeq`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2106_00229

open Filter Ultrafilter
open scoped Topology

/-! ### 1. Continuous Functions on $[0, 1]$ and $[0, 1]^*$ via Cauchy Sequences -/

/-- If a real Cauchy sequence `u` takes all its values in `[0, 1]`, its classical limit
`cauchyLimRingHom u` belongs to `[0, 1]`. -/
theorem cauchyLimRingHom_mem_unitIcc {u : realCauchySubring}
    (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    cauchyLimRingHom u ∈ Set.Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_cauchyLimRingHom u) (Filter.Eventually.of_forall hu)

/-- Composing a function `f` continuous on `[0, 1]` with a Cauchy sequence `u` valued in `[0, 1]`
produces a sequence converging along `Filter.atTop` to `f (cauchyLimRingHom u)`. -/
theorem tendsto_comp_of_continuousOn_unitIcc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (u : realCauchySubring) (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    Filter.Tendsto (f ∘ (u : ℕ → ℝ)) Filter.atTop (nhds (f (cauchyLimRingHom u))) :=
  (hf (cauchyLimRingHom u) (cauchyLimRingHom_mem_unitIcc hu)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_cauchyLimRingHom u) (Filter.Eventually.of_forall hu))

/-- Composing a function `f` continuous on `[0, 1]` with a Cauchy sequence `u` valued in `[0, 1]`
yields a real Cauchy sequence in `realCauchySubring`. -/
theorem comp_mem_realCauchySubring_of_continuousOn_unitIcc {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (u : realCauchySubring)
    (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    f ∘ (u : ℕ → ℝ) ∈ realCauchySubring :=
  mem_realCauchySubring_iff.mpr (tendsto_comp_of_continuousOn_unitIcc hf u hu).cauchySeq

/-- The Cauchy sequence $n \mapsto f(u_n)$ in `realCauchySubring` associated to a continuous
function $f$ on $[0, 1]$ and a $[0, 1]$-valued Cauchy sequence $u$. -/
def compContinuousOnUnitCauchy (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (u : realCauchySubring) (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    realCauchySubring :=
  ⟨f ∘ (u : ℕ → ℝ), comp_mem_realCauchySubring_of_continuousOn_unitIcc hf u hu⟩

/-- Definitional unfolding of `compContinuousOnUnitCauchy`. -/
theorem compContinuousOnUnitCauchy_def (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (u : realCauchySubring) (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    compContinuousOnUnitCauchy f hf u hu =
      ⟨f ∘ (u : ℕ → ℝ), comp_mem_realCauchySubring_of_continuousOn_unitIcc hf u hu⟩ := rfl

/-- Function-level coercion of `compContinuousOnUnitCauchy` to `ℕ → ℝ`. -/
theorem coe_compContinuousOnUnitCauchy (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (u : realCauchySubring) (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    (compContinuousOnUnitCauchy f hf u hu : ℕ → ℝ) = f ∘ (u : ℕ → ℝ) := rfl

/-- Coordinatewise evaluation of `compContinuousOnUnitCauchy`. -/
@[simp]
theorem compContinuousOnUnitCauchy_coe_apply (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (u : realCauchySubring) (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) (n : ℕ) :
    (compContinuousOnUnitCauchy f hf u hu : ℕ → ℝ) n = f ((u : ℕ → ℝ) n) := rfl

/-- `compContinuousOnUnitCauchy f hf u hu` converges along `Filter.atTop` to
`f (cauchyLimRingHom u)`. -/
theorem tendsto_compContinuousOnUnitCauchy (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (u : realCauchySubring) (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    Filter.Tendsto (compContinuousOnUnitCauchy f hf u hu : ℕ → ℝ) Filter.atTop
      (nhds (f (cauchyLimRingHom u))) := by
  rw [coe_compContinuousOnUnitCauchy]
  exact tendsto_comp_of_continuousOn_unitIcc hf u hu

/-- Continuity of the classical limit under `compContinuousOnUnitCauchy`. -/
@[simp]
theorem cauchyLimRingHom_compContinuousOnUnitCauchy (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (u : realCauchySubring) (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    cauchyLimRingHom (compContinuousOnUnitCauchy f hf u hu) = f (cauchyLimRingHom u) :=
  cauchyLimRingHom_eq_iff_tendsto.mpr (tendsto_compContinuousOnUnitCauchy f hf u hu)

/-- Every $[0, 1]$-valued Cauchy sequence projects into the hyperreal unit interval
`U.starSet (Set.Icc 0 1)`. -/
theorem toGermRingHom_cauchyQuotMk_mem_starSet_unitIcc (U : Ultrafilter ℕ) {u : realCauchySubring}
    (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    toGermRingHom U (cauchyQuotMk U u) ∈ U.starSet (Set.Icc 0 1) := by
  rw [toGermRingHom_cauchyQuotMk, coe_mem_starSet]
  exact Filter.Eventually.of_forall hu

/-- Hyperreal extension identity on $[0, 1]^*$: the image in $\mathbb{R}^{\mathbb{N}} / U$ of the
Cauchy sequence $(f(u_n))$ equals the nonstandard extension $f^*([u]_U)$ (`Filter.Germ.map f`). -/
theorem toGermRingHom_cauchyQuotMk_compContinuousOnUnitCauchy (U : Ultrafilter ℕ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 1)) (u : realCauchySubring)
    (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    toGermRingHom U (cauchyQuotMk U (compContinuousOnUnitCauchy f hf u hu)) =
      Filter.Germ.map f (toGermRingHom U (cauchyQuotMk U u)) := by
  rw [toGermRingHom_cauchyQuotMk, toGermRingHom_cauchyQuotMk, Filter.Germ.map_coe,
    coe_compContinuousOnUnitCauchy]

/-- For any free ultrafilter `U`, the shadow $\mathbf{sh} : D_U \to \mathbb{R}$ commutes with
continuous functions on $[0, 1]$. -/
theorem shadowRingHom_cauchyQuotMk_compContinuousOnUnitCauchy (U : Ultrafilter ℕ) (hU : U.IsFree)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) (u : realCauchySubring)
    (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    shadowRingHom U hU (cauchyQuotMk U (compContinuousOnUnitCauchy f hf u hu)) =
      f (shadowRingHom U hU (cauchyQuotMk U u)) := by
  rw [shadowRingHom_cauchyQuotMk, shadowRingHom_cauchyQuotMk,
    cauchyLimRingHom_compContinuousOnUnitCauchy]

/-- Congruence of `compContinuousOnUnitCauchy` on $D_U$: if two $[0, 1]$-valued Cauchy sequences
represent the same element of `CauchyUltrafilterQuot U`, so do their compositions with a continuous
function `f` on `[0, 1]`. -/
theorem cauchyQuotMk_compContinuousOnUnitCauchy_congr (U : Ultrafilter ℕ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 1)) {u v : realCauchySubring}
    (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1)
    (hv : ∀ n : ℕ, (v : ℕ → ℝ) n ∈ Set.Icc 0 1)
    (huv : cauchyQuotMk U u = cauchyQuotMk U v) :
    cauchyQuotMk U (compContinuousOnUnitCauchy f hf u hu) =
      cauchyQuotMk U (compContinuousOnUnitCauchy f hf v hv) := by
  apply toGermRingHom_injective U
  rw [toGermRingHom_cauchyQuotMk_compContinuousOnUnitCauchy,
    toGermRingHom_cauchyQuotMk_compContinuousOnUnitCauchy, huv]

/-! ### 2. Derivatives on $[0, 1]$ and $\mathbb{R}$ as Shadows of Difference Quotients -/

/-- A hyperreal germ `z : Filter.Germ (U : Filter ℕ) ℝ` belongs to the monad of `0` if and only if
its Archimedean class is strictly positive (i.e., `z` is infinitesimal). -/
theorem mem_monadSet_zero_iff_archimedeanClassMk_pos (U : Ultrafilter ℕ)
    (z : Filter.Germ (U : Filter ℕ) ℝ) :
    z ∈ U.monadSet 0 ↔ 0 < ArchimedeanClass.mk z := by
  rw [mem_monadSet_iff_mem_nearstandard_and_st_eq,
    mem_nearstandard_real_iff_archimedeanClassMk_nonneg]
  refine ⟨fun ⟨hz, hst⟩ ↦ ?_, fun hz ↦ ⟨hz.le, ?_⟩⟩
  · rw [st_eq_stdPart_of_archimedeanClassMk_nonneg U hz,
      ArchimedeanClass.stdPart_eq_zero] at hst
    exact lt_of_le_of_ne hz (Ne.symm hst)
  · rw [st_eq_stdPart_of_archimedeanClassMk_nonneg U hz.le,
      ArchimedeanClass.stdPart_eq_zero]
    exact hz.ne'

/-- If `ε` is infinitesimal and `x + ε ∈ U.starSet (Set.Icc 0 1)` for a standard real `x`, then
`x ∈ Set.Icc 0 1`. -/
theorem mem_unitIcc_of_add_mem_starSet_of_archimedeanClassMk_pos {U : Ultrafilter ℕ} {x : ℝ}
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    x ∈ Set.Icc 0 1 := by
  have hε0 : ε ∈ U.monadSet 0 := (mem_monadSet_zero_iff_archimedeanClassMk_pos U ε).mpr hε_inf
  have hx_monad : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.monadSet x := by
    simpa only [add_zero] using add_mem_monadSet U (const_mem_monadSet U x) hε0
  exact isClosed_Icc.forall_starSet_inter_monadSet_nonempty U x
    ⟨(x : Filter.Germ (U : Filter ℕ) ℝ) + ε, hxε, hx_monad⟩

/-- Any infinitesimal perturbation `x + ε` of an interior point `x ∈ (0, 1)` remains inside
`U.starSet (Set.Icc 0 1)`. -/
theorem mem_starSet_unitIcc_of_mem_Ioo_of_archimedeanClassMk_pos {U : Ultrafilter ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) {ε : Filter.Germ (U : Filter ℕ) ℝ}
    (hε_inf : 0 < ArchimedeanClass.mk ε) :
    (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1) := by
  have hε0 : ε ∈ U.monadSet 0 := (mem_monadSet_zero_iff_archimedeanClassMk_pos U ε).mpr hε_inf
  have hx_monad : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.monadSet x := by
    simpa only [add_zero] using add_mem_monadSet U (const_mem_monadSet U x) hε0
  have hx_ioo : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Ioo 0 1) :=
    isOpen_Ioo.monadSet_subset_starSet U hx hx_monad
  induction ε using Filter.Germ.inductionOn with | h d
  have hx_coe : (x : Filter.Germ (U : Filter ℕ) ℝ) =
      ((fun _ : ℕ ↦ x) : Filter.Germ (U : Filter ℕ) ℝ) := rfl
  rw [hx_coe, ← Filter.Germ.coe_add, coe_mem_starSet] at hx_ioo ⊢
  exact hx_ioo.mono fun _ h ↦ Set.Ioo_subset_Icc_self h

/-- Every real point `x ∈ [0, 1]` admits a coordinatewise nonzero null Cauchy sequence `δ` such
that `x + δ_n ∈ [0, 1]` for all `n : ℕ`. -/
theorem exists_null_seq_add_mem_unitIcc {U : Ultrafilter ℕ} (hU : U.IsFree) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    ∃ δ : realCauchySubring,
      Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0) ∧
      δ ≠ 0 ∧
      cauchyQuotMk U δ ∈ infinitesimalIdeal U ∧
      cauchyQuotMk U δ ≠ 0 ∧
      (∀ n : ℕ, (δ : ℕ → ℝ) n ≠ 0) ∧
      ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1 := by
  let c : ℝ := if x ≤ 1 / 2 then 1 / 2 else -(1 / 2)
  have hc_ne : c ≠ 0 := by dsimp only [c]; split_ifs <;> norm_num
  let δ : realCauchySubring := constRealCauchyRingHom c * invSuccRealCauchy
  have hδ_apply : ∀ n : ℕ, (δ : ℕ → ℝ) n = c * ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    simp only [δ, Subring.coe_mul, Pi.mul_apply, constRealCauchyRingHom_coe_apply,
      invSuccRealCauchy_coe_apply]
  have hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0) :=
    cauchyLimRingHom_eq_iff_tendsto.mp (by
      simp only [δ, map_mul, cauchyLimRingHom_const, cauchyLimRingHom_invSuccRealCauchy, mul_zero])
  have hδ_ne : ∀ n : ℕ, (δ : ℕ → ℝ) n ≠ 0 := fun n ↦ by
    rw [hδ_apply]
    exact mul_ne_zero hc_ne (inv_ne_zero (by positivity))
  have hquot_ne : cauchyQuotMk U δ ≠ 0 := fun h0 ↦
    let ⟨n, hn⟩ := Filter.nonempty_of_mem (cauchyQuotMk_eq_zero_iff.mp h0)
    hδ_ne n hn
  refine ⟨δ, hδ_null, fun h0 ↦ hquot_ne (by rw [h0, map_zero]),
    (cauchyQuotMk_mem_infinitesimalIdeal_iff_tendsto_zero hU δ).mpr hδ_null, hquot_ne, hδ_ne,
    fun n ↦ ?_⟩
  rw [hδ_apply]
  have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp only [c]
  split_ifs with hxh <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For a free ultrafilter `U`, a standard real `x` admits a nonzero infinitesimal perturbation `ε`
with `x + ε ∈ [0, 1]^*` if and only if `x ∈ [0, 1]`. -/
theorem exists_infinitesimal_add_mem_starSet_unitIcc_iff {U : Ultrafilter ℕ} (hU : U.IsFree)
    (x : ℝ) :
    (∃ ε : Filter.Germ (U : Filter ℕ) ℝ,
      0 < ArchimedeanClass.mk ε ∧ ε ≠ 0 ∧
        (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) ↔
      x ∈ Set.Icc 0 1 := by
  refine ⟨fun ⟨ε, hε_inf, _, hxε⟩ ↦
    mem_unitIcc_of_add_mem_starSet_of_archimedeanClassMk_pos hε_inf hxε, fun hx ↦ ?_⟩
  obtain ⟨δ, _, _, hδ_inf, hδ_ne, _, hxδ⟩ := exists_null_seq_add_mem_unitIcc hU hx
  refine ⟨toGermRingHom U (cauchyQuotMk U δ), mem_infinitesimalIdeal_iff.mp hδ_inf,
    toGermRingHom_eq_zero_iff.not.mpr hδ_ne, ?_⟩
  have hx_coe : (x : Filter.Germ (U : Filter ℕ) ℝ) =
      ((fun _ : ℕ ↦ x) : Filter.Germ (U : Filter ℕ) ℝ) := rfl
  rw [toGermRingHom_cauchyQuotMk, hx_coe, ← Filter.Germ.coe_add, coe_mem_starSet]
  exact Filter.Eventually.of_forall hxδ

/-- The hyperreal difference quotient $(f^*(x + \varepsilon) - f^*(x)) / \varepsilon$ of
`f : ℝ → ℝ` at a standard real `x : ℝ` with hyperreal increment
`ε : Filter.Germ (U : Filter ℕ) ℝ`. -/
def hyperrealDiffQuotient (U : Ultrafilter ℕ) (f : ℝ → ℝ) (x : ℝ)
    (ε : Filter.Germ (U : Filter ℕ) ℝ) : Filter.Germ (U : Filter ℕ) ℝ :=
  (Filter.Germ.map f ((x : Filter.Germ (U : Filter ℕ) ℝ) + ε) -
    (f x : Filter.Germ (U : Filter ℕ) ℝ)) / ε

/-- Definitional unfolding of `hyperrealDiffQuotient`. -/
theorem hyperrealDiffQuotient_def (U : Ultrafilter ℕ) (f : ℝ → ℝ) (x : ℝ)
    (ε : Filter.Germ (U : Filter ℕ) ℝ) :
    hyperrealDiffQuotient U f x ε =
      (Filter.Germ.map f ((x : Filter.Germ (U : Filter ℕ) ℝ) + ε) -
        (f x : Filter.Germ (U : Filter ℕ) ℝ)) / ε := rfl

/-- Coordinatewise representation of `hyperrealDiffQuotient` on a sequence germ. -/
@[simp]
theorem hyperrealDiffQuotient_coe (U : Ultrafilter ℕ) (f : ℝ → ℝ) (x : ℝ) (d : ℕ → ℝ) :
    hyperrealDiffQuotient U f x (d : Filter.Germ (U : Filter ℕ) ℝ) =
      ((fun n : ℕ ↦ (f (x + d n) - f x) / d n) : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- For a continuous function `f` on `[0, 1]`, a point `x ∈ [0, 1]`, and a Cauchy perturbation `δ`
keeping `x + δ_n ∈ [0, 1]`, `hyperrealDiffQuotient` agrees with the quotient in $\mathbb{R}^*$
formed from `compContinuousOnUnitCauchy` on $D_U$. -/
theorem hyperrealDiffQuotient_toGermRingHom_eq_div_compContinuousOnUnitCauchy (U : Ultrafilter ℕ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    (δ : realCauchySubring)
    (hxδ : ∀ n : ℕ, ((constRealCauchyRingHom x + δ : realCauchySubring) : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    hyperrealDiffQuotient U f x (toGermRingHom U (cauchyQuotMk U δ)) =
      (toGermRingHom U (cauchyQuotMk U
          (compContinuousOnUnitCauchy f hf (constRealCauchyRingHom x + δ) hxδ)) -
        toGermRingHom U (cauchyQuotMk U
          (compContinuousOnUnitCauchy f hf (constRealCauchyRingHom x)
            (fun n ↦ by simpa only [constRealCauchyRingHom_coe_apply] using hx)))) /
        toGermRingHom U (cauchyQuotMk U δ) := by
  rw [toGermRingHom_cauchyQuotMk_compContinuousOnUnitCauchy,
    toGermRingHom_cauchyQuotMk_compContinuousOnUnitCauchy, map_add, map_add,
    ← constCauchyQuotOrderRingHom_apply, toGermRingHom_const, Filter.Germ.map_const,
    hyperrealDiffQuotient_def]

/-- If `f` has derivative `f'` within `[0, 1]` at `x`, then for every nonzero infinitesimal `ε`
with `x + ε ∈ [0, 1]^*`, `hyperrealDiffQuotient U f x ε` belongs to the monad `U.monadSet f'`. -/
theorem hyperrealDiffQuotient_mem_monadSet_of_hasDerivWithinAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    hyperrealDiffQuotient U f x ε ∈ U.monadSet f' := by
  induction ε using Filter.Germ.inductionOn with | h d
  have hd_zero : Filter.Tendsto d (U : Filter ℕ) (nhds 0) :=
    (coe_mem_monadSet_iff_tendsto_nhds U d).mp
      ((mem_monadSet_zero_iff_archimedeanClassMk_pos U _).mpr hε_inf)
  have hd_ne : ∀ᶠ n : ℕ in (U : Filter ℕ), d n ≠ 0 := by
    have hnot : {n : ℕ | d n = 0} ∉ U := fun h0 ↦ hε_ne (Filter.Germ.coe_eq.mpr h0)
    exact U.compl_mem_iff_notMem.mpr hnot
  have hxd_mem : ∀ᶠ n : ℕ in (U : Filter ℕ), x + d n ∈ Set.Icc 0 1 := by
    have hx_coe : (x : Filter.Germ (U : Filter ℕ) ℝ) =
        ((fun _ : ℕ ↦ x) : Filter.Germ (U : Filter ℕ) ℝ) := rfl
    rw [hx_coe, ← Filter.Germ.coe_add, coe_mem_starSet] at hxε
    exact hxε
  have hxd_sdiff : ∀ᶠ n : ℕ in (U : Filter ℕ), x + d n ∈ Set.Icc 0 1 \ {x} :=
    (hxd_mem.and hd_ne).mono fun n ⟨hmem, hne⟩ ↦ ⟨hmem, by simpa only [Set.mem_singleton_iff,
      add_eq_left] using hne⟩
  have hxd_nhds : Filter.Tendsto (fun n : ℕ ↦ x + d n) (U : Filter ℕ)
      (nhdsWithin x (Set.Icc 0 1 \ {x})) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [add_zero] using tendsto_const_nhds.add hd_zero) hxd_sdiff
  have hslope : Filter.Tendsto (fun n : ℕ ↦ slope f x (x + d n)) (U : Filter ℕ) (nhds f') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hf).comp hxd_nhds
  rw [hyperrealDiffQuotient_coe, coe_mem_monadSet_iff_tendsto_nhds]
  refine hslope.congr fun n ↦ ?_
  rw [slope_def_field, add_sub_cancel_left]

/-- Nearstandardness guard for `hyperrealDiffQuotient` on `[0, 1]`. -/
theorem hyperrealDiffQuotient_mem_nearstandard_of_hasDerivWithinAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    hyperrealDiffQuotient U f x ε ∈ U.nearstandard ℝ :=
  mem_nearstandard_of_mem_monadSet U
    (hyperrealDiffQuotient_mem_monadSet_of_hasDerivWithinAt U hf hε_inf hε_ne hxε)

/-- Finiteness guard (`0 ≤ ArchimedeanClass.mk`) for `hyperrealDiffQuotient` on `[0, 1]`. -/
theorem archimedeanClassMk_hyperrealDiffQuotient_nonneg_of_hasDerivWithinAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    0 ≤ ArchimedeanClass.mk (hyperrealDiffQuotient U f x ε) :=
  (mem_nearstandard_real_iff_archimedeanClassMk_nonneg U _).mp
    (hyperrealDiffQuotient_mem_nearstandard_of_hasDerivWithinAt U hf hε_inf hε_ne hxε)

/-- Topological standard-part (`Ultrafilter.st`) shadow formula for the derivative of `f` within
`[0, 1]` at `x`. -/
theorem st_hyperrealDiffQuotient_eq_of_hasDerivWithinAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    U.st (hyperrealDiffQuotient U f x ε) = f' :=
  st_of_mem_monadSet U
    (hyperrealDiffQuotient_mem_monadSet_of_hasDerivWithinAt U hf hε_inf hε_ne hxε)

/-- Order-valuation standard-part (`ArchimedeanClass.stdPart`) shadow formula for the derivative of
`f` within `[0, 1]` at `x`. -/
theorem stdPart_hyperrealDiffQuotient_eq_of_hasDerivWithinAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    ArchimedeanClass.stdPart (hyperrealDiffQuotient U f x ε) = f' := by
  rw [← st_eq_stdPart_of_archimedeanClassMk_nonneg U
      (archimedeanClassMk_hyperrealDiffQuotient_nonneg_of_hasDerivWithinAt U hf hε_inf hε_ne hxε),
    st_hyperrealDiffQuotient_eq_of_hasDerivWithinAt U hf hε_inf hε_ne hxε]

/-- Finiteness guard for `hyperrealDiffQuotient` under `DifferentiableWithinAt` on `[0, 1]`. -/
theorem archimedeanClassMk_hyperrealDiffQuotient_nonneg_of_differentiableWithinAt
    (U : Ultrafilter ℕ) {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableWithinAt ℝ f (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    0 ≤ ArchimedeanClass.mk (hyperrealDiffQuotient U f x ε) :=
  archimedeanClassMk_hyperrealDiffQuotient_nonneg_of_hasDerivWithinAt U hf.hasDerivWithinAt
    hε_inf hε_ne hxε

/-- For `f` differentiable within `[0, 1]` at `x`, `ArchimedeanClass.stdPart` of the infinitesimal
difference quotient equals `derivWithin f (Set.Icc 0 1) x`. -/
theorem stdPart_hyperrealDiffQuotient_eq_derivWithin (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableWithinAt ℝ f (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    ArchimedeanClass.stdPart (hyperrealDiffQuotient U f x ε) =
      derivWithin f (Set.Icc 0 1) x :=
  stdPart_hyperrealDiffQuotient_eq_of_hasDerivWithinAt U hf.hasDerivWithinAt hε_inf hε_ne hxε

/-- For `f` differentiable within `[0, 1]` at `x`, `Ultrafilter.st` of the infinitesimal difference
quotient equals `derivWithin f (Set.Icc 0 1) x`. -/
theorem st_hyperrealDiffQuotient_eq_derivWithin (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableWithinAt ℝ f (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    U.st (hyperrealDiffQuotient U f x ε) = derivWithin f (Set.Icc 0 1) x :=
  st_hyperrealDiffQuotient_eq_of_hasDerivWithinAt U hf.hasDerivWithinAt hε_inf hε_ne hxε

/-- Unconditional real-line monad membership of `hyperrealDiffQuotient` when `HasDerivAt f f' x`
holds on `ℝ`. -/
theorem hyperrealDiffQuotient_mem_monadSet_of_hasDerivAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0) :
    hyperrealDiffQuotient U f x ε ∈ U.monadSet f' := by
  induction ε using Filter.Germ.inductionOn with | h d
  have hd_zero : Filter.Tendsto d (U : Filter ℕ) (nhds 0) :=
    (coe_mem_monadSet_iff_tendsto_nhds U d).mp
      ((mem_monadSet_zero_iff_archimedeanClassMk_pos U _).mpr hε_inf)
  have hd_ne : ∀ᶠ n : ℕ in (U : Filter ℕ), d n ≠ 0 := by
    have hnot : {n : ℕ | d n = 0} ∉ U := fun h0 ↦ hε_ne (Filter.Germ.coe_eq.mpr h0)
    exact U.compl_mem_iff_notMem.mpr hnot
  have hxd_nhds : Filter.Tendsto (fun n : ℕ ↦ x + d n) (U : Filter ℕ) (nhdsWithin x {x}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [add_zero] using tendsto_const_nhds.add hd_zero)
      (hd_ne.mono fun n hne ↦ by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff,
        add_eq_left] using hne)
  have hslope : Filter.Tendsto (fun n : ℕ ↦ slope f x (x + d n)) (U : Filter ℕ) (nhds f') :=
    hf.tendsto_slope.comp hxd_nhds
  rw [hyperrealDiffQuotient_coe, coe_mem_monadSet_iff_tendsto_nhds]
  refine hslope.congr fun n ↦ ?_
  rw [slope_def_field, add_sub_cancel_left]

/-- Nearstandardness guard for `hyperrealDiffQuotient` under `HasDerivAt`. -/
theorem hyperrealDiffQuotient_mem_nearstandard_of_hasDerivAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0) :
    hyperrealDiffQuotient U f x ε ∈ U.nearstandard ℝ :=
  mem_nearstandard_of_mem_monadSet U
    (hyperrealDiffQuotient_mem_monadSet_of_hasDerivAt U hf hε_inf hε_ne)

/-- Finiteness guard (`0 ≤ ArchimedeanClass.mk`) for `hyperrealDiffQuotient` under `HasDerivAt`. -/
theorem archimedeanClassMk_hyperrealDiffQuotient_nonneg_of_hasDerivAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0) :
    0 ≤ ArchimedeanClass.mk (hyperrealDiffQuotient U f x ε) :=
  (mem_nearstandard_real_iff_archimedeanClassMk_nonneg U _).mp
    (hyperrealDiffQuotient_mem_nearstandard_of_hasDerivAt U hf hε_inf hε_ne)

/-- Topological standard-part formula for `hyperrealDiffQuotient` under `HasDerivAt`. -/
theorem st_hyperrealDiffQuotient_eq_of_hasDerivAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0) :
    U.st (hyperrealDiffQuotient U f x ε) = f' :=
  st_of_mem_monadSet U (hyperrealDiffQuotient_mem_monadSet_of_hasDerivAt U hf hε_inf hε_ne)

/-- `ArchimedeanClass.stdPart` formula for `hyperrealDiffQuotient` under `HasDerivAt`. -/
theorem stdPart_hyperrealDiffQuotient_eq_of_hasDerivAt (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0) :
    ArchimedeanClass.stdPart (hyperrealDiffQuotient U f x ε) = f' := by
  rw [← st_eq_stdPart_of_archimedeanClassMk_nonneg U
      (archimedeanClassMk_hyperrealDiffQuotient_nonneg_of_hasDerivAt U hf hε_inf hε_ne),
    st_hyperrealDiffQuotient_eq_of_hasDerivAt U hf hε_inf hε_ne]

/-- For `f` differentiable at `x : ℝ`, `ArchimedeanClass.stdPart` of the infinitesimal difference
quotient equals `deriv f x`. -/
theorem stdPart_hyperrealDiffQuotient_eq_deriv (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0) :
    ArchimedeanClass.stdPart (hyperrealDiffQuotient U f x ε) = deriv f x :=
  stdPart_hyperrealDiffQuotient_eq_of_hasDerivAt U hf.hasDerivAt hε_inf hε_ne

/-- For `f` differentiable at `x : ℝ`, `Ultrafilter.st` of the infinitesimal difference quotient
equals `deriv f x`. -/
theorem st_hyperrealDiffQuotient_eq_deriv (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0) :
    U.st (hyperrealDiffQuotient U f x ε) = deriv f x :=
  st_hyperrealDiffQuotient_eq_of_hasDerivAt U hf.hasDerivAt hε_inf hε_ne

/-- Along any null Cauchy perturbation `δ` keeping `x + δ_n ∈ [0, 1]`, the difference-quotient
sequence (filled by `f'` on zero coordinates of `δ`) converges along `Filter.atTop` to `f'`. -/
theorem tendsto_cauchyDiffQuotient_aux {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x) (δ : realCauchySubring)
    (hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0))
    (hxδ : ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        if (δ : ℕ → ℝ) n = 0 then f' else (f (x + (δ : ℕ → ℝ) n) - f x) / (δ : ℕ → ℝ) n)
      Filter.atTop (nhds f') := by
  intro V hV
  have hslope : slope f x ⁻¹' V ∈ nhdsWithin x (Set.Icc 0 1 \ {x}) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hf hV
  obtain ⟨W, hW_open, hxW, hW_sub⟩ := mem_nhdsWithin.mp hslope
  have hxd_tendsto : Filter.Tendsto (fun n : ℕ ↦ x + (δ : ℕ → ℝ) n) Filter.atTop (nhds x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hδ_null
  have hxd_W : ∀ᶠ n : ℕ in Filter.atTop, x + (δ : ℕ → ℝ) n ∈ W :=
    hxd_tendsto (hW_open.mem_nhds hxW)
  refine Filter.mem_map.mpr (hxd_W.mono fun n hnW ↦ ?_)
  by_cases h0 : (δ : ℕ → ℝ) n = 0
  · simp only [h0, ↓reduceIte]
    exact mem_of_mem_nhds hV
  · simp only [h0, ↓reduceIte]
    have hmem : x + (δ : ℕ → ℝ) n ∈ W ∩ (Set.Icc 0 1 \ {x}) :=
      ⟨hnW, hxδ n, by simpa only [Set.mem_singleton_iff, add_eq_left] using h0⟩
    have hsl : slope f x (x + (δ : ℕ → ℝ) n) ∈ V := hW_sub hmem
    rwa [slope_def_field, add_sub_cancel_left] at hsl

/-- The Cauchy difference-quotient sequence in `realCauchySubring` associated to
`hf : HasDerivWithinAt f f' (Set.Icc 0 1) x` and a null Cauchy sequence `δ` with
`x + δ_n ∈ [0, 1]`. -/
def cauchyDiffQuotientSeq (f : ℝ → ℝ) {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x) (δ : realCauchySubring)
    (hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0))
    (hxδ : ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1) : realCauchySubring :=
  ⟨fun n : ℕ ↦
      if (δ : ℕ → ℝ) n = 0 then f' else (f (x + (δ : ℕ → ℝ) n) - f x) / (δ : ℕ → ℝ) n,
    (tendsto_cauchyDiffQuotient_aux hf δ hδ_null hxδ).cauchySeq⟩

/-- Definitional unfolding of `cauchyDiffQuotientSeq`. -/
theorem cauchyDiffQuotientSeq_def (f : ℝ → ℝ) {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x) (δ : realCauchySubring)
    (hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0))
    (hxδ : ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    cauchyDiffQuotientSeq f hf δ hδ_null hxδ =
      ⟨fun n : ℕ ↦
          if (δ : ℕ → ℝ) n = 0 then f' else (f (x + (δ : ℕ → ℝ) n) - f x) / (δ : ℕ → ℝ) n,
        (tendsto_cauchyDiffQuotient_aux hf δ hδ_null hxδ).cauchySeq⟩ := rfl

/-- Coordinatewise evaluation of `cauchyDiffQuotientSeq`. -/
@[simp]
theorem cauchyDiffQuotientSeq_coe_apply (f : ℝ → ℝ) {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x) (δ : realCauchySubring)
    (hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0))
    (hxδ : ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1) (n : ℕ) :
    (cauchyDiffQuotientSeq f hf δ hδ_null hxδ : ℕ → ℝ) n =
      if (δ : ℕ → ℝ) n = 0 then f' else (f (x + (δ : ℕ → ℝ) n) - f x) / (δ : ℕ → ℝ) n := rfl

/-- `cauchyDiffQuotientSeq` converges along `Filter.atTop` to `f'`. -/
theorem tendsto_cauchyDiffQuotientSeq (f : ℝ → ℝ) {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x) (δ : realCauchySubring)
    (hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0))
    (hxδ : ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    Filter.Tendsto (cauchyDiffQuotientSeq f hf δ hδ_null hxδ : ℕ → ℝ) Filter.atTop (nhds f') :=
  tendsto_cauchyDiffQuotient_aux hf δ hδ_null hxδ

/-- The classical limit of `cauchyDiffQuotientSeq` is `f'`. -/
@[simp]
theorem cauchyLimRingHom_cauchyDiffQuotientSeq (f : ℝ → ℝ) {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x) (δ : realCauchySubring)
    (hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0))
    (hxδ : ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    cauchyLimRingHom (cauchyDiffQuotientSeq f hf δ hδ_null hxδ) = f' :=
  cauchyLimRingHom_eq_iff_tendsto.mpr (tendsto_cauchyDiffQuotientSeq f hf δ hδ_null hxδ)

/-- Whenever `δ` is nonzero on a `U`-dominant set, the image of
`cauchyQuotMk U (cauchyDiffQuotientSeq ...)` in $\mathbb{R}^{\mathbb{N}} / U$ equals the hyperreal
difference quotient `hyperrealDiffQuotient U f x (toGermRingHom U (cauchyQuotMk U δ))`. -/
theorem toGermRingHom_cauchyQuotMk_cauchyDiffQuotientSeq (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x) (δ : realCauchySubring)
    (hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0))
    (hδ_ne : {n : ℕ | (δ : ℕ → ℝ) n ≠ 0} ∈ U)
    (hxδ : ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    toGermRingHom U (cauchyQuotMk U (cauchyDiffQuotientSeq f hf δ hδ_null hxδ)) =
      hyperrealDiffQuotient U f x (toGermRingHom U (cauchyQuotMk U δ)) := by
  rw [toGermRingHom_cauchyQuotMk, toGermRingHom_cauchyQuotMk, hyperrealDiffQuotient_coe]
  refine Filter.Germ.coe_eq.mpr (Filter.Eventually.mono hδ_ne fun n hn ↦ ?_)
  simp only [cauchyDiffQuotientSeq_coe_apply, hn, ↓reduceIte]

/-- Direct $D_U$ shadow theorem for derivatives on `[0, 1]`: for a free ultrafilter `U` and a
`U`-nonzero null Cauchy perturbation `δ` keeping `x + δ_n ∈ [0, 1]`, the $D_U$ class of
`cauchyDiffQuotientSeq` realizes the hyperreal difference quotient and its shadow
`shadowRingHom U hU` equals `f'`. -/
theorem shadowRingHom_cauchyQuotMk_cauchyDiffQuotientSeq (U : Ultrafilter ℕ) (hU : U.IsFree)
    {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x) (δ : realCauchySubring)
    (hδ_null : Filter.Tendsto (δ : ℕ → ℝ) Filter.atTop (nhds 0))
    (hδ_ne : {n : ℕ | (δ : ℕ → ℝ) n ≠ 0} ∈ U)
    (hxδ : ∀ n : ℕ, x + (δ : ℕ → ℝ) n ∈ Set.Icc 0 1) :
    toGermRingHom U (cauchyQuotMk U (cauchyDiffQuotientSeq f hf δ hδ_null hxδ)) =
        hyperrealDiffQuotient U f x (toGermRingHom U (cauchyQuotMk U δ)) ∧
      shadowRingHom U hU (cauchyQuotMk U (cauchyDiffQuotientSeq f hf δ hδ_null hxδ)) = f' := by
  refine ⟨toGermRingHom_cauchyQuotMk_cauchyDiffQuotientSeq U hf δ hδ_null hδ_ne hxδ, ?_⟩
  rw [shadowRingHom_cauchyQuotMk, cauchyLimRingHom_cauchyDiffQuotientSeq]

end Papers.arxiv_2106_00229

end
