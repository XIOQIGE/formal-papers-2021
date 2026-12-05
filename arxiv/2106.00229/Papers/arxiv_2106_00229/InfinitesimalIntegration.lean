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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_00229.InfinitesimalIdeal

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinitesimal Integration on $[0, 1]$ via Hyperfinite Riemann Sums

This module formalizes the definite-integral construction of Section 3 of Bottazzi–Katz
(`arXiv:2106.00229`), expressing $\int_0^1 f(x)\,dx$ as the shadow (standard part) of Keisler's
hyperfinite Riemann sums $\sum_{i=1}^{\mu} f^*(x_i)\,\varepsilon$ over infinite hypernaturals
$\mu \in \mathbb{N}^{\mathbb{N}} / U$ with infinitesimal step size $\varepsilon = \mu^{-1}$:

1. **Uniform and Hyperfinite Riemann Sums on $[0, 1]$**:
   Right-endpoint Riemann sums `uniformRightRiemannSum` and general tagged uniform Riemann sums
   `uniformTaggedRiemannSum`, together with their hyperreal extensions
   `hyperfiniteRightRiemannSum` and `hyperfiniteTaggedRiemannSum` on `Filter.Germ (U : Filter ℕ) ℝ`.
2. **Infinite Hypernaturals and Infinitesimal Step Size $\varepsilon = \mu^{-1}$**:
   Characterization of `IsInfiniteHypernat U μ`, equivalence of the existence of infinite
   hypernaturals with freeness of `U` (`exists_isInfiniteHypernat_iff_isFree`), positivity and
   infinitesimality of the mesh $\mu^{-1}$, and infinitude of $\mu$ in $\mathbb{R}^*$.
3. **Convergence and Hyperfinite Standard-Part Identities for $\int_0^1 f(x)\,dx$**:
   Uniform-continuity convergence of tagged and right-endpoint Riemann sums to the interval
   integral `∫ x in (0 : ℝ)..1, f x`, monad membership, nearstandardness, finiteness guards, and
   agreement with both `Ultrafilter.st` and `ArchimedeanClass.stdPart`.
4. **Realization in $D_U = C / \!\sim_U$ and Non-Vacuity Witness**:
   Construction of `cauchyRightRiemannSumSeq` inside `realCauchySubring` along sequences
   $m_n \to \infty$, identification of its image under `toGermRingHom` and `shadowRingHom`, and a
   concrete intended-domain witness on `Filter.hyperfilter ℕ` for $f(t) = t^2$.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2106_00229

open Filter Ultrafilter MeasureTheory
open scoped Topology

/-! ### 1. Uniform and Hyperfinite Riemann Sums on $[0, 1]$ -/

/-- The `m`-subinterval uniform tagged Riemann sum $\sum_{i=1}^m f(\xi_{m, i})\,m^{-1}$ of
`f : ℝ → ℝ` on `[0, 1]` with tag array `ξ : ℕ → ℕ → ℝ`. -/
def uniformTaggedRiemannSum (f : ℝ → ℝ) (ξ : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, f (ξ m i) * (m : ℝ)⁻¹

/-- Definitional unfolding of `uniformTaggedRiemannSum`. -/
theorem uniformTaggedRiemannSum_def (f : ℝ → ℝ) (ξ : ℕ → ℕ → ℝ) (m : ℕ) :
    uniformTaggedRiemannSum f ξ m =
      ∑ i ∈ Finset.Icc 1 m, f (ξ m i) * (m : ℝ)⁻¹ := rfl

/-- At `m = 0`, `uniformTaggedRiemannSum` vanishes. -/
@[simp]
theorem uniformTaggedRiemannSum_zero (f : ℝ → ℝ) (ξ : ℕ → ℕ → ℝ) :
    uniformTaggedRiemannSum f ξ 0 = 0 := by
  rw [uniformTaggedRiemannSum_def]
  simp

/-- Reindexing `uniformTaggedRiemannSum f ξ m` over `Finset.range m` via `i = k + 1`. -/
theorem uniformTaggedRiemannSum_eq_sum_range (f : ℝ → ℝ) (ξ : ℕ → ℕ → ℝ) (m : ℕ) :
    uniformTaggedRiemannSum f ξ m =
      ∑ k ∈ Finset.range m, f (ξ m (k + 1)) * (m : ℝ)⁻¹ := by
  rw [uniformTaggedRiemannSum_def]
  symm
  refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · omega
  · rw [Finset.mem_Icc] at hi
    refine ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- The `m`-subinterval uniform right-endpoint Riemann sum $\sum_{i=1}^m f(i / m)\,m^{-1}$ of
`f : ℝ → ℝ` on `[0, 1]`. -/
def uniformRightRiemannSum (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, f ((i : ℝ) / (m : ℝ)) * (m : ℝ)⁻¹

/-- Definitional unfolding of `uniformRightRiemannSum`. -/
theorem uniformRightRiemannSum_def (f : ℝ → ℝ) (m : ℕ) :
    uniformRightRiemannSum f m =
      ∑ i ∈ Finset.Icc 1 m, f ((i : ℝ) / (m : ℝ)) * (m : ℝ)⁻¹ := rfl

/-- At `m = 0`, `uniformRightRiemannSum` vanishes. -/
@[simp]
theorem uniformRightRiemannSum_zero (f : ℝ → ℝ) : uniformRightRiemannSum f 0 = 0 := by
  rw [uniformRightRiemannSum_def]
  simp

/-- The right-endpoint uniform Riemann sum is the special case of `uniformTaggedRiemannSum` with
right-endpoint tags `ξ n i = i / n`. -/
theorem uniformRightRiemannSum_eq_tagged (f : ℝ → ℝ) (m : ℕ) :
    uniformRightRiemannSum f m =
      uniformTaggedRiemannSum f (fun n i ↦ (i : ℝ) / (n : ℝ)) m := rfl

/-- Reindexing `uniformRightRiemannSum f m` over `Finset.range m` via `i = k + 1`. -/
theorem uniformRightRiemannSum_eq_sum_range (f : ℝ → ℝ) (m : ℕ) :
    uniformRightRiemannSum f m =
      ∑ k ∈ Finset.range m, f (((k + 1 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ)⁻¹ :=
  uniformTaggedRiemannSum_eq_sum_range f (fun n i ↦ (i : ℝ) / (n : ℝ)) m

/-- Keisler's hyperfinite right-endpoint Riemann sum $\sum_{i=1}^{\mu} f^*(i / \mu)\,\mu^{-1}$ on
$[0, 1]^*$ for a hypernatural partition count `μ : Filter.Germ (U : Filter ℕ) ℕ`. -/
def hyperfiniteRightRiemannSum (U : Ultrafilter ℕ) (f : ℝ → ℝ)
    (μ : Filter.Germ (U : Filter ℕ) ℕ) : Filter.Germ (U : Filter ℕ) ℝ :=
  Filter.Germ.map (l := (U : Filter ℕ)) (uniformRightRiemannSum f) μ

/-- Definitional unfolding of `hyperfiniteRightRiemannSum`. -/
theorem hyperfiniteRightRiemannSum_def (U : Ultrafilter ℕ) (f : ℝ → ℝ)
    (μ : Filter.Germ (U : Filter ℕ) ℕ) :
    hyperfiniteRightRiemannSum U f μ = Filter.Germ.map (uniformRightRiemannSum f) μ := rfl

/-- Coordinatewise evaluation of `hyperfiniteRightRiemannSum` on a sequence germ of naturals. -/
@[simp]
theorem hyperfiniteRightRiemannSum_coe (U : Ultrafilter ℕ) (f : ℝ → ℝ) (m : ℕ → ℕ) :
    hyperfiniteRightRiemannSum U f (m : Filter.Germ (U : Filter ℕ) ℕ) =
      ((fun n : ℕ ↦ uniformRightRiemannSum f (m n)) : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- Keisler's hyperfinite tagged Riemann sum $\sum_{i=1}^{\mu} f^*(x_i)\,\mu^{-1}$ on $[0, 1]^*$
for a tag array `ξ : ℕ → ℕ → ℝ` and a hypernatural partition count `μ`. -/
def hyperfiniteTaggedRiemannSum (U : Ultrafilter ℕ) (f : ℝ → ℝ) (ξ : ℕ → ℕ → ℝ)
    (μ : Filter.Germ (U : Filter ℕ) ℕ) : Filter.Germ (U : Filter ℕ) ℝ :=
  Filter.Germ.map (l := (U : Filter ℕ)) (uniformTaggedRiemannSum f ξ) μ

/-- Definitional unfolding of `hyperfiniteTaggedRiemannSum`. -/
theorem hyperfiniteTaggedRiemannSum_def (U : Ultrafilter ℕ) (f : ℝ → ℝ) (ξ : ℕ → ℕ → ℝ)
    (μ : Filter.Germ (U : Filter ℕ) ℕ) :
    hyperfiniteTaggedRiemannSum U f ξ μ =
      Filter.Germ.map (uniformTaggedRiemannSum f ξ) μ := rfl

/-- Coordinatewise evaluation of `hyperfiniteTaggedRiemannSum` on a sequence germ of naturals. -/
@[simp]
theorem hyperfiniteTaggedRiemannSum_coe (U : Ultrafilter ℕ) (f : ℝ → ℝ) (ξ : ℕ → ℕ → ℝ)
    (m : ℕ → ℕ) :
    hyperfiniteTaggedRiemannSum U f ξ (m : Filter.Germ (U : Filter ℕ) ℕ) =
      ((fun n : ℕ ↦ uniformTaggedRiemannSum f ξ (m n)) : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- `hyperfiniteRightRiemannSum` agrees definitionally with `hyperfiniteTaggedRiemannSum` at
right-endpoint tags `ξ n i = i / n`. -/
theorem hyperfiniteRightRiemannSum_eq_tagged (U : Ultrafilter ℕ) (f : ℝ → ℝ)
    (μ : Filter.Germ (U : Filter ℕ) ℕ) :
    hyperfiniteRightRiemannSum U f μ =
      hyperfiniteTaggedRiemannSum U f (fun n i ↦ (i : ℝ) / (n : ℝ)) μ := rfl

/-! ### 2. Infinite Hypernaturals and Infinitesimal Mesh Size $\varepsilon = \mu^{-1}$ -/

/-- A hypernatural `μ : Filter.Germ (U : Filter ℕ) ℕ` is *infinite* if it strictly exceeds every
embedded standard natural number `k : ℕ`. -/
def IsInfiniteHypernat (U : Ultrafilter ℕ) (μ : Filter.Germ (U : Filter ℕ) ℕ) : Prop :=
  ∀ k : ℕ, (k : Filter.Germ (U : Filter ℕ) ℕ) < μ

/-- Definitional equality for `IsInfiniteHypernat`. -/
theorem isInfiniteHypernat_def (U : Ultrafilter ℕ) (μ : Filter.Germ (U : Filter ℕ) ℕ) :
    IsInfiniteHypernat U μ = ∀ k : ℕ, (k : Filter.Germ (U : Filter ℕ) ℕ) < μ := rfl

/-- Unfolding equivalence for `IsInfiniteHypernat`. -/
@[simp]
theorem isInfiniteHypernat_iff {U : Ultrafilter ℕ} {μ : Filter.Germ (U : Filter ℕ) ℕ} :
    IsInfiniteHypernat U μ ↔ ∀ k : ℕ, (k : Filter.Germ (U : Filter ℕ) ℕ) < μ := Iff.rfl

/-- A sequence germ `[m]_U` in `ℕ^ℕ / U` is an infinite hypernatural if and only if `m` diverges to
`Filter.atTop` along `U`. -/
theorem isInfiniteHypernat_coe_iff_tendsto_atTop {U : Ultrafilter ℕ} (m : ℕ → ℕ) :
    IsInfiniteHypernat U (m : Filter.Germ (U : Filter ℕ) ℕ) ↔
      Filter.Tendsto m (U : Filter ℕ) Filter.atTop := by
  rw [isInfiniteHypernat_iff, Filter.tendsto_atTop]
  refine ⟨fun h b ↦ ?_, fun h k ↦ Filter.Germ.coe_lt.mpr (h (k + 1))⟩
  rcases b with _ | k
  · exact Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _
  · exact Filter.Germ.coe_lt.mp (h k)

/-- For a free ultrafilter `U`, any sequence `m : ℕ → ℕ` diverging to `Filter.atTop` along
`Filter.atTop` generates an infinite hypernatural `[m]_U`. -/
theorem isInfiniteHypernat_of_tendsto_atTop {U : Ultrafilter ℕ} (hU : U.IsFree)
    {m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    IsInfiniteHypernat U (m : Filter.Germ (U : Filter ℕ) ℕ) :=
  (isInfiniteHypernat_coe_iff_tendsto_atTop m).mpr (hm.mono_left hU.le_atTop)

/-- Sharp freeness characterization: `Filter.Germ (U : Filter ℕ) ℕ` contains an infinite
hypernatural if and only if `U` is free. -/
theorem exists_isInfiniteHypernat_iff_isFree (U : Ultrafilter ℕ) :
    (∃ μ : Filter.Germ (U : Filter ℕ) ℕ, IsInfiniteHypernat U μ) ↔ U.IsFree := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun hU ↦
    ⟨((id : ℕ → ℕ) : Filter.Germ (U : Filter ℕ) ℕ),
      isInfiniteHypernat_of_tendsto_atTop hU tendsto_id⟩⟩
  rcases U.le_cofinite_or_eq_pure with hfree | ⟨k, rfl⟩
  · exact (isFree_iff U).mpr hfree
  · induction μ using Filter.Germ.inductionOn with | h m
    have hlt : m k < m k := Filter.Germ.coe_lt.mp (hμ (m k))
    exact (lt_irrefl _ hlt).elim

/-- For any infinite hypernatural `μ`, the step size $\varepsilon = \mu^{-1}$ in
`Filter.Germ (U : Filter ℕ) ℝ` is strictly positive. -/
theorem IsInfiniteHypernat.inv_map_natCast_pos {U : Ultrafilter ℕ}
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    0 < (μ.map Nat.cast : Filter.Germ (U : Filter ℕ) ℝ)⁻¹ := by
  induction μ using Filter.Germ.inductionOn with | h m
  have hm0 : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < m n := Filter.Germ.coe_lt.mp (hμ 0)
  rw [Filter.Germ.map_coe, ← Filter.Germ.coe_inv]
  refine Filter.Germ.coe_lt.mpr (hm0.mono fun n hn ↦ ?_)
  have hcast : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hn
  exact inv_pos.mpr hcast

/-- For any infinite hypernatural `μ`, the step size $\varepsilon = \mu^{-1}$ in
`Filter.Germ (U : Filter ℕ) ℝ` has strictly positive Archimedean class (i.e., is infinitesimal). -/
theorem IsInfiniteHypernat.archimedeanClassMk_inv_map_natCast_pos {U : Ultrafilter ℕ}
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    0 < ArchimedeanClass.mk (μ.map Nat.cast : Filter.Germ (U : Filter ℕ) ℝ)⁻¹ := by
  induction μ using Filter.Germ.inductionOn with | h m
  have hm : Filter.Tendsto m (U : Filter ℕ) Filter.atTop :=
    (isInfiniteHypernat_coe_iff_tendsto_atTop m).mp hμ
  let ε : Filter.Germ (U : Filter ℕ) ℝ :=
    ((m : Filter.Germ (U : Filter ℕ) ℕ).map Nat.cast : Filter.Germ (U : Filter ℕ) ℝ)⁻¹
  have hmem : ε ∈ U.monadSet 0 := by
    rw [show ε = ((fun n : ℕ ↦ ((m n : ℝ))⁻¹) : Filter.Germ (U : Filter ℕ) ℝ) from rfl,
      coe_mem_monadSet_iff_tendsto_nhds]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hm
  have hfin : 0 ≤ ArchimedeanClass.mk ε :=
    (mem_nearstandard_real_iff_archimedeanClassMk_nonneg U _).mp
      (mem_nearstandard_of_mem_monadSet U hmem)
  have hstd : ArchimedeanClass.stdPart ε = 0 := by
    rw [← st_eq_stdPart_of_archimedeanClassMk_nonneg U hfin]
    exact st_of_mem_monadSet U hmem
  exact lt_of_le_of_ne hfin (Ne.symm (ArchimedeanClass.stdPart_eq_zero.mp hstd))

/-- Any infinite hypernatural `μ` casts to an infinite positive hyperreal
(`ArchimedeanClass.mk < 0`) in `Filter.Germ (U : Filter ℕ) ℝ`. -/
theorem IsInfiniteHypernat.archimedeanClassMk_map_natCast_neg {U : Ultrafilter ℕ}
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    ArchimedeanClass.mk (μ.map Nat.cast : Filter.Germ (U : Filter ℕ) ℝ) < 0 := by
  by_contra! hnonneg
  have hne : (μ.map Nat.cast : Filter.Germ (U : Filter ℕ) ℝ) ≠ 0 :=
    fun h0 ↦ hμ.inv_map_natCast_pos.ne' (by rw [h0, inv_zero])
  have h0 : 0 < ArchimedeanClass.mk
      ((μ.map Nat.cast : Filter.Germ (U : Filter ℕ) ℝ) *
        (μ.map Nat.cast : Filter.Germ (U : Filter ℕ) ℝ)⁻¹) := by
    rw [ArchimedeanClass.mk_mul]
    exact hμ.archimedeanClassMk_inv_map_natCast_pos.trans_le
      (by simpa only [zero_add] using add_le_add_left hnonneg _)
  rw [mul_inv_cancel₀ hne, ArchimedeanClass.mk_one] at h0
  exact lt_irrefl _ h0

/-! ### 3. Convergence and Hyperfinite Standard-Part Identities for $\int_0^1 f(x)\,dx$ -/

/-- Sequential tagged Riemann-sum convergence on `[0, 1]`: for any `f : ℝ → ℝ` continuous on
`[0, 1]` and any tag array `ξ` choosing `ξ m i ∈ [(i - 1) / m, i / m]`,
`uniformTaggedRiemannSum f ξ m` converges along `Filter.atTop` to `∫ x in (0 : ℝ)..1, f x`. -/
theorem tendsto_uniformTaggedRiemannSum_intervalIntegral {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {ξ : ℕ → ℕ → ℝ}
    (hξ : ∀ m i, i ∈ Finset.Icc 1 m →
      ξ m i ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / (m : ℝ)) ((i : ℝ) / (m : ℝ))) :
    Filter.Tendsto (uniformTaggedRiemannSum f ξ) Filter.atTop
      (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
  refine ⟨max 1 N₀, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 N₀).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm1))
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm_inv_lt : (m : ℝ)⁻¹ < δ := by
    have hN₀_le : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ((le_max_right 1 N₀).trans hm)
    exact (inv_lt_comm₀ hδ_pos hm_pos).mp (hN₀.trans_le hN₀_le)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (m : ℝ)
  have ha_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
    dsimp only [a]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hm_pos.le
  have ha_sub : ∀ k : ℕ, a (k + 1) - a k = (m : ℝ)⁻¹ := fun k ↦ by
    dsimp only [a]
    rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div]
  have ha_Icc : ∀ k < m, Set.Icc (a k) (a (k + 1)) ⊆ Set.Icc 0 1 := by
    intro k hk x hx
    have h0 : 0 ≤ a k := div_nonneg (Nat.cast_nonneg k) hm_pos.le
    have h1 : a (k + 1) ≤ 1 := by
      dsimp only [a]
      rw [div_le_one hm_pos]
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
    exact ⟨h0.trans hx.1, hx.2.trans h1⟩
  have hint : ∀ k < m, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk ↦
    (hf.mono (ha_Icc k hk)).intervalIntegrable_of_Icc (ha_le k)
  have hsum_int : ∫ x in (0 : ℝ)..1, f x =
      ∑ k ∈ Finset.range m, ∫ x in (a k)..(a (k + 1)), f x := by
    have ha0 : a 0 = 0 := by simp [a]
    have ham : a m = 1 := div_self hm_ne
    rw [← ha0, ← ham, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  have hdiff_eq : uniformTaggedRiemannSum f ξ m - ∫ x in (0 : ℝ)..1, f x =
      ∑ k ∈ Finset.range m, ∫ x in (a k)..(a (k + 1)), (f (ξ m (k + 1)) - f x) := by
    rw [uniformTaggedRiemannSum_eq_sum_range, hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hconst : f (ξ m (k + 1)) * (m : ℝ)⁻¹ =
        ∫ _ in (a k)..(a (k + 1)), f (ξ m (k + 1)) := by
      rw [intervalIntegral.integral_const, ha_sub k, smul_eq_mul, mul_comm]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk_lt)]
  rw [dist_eq_norm, hdiff_eq]
  have hterm_le : ∀ k ∈ Finset.range m,
      ‖∫ x in (a k)..(a (k + 1)), (f (ξ m (k + 1)) - f x)‖ ≤ (ε / 2) * (m : ℝ)⁻¹ := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hk_mem : k + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hξk : ξ m (k + 1) ∈ Set.Icc (a k) (a (k + 1)) := by
      simpa only [Nat.add_sub_cancel] using hξ m (k + 1) hk_mem
    have hbound : ∀ x ∈ Set.uIoc (a k) (a (k + 1)), ‖f (ξ m (k + 1)) - f x‖ ≤ ε / 2 := by
      intro x hx
      rw [Set.uIoc_of_le (ha_le k)] at hx
      have hx_Icc : x ∈ Set.Icc 0 1 := ha_Icc k hk_lt ⟨hx.1.le, hx.2⟩
      have hξk_Icc : ξ m (k + 1) ∈ Set.Icc 0 1 := ha_Icc k hk_lt hξk
      have hdist_x : dist (ξ m (k + 1)) x < δ := by
        rw [Real.dist_eq]
        have habs_le : |ξ m (k + 1) - x| ≤ a (k + 1) - a k :=
          abs_le.mpr ⟨by linarith [hξk.1, hx.2], by linarith [hξk.2, hx.1]⟩
        exact (habs_le.trans_eq (ha_sub k)).trans_lt hm_inv_lt
      rw [← dist_eq_norm]
      exact (hδ (ξ m (k + 1)) hξk_Icc x hx_Icc hdist_x).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rwa [ha_sub k, abs_of_pos (inv_pos.mpr hm_pos)] at hnorm
  have hsum_le : ‖∑ k ∈ Finset.range m, ∫ x in (a k)..(a (k + 1)), (f (ξ m (k + 1)) - f x)‖ ≤
      ε / 2 := by
    calc
      ‖∑ k ∈ Finset.range m, ∫ x in (a k)..(a (k + 1)), (f (ξ m (k + 1)) - f x)‖
        ≤ ∑ k ∈ Finset.range m, ‖∫ x in (a k)..(a (k + 1)), (f (ξ m (k + 1)) - f x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range m, (ε / 2) * (m : ℝ)⁻¹ := Finset.sum_le_sum hterm_le
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (m : ℝ), mul_assoc,
            inv_mul_cancel₀ hm_ne, mul_one]
  exact hsum_le.trans_lt (half_lt_self hε)

/-- Sequential right-endpoint Riemann-sum convergence on `[0, 1]`, deduced immediately from
`tendsto_uniformTaggedRiemannSum_intervalIntegral` at `ξ m i = i / m`. -/
theorem tendsto_uniformRightRiemannSum_intervalIntegral {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    Filter.Tendsto (uniformRightRiemannSum f) Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  refine tendsto_uniformTaggedRiemannSum_intervalIntegral hf (ξ := fun n i ↦ (i : ℝ) / (n : ℝ)) ?_
  intro m i _
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hm0, le_rfl⟩

/-- For any continuous `f` on `[0, 1]`, valid tag array `ξ`, and infinite hypernatural `μ`,
Keisler's hyperfinite tagged Riemann sum lies in the monad of `∫ x in (0 : ℝ)..1, f x`. -/
theorem hyperfiniteTaggedRiemannSum_mem_monadSet_intervalIntegral (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ξ : ℕ → ℕ → ℝ}
    (hξ : ∀ m i, i ∈ Finset.Icc 1 m →
      ξ m i ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / (m : ℝ)) ((i : ℝ) / (m : ℝ)))
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    hyperfiniteTaggedRiemannSum U f ξ μ ∈ U.monadSet (∫ x in (0 : ℝ)..1, f x) := by
  induction μ using Filter.Germ.inductionOn with | h m
  rw [hyperfiniteTaggedRiemannSum_coe, coe_mem_monadSet_iff_tendsto_nhds]
  exact (tendsto_uniformTaggedRiemannSum_intervalIntegral hf hξ).comp
    ((isInfiniteHypernat_coe_iff_tendsto_atTop m).mp hμ)

/-- Nearstandardness guard for `hyperfiniteTaggedRiemannSum` on `[0, 1]`. -/
theorem hyperfiniteTaggedRiemannSum_mem_nearstandard (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ξ : ℕ → ℕ → ℝ}
    (hξ : ∀ m i, i ∈ Finset.Icc 1 m →
      ξ m i ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / (m : ℝ)) ((i : ℝ) / (m : ℝ)))
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    hyperfiniteTaggedRiemannSum U f ξ μ ∈ U.nearstandard ℝ :=
  mem_nearstandard_of_mem_monadSet U
    (hyperfiniteTaggedRiemannSum_mem_monadSet_intervalIntegral U hf hξ hμ)

/-- Finiteness guard (`0 ≤ ArchimedeanClass.mk`) for `hyperfiniteTaggedRiemannSum` on `[0, 1]`. -/
theorem archimedeanClassMk_hyperfiniteTaggedRiemannSum_nonneg (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ξ : ℕ → ℕ → ℝ}
    (hξ : ∀ m i, i ∈ Finset.Icc 1 m →
      ξ m i ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / (m : ℝ)) ((i : ℝ) / (m : ℝ)))
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    0 ≤ ArchimedeanClass.mk (hyperfiniteTaggedRiemannSum U f ξ μ) :=
  (mem_nearstandard_real_iff_archimedeanClassMk_nonneg U _).mp
    (hyperfiniteTaggedRiemannSum_mem_nearstandard U hf hξ hμ)

/-- Topological standard-part (`Ultrafilter.st`) formula for Keisler's hyperfinite tagged Riemann
sum on `[0, 1]`. -/
theorem st_hyperfiniteTaggedRiemannSum_eq_intervalIntegral (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ξ : ℕ → ℕ → ℝ}
    (hξ : ∀ m i, i ∈ Finset.Icc 1 m →
      ξ m i ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / (m : ℝ)) ((i : ℝ) / (m : ℝ)))
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    U.st (hyperfiniteTaggedRiemannSum U f ξ μ) = ∫ x in (0 : ℝ)..1, f x :=
  st_of_mem_monadSet U (hyperfiniteTaggedRiemannSum_mem_monadSet_intervalIntegral U hf hξ hμ)

/-- Order-valuation standard-part (`ArchimedeanClass.stdPart`) formula for Keisler's hyperfinite
tagged Riemann sum on `[0, 1]`. -/
theorem stdPart_hyperfiniteTaggedRiemannSum_eq_intervalIntegral (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {ξ : ℕ → ℕ → ℝ}
    (hξ : ∀ m i, i ∈ Finset.Icc 1 m →
      ξ m i ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / (m : ℝ)) ((i : ℝ) / (m : ℝ)))
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    ArchimedeanClass.stdPart (hyperfiniteTaggedRiemannSum U f ξ μ) = ∫ x in (0 : ℝ)..1, f x := by
  rw [← st_eq_stdPart_of_archimedeanClassMk_nonneg U
      (archimedeanClassMk_hyperfiniteTaggedRiemannSum_nonneg U hf hξ hμ),
    st_hyperfiniteTaggedRiemannSum_eq_intervalIntegral U hf hξ hμ]

private lemma rightTag_mem_subinterval (m i : ℕ) (_hi : i ∈ Finset.Icc 1 m) :
    (i : ℝ) / (m : ℝ) ∈ Set.Icc (((i - 1 : ℕ) : ℝ) / (m : ℝ)) ((i : ℝ) / (m : ℝ)) :=
  ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) (Nat.cast_nonneg m), le_rfl⟩

/-- For any continuous `f` on `[0, 1]` and infinite hypernatural `μ`, Keisler's hyperfinite
right-endpoint Riemann sum lies in the monad of `∫ x in (0 : ℝ)..1, f x`. -/
theorem hyperfiniteRightRiemannSum_mem_monadSet_intervalIntegral (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {μ : Filter.Germ (U : Filter ℕ) ℕ}
    (hμ : IsInfiniteHypernat U μ) :
    hyperfiniteRightRiemannSum U f μ ∈ U.monadSet (∫ x in (0 : ℝ)..1, f x) :=
  hyperfiniteTaggedRiemannSum_mem_monadSet_intervalIntegral U hf rightTag_mem_subinterval hμ

/-- Nearstandardness guard for `hyperfiniteRightRiemannSum` on `[0, 1]`. -/
theorem hyperfiniteRightRiemannSum_mem_nearstandard (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {μ : Filter.Germ (U : Filter ℕ) ℕ}
    (hμ : IsInfiniteHypernat U μ) :
    hyperfiniteRightRiemannSum U f μ ∈ U.nearstandard ℝ :=
  hyperfiniteTaggedRiemannSum_mem_nearstandard U hf rightTag_mem_subinterval hμ

/-- Finiteness guard (`0 ≤ ArchimedeanClass.mk`) for `hyperfiniteRightRiemannSum` on `[0, 1]`. -/
theorem archimedeanClassMk_hyperfiniteRightRiemannSum_nonneg (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {μ : Filter.Germ (U : Filter ℕ) ℕ}
    (hμ : IsInfiniteHypernat U μ) :
    0 ≤ ArchimedeanClass.mk (hyperfiniteRightRiemannSum U f μ) :=
  archimedeanClassMk_hyperfiniteTaggedRiemannSum_nonneg U hf rightTag_mem_subinterval hμ

/-- Topological standard-part (`Ultrafilter.st`) formula for Keisler's hyperfinite right-endpoint
Riemann sum on `[0, 1]`, deduced from `st_hyperfiniteTaggedRiemannSum_eq_intervalIntegral`. -/
theorem st_hyperfiniteRightRiemannSum_eq_intervalIntegral (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {μ : Filter.Germ (U : Filter ℕ) ℕ}
    (hμ : IsInfiniteHypernat U μ) :
    U.st (hyperfiniteRightRiemannSum U f μ) = ∫ x in (0 : ℝ)..1, f x :=
  st_hyperfiniteTaggedRiemannSum_eq_intervalIntegral U hf rightTag_mem_subinterval hμ

/-- Order-valuation standard-part (`ArchimedeanClass.stdPart`) formula for Keisler's hyperfinite
right-endpoint Riemann sum on `[0, 1]`. -/
theorem stdPart_hyperfiniteRightRiemannSum_eq_intervalIntegral (U : Ultrafilter ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {μ : Filter.Germ (U : Filter ℕ) ℕ}
    (hμ : IsInfiniteHypernat U μ) :
    ArchimedeanClass.stdPart (hyperfiniteRightRiemannSum U f μ) = ∫ x in (0 : ℝ)..1, f x :=
  stdPart_hyperfiniteTaggedRiemannSum_eq_intervalIntegral U hf rightTag_mem_subinterval hμ

/-! ### 4. Realization inside $D_U = C / \!\sim_U$ via `cauchyRightRiemannSumSeq` -/

/-- Along any natural-number sequence `m : ℕ → ℕ` diverging to `Filter.atTop`, the Riemann sums
`n ↦ uniformRightRiemannSum f (m n)` converge along `Filter.atTop` to `∫ x in (0 : ℝ)..1, f x`. -/
theorem tendsto_comp_uniformRightRiemannSum_intervalIntegral {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ uniformRightRiemannSum f (m n)) Filter.atTop
      (nhds (∫ x in (0 : ℝ)..1, f x)) :=
  (tendsto_uniformRightRiemannSum_intervalIntegral hf).comp hm

/-- The Cauchy sequence $n \mapsto \sum_{i=1}^{m_n} f(i / m_n)\,m_n^{-1}$ in
`realCauchySubring` for `f` continuous on `[0, 1]` and `m_n → ∞`. -/
def cauchyRightRiemannSumSeq (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) {m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) : realCauchySubring :=
  ⟨fun n : ℕ ↦ uniformRightRiemannSum f (m n),
    (tendsto_comp_uniformRightRiemannSum_intervalIntegral hf hm).cauchySeq⟩

/-- Definitional unfolding of `cauchyRightRiemannSumSeq`. -/
theorem cauchyRightRiemannSumSeq_def (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) {m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    cauchyRightRiemannSumSeq f hf hm =
      ⟨fun n : ℕ ↦ uniformRightRiemannSum f (m n),
        (tendsto_comp_uniformRightRiemannSum_intervalIntegral hf hm).cauchySeq⟩ := rfl

/-- Coordinatewise evaluation of `cauchyRightRiemannSumSeq`. -/
@[simp]
theorem cauchyRightRiemannSumSeq_coe_apply (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    {m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop) (n : ℕ) :
    (cauchyRightRiemannSumSeq f hf hm : ℕ → ℝ) n = uniformRightRiemannSum f (m n) := rfl

/-- `cauchyRightRiemannSumSeq` converges along `Filter.atTop` to `∫ x in (0 : ℝ)..1, f x`. -/
theorem tendsto_cauchyRightRiemannSumSeq (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    {m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    Filter.Tendsto (cauchyRightRiemannSumSeq f hf hm : ℕ → ℝ) Filter.atTop
      (nhds (∫ x in (0 : ℝ)..1, f x)) :=
  tendsto_comp_uniformRightRiemannSum_intervalIntegral hf hm

/-- The classical limit of `cauchyRightRiemannSumSeq` equals `∫ x in (0 : ℝ)..1, f x`. -/
@[simp]
theorem cauchyLimRingHom_cauchyRightRiemannSumSeq (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    {m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    cauchyLimRingHom (cauchyRightRiemannSumSeq f hf hm) = ∫ x in (0 : ℝ)..1, f x :=
  cauchyLimRingHom_eq_iff_tendsto.mpr (tendsto_cauchyRightRiemannSumSeq f hf hm)

/-- The image of `cauchyQuotMk U (cauchyRightRiemannSumSeq f hf hm)` in
$\mathbb{R}^{\mathbb{N}} / U$ coincides with `hyperfiniteRightRiemannSum U f [m]_U`. -/
theorem toGermRingHom_cauchyQuotMk_cauchyRightRiemannSumSeq (U : Ultrafilter ℕ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 1)) {m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    toGermRingHom U (cauchyQuotMk U (cauchyRightRiemannSumSeq f hf hm)) =
      hyperfiniteRightRiemannSum U f (m : Filter.Germ (U : Filter ℕ) ℕ) := rfl

/-- Direct $D_U$ shadow theorem for definite integrals on `[0, 1]`: for a free ultrafilter `U` and
any sequence `m_n → ∞`, `cauchyRightRiemannSumSeq` represents `hyperfiniteRightRiemannSum` in $D_U$
and `shadowRingHom U hU` evaluates it to the interval integral `∫ x in (0 : ℝ)..1, f x` (with
`IntervalIntegrable` guard). -/
theorem shadowRingHom_cauchyQuotMk_cauchyRightRiemannSumSeq (U : Ultrafilter ℕ) (hU : U.IsFree)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    IntervalIntegrable f volume 0 1 ∧
      toGermRingHom U (cauchyQuotMk U (cauchyRightRiemannSumSeq f hf hm)) =
        hyperfiniteRightRiemannSum U f (m : Filter.Germ (U : Filter ℕ) ℕ) ∧
      shadowRingHom U hU (cauchyQuotMk U (cauchyRightRiemannSumSeq f hf hm)) =
        ∫ x in (0 : ℝ)..1, f x := by
  refine ⟨hf.intervalIntegrable_of_Icc zero_le_one, rfl, ?_⟩
  rw [shadowRingHom_cauchyQuotMk, cauchyLimRingHom_cauchyRightRiemannSumSeq]

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witness on $[0, 1]$ -/

/-- Joint intended-domain non-vacuity witness on `[0, 1]` over `U = Filter.hyperfilter ℕ` for
`f t = 2 * t` and `μ = [n + 1]_U`, simultaneously verifying the domain guards, infinite
hypernatural partition count, positive infinitesimal step size $\mu^{-1}$, and both
right-endpoint and left-endpoint hyperfinite Riemann-sum shadows equal to `1`. -/
theorem hyperfilter_linear_unitIcc_integral_witness :
    let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
    let f : ℝ → ℝ := fun t ↦ 2 * t
    let μ : Filter.Germ (U : Filter ℕ) ℕ :=
      ((fun n : ℕ ↦ n + 1) : Filter.Germ (U : Filter ℕ) ℕ)
    ContinuousOn f (Set.Icc 0 1) ∧
      IntervalIntegrable f volume 0 1 ∧
      IsInfiniteHypernat U μ ∧
      0 < ArchimedeanClass.mk (μ.map Nat.cast : Filter.Germ (U : Filter ℕ) ℝ)⁻¹ ∧
      ArchimedeanClass.stdPart (hyperfiniteRightRiemannSum U f μ) = 1 ∧
      U.st (hyperfiniteTaggedRiemannSum U f
        (fun n i ↦ ((i - 1 : ℕ) : ℝ) / (n : ℝ)) μ) = 1 := by
  intro U f μ
  have hU : U.IsFree := isFree_hyperfilter ℕ
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := (continuous_const.mul continuous_id).continuousOn
  have hf_int : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable_of_Icc zero_le_one
  have hμ_inf : IsInfiniteHypernat U μ :=
    isInfiniteHypernat_of_tendsto_atTop hU
      (Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun _ hn ↦ by omega⟩)
  have hint_eq : ∫ t in (0 : ℝ)..1, f t = 1 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2) (f t) t := by
      intro t _
      rw [hasDerivAt_iff_tendsto_slope]
      have hcongr : ∀ᶠ s in nhdsWithin t {t}ᶜ, slope (fun y : ℝ ↦ y ^ 2) t s = s + t := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ t)
        have hne : s - t ≠ 0 := sub_ne_zero.mpr hs
        rw [slope_def_field]
        calc
          (s ^ 2 - t ^ 2) / (s - t) = ((s - t) * (s + t)) / (s - t) := by ring
          _ = s + t := mul_div_cancel_left₀ (s + t) hne
      have ht2 : t + t = f t := by dsimp only [f]; ring
      rw [← ht2]
      exact (((continuous_id.add continuous_const).tendsto t).mono_left
        nhdsWithin_le_nhds).congr' (hcongr.mono fun _ h ↦ h.symm)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf_int]
    norm_num
  have hleft_tag : ∀ m i, i ∈ Finset.Icc 1 m →
      ((i - 1 : ℕ) : ℝ) / (m : ℝ) ∈
        Set.Icc (((i - 1 : ℕ) : ℝ) / (m : ℝ)) ((i : ℝ) / (m : ℝ)) := fun m i _ ↦
    ⟨le_rfl, div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) (Nat.cast_nonneg m)⟩
  refine ⟨hf_cont, hf_int, hμ_inf, hμ_inf.archimedeanClassMk_inv_map_natCast_pos, ?_, ?_⟩
  · rw [stdPart_hyperfiniteRightRiemannSum_eq_intervalIntegral U hf_cont hμ_inf, hint_eq]
  · rw [st_hyperfiniteTaggedRiemannSum_eq_intervalIntegral U hf_cont hleft_tag hμ_inf, hint_eq]

end Papers.arxiv_2106_00229

end
