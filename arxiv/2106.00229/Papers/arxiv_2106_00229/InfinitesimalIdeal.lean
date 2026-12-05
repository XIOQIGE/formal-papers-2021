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

public import Papers.arxiv_2106_00229.CauchyQuotient

/-!
# The Infinitesimal Ideal $I_U \subseteq D_U$, Residue Isomorphism, and Non-Archimedeanity

This module formalizes Section 2 of Bottazzi–Katz (`arXiv:2106.00229`), establishing the ideal
structure of infinitesimals in the ultrafilter-refined Cauchy sequence quotient $D_U = C / \!\sim_U$
(`CauchyUltrafilterQuot U`):

1. **The Infinitesimal Ideal $I_U \subseteq D_U$**:
   Definition of `infinitesimalIdeal U`, properness (`infinitesimalIdeal_ne_top`), non-invertibility
   of infinitesimals (`not_isUnit_of_mem_infinitesimalIdeal`), non-membership of hyperreal inverses
   of nonzero infinitesimals in the range of `toGermRingHom U`, and order/monad characterizations
   (`mem_infinitesimalIdeal_iff_forall_pos_abs_lt`, `mem_infinitesimalIdeal_iff_mem_monadSet_zero`).
2. **Null-Sequence Generation, Maximality, and Residue Field $(D_U / I_U) \simeq+* \mathbb{R}$**:
   Identification `infinitesimalIdeal U = RingHom.ker (shadowRingHom U hU)` for free `U`,
   null-sequence generation (`cauchyQuotMk_mem_infinitesimalIdeal_iff_tendsto_zero`,
   `mem_infinitesimalIdeal_iff_exists_null_seq`), maximality (`isMaximal_infinitesimalIdeal`), and
   the residue isomorphism `cauchyQuotModInfinitesimalEquivReal`.
3. **Explicit Positive Infinitesimal Witness and Non-Archimedeanity**:
   Construction of `invSuccRealCauchy` ($i \mapsto (i + 1)^{-1}$), strict positivity in $D_U$,
   sharp freeness criterion `cauchyQuotMk_invSucc_mem_infinitesimalIdeal_iff_isFree`, failure of
   `IsField` and `Archimedean` for free `U`, and the exact characterization
   `archimedean_cauchyUltrafilterQuot_iff_not_isFree`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2106_00229

open Filter Ultrafilter
open scoped Topology

/-! ### 1. The Infinitesimal Ideal $I_U \subseteq D_U$ -/

/-- The ideal $I_U \subseteq D_U$ of infinitesimals in `CauchyUltrafilterQuot U`, consisting of
elements whose hyperreal image has strictly positive Archimedean class. -/
def infinitesimalIdeal (U : Ultrafilter ℕ) : Ideal (CauchyUltrafilterQuot U) where
  carrier := {x : CauchyUltrafilterQuot U | 0 < ArchimedeanClass.mk (toGermRingHom U x)}
  zero_mem' := by
    change 0 < ArchimedeanClass.mk (toGermRingHom U 0)
    rw [map_zero, ArchimedeanClass.mk_zero]
    exact lt_top_iff_ne_top.mpr ArchimedeanClass.zero_ne_top
  add_mem' {x y} hx hy := by
    have hx' : 0 < ArchimedeanClass.mk (toGermRingHom U x) := hx
    have hy' : 0 < ArchimedeanClass.mk (toGermRingHom U y) := hy
    change 0 < ArchimedeanClass.mk (toGermRingHom U (x + y))
    rw [map_add]
    exact (lt_min hx' hy').trans_le (ArchimedeanClass.min_le_mk_add _ _)
  smul_mem' c x hx := by
    have hc : 0 ≤ ArchimedeanClass.mk (toGermRingHom U c) :=
      archimedeanClassMk_toGermRingHom_nonneg U c
    have hx' : 0 < ArchimedeanClass.mk (toGermRingHom U x) := hx
    change 0 < ArchimedeanClass.mk (toGermRingHom U (c * x))
    rw [map_mul, ArchimedeanClass.mk_mul]
    exact hx'.trans_le (by simpa only [zero_add] using add_le_add_left hc _)

/-- Carrier-set unfolding of `infinitesimalIdeal`. -/
theorem infinitesimalIdeal_def (U : Ultrafilter ℕ) :
    (infinitesimalIdeal U : Set (CauchyUltrafilterQuot U)) =
      {x : CauchyUltrafilterQuot U | 0 < ArchimedeanClass.mk (toGermRingHom U x)} := rfl

/-- Membership in `infinitesimalIdeal U` via `ArchimedeanClass.mk`. -/
@[simp]
theorem mem_infinitesimalIdeal_iff {U : Ultrafilter ℕ} {x : CauchyUltrafilterQuot U} :
    x ∈ infinitesimalIdeal U ↔ 0 < ArchimedeanClass.mk (toGermRingHom U x) := Iff.rfl

/-- The infinitesimal ideal $I_U \subseteq D_U$ is always proper (`1 ∉ I_U`). -/
theorem infinitesimalIdeal_ne_top (U : Ultrafilter ℕ) : infinitesimalIdeal U ≠ ⊤ := by
  intro htop
  have h1 : (1 : CauchyUltrafilterQuot U) ∈ infinitesimalIdeal U := htop ▸ Submodule.mem_top
  rw [mem_infinitesimalIdeal_iff, map_one, ArchimedeanClass.mk_one] at h1
  exact lt_irrefl _ h1

/-- No element of `infinitesimalIdeal U` is a unit in `CauchyUltrafilterQuot U`. -/
theorem not_isUnit_of_mem_infinitesimalIdeal {U : Ultrafilter ℕ}
    {x : CauchyUltrafilterQuot U} (hx : x ∈ infinitesimalIdeal U) : ¬ IsUnit x :=
  fun hu ↦ infinitesimalIdeal_ne_top U ((infinitesimalIdeal U).eq_top_of_isUnit_mem hx hu)

/-- The hyperreal inverse of any nonzero infinitesimal in $D_U$ has strictly negative Archimedean
class (i.e., is infinite in `Filter.Germ (U : Filter ℕ) ℝ`). -/
theorem archimedeanClassMk_inv_neg_of_mem_infinitesimalIdeal {U : Ultrafilter ℕ}
    {x : CauchyUltrafilterQuot U} (hx : x ∈ infinitesimalIdeal U) (hx0 : x ≠ 0) :
    ArchimedeanClass.mk (toGermRingHom U x)⁻¹ < 0 := by
  by_contra! hnonneg
  have hzx0 : toGermRingHom U x ≠ 0 := (toGermRingHom_eq_zero_iff.not).mpr hx0
  have hpos : 0 < ArchimedeanClass.mk (toGermRingHom U x) := hx
  have h0 : 0 < ArchimedeanClass.mk (toGermRingHom U x * (toGermRingHom U x)⁻¹) := by
    rw [ArchimedeanClass.mk_mul]
    exact hpos.trans_le (by simpa only [add_zero] using add_le_add_right hnonneg _)
  rw [mul_inv_cancel₀ hzx0, ArchimedeanClass.mk_one] at h0
  exact lt_irrefl _ h0

/-- The hyperreal inverse of any nonzero infinitesimal in $D_U$ lies outside the image of $D_U$ in
`Filter.Germ (U : Filter ℕ) ℝ`. -/
theorem inv_toGermRingHom_notMem_range_of_mem_infinitesimalIdeal {U : Ultrafilter ℕ}
    {x : CauchyUltrafilterQuot U} (hx : x ∈ infinitesimalIdeal U) (hx0 : x ≠ 0) :
    (toGermRingHom U x)⁻¹ ∉ Set.range (toGermRingHom U) := by
  rintro ⟨y, hy⟩
  have hlt := archimedeanClassMk_inv_neg_of_mem_infinitesimalIdeal hx hx0
  rw [← hy] at hlt
  exact hlt.not_ge (archimedeanClassMk_toGermRingHom_nonneg U y)

/-- Order characterization of infinitesimals in $D_U$: `x ∈ infinitesimalIdeal U` if and only if
`|x|` is strictly bounded by every positive embedded standard real `r > 0`. -/
theorem mem_infinitesimalIdeal_iff_forall_pos_abs_lt {U : Ultrafilter ℕ}
    {x : CauchyUltrafilterQuot U} :
    x ∈ infinitesimalIdeal U ↔
      ∀ r : ℝ, 0 < r → |x| < constCauchyQuotOrderRingHom U r := by
  have hx_fin : 0 ≤ ArchimedeanClass.mk (toGermRingHom U x) :=
    archimedeanClassMk_toGermRingHom_nonneg U x
  have hpos_iff_std :
      0 < ArchimedeanClass.mk (toGermRingHom U x) ↔
        ArchimedeanClass.stdPart (toGermRingHom U x) = 0 := by
    simpa only [map_zero, sub_zero] using
      ArchimedeanClass.mk_sub_pos_iff (germConstOrderRingHom U) (r := 0) hx_fin
  rw [mem_infinitesimalIdeal_iff, hpos_iff_std]
  refine ⟨fun hstd r hr ↦ ?_, fun h ↦ ?_⟩
  · rw [← hpos_iff_std, ← ArchimedeanClass.mk_abs] at hstd
    have hlt := ArchimedeanClass.lt_of_pos_of_archimedean (germConstOrderRingHom U) hstd hr
    rwa [germConstOrderRingHom_apply, ← toGermRingHom_const, ← toGermRingHom_abs,
      toGermRingHom_lt_iff] at hlt
  · refine ArchimedeanClass.stdPart_eq (germConstOrderRingHom U) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have habs : |x| < constCauchyQuotOrderRingHom U (-s) := h (-s) (neg_pos.mpr hs)
      have hlo : -constCauchyQuotOrderRingHom U (-s) < x := (abs_lt.mp habs).1
      rw [map_neg, neg_neg] at hlo
      exact (toGermRingHom_lt_iff.mpr hlo).le
    · have habs : |x| < constCauchyQuotOrderRingHom U s := h s hs
      exact (toGermRingHom_lt_iff.mpr (abs_lt.mp habs).2).le

/-- Topological monad characterization of infinitesimals in $D_U$: `x ∈ infinitesimalIdeal U` if
and only if `toGermRingHom U x` belongs to the monad of `0` in `Filter.Germ (U : Filter ℕ) ℝ`. -/
theorem mem_infinitesimalIdeal_iff_mem_monadSet_zero {U : Ultrafilter ℕ}
    {x : CauchyUltrafilterQuot U} :
    x ∈ infinitesimalIdeal U ↔ toGermRingHom U x ∈ U.monadSet 0 := by
  rw [mem_infinitesimalIdeal_iff_forall_pos_abs_lt,
    PaperLib.Ultrafilter.mem_monadSet_real_iff_lt]
  refine forall₂_congr fun r _ ↦ ?_
  have hzero : ((0 : ℝ) : Filter.Germ (U : Filter ℕ) ℝ) = 0 := rfl
  rw [hzero, sub_zero, ← toGermRingHom_abs, ← toGermRingHom_const, toGermRingHom_lt_iff]

/-! ### 2. Null-Sequence Generation, Maximality, and Residue Isomorphism -/

/-- For a free ultrafilter `U`, the infinitesimal ideal $I_U$ coincides with the kernel of the
shadow ring homomorphism $\mathbf{sh} : D_U \to \mathbb{R}$. -/
theorem infinitesimalIdeal_eq_ker_shadowRingHom (U : Ultrafilter ℕ) (hU : U.IsFree) :
    infinitesimalIdeal U = RingHom.ker (shadowRingHom U hU) := by
  ext x
  have hx_fin : 0 ≤ ArchimedeanClass.mk (toGermRingHom U x) :=
    archimedeanClassMk_toGermRingHom_nonneg U x
  rw [mem_infinitesimalIdeal_iff, RingHom.mem_ker, ← stdPart_toGermRingHom_eq_shadowRingHom U hU x,
    ArchimedeanClass.stdPart_eq_zero]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hx_fin (Ne.symm h)⟩

/-- For a free ultrafilter `U`, an element of $D_U$ is infinitesimal if and only if its shadow is
`0`. -/
theorem mem_infinitesimalIdeal_iff_shadowRingHom_eq_zero {U : Ultrafilter ℕ} (hU : U.IsFree)
    {x : CauchyUltrafilterQuot U} :
    x ∈ infinitesimalIdeal U ↔ shadowRingHom U hU x = 0 := by
  rw [infinitesimalIdeal_eq_ker_shadowRingHom U hU, RingHom.mem_ker]

/-- For a free ultrafilter `U`, the `U`-class of a Cauchy sequence `u` belongs to
`infinitesimalIdeal U` if and only if `u` is a null sequence tending to `0` along
`Filter.atTop`. -/
theorem cauchyQuotMk_mem_infinitesimalIdeal_iff_tendsto_zero {U : Ultrafilter ℕ} (hU : U.IsFree)
    (u : realCauchySubring) :
    cauchyQuotMk U u ∈ infinitesimalIdeal U ↔
      Filter.Tendsto (u : ℕ → ℝ) Filter.atTop (nhds 0) := by
  rw [mem_infinitesimalIdeal_iff_shadowRingHom_eq_zero hU, shadowRingHom_cauchyQuotMk,
    cauchyLimRingHom_eq_iff_tendsto]

/-- For a free ultrafilter `U`, an element of $D_U$ is infinitesimal if and only if it is
represented by a null sequence tending to `0` along `Filter.atTop`. -/
theorem mem_infinitesimalIdeal_iff_exists_null_seq {U : Ultrafilter ℕ} (hU : U.IsFree)
    {x : CauchyUltrafilterQuot U} :
    x ∈ infinitesimalIdeal U ↔
      ∃ u : realCauchySubring,
        Filter.Tendsto (u : ℕ → ℝ) Filter.atTop (nhds 0) ∧ cauchyQuotMk U u = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu, hux⟩ ↦
    hux ▸ (cauchyQuotMk_mem_infinitesimalIdeal_iff_tendsto_zero hU u).mpr hu⟩
  obtain ⟨u, rfl⟩ := cauchyQuotMk_surjective U x
  exact ⟨u, (cauchyQuotMk_mem_infinitesimalIdeal_iff_tendsto_zero hU u).mp hx, rfl⟩

/-- For a free ultrafilter `U`, the infinitesimal ideal $I_U \subseteq D_U$ is maximal. -/
theorem isMaximal_infinitesimalIdeal {U : Ultrafilter ℕ} (hU : U.IsFree) :
    (infinitesimalIdeal U).IsMaximal := by
  rw [infinitesimalIdeal_eq_ker_shadowRingHom U hU]
  exact RingHom.ker_isMaximal_of_surjective (shadowRingHom U hU) (shadowRingHom_surjective U hU)

/-- The canonical ring isomorphism $(D_U / I_U) \simeq+* \mathbb{R}$ induced by the shadow
epimorphism $\mathbf{sh} : D_U \to \mathbb{R}$ for a free ultrafilter `U`. -/
def cauchyQuotModInfinitesimalEquivReal (U : Ultrafilter ℕ) (hU : U.IsFree) :
    (CauchyUltrafilterQuot U ⧸ infinitesimalIdeal U) ≃+* ℝ :=
  (Ideal.quotEquivOfEq (infinitesimalIdeal_eq_ker_shadowRingHom U hU)).trans
    (RingHom.quotientKerEquivOfSurjective (shadowRingHom_surjective U hU))

/-- Definitional unfolding of `cauchyQuotModInfinitesimalEquivReal`. -/
theorem cauchyQuotModInfinitesimalEquivReal_def (U : Ultrafilter ℕ) (hU : U.IsFree) :
    cauchyQuotModInfinitesimalEquivReal U hU =
      (Ideal.quotEquivOfEq (infinitesimalIdeal_eq_ker_shadowRingHom U hU)).trans
        (RingHom.quotientKerEquivOfSurjective (shadowRingHom_surjective U hU)) := rfl

/-- Evaluating `cauchyQuotModInfinitesimalEquivReal U hU` on a residue class modulo $I_U$ returns
`shadowRingHom U hU`. -/
@[simp]
theorem cauchyQuotModInfinitesimalEquivReal_mk (U : Ultrafilter ℕ) (hU : U.IsFree)
    (x : CauchyUltrafilterQuot U) :
    cauchyQuotModInfinitesimalEquivReal U hU (Ideal.Quotient.mk (infinitesimalIdeal U) x) =
      shadowRingHom U hU x := rfl

/-- The inverse of `cauchyQuotModInfinitesimalEquivReal U hU` sends `r : ℝ` to the residue class of
the embedded constant `constCauchyQuotOrderRingHom U r`. -/
@[simp]
theorem cauchyQuotModInfinitesimalEquivReal_symm_apply (U : Ultrafilter ℕ) (hU : U.IsFree)
    (r : ℝ) :
    (cauchyQuotModInfinitesimalEquivReal U hU).symm r =
      Ideal.Quotient.mk (infinitesimalIdeal U) (constCauchyQuotOrderRingHom U r) := by
  apply (cauchyQuotModInfinitesimalEquivReal U hU).injective
  rw [RingEquiv.apply_symm_apply, cauchyQuotModInfinitesimalEquivReal_mk, shadowRingHom_const]

/-! ### 3. Explicit Positive Infinitesimal Witness and Non-Archimedeanity -/

/-- The canonical null Cauchy sequence $i \mapsto (i + 1)^{-1}$ in `realCauchySubring`. -/
def invSuccRealCauchy : realCauchySubring :=
  ⟨fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹,
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).cauchySeq⟩

/-- Definitional unfolding of `invSuccRealCauchy`. -/
theorem invSuccRealCauchy_def :
    invSuccRealCauchy =
      ⟨fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹,
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).cauchySeq⟩ := rfl

/-- Coordinatewise evaluation of `invSuccRealCauchy`. -/
@[simp]
theorem invSuccRealCauchy_coe_apply (i : ℕ) :
    (invSuccRealCauchy : ℕ → ℝ) i = ((i : ℝ) + 1)⁻¹ := rfl

/-- `invSuccRealCauchy` tends to `0` along `Filter.atTop`. -/
theorem tendsto_invSuccRealCauchy :
    Filter.Tendsto (invSuccRealCauchy : ℕ → ℝ) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The classical limit of `invSuccRealCauchy` is `0`. -/
@[simp]
theorem cauchyLimRingHom_invSuccRealCauchy : cauchyLimRingHom invSuccRealCauchy = 0 :=
  cauchyLimRingHom_eq_iff_tendsto.mpr tendsto_invSuccRealCauchy

/-- For every ultrafilter `U` on `ℕ`, the quotient class of `invSuccRealCauchy` in
`CauchyUltrafilterQuot U` is strictly positive. -/
theorem pos_cauchyQuotMk_invSucc (U : Ultrafilter ℕ) :
    0 < cauchyQuotMk U invSuccRealCauchy := by
  rw [← map_zero (cauchyQuotMk U), cauchyQuotMk_lt_iff]
  refine Filter.Eventually.of_forall fun i ↦ ?_
  change (0 : ℝ) < ((i : ℝ) + 1)⁻¹
  positivity

/-- For every ultrafilter `U` on `ℕ`, the quotient class of `invSuccRealCauchy` in
`CauchyUltrafilterQuot U` is nonzero. -/
theorem ne_zero_cauchyQuotMk_invSucc (U : Ultrafilter ℕ) :
    cauchyQuotMk U invSuccRealCauchy ≠ 0 :=
  (pos_cauchyQuotMk_invSucc U).ne'

/-- For a free ultrafilter `U`, the sequence $i \mapsto (i + 1)^{-1}$ generates an infinitesimal in
`CauchyUltrafilterQuot U`. -/
theorem mem_infinitesimalIdeal_invSucc {U : Ultrafilter ℕ} (hU : U.IsFree) :
    cauchyQuotMk U invSuccRealCauchy ∈ infinitesimalIdeal U :=
  (cauchyQuotMk_mem_infinitesimalIdeal_iff_tendsto_zero hU invSuccRealCauchy).mpr
    tendsto_invSuccRealCauchy

/-- Sharpness of freeness for `invSuccRealCauchy`: its class in `CauchyUltrafilterQuot U` is
infinitesimal if and only if `U` is free. -/
theorem cauchyQuotMk_invSucc_mem_infinitesimalIdeal_iff_isFree (U : Ultrafilter ℕ) :
    cauchyQuotMk U invSuccRealCauchy ∈ infinitesimalIdeal U ↔ U.IsFree := by
  refine ⟨fun h ↦ ?_, fun hU ↦ mem_infinitesimalIdeal_invSucc hU⟩
  rcases U.le_cofinite_or_eq_pure with hfree | ⟨k, rfl⟩
  · exact (isFree_iff U).mpr hfree
  · have hlt :=
      (mem_infinitesimalIdeal_iff_forall_pos_abs_lt.mp h) (((k : ℝ) + 1)⁻¹) (by positivity)
    have hpos := (pos_cauchyQuotMk_invSucc (pure k)).le
    rw [abs_of_nonneg hpos, constCauchyQuotOrderRingHom_apply, cauchyQuotMk_lt_iff,
      Ultrafilter.mem_pure] at hlt
    exact (lt_irrefl (((k : ℝ) + 1)⁻¹) hlt).elim

/-- For every free ultrafilter `U` on `ℕ`, `CauchyUltrafilterQuot U` contains an explicit strictly
positive infinitesimal. -/
theorem exists_pos_mem_infinitesimalIdeal {U : Ultrafilter ℕ} (hU : U.IsFree) :
    ∃ ε ∈ infinitesimalIdeal U, 0 < ε :=
  ⟨cauchyQuotMk U invSuccRealCauchy, mem_infinitesimalIdeal_invSucc hU,
    pos_cauchyQuotMk_invSucc U⟩

/-- For any free ultrafilter `U` on `ℕ`, the intermediate integral domain
`CauchyUltrafilterQuot U` is not a field (nonzero infinitesimals are non-units). -/
theorem not_isField_cauchyUltrafilterQuot {U : Ultrafilter ℕ} (hU : U.IsFree) :
    ¬ IsField (CauchyUltrafilterQuot U) := by
  intro hField
  obtain ⟨y, hy⟩ := hField.mul_inv_cancel (ne_zero_cauchyQuotMk_invSucc U)
  exact not_isUnit_of_mem_infinitesimalIdeal (mem_infinitesimalIdeal_invSucc hU)
    (isUnit_iff_exists_inv.mpr ⟨y, hy⟩)

/-- For any free ultrafilter `U` on `ℕ`, the intermediate ordered integral domain
`CauchyUltrafilterQuot U` is non-Archimedean. -/
theorem not_archimedean_cauchyUltrafilterQuot {U : Ultrafilter ℕ} (hU : U.IsFree) :
    ¬ Archimedean (CauchyUltrafilterQuot U) := by
  intro hArch
  obtain ⟨n, hn⟩ := hArch.arch 1 (pos_cauchyQuotMk_invSucc U)
  have hmem : n • cauchyQuotMk U invSuccRealCauchy ∈ infinitesimalIdeal U :=
    (infinitesimalIdeal U).toAddSubmonoid.nsmul_mem (mem_infinitesimalIdeal_invSucc hU) n
  have hlt1 : |n • cauchyQuotMk U invSuccRealCauchy| < 1 := by
    simpa only [map_one] using
      (mem_infinitesimalIdeal_iff_forall_pos_abs_lt.mp hmem) 1 zero_lt_one
  exact lt_irrefl (1 : CauchyUltrafilterQuot U) (hn.trans_lt ((le_abs_self _).trans_lt hlt1))

/-- Sharpness characterization: `CauchyUltrafilterQuot U` is Archimedean if and only if `U` is not
free (i.e., `U` is principal). -/
theorem archimedean_cauchyUltrafilterQuot_iff_not_isFree (U : Ultrafilter ℕ) :
    Archimedean (CauchyUltrafilterQuot U) ↔ ¬ U.IsFree := by
  refine ⟨fun hArch hU ↦ not_archimedean_cauchyUltrafilterQuot hU hArch, fun hnot ↦ ?_⟩
  obtain ⟨k, rfl⟩ := U.le_cofinite_or_eq_pure.resolve_left ((isFree_iff U).not.mp hnot)
  refine ⟨fun x y hy ↦ ?_⟩
  obtain ⟨u, rfl⟩ := cauchyQuotMk_surjective (pure k) x
  obtain ⟨v, rfl⟩ := cauchyQuotMk_surjective (pure k) y
  have hvk : 0 < (v : ℕ → ℝ) k := by
    rw [← map_zero (cauchyQuotMk (pure k)), cauchyQuotMk_lt_iff, Ultrafilter.mem_pure] at hy
    exact hy
  obtain ⟨n, hn⟩ := Archimedean.arch ((u : ℕ → ℝ) k) hvk
  refine ⟨n, ?_⟩
  rw [← map_nsmul (cauchyQuotMk (pure k)), cauchyQuotMk_le_iff, Ultrafilter.mem_pure]
  exact hn

end Papers.arxiv_2106_00229

end
