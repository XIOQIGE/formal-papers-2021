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

public import Mathlib.Algebra.Order.Ring.StandardPart
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.Congruence.Hom

/-!
# Shared Carriers for Ultrafilter-Refined Cauchy Sequence Quotients

Core definitions and basic API for Section 2 of Bottazzi–Katz (`arXiv:2106.00229`):
`realCauchySubring`, `constRealCauchyRingHom`, `cauchyLimRingHom`,
`cauchyUltrafilterRingCon`, `CauchyUltrafilterQuot`, `cauchyQuotMk`, and `toGermRingHom`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2106_00229

open Filter
open scoped Topology

/-- The subring $C \subseteq \mathbb{R}^{\mathbb{N}}$ of Cauchy sequences of real numbers. -/
def realCauchySubring : Subring (ℕ → ℝ) where
  carrier := {u : ℕ → ℝ | CauchySeq u}
  mul_mem' {u v} hu hv := by
    obtain ⟨lu, hlu⟩ := cauchySeq_tendsto_of_complete hu
    obtain ⟨lv, hlv⟩ := cauchySeq_tendsto_of_complete hv
    exact (hlu.mul hlv).cauchySeq
  one_mem' := cauchySeq_const 1
  add_mem' {u v} hu hv := by
    obtain ⟨lu, hlu⟩ := cauchySeq_tendsto_of_complete hu
    obtain ⟨lv, hlv⟩ := cauchySeq_tendsto_of_complete hv
    exact (hlu.add hlv).cauchySeq
  zero_mem' := cauchySeq_const 0
  neg_mem' {u} hu := by
    obtain ⟨lu, hlu⟩ := cauchySeq_tendsto_of_complete hu
    exact hlu.neg.cauchySeq

/-- Set-level unfolding of `realCauchySubring`. -/
theorem realCauchySubring_def :
    (realCauchySubring : Set (ℕ → ℝ)) = {u : ℕ → ℝ | CauchySeq u} := rfl

/-- A real sequence belongs to `realCauchySubring` if and only if it is Cauchy. -/
@[simp]
theorem mem_realCauchySubring_iff {u : ℕ → ℝ} : u ∈ realCauchySubring ↔ CauchySeq u := Iff.rfl

/-- The injective ring homomorphism embedding `ℝ` into `realCauchySubring` as constant
sequences. -/
def constRealCauchyRingHom : ℝ →+* realCauchySubring where
  toFun r := ⟨fun _ : ℕ ↦ r, cauchySeq_const r⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `constRealCauchyRingHom`. -/
theorem constRealCauchyRingHom_def (r : ℝ) :
    constRealCauchyRingHom r = ⟨fun _ : ℕ ↦ r, cauchySeq_const r⟩ := rfl

/-- Coordinatewise evaluation of `constRealCauchyRingHom`. -/
@[simp]
theorem constRealCauchyRingHom_coe_apply (r : ℝ) (i : ℕ) :
    (constRealCauchyRingHom r : ℕ → ℝ) i = r := rfl

/-- The classical limit ring homomorphism $C \to \mathbb{R}$ sending each real Cauchy sequence to
its limit along `Filter.atTop`. -/
def cauchyLimRingHom : realCauchySubring →+* ℝ where
  toFun u := limUnder Filter.atTop (u : ℕ → ℝ)
  map_one' := tendsto_const_nhds.limUnder_eq
  map_mul' u v := by
    obtain ⟨lu, hlu⟩ := cauchySeq_tendsto_of_complete u.2
    obtain ⟨lv, hlv⟩ := cauchySeq_tendsto_of_complete v.2
    exact hlu.limUnder_eq ▸ hlv.limUnder_eq ▸ (hlu.mul hlv).limUnder_eq
  map_zero' := tendsto_const_nhds.limUnder_eq
  map_add' u v := by
    obtain ⟨lu, hlu⟩ := cauchySeq_tendsto_of_complete u.2
    obtain ⟨lv, hlv⟩ := cauchySeq_tendsto_of_complete v.2
    exact hlu.limUnder_eq ▸ hlv.limUnder_eq ▸ (hlu.add hlv).limUnder_eq

/-- Definitional unfolding of `cauchyLimRingHom` via `limUnder Filter.atTop`. -/
theorem cauchyLimRingHom_def (u : realCauchySubring) :
    cauchyLimRingHom u = limUnder Filter.atTop (u : ℕ → ℝ) := rfl

/-- Every `u : realCauchySubring` converges along `Filter.atTop` to `cauchyLimRingHom u`. -/
theorem tendsto_cauchyLimRingHom (u : realCauchySubring) :
    Filter.Tendsto (u : ℕ → ℝ) Filter.atTop (nhds (cauchyLimRingHom u)) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete u.2
  rw [cauchyLimRingHom_def, hl.limUnder_eq]
  exact hl

/-- Uniqueness characterization of `cauchyLimRingHom`. -/
theorem cauchyLimRingHom_eq_iff_tendsto {u : realCauchySubring} {l : ℝ} :
    cauchyLimRingHom u = l ↔ Filter.Tendsto (u : ℕ → ℝ) Filter.atTop (nhds l) :=
  ⟨fun h ↦ h ▸ tendsto_cauchyLimRingHom u,
    fun hl ↦ tendsto_nhds_unique (tendsto_cauchyLimRingHom u) hl⟩

/-- The classical limit of the constant sequence `r` is `r`. -/
@[simp]
theorem cauchyLimRingHom_const (r : ℝ) : cauchyLimRingHom (constRealCauchyRingHom r) = r :=
  cauchyLimRingHom_eq_iff_tendsto.mpr tendsto_const_nhds

/-- The ultrafilter-refined ring congruence $\sim_U$ on `realCauchySubring`. -/
def cauchyUltrafilterRingCon (U : Ultrafilter ℕ) : RingCon realCauchySubring where
  r u v := {i : ℕ | (u : ℕ → ℝ) i = (v : ℕ → ℝ) i} ∈ U
  iseqv :=
    { refl := fun _ ↦ Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ rfl
      symm := fun h ↦ Filter.mem_of_superset h fun _ hi ↦ hi.symm
      trans := fun h₁ h₂ ↦
        Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun _ ⟨h₁i, h₂i⟩ ↦ h₁i.trans h₂i }
  add' h₁ h₂ :=
    Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun _ ⟨h₁i, h₂i⟩ ↦ congr_arg₂ (· + ·) h₁i h₂i
  mul' h₁ h₂ :=
    Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun _ ⟨h₁i, h₂i⟩ ↦ congr_arg₂ (· * ·) h₁i h₂i

/-- Definitional unfolding of `cauchyUltrafilterRingCon U`. -/
theorem cauchyUltrafilterRingCon_def (U : Ultrafilter ℕ) (u v : realCauchySubring) :
    cauchyUltrafilterRingCon U u v = ({i : ℕ | (u : ℕ → ℝ) i = (v : ℕ → ℝ) i} ∈ U) := rfl

/-- Characterization of `cauchyUltrafilterRingCon U`. -/
@[simp]
theorem cauchyUltrafilterRingCon_rel_iff {U : Ultrafilter ℕ} {u v : realCauchySubring} :
    cauchyUltrafilterRingCon U u v ↔ {i : ℕ | (u : ℕ → ℝ) i = (v : ℕ → ℝ) i} ∈ U := Iff.rfl

/-- The intermediate quotient ring $D_U = C / \!\sim_U$. -/
def CauchyUltrafilterQuot (U : Ultrafilter ℕ) : Type :=
  (cauchyUltrafilterRingCon U).Quotient

instance instCommRingCauchyUltrafilterQuot (U : Ultrafilter ℕ) :
    CommRing (CauchyUltrafilterQuot U) :=
  inferInstanceAs (CommRing (cauchyUltrafilterRingCon U).Quotient)

instance instInhabitedCauchyUltrafilterQuot (U : Ultrafilter ℕ) :
    Inhabited (CauchyUltrafilterQuot U) := ⟨0⟩

/-- The canonical surjective quotient ring homomorphism $C \to D_U$. -/
def cauchyQuotMk (U : Ultrafilter ℕ) : realCauchySubring →+* CauchyUltrafilterQuot U :=
  (cauchyUltrafilterRingCon U).mk'

/-- Definitional unfolding of `cauchyQuotMk`. -/
theorem cauchyQuotMk_def (U : Ultrafilter ℕ) :
    cauchyQuotMk U = (cauchyUltrafilterRingCon U).mk' := rfl

/-- The canonical projection `cauchyQuotMk U` is surjective. -/
theorem cauchyQuotMk_surjective (U : Ultrafilter ℕ) : Function.Surjective (cauchyQuotMk U) :=
  (cauchyUltrafilterRingCon U).mk'_surjective

/-- Induction principle for `CauchyUltrafilterQuot U` along `cauchyQuotMk U`. -/
@[elab_as_elim]
private theorem cauchyQuot_inductionOn {U : Ultrafilter ℕ}
    {motive : CauchyUltrafilterQuot U → Prop} (x : CauchyUltrafilterQuot U)
    (h : ∀ u : realCauchySubring, motive (cauchyQuotMk U u)) : motive x := by
  obtain ⟨u, rfl⟩ := cauchyQuotMk_surjective U x
  exact h u

/-- Two Cauchy sequences project to the same element of `CauchyUltrafilterQuot U` iff they
agree on a member set of `U`. -/
@[simp]
theorem cauchyQuotMk_eq_iff {U : Ultrafilter ℕ} {u v : realCauchySubring} :
    cauchyQuotMk U u = cauchyQuotMk U v ↔ {i : ℕ | (u : ℕ → ℝ) i = (v : ℕ → ℝ) i} ∈ U :=
  (cauchyUltrafilterRingCon U).eq

/-- A Cauchy sequence projects to `0` in `CauchyUltrafilterQuot U` iff its zero set lies in `U`. -/
@[simp]
theorem cauchyQuotMk_eq_zero_iff {U : Ultrafilter ℕ} {u : realCauchySubring} :
    cauchyQuotMk U u = 0 ↔ {i : ℕ | (u : ℕ → ℝ) i = 0} ∈ U := by
  rw [← map_zero (cauchyQuotMk U), cauchyQuotMk_eq_iff]
  rfl

/-- The natural injective ring homomorphism $D_U \to \mathbb{R}^{\mathbb{N}} / U$. -/
def toGermRingHom (U : Ultrafilter ℕ) :
    CauchyUltrafilterQuot U →+* Filter.Germ (U : Filter ℕ) ℝ :=
  (cauchyUltrafilterRingCon U).lift
    ((Filter.Germ.coeRingHom (U : Filter ℕ)).comp realCauchySubring.subtype)
    fun _ _ h ↦ Filter.Germ.coe_eq.mpr h

/-- `toGermRingHom U` maps the quotient class of `u` to the germ of `u` along `U`. -/
@[simp]
theorem toGermRingHom_cauchyQuotMk (U : Ultrafilter ℕ) (u : realCauchySubring) :
    toGermRingHom U (cauchyQuotMk U u) = ((u : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- The natural homomorphism `toGermRingHom U` is injective. -/
theorem toGermRingHom_injective (U : Ultrafilter ℕ) : Function.Injective (toGermRingHom U) := by
  intro x y hxy
  induction x using cauchyQuot_inductionOn with | h u
  induction y using cauchyQuot_inductionOn with | h v
  exact cauchyQuotMk_eq_iff.mpr (Filter.Germ.coe_eq.mp hxy)

/-- Injectivity equivalence for `toGermRingHom U`. -/
@[simp]
theorem toGermRingHom_inj {U : Ultrafilter ℕ} {x y : CauchyUltrafilterQuot U} :
    toGermRingHom U x = toGermRingHom U y ↔ x = y :=
  (toGermRingHom_injective U).eq_iff

/-- `toGermRingHom U x = 0` if and only if `x = 0`. -/
@[simp]
theorem toGermRingHom_eq_zero_iff {U : Ultrafilter ℕ} {x : CauchyUltrafilterQuot U} :
    toGermRingHom U x = 0 ↔ x = 0 :=
  map_eq_zero_iff (toGermRingHom U) (toGermRingHom_injective U)

instance instIsDomainCauchyUltrafilterQuot (U : Ultrafilter ℕ) :
    IsDomain (CauchyUltrafilterQuot U) :=
  (toGermRingHom_injective U).isDomain (toGermRingHom U)

instance instLinearOrderCauchyUltrafilterQuot (U : Ultrafilter ℕ) :
    LinearOrder (CauchyUltrafilterQuot U) :=
  LinearOrder.lift' (toGermRingHom U) (toGermRingHom_injective U)

instance instIsStrictOrderedRingCauchyUltrafilterQuot (U : Ultrafilter ℕ) :
    IsStrictOrderedRing (CauchyUltrafilterQuot U) :=
  Function.Injective.isStrictOrderedRing (toGermRingHom U)
    (map_zero _) (map_one _) (map_add _) (map_mul _) Iff.rfl Iff.rfl

/-- `toGermRingHom U` reflects and preserves `≤`. -/
@[simp] theorem toGermRingHom_le_iff {U : Ultrafilter ℕ} {x y : CauchyUltrafilterQuot U} :
    toGermRingHom U x ≤ toGermRingHom U y ↔ x ≤ y := Iff.rfl

/-- `toGermRingHom U` reflects and preserves `<`. -/
@[simp] theorem toGermRingHom_lt_iff {U : Ultrafilter ℕ} {x y : CauchyUltrafilterQuot U} :
    toGermRingHom U x < toGermRingHom U y ↔ x < y := Iff.rfl

/-- Non-strict order comparison of Cauchy sequence classes in `CauchyUltrafilterQuot U` via `U`. -/
@[simp] theorem cauchyQuotMk_le_iff {U : Ultrafilter ℕ} {u v : realCauchySubring} :
    cauchyQuotMk U u ≤ cauchyQuotMk U v ↔ {i : ℕ | (u : ℕ → ℝ) i ≤ (v : ℕ → ℝ) i} ∈ U :=
  Filter.Germ.coe_le

/-- Strict order comparison of Cauchy sequence classes in `CauchyUltrafilterQuot U` via `U`. -/
@[simp] theorem cauchyQuotMk_lt_iff {U : Ultrafilter ℕ} {u v : realCauchySubring} :
    cauchyQuotMk U u < cauchyQuotMk U v ↔ {i : ℕ | (u : ℕ → ℝ) i < (v : ℕ → ℝ) i} ∈ U :=
  Filter.Germ.coe_lt

end Papers.arxiv_2106_00229

end
