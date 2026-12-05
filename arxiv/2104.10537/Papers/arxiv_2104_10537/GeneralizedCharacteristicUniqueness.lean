module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10537.CharacteristicNesting
public import Papers.arxiv_2104_10537.GeneralizedCharacteristics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Generalized Characteristic Uniqueness and Section 3 Errata Counterexamples

Formalizes Lemma `` part (ii) (`arXiv:2104.10537v1`, lines 780--902) and
counterexamples to the three Section 3 errata on canonical carriers under standard Lean axioms.

## Main declarations

- `eq_bdryCharCurve_of_monotoneOn_charTriangle`: uniqueness of boundary monotone-triangle
  extensions `Y t = bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t` on `[ξ, ∞)` (`ξ > 0`, `(0, ξ) ∉ S`).
- `origBMinusSet`, `origBPlusSet`, `origBMinus`, `origBPlus`: literal paper definitions of
  $B^\pm(\xi, t)$ and $b^\pm(\xi, t)$ (lines 801--822).
- `erratum_contcurves_orig_B_counterexample`: `origBMinus = 1/2 > 1 - ξ = origBPlus` on `(1/2, 1)`.
- `erratum_contcurves_Sb_nonmonotone_counterexample`: `(0, 1) ∈ S_b(3) \ S_b(11/10)`.
- `erratum_contcurves_nesting_counterexample`: `(1, 0) ∉ S` while `t ↦ Δ(X(1, t), t)` fails
  `MonotoneOn` on `[0, ∞)` since `(0, 11/10) ∈ Δ(0, 11/10) \ Δ(1, 3)`.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Lemma `` part (ii) (line 784):
    `eq_bdryCharCurve_of_monotoneOn_charTriangle`.
  - Literal definitions & errata (lines 801--822, 851, 866--902): `origBMinusSet`,
    `origBPlusSet`, `origBMinus`, `origBPlus`, `erratum_contcurves_orig_B_counterexample`,
    `erratum_contcurves_Sb_nonmonotone_counterexample`, `erratum_contcurves_nesting_counterexample`.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology

namespace Papers.arxiv_2104_10537

/-! ### 1. Boundary Characteristic Uniqueness -/

section BoundaryUniqueness

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Unconditional uniqueness of boundary monotone-triangle extensions: if `Y ξ = 0` (`ξ > 0`),
`(0, ξ) ∉ exceptionalSet`, `Y t ≥ 0` on `[ξ, ∞)`, and `t ↦ Δ(Y t, t)` is monotone on `[ξ, ∞)`,
then `Y t = bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t` for all `t ≥ ξ`. -/
theorem eq_bdryCharCurve_of_monotoneOn_charTriangle {ξ : ℝ} (hξ : 0 < ξ)
    (hnot : ((0 : ℝ), ξ) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b)
    {Y : ℝ → ℝ} (hYξ : Y ξ = 0) (hY_nn : ∀ t ≥ ξ, 0 ≤ Y t)
    (hmono : MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (Y t) t) (Set.Ici ξ))
    {t : ℝ} (ht : ξ ≤ t) :
    Y t = bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := by
  rcases ht.eq_or_lt with rfl | hξt
  · rw [bdryCharCurve_self, hYξ]
  rw [bdryCharCurve_of_lt hξt]
  have ht_pos : 0 < t := hξ.trans hξt
  let x := Y t
  have hx0 : 0 ≤ x := hY_nn t ht
  have hmem : ((0 : ℝ), ξ) ∈ charTriangle ρ₀ u₀ ρ_b u_b x t := by
    have h := hmono Set.self_mem_Ici ht ht (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (Y ξ) ξ)
    rwa [hYξ] at h
  rcases hx0.eq_or_lt with hx0' | hx_pos
  · have hx_eq0 : x = 0 := hx0'.symm
    change x = bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t
    rw [hx_eq0] at hmem ⊢
    have hFG0 : initPotential ρ₀ u₀ 0 t ≤ bdryPotential ρ_b u_b 0 t := by
      by_contra! hG
      rw [charTriangle_zero_of_bdry_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        ht_pos.le hG, Set.mem_singleton_iff] at hmem
      exact hξt.ne (Prod.ext_iff.mp hmem).2
    have hupper : ∀ w > 0, w ∈ bdryUpperSet ρ₀ u₀ ρ_b u_b ξ t := fun w hw ↦ by
      refine mem_bdryUpperSet_iff.mpr ⟨hw.le, ?_⟩
      rcases hFG0.lt_or_eq with hFlt0 | hFeq0
      · left
        linarith [antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hw.le,
          monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
            le_rfl hw.le hw.le]
      · have h0E : (0 : ℝ) ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
          mem_equalPotentialSet_iff.mpr ⟨le_rfl, hFeq0⟩
        have hneE : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨0, h0E⟩
        have hK := isCompact_equalPotentialSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le
        have hl0 : equalLeft ρ₀ u₀ ρ_b u_b t = 0 := by
          refine le_antisymm ?_ (equalLeft_le_equalRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le hneE).1
          rw [equalLeft_def]; exact csInf_le hK.bddBelow h0E
        rcases lt_or_ge (equalRight ρ₀ u₀ ρ_b u_b t) w with hrw | hwr
        · exact Or.inl (initPotential_lt_bdryPotential_of_equalRight_lt hρ₀_meas hu₀_meas hρ₀_pos
            hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le hneE hrw)
        · have hint_ne : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty :=
            (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
              hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le).mpr ⟨hneE, by linarith⟩
          have hτ0 := (tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas hu₀_meas
            hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
            ht_pos hint_ne w ⟨by linarith, hwr⟩).1
          exact Or.inr (hτ0 ▸ hξ)
    have hR_le : bdryCharRight ρ₀ u₀ ρ_b u_b ξ t ≤ 0 := by
      by_contra! hR_pos
      have hle := csInf_le (bddBelow_bdryUpperSet ξ t)
        (hupper (bdryCharRight ρ₀ u₀ ρ_b u_b ξ t / 2) (half_pos hR_pos))
      rw [← bdryCharRight_def] at hle; linarith
    have hL0 := bdryCharLeft_nonneg (ρ₀ := ρ₀) (u₀ := u₀) (ρ_b := ρ_b) (u_b := u_b) ξ t
    have hLR := bdryCharLeft_le_bdryCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ ht_pos.le
    linarith
  · have hno_init : ∀ y₀ ≥ 0, ((0 : ℝ), ξ) ∉ segment ℝ (y₀, (0 : ℝ)) (x, t) :=
      fun y₀ hy₀ ⟨u, v, hu, hv, _, hq⟩ ↦ by
        have hx_eq := (Prod.ext_iff.mp hq).1; have ht_eq := (Prod.ext_iff.mp hq).2
        simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
          zero_add] at hx_eq ht_eq
        have hv_pos : 0 < v := lt_of_not_ge fun hv0 ↦ by
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hv0 ht_pos.le]
        nlinarith [mul_nonneg hu hy₀, mul_pos hv_pos hx_pos]
    have hseg_τ : ∀ {τ₀ : ℝ}, ((0 : ℝ), ξ) ∈ segment ℝ (x, t) ((0 : ℝ), τ₀) → ξ = τ₀ :=
      fun {τ₀} ⟨u, v, hu, _, huv, hq⟩ ↦ by
        have hx_eq := (Prod.ext_iff.mp hq).1; have ht_eq := (Prod.ext_iff.mp hq).2
        simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
          add_zero] at hx_eq ht_eq
        have hu0 : u = 0 := le_antisymm (le_of_not_gt fun hp ↦ by nlinarith [mul_pos hp hx_pos]) hu
        have hv1 : v = 1 := by linarith
        rw [hu0, hv1, zero_mul, one_mul, zero_add] at ht_eq; exact ht_eq.symm
    have hGF_le : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t := by
      by_contra! hF
      obtain ⟨y₀, hy₀, hseg⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas hρ₀_pos
        hρ₀_bdd hu₀_bdd hx_pos.ne' hF).mp hmem
      exact hno_init y₀ ((yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).trans hy₀.1)
        hseg
    have hξ_le_tauMax : ξ ≤ tauMax ρ_b u_b x t := by
      rcases hGF_le.lt_or_eq with hGlt | hGeq
      · obtain ⟨τ₀, hτ₀, hseg⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos
          hub_pos hρb_bdd hub_bdd hx_pos.le hGlt).mp hmem
        exact (hseg_τ hseg).symm ▸ hτ₀.2
      · rcases (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
            hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos.le ht_pos hGeq.symm).mp hmem with
          ⟨y₀, hy₀, hseg⟩ | ⟨τ₀, hτ₀, hseg⟩
        · exact False.elim (hno_init y₀ hy₀.1 hseg)
        · exact (hseg_τ hseg).symm ▸ hτ₀.2
    let L := bdryCharLeft ρ₀ u₀ ρ_b u_b ξ t
    let R := bdryCharRight ρ₀ u₀ ρ_b u_b ξ t
    have hLR : L = R := bdryCharLeft_eq_bdryCharRight_of_notMem hξ ht_pos hnot
    change x = L; refine le_antisymm ?_ ?_
    · rw [hLR]; by_contra! hRx
      let x' := (R + x) / 2
      have hR0 : 0 ≤ R := hLR ▸ bdryCharLeft_nonneg ξ t
      have hx'_pos : 0 < x' := by dsimp only [x']; linarith
      have hx'x : x' < x := by dsimp only [x']; linarith
      have hx'_mem := mem_bdryUpperSet_of_bdryCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le
        (by dsimp only [x']; linarith : R < x')
      rw [mem_bdryUpperSet_iff] at hx'_mem
      rcases hx'_mem.2 with hFG' | hτ'
      · linarith [antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t hx'x.le,
          monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
            hx'_pos.le hx_pos.le hx'x.le]
      · linarith [tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hx'_pos.le hx'x t]
    · by_contra! hxL
      let x' := (x + L) / 2
      have hx'_pos : 0 < x' := by dsimp only [x']; linarith
      have hxx' : x < x' := by dsimp only [x']; linarith
      have hx'_mem := mem_bdryLowerSet_of_lt_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le hx'_pos.le
        (by dsimp only [x']; linarith : x' < L)
      rw [mem_bdryLowerSet_iff] at hx'_mem
      rcases hGF_le.lt_or_eq with hGlt | hGeq
      · obtain ⟨τ₀, hτ₀, hseg⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas hρb_pos
          hub_pos hρb_bdd hub_bdd hx_pos.le hGlt).mp hmem
        have hτx_le : tauMin ρ_b u_b x t ≤ ξ := (hseg_τ hseg).symm ▸ hτ₀.1
        linarith [hx'_mem.2.2, tauMax_le_tauMin_of_space_lt hρb_meas hub_meas hρb_pos hub_pos
          hρb_bdd hub_bdd hx_pos.le hxx' t, tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos
          hρb_bdd hub_bdd hx'_pos.le t]
      · have hF_mono := antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd t
          hxx'.le
        have hG_mono := monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
          hub_bdd t hx_pos.le hx'_pos.le hxx'.le
        have hx_memE : x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
          mem_equalPotentialSet_iff.mpr ⟨hx_pos.le, hGeq.symm⟩
        have hx'_memE : x' ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
          mem_equalPotentialSet_iff.mpr ⟨hx'_pos.le, by linarith [hx'_mem.2.1]⟩
        have hneE : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨x, hx_memE⟩
        have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le hneE
        have hint_ne : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty :=
          (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht_pos.le).mpr
            ⟨hneE, (hIcc ▸ hx_memE).1.trans_lt (hxx'.trans_le (hIcc ▸ hx'_memE).2)⟩
        have hτ'_zero := (tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas
          hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          ht_pos hint_ne x' ⟨(hIcc ▸ hx_memE).1.trans_lt hxx', (hIcc ▸ hx'_memE).2⟩).1
        linarith [hx'_mem.2.2]

end BoundaryUniqueness

/-! ### 2. Literal Paper Boundary Brackets and Counterexample -/

section OriginalBoundaryBrackets

/-- Literal boundary lower-bracket set $B^-(\xi, t)$ with the paper's typo $F \ge G$
(omitting the $F < G$ branch) and $\tau_*(x, t) < \xi$. -/
def origBMinusSet (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : Set ℝ :=
  {x ∈ Set.Ici 0 | bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧ tauMin ρ_b u_b x t < ξ}

/-- Literal boundary upper-bracket set $B^+(\xi, t)$ with $\tau_*(x, t) > \xi$. -/
def origBPlusSet (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : Set ℝ :=
  {x ∈ Set.Ici 0 | bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧ ξ < tauMin ρ_b u_b x t}

/-- Literal endpoint $b^-(\xi, t) = \sup B^-(\xi, t)$ when nonempty and $0$ otherwise. -/
noncomputable def origBMinus (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  ite (h := Classical.propDecidable _) (origBMinusSet ρ₀ u₀ ρ_b u_b ξ t).Nonempty
    (sSup (origBMinusSet ρ₀ u₀ ρ_b u_b ξ t)) 0

/-- Literal endpoint $b^+(\xi, t) = \sup B^+(\xi, t)$ when nonempty and $0$ otherwise. -/
noncomputable def origBPlus (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  ite (h := Classical.propDecidable _) (origBPlusSet ρ₀ u₀ ρ_b u_b ξ t).Nonempty
    (sSup (origBPlusSet ρ₀ u₀ ρ_b u_b ξ t)) 0

/-- Unfolding equation for `origBMinusSet`. -/
theorem origBMinusSet_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    origBMinusSet ρ₀ u₀ ρ_b u_b ξ t =
      {x ∈ Set.Ici 0 |
        bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧ tauMin ρ_b u_b x t < ξ} := by rfl

/-- Unfolding equation for `origBPlusSet`. -/
theorem origBPlusSet_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    origBPlusSet ρ₀ u₀ ρ_b u_b ξ t =
      {x ∈ Set.Ici 0 |
        bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧ ξ < tauMin ρ_b u_b x t} := by rfl

/-- Membership characterization for `origBMinusSet`. -/
@[simp, grind =]
theorem mem_origBMinusSet_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {ξ t x : ℝ} :
    x ∈ origBMinusSet ρ₀ u₀ ρ_b u_b ξ t ↔
      0 ≤ x ∧ bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧
        tauMin ρ_b u_b x t < ξ := by rfl

/-- Membership characterization for `origBPlusSet`. -/
@[simp, grind =]
theorem mem_origBPlusSet_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {ξ t x : ℝ} :
    x ∈ origBPlusSet ρ₀ u₀ ρ_b u_b ξ t ↔
      0 ≤ x ∧ bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t ∧
        ξ < tauMin ρ_b u_b x t := by rfl

/-- Unfolding equation for `origBMinus`. -/
theorem origBMinus_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    origBMinus ρ₀ u₀ ρ_b u_b ξ t =
      ite (h := Classical.propDecidable _) (origBMinusSet ρ₀ u₀ ρ_b u_b ξ t).Nonempty
        (sSup (origBMinusSet ρ₀ u₀ ρ_b u_b ξ t)) 0 := by rfl

/-- Unfolding equation for `origBPlus`. -/
theorem origBPlus_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (ξ t : ℝ) :
    origBPlus ρ₀ u₀ ρ_b u_b ξ t =
      ite (h := Classical.propDecidable _) (origBPlusSet ρ₀ u₀ ρ_b u_b ξ t).Nonempty
        (sSup (origBPlusSet ρ₀ u₀ ρ_b u_b ξ t)) 0 := by rfl

private lemma integral_affine (a b c₁ c₀ : ℝ) :
    (∫ η in a..b, (c₁ * η + c₀)) = c₁ * (b ^ 2 - a ^ 2) / 2 + c₀ * (b - a) := by
  have hderiv : ∀ η ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ c₁ / 2 * s ^ 2 + c₀ * s) (c₁ * η + c₀) η := fun η _ ↦ by
    have h := (((hasDerivAt_id η).mul (hasDerivAt_id η)).const_mul (c₁ / 2)).add
      ((hasDerivAt_id η).const_mul c₀)
    exact (h.congr_deriv (by simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (by ext s; simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun η : ℝ ↦ c₁ * η + c₀).intervalIntegrable a b)]
  ring

/-- Counterexample showing that the literal paper definitions `origBMinus` and `origBPlus` satisfy
`origBMinus = 1 / 2 > 1 - ξ = origBPlus` on the entire open interval `(1 / 2, 1)` at `t = 1` for
constant unit data `ρ₀ ≡ 1, u₀ ≡ 0, ρ_b ≡ 1, u_b ≡ 1`. -/
theorem erratum_contcurves_orig_B_counterexample :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun _ ↦ 0
    let ρ_b : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun _ ↦ 1
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧ Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ t ≥ 0, 0 < ρ_b t) ∧ (∀ t ≥ 0, 0 < u_b t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧ Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      ∀ ξ ∈ Set.Ioo (1 / 2 : ℝ) 1,
        origBMinus ρ₀ u₀ ρ_b u_b ξ 1 = 1 / 2 ∧
          origBPlus ρ₀ u₀ ρ_b u_b ξ 1 = 1 - ξ ∧
          origBMinus ρ₀ u₀ ρ_b u_b ξ 1 ≠ origBPlus ρ₀ u₀ ρ_b u_b ξ 1 := by
  classical
  intro ρ₀ u₀ ρ_b u_b
  have hF_eval (y x : ℝ) : initPotentialFun ρ₀ u₀ y x 1 = y ^ 2 / 2 - x * y := by
    rw [initPotentialFun_apply, show (∫ η in (0 : ℝ)..y, (1 * u₀ η + η - x) * ρ₀ η) =
        ∫ η in (0 : ℝ)..y, (1 * η + (-x)) from
      intervalIntegral.integral_congr fun η _ ↦ by dsimp only [u₀, ρ₀]; ring, integral_affine]
    ring
  have hG_eval (τ x : ℝ) : bdryPotentialFun ρ_b u_b τ x 1 = τ ^ 2 / 2 + (x - 1) * τ := by
    rw [bdryPotentialFun_apply, show (∫ η in (0 : ℝ)..τ, (x - u_b η * (1 - η)) * ρ_b η * u_b η) =
        ∫ η in (0 : ℝ)..τ, (1 * η + (x - 1)) from
      intervalIntegral.integral_congr fun η _ ↦ by dsimp only [u_b, ρ_b]; ring, integral_affine]
    ring
  have hF_min {x : ℝ} (hx : 0 ≤ x) : initPotential ρ₀ u₀ x 1 = -x ^ 2 / 2 := by
    refine IsLeast.csInf_eq ⟨⟨x, hx, by dsimp only; rw [hF_eval]; ring⟩, ?_⟩
    rintro _ ⟨y, _, rfl⟩; dsimp only; rw [hF_eval]; nlinarith [sq_nonneg (y - x)]
  have hG_le1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      bdryPotential ρ_b u_b x 1 = -(1 - x) ^ 2 / 2 ∧ tauMin ρ_b u_b x 1 = 1 - x := by
    have hG_val : bdryPotential ρ_b u_b x 1 = -(1 - x) ^ 2 / 2 := by
      refine IsLeast.csInf_eq ⟨⟨1 - x, sub_nonneg.mpr hx1, by dsimp only; rw [hG_eval]; ring⟩, ?_⟩
      rintro _ ⟨τ, _, rfl⟩; dsimp only; rw [hG_eval]; nlinarith [sq_nonneg (τ - (1 - x))]
    have harg : bdryArgmin ρ_b u_b x 1 = {1 - x} := by
      ext τ; simp only [mem_bdryArgmin_iff, hG_val, Set.mem_singleton_iff]; constructor
      · rintro ⟨_, heq⟩; rw [hG_eval] at heq
        linarith [(pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp (by linarith : (τ - (1 - x)) ^ 2 = 0)]
      · rintro rfl; exact ⟨sub_nonneg.mpr hx1, by rw [hG_eval]; ring⟩
    exact ⟨hG_val, by rw [tauMin_def, harg, csInf_singleton]⟩
  have hG_ge1 {x : ℝ} (hx1 : 1 ≤ x) : bdryPotential ρ_b u_b x 1 = 0 := by
    refine IsLeast.csInf_eq ⟨⟨0, le_rfl, by dsimp only; rw [hG_eval]; ring⟩, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [hG_eval]
    nlinarith [sq_nonneg τ, mul_nonneg (sub_nonneg.mpr hx1) hτ]
  have hGF_iff {x : ℝ} (hx : 0 ≤ x) :
      bdryPotential ρ_b u_b x 1 ≤ initPotential ρ₀ u₀ x 1 ↔ x ≤ 1 / 2 := by
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [(hG_le1 hx hx1).1, hF_min hx]; constructor <;> intro h <;> linarith
    · rw [hG_ge1 hx1.le, hF_min hx]; constructor <;> intro h <;> nlinarith
  refine ⟨measurable_const, measurable_const, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ₀]⟩,
    isBounded_iff_forall_norm_le.mpr ⟨0, by rintro _ ⟨_, _, rfl⟩; norm_num [u₀]⟩,
    measurable_const, measurable_const, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [ρ_b]⟩,
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [u_b]⟩, fun ξ hξ ↦ ?_⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ origBMinusSet ρ₀ u₀ ρ_b u_b ξ 1 := by
    refine mem_origBMinusSet_iff.mpr ⟨by norm_num, (hGF_iff (by norm_num)).mpr le_rfl, ?_⟩
    rw [(hG_le1 (by norm_num) (by norm_num)).2]; linarith [hξ.1]
  have hne_minus : (origBMinusSet ρ₀ u₀ ρ_b u_b ξ 1).Nonempty := ⟨1 / 2, hhalf_mem⟩
  have hminus : origBMinus ρ₀ u₀ ρ_b u_b ξ 1 = 1 / 2 := by
    rw [origBMinus_def, ite_eq_left_iff.mpr fun h ↦ absurd hne_minus h]
    exact IsGreatest.csSup_eq ⟨hhalf_mem, fun x hx ↦
      (hGF_iff (mem_origBMinusSet_iff.mp hx).1).mp (mem_origBMinusSet_iff.mp hx).2.1⟩
  have hBplus_eq : origBPlusSet ρ₀ u₀ ρ_b u_b ξ 1 = Set.Ico 0 (1 - ξ) := by
    ext x; simp only [mem_origBPlusSet_iff, Set.mem_Ico]; constructor
    · rintro ⟨hx0, hGF, hτ⟩
      have hx_half : x ≤ 1 / 2 := (hGF_iff hx0).mp hGF
      rw [(hG_le1 hx0 (by linarith)).2] at hτ; exact ⟨hx0, by linarith⟩
    · rintro ⟨hx0, hx_lt⟩
      refine ⟨hx0, (hGF_iff hx0).mpr (by linarith [hξ.1]), ?_⟩
      rw [(hG_le1 hx0 (by linarith [hξ.1])).2]; linarith
  have hplus : origBPlus ρ₀ u₀ ρ_b u_b ξ 1 = 1 - ξ := by
    have h0_lt : (0 : ℝ) < 1 - ξ := sub_pos.mpr hξ.2
    have hne : (origBPlusSet ρ₀ u₀ ρ_b u_b ξ 1).Nonempty :=
      ⟨0, hBplus_eq ▸ Set.left_mem_Ico.mpr h0_lt⟩
    rw [origBPlus_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h, hBplus_eq, csSup_Ico h0_lt]
  refine ⟨hminus, hplus, ?_⟩; rw [hminus, hplus]; linarith [hξ.1]

end OriginalBoundaryBrackets

/-! ### 3. Crossing-Data Counterexamples to `S_b` Antitonicity and Triangle Nesting -/

section CrossingCounterexamples

private lemma crossInit_admissible :
    Measurable (fun _ : ℝ ↦ (1 : ℝ)) ∧
      Measurable (fun y : ℝ ↦ if y ≤ 2 then (-40 : ℝ) else 0) ∧
      (∀ x : ℝ, 0 ≤ x → (0 : ℝ) < 1) ∧
      (∀ R ≥ 0, Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Icc 0 R)) ∧
      Bornology.IsBounded ((fun y : ℝ ↦ if y ≤ 2 then (-40 : ℝ) else 0) '' Set.Ici 0) :=
  ⟨measurable_const, Measurable.ite measurableSet_Iic measurable_const measurable_const,
    fun _ _ ↦ zero_lt_one,
    fun _ _ ↦ isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num⟩,
    isBounded_iff_forall_norm_le.mpr ⟨40, by
      rintro _ ⟨_, _, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩

private lemma crossBdry_admissible :
    Measurable (fun _ : ℝ ↦ (1 : ℝ)) ∧
      Measurable (fun η : ℝ ↦ if η ≤ 1 then (10 : ℝ) else 1 / 10) ∧
      (∀ t : ℝ, 0 ≤ t → (0 : ℝ) < 1) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < if t ≤ 1 then (10 : ℝ) else 1 / 10) ∧
      (∀ R ≥ 0, Bornology.IsBounded ((fun _ : ℝ ↦ (1 : ℝ)) '' Set.Icc 0 R)) ∧
      Bornology.IsBounded ((fun η : ℝ ↦ if η ≤ 1 then (10 : ℝ) else 1 / 10) '' Set.Ici 0) :=
  ⟨measurable_const, Measurable.ite measurableSet_Iic measurable_const measurable_const,
    fun _ _ ↦ zero_lt_one, fun t _ ↦ by split_ifs <;> norm_num,
    fun _ _ ↦ isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num⟩,
    isBounded_iff_forall_norm_le.mpr ⟨10, by
      rintro _ ⟨_, _, rfl⟩; dsimp only; split_ifs <;> norm_num⟩⟩

private lemma crossInit_eval {x t y : ℝ} (hy : 0 ≤ y) :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun η ↦ if η ≤ 2 then -40 else 0
    initPotentialFun ρ₀ u₀ y x t =
      if y ≤ 2 then y ^ 2 / 2 - (40 * t + x) * y
      else (2 - 80 * t - 2 * x) + ((y ^ 2 - 4) / 2 - x * (y - 2)) := by
  intro ρ₀ u₀
  have hle2 : ∀ z ∈ Set.Icc (0 : ℝ) 2,
      initPotentialFun ρ₀ u₀ z x t = z ^ 2 / 2 - (40 * t + x) * z := fun z hz ↦ by
    rw [initPotentialFun_apply, intervalIntegral.integral_of_le hz.1]
    have hcongr : (∫ η in Set.Ioc 0 z, (t * u₀ η + η - x) * ρ₀ η) =
        ∫ η in Set.Ioc 0 z, (1 * η + (-(40 * t + x))) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ by
        dsimp only [u₀, ρ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hη.2.trans hz.2) h]; ring
    rw [hcongr, ← intervalIntegral.integral_of_le hz.1, integral_affine]; ring
  split_ifs with hy2
  · exact hle2 y ⟨hy, hy2⟩
  · push Not at hy2
    have h2 := hle2 2 ⟨by norm_num, le_rfl⟩
    obtain ⟨hρ_meas, hu_meas, _, hρ_bdd, hu_bdd⟩ := crossInit_admissible
    have hsub := initPotentialFun_sub_eq_intervalIntegral hρ_meas hu_meas hρ_bdd hu_bdd
      (by norm_num : (0 : ℝ) ≤ 2) hy x t
    have hcongr : (∫ η in (2 : ℝ)..y, (t * u₀ η + η - x) * ρ₀ η) =
        ∫ η in (2 : ℝ)..y, (1 * η + (-x)) := by
      rw [intervalIntegral.integral_of_le hy2.le, intervalIntegral.integral_of_le hy2.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      dsimp only [u₀, ρ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hη.1)]; ring
    rw [hcongr, integral_affine] at hsub; linarith

private lemma crossBdry_eval {x t τ : ℝ} (hτ : 0 ≤ τ) :
    let ρ_b : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 10 else 1 / 10
    bdryPotentialFun ρ_b u_b τ x t =
      if τ ≤ 1 then 50 * τ ^ 2 + (10 * x - 100 * t) * τ
      else (50 + 10 * x - 100 * t) + ((τ ^ 2 - 1) / 200 + (x / 10 - t / 100) * (τ - 1)) := by
  intro ρ_b u_b
  have hle1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      bdryPotentialFun ρ_b u_b s x t = 50 * s ^ 2 + (10 * x - 100 * t) * s := fun s hs ↦ by
    rw [bdryPotentialFun_apply, intervalIntegral.integral_of_le hs.1]
    have hcongr : (∫ η in Set.Ioc 0 s, (x - u_b η * (t - η)) * ρ_b η * u_b η) =
        ∫ η in Set.Ioc 0 s, (100 * η + (10 * x - 100 * t)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ by
        dsimp only [u_b, ρ_b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hη.2.trans hs.2) h]; ring
    rw [hcongr, ← intervalIntegral.integral_of_le hs.1, integral_affine]; ring
  split_ifs with hτ1
  · exact hle1 τ ⟨hτ, hτ1⟩
  · push Not at hτ1
    have h1 := hle1 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨hρ_meas, hu_meas, _, _, hρ_bdd, hu_bdd⟩ := crossBdry_admissible
    have hsub := bdryPotentialFun_sub_eq_intervalIntegral hρ_meas hu_meas hρ_bdd hu_bdd
      zero_le_one hτ x t
    have hcongr : (∫ η in (1 : ℝ)..τ, (x - u_b η * (t - η)) * ρ_b η * u_b η) =
        ∫ η in (1 : ℝ)..τ, ((1 / 100 : ℝ) * η + (x / 10 - t / 100)) := by
      rw [intervalIntegral.integral_of_le hτ1.le, intervalIntegral.integral_of_le hτ1.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
      dsimp only [u_b, ρ_b]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hη.1)]; ring
    rw [hcongr, integral_affine] at hsub; linarith

private lemma crossInit_Icc_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) {t : ℝ} (ht1 : 1 ≤ t) :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun y ↦ if y ≤ 2 then -40 else 0
    initPotential ρ₀ u₀ x t = -80 * t - 2 * x + 2 ∧ initArgmin ρ₀ u₀ x t = {2} := by
  intro ρ₀ u₀
  have hF_eq : initPotential ρ₀ u₀ x t = -80 * t - 2 * x + 2 := by
    refine IsLeast.csInf_eq ⟨⟨2, by norm_num, ?_⟩, ?_⟩
    · dsimp only; rw [crossInit_eval (by norm_num)]; simp only [le_refl, ↓reduceIte]; ring
    · rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [crossInit_eval hy]; split_ifs with hy2
      · have hid : y ^ 2 / 2 - (40 * t + x) * y - (-80 * t - 2 * x + 2) =
            (2 - y) * (80 * t + 2 * x - 2 - y) / 2 := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (by linarith : 0 ≤ 80 * t + 2 * x - 2 - y)]
      · push Not at hy2
        have hid : (2 - 80 * t - 2 * x) + ((y ^ 2 - 4) / 2 - x * (y - 2)) - (-80 * t - 2 * x + 2) =
            (y - 2) * ((y + 2) - 2 * x) / 2 := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hy2.le) (by linarith : 0 ≤ (y + 2) - 2 * x)]
  have harg : initArgmin ρ₀ u₀ x t = {2} := by
    ext y; simp only [mem_initArgmin_iff, hF_eq, Set.mem_singleton_iff]; constructor
    · rintro ⟨hy, heq⟩; rw [crossInit_eval hy] at heq; split_ifs at heq with hy2
      · rcases mul_eq_zero.mp (by linarith : (2 - y) * (80 * t + 2 * x - 2 - y) = 0) with
          h0 | h0 <;> linarith
      · push Not at hy2; nlinarith [mul_pos (sub_pos.mpr hy2) (by linarith : 0 < y + 2 - 2 * x)]
    · rintro rfl
      refine ⟨by norm_num, ?_⟩
      rw [crossInit_eval (by norm_num)]; simp only [le_refl, ↓reduceIte]; ring
  exact ⟨hF_eq, harg⟩

private lemma crossBdry_three_Icc {x : ℝ} (hx15 : 1 / 5 ≤ x) (hx1 : x ≤ 1) :
    let ρ_b : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 10 else 1 / 10
    bdryPotential ρ_b u_b x 3 = 10 * x - 250 ∧ bdryArgmin ρ_b u_b x 3 = {1} := by
  intro ρ_b u_b
  have hG_eq : bdryPotential ρ_b u_b x 3 = 10 * x - 250 := by
    refine IsLeast.csInf_eq ⟨⟨1, zero_le_one, ?_⟩, ?_⟩
    · dsimp only; rw [crossBdry_eval zero_le_one]; simp only [le_refl, ↓reduceIte]; ring
    · rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [crossBdry_eval hτ]; split_ifs with hτ1
      · have hid : 50 * τ ^ 2 + (10 * x - 100 * 3) * τ - (10 * x - 250) =
            (1 - τ) * (250 - 10 * x - 50 * τ) := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ1) (by linarith : 0 ≤ 250 - 10 * x - 50 * τ)]
      · push Not at hτ1
        have hid : (50 + 10 * x - 100 * 3) +
            ((τ ^ 2 - 1) / 200 + (x / 10 - 3 / 100) * (τ - 1)) - (10 * x - 250) =
            (τ - 1) * (τ + 20 * x - 5) / 200 := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ1.le) (by linarith : 0 ≤ τ + 20 * x - 5)]
  have harg : bdryArgmin ρ_b u_b x 3 = {1} := by
    ext τ; simp only [mem_bdryArgmin_iff, hG_eq, Set.mem_singleton_iff]; constructor
    · rintro ⟨hτ, heq⟩; rw [crossBdry_eval hτ] at heq; split_ifs at heq with hτ1
      · rcases mul_eq_zero.mp (by linarith : (1 - τ) * (250 - 10 * x - 50 * τ) = 0) with
          h0 | h0 <;> linarith
      · push Not at hτ1
        nlinarith [mul_pos (sub_pos.mpr hτ1) (by linarith : 0 < τ + 20 * x - 5)]
    · rintro rfl
      refine ⟨zero_le_one, ?_⟩
      rw [crossBdry_eval zero_le_one]; simp only [le_refl, ↓reduceIte]; ring
  exact ⟨hG_eq, harg⟩

private lemma crossBdry_zero_elevenTenths_gt :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun y ↦ if y ≤ 2 then -40 else 0
    let ρ_b : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 10 else 1 / 10
    initPotential ρ₀ u₀ 0 (11 / 10) < bdryPotential ρ_b u_b 0 (11 / 10) := by
  intro ρ₀ u₀ ρ_b u_b
  obtain ⟨hF0, _⟩ := crossInit_Icc_two (x := 0) le_rfl (by norm_num)
    (by norm_num : (1 : ℝ) ≤ 11 / 10)
  have hG0 : (-61 : ℝ) ≤ bdryPotential ρ_b u_b 0 (11 / 10) := by
    refine le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [crossBdry_eval hτ]; split_ifs with hτ1
    · have hid : 50 * τ ^ 2 + (10 * 0 - 100 * (11 / 10)) * τ - (-61) =
          50 * (τ - 1) ^ 2 + 10 * (1 - τ) + 1 := by ring
      linarith [sq_nonneg (τ - 1), sub_nonneg.mpr hτ1]
    · have hid : (50 + 10 * 0 - 100 * (11 / 10)) +
          ((τ ^ 2 - 1) / 200 + (0 / 10 - (11 / 10) / 100) * (τ - 1)) - (-61) =
          (τ - 11 / 10) ^ 2 / 200 + 19999 / 20000 := by ring
      linarith [sq_nonneg (τ - 11 / 10)]
  linarith

/-- Counterexample showing that the boundary exceptional set $S_b(t)$ is not decreasing in $t$
for the crossing data: `(0, 1) ∈ bdryExceptionalSetAt ... 3`, while
`(0, 1) ∉ bdryExceptionalSetAt ... (11 / 10)`. -/
theorem erratum_contcurves_Sb_nonmonotone_counterexample :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun y ↦ if y ≤ 2 then -40 else 0
    let ρ_b : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 10 else 1 / 10
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧ Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ t ≥ 0, 0 < ρ_b t) ∧ (∀ t ≥ 0, 0 < u_b t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧ Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      (1 : ℝ) < 11 / 10 ∧ (11 / 10 : ℝ) < 3 ∧
      ((0 : ℝ), (1 : ℝ)) ∈ bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b 3 ∧
      ((0 : ℝ), (1 : ℝ)) ∉ bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b (11 / 10) ∧
      ¬ ∀ t' t, 0 < t' → t' ≤ t →
        bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t ⊆ bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b t' := by
  intro ρ₀ u₀ ρ_b u_b
  obtain ⟨hρ₀_meas, hu₀_meas, hρ₀_pos, hρ₀_bdd, hu₀_bdd⟩ := crossInit_admissible
  obtain ⟨hρb_meas, hub_meas, hρb_pos, hub_pos, hρb_bdd, hub_bdd⟩ := crossBdry_admissible
  have htauMin_fifth : tauMin ρ_b u_b (1 / 5) 3 = 1 := by
    rw [tauMin_def, (crossBdry_three_Icc le_rfl (by norm_num)).2, csInf_singleton]
  have hF_one : initPotential ρ₀ u₀ 1 3 = -240 := by
    have h := (crossInit_Icc_two (x := 1) zero_le_one (by norm_num) (by norm_num : (1 : ℝ) ≤ 3)).1
    linarith
  obtain ⟨hG_one, harg_one⟩ := crossBdry_three_Icc (by norm_num) le_rfl
  have htauMin_one : tauMin ρ_b u_b 1 3 = 1 := by rw [tauMin_def, harg_one, csInf_singleton]
  have hbL_le : bdryCharLeft ρ₀ u₀ ρ_b u_b 1 3 ≤ 1 / 5 := by
    rw [bdryCharLeft_def]; refine Real.sSup_le (fun x hx ↦ ?_) (by norm_num)
    rw [mem_bdryLowerSet_iff] at hx; by_contra! hxgt
    linarith [hx.2.2, htauMin_fifth, antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos
      hρb_bdd hub_bdd 3 (by norm_num : (0 : ℝ) ≤ 1 / 5) hx.1 hxgt.le]
  have hbR_ge : 1 ≤ bdryCharRight ρ₀ u₀ ρ_b u_b 1 3 := by
    rw [bdryCharRight_def]
    refine le_csInf (bdryUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd 1 (by norm_num)) fun x hx ↦ ?_
    rw [mem_bdryUpperSet_iff] at hx; by_contra! hxlt
    rcases hx.2 with hFG | hτ
    · linarith [hF_one, hG_one, antitone_initPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd 3 hxlt.le, monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos
        hρb_bdd hub_bdd 3 hx.1 zero_le_one hxlt.le]
    · linarith [htauMin_one, antitoneOn_tauMin_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
        hub_bdd 3 hx.1 zero_le_one hxlt.le]
  have hmem_3 : ((0 : ℝ), (1 : ℝ)) ∈ bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b 3 :=
    mem_bdryExceptionalSetAt_iff.mpr
      ⟨rfl, zero_lt_one, ne_of_lt (hbL_le.trans_lt (lt_of_lt_of_le (by norm_num) hbR_ge))⟩
  have hFG_11 : ∀ x ≥ 0, initPotential ρ₀ u₀ x (11 / 10) < bdryPotential ρ_b u_b x (11 / 10) :=
    fun x hx ↦ by
      linarith [crossBdry_zero_elevenTenths_gt, antitone_initPotential_space hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd (11 / 10) hx, monotoneOn_bdryPotential_space hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd (11 / 10) le_rfl hx hx]
  have hbL_11 : bdryCharLeft ρ₀ u₀ ρ_b u_b 1 (11 / 10) = 0 := by
    have hemp : bdryLowerSet ρ₀ u₀ ρ_b u_b 1 (11 / 10) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        let hx' := mem_bdryLowerSet_iff.mp hx; (hFG_11 x hx'.1).not_ge hx'.2.1
    rw [bdryCharLeft_def, hemp, Real.sSup_empty]
  have hbR_11 : bdryCharRight ρ₀ u₀ ρ_b u_b 1 (11 / 10) = 0 := by
    rw [bdryCharRight_def]
    exact le_antisymm (csInf_le (bddBelow_bdryUpperSet 1 (11 / 10))
        (mem_bdryUpperSet_iff.mpr ⟨le_rfl, Or.inl (hFG_11 0 le_rfl)⟩))
      (Real.sInf_nonneg fun _ hx ↦ (mem_bdryUpperSet_iff.mp hx).1)
  have hnot_11 : ((0 : ℝ), (1 : ℝ)) ∉ bdryExceptionalSetAt ρ₀ u₀ ρ_b u_b (11 / 10) := fun h ↦
    (mem_bdryExceptionalSetAt_iff.mp h).2.2 (hbL_11.trans hbR_11.symm)
  refine ⟨hρ₀_meas, hu₀_meas, hρ₀_pos, hρ₀_bdd, hu₀_bdd, hρb_meas, hub_meas, hρb_pos, hub_pos,
    hρb_bdd, hub_bdd, by norm_num, by norm_num, hmem_3, hnot_11, fun hall ↦ ?_⟩
  exact hnot_11 (hall (11 / 10) 3 (by norm_num) (by norm_num) hmem_3)

/-- Counterexample showing that for the crossing data, `(1, 0) ∉ exceptionalSet` yet
`t ↦ Δ(X(1, t), t)` fails `MonotoneOn` on `[0, ∞)` because `X(1, 11 / 10) = 0` and
`X(1, 3) = 1`, placing `(0, 11 / 10) ∈ Δ(X(1, 11 / 10), 11 / 10) \ Δ(X(1, 3), 3)`. -/
theorem erratum_contcurves_nesting_counterexample :
    let ρ₀ : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ → ℝ := fun y ↦ if y ≤ 2 then -40 else 0
    let ρ_b : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun η ↦ if η ≤ 1 then 10 else 1 / 10
    Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧ Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ t ≥ 0, 0 < ρ_b t) ∧ (∀ t ≥ 0, 0 < u_b t) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧ Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      ((1 : ℝ), (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b ∧
      initCharCurve ρ₀ u₀ ρ_b u_b 1 (11 / 10) = 0 ∧
      initCharCurve ρ₀ u₀ ρ_b u_b 1 3 = 1 ∧
      ((0 : ℝ), (11 / 10 : ℝ)) ∈
        charTriangle ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b 1 (11 / 10)) (11 / 10) ∧
      ((0 : ℝ), (11 / 10 : ℝ)) ∉
        charTriangle ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b 1 3) 3 ∧
      ¬ MonotoneOn
        (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b 1 t) t) (Set.Ici 0) := by
  intro ρ₀ u₀ ρ_b u_b
  obtain ⟨hρ₀_meas, hu₀_meas, hρ₀_pos, hρ₀_bdd, hu₀_bdd⟩ := crossInit_admissible
  obtain ⟨hρb_meas, hub_meas, hρb_pos, hub_pos, hρb_bdd, hub_bdd⟩ := crossBdry_admissible
  have hnot_ex : ((1 : ℝ), (0 : ℝ)) ∉ exceptionalSet ρ₀ u₀ ρ_b u_b := by
    intro hmem
    rcases mem_exceptionalSet_iff.mp hmem with ⟨t, ht, hinit | hbdry⟩
    · rw [mem_initExceptionalSetAt_iff] at hinit
      have hlt_a : initCharLeft ρ₀ u₀ ρ_b u_b 1 t < initCharRight ρ₀ u₀ ρ_b u_b 1 t :=
        (initCharLeft_le_initCharRight hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
          hρb_pos hub_pos hρb_bdd hub_bdd 1 ht.le).lt_of_ne hinit.2.2
      let aL := initCharLeft ρ₀ u₀ ρ_b u_b 1 t
      let aR := initCharRight ρ₀ u₀ ρ_b u_b 1 t
      let x₁ := (2 * aL + aR) / 3
      let x₂ := (aL + 2 * aR) / 3
      have haL0 : 0 ≤ aL := initCharLeft_nonneg 1 t
      have hx1_gt : aL < x₁ := by dsimp only [x₁]; linarith
      have hx12 : x₁ < x₂ := by dsimp only [x₁, x₂]; linarith
      have hx2_lt : x₂ < aR := by dsimp only [x₂]; linarith
      have hy_one {x : ℝ} (hxL : aL < x) (hxR : x < aR) : (1 : ℝ) ∈ initArgmin ρ₀ u₀ x t := by
        have hx0 : 0 < x := haL0.trans_lt hxL
        have hnL : x ∉ initLowerSet ρ₀ u₀ ρ_b u_b 1 t := fun hm ↦ hxL.not_ge (by
          dsimp only [aL]; rw [initCharLeft_def]
          exact le_csSup (bddAbove_initLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
            hub_meas hρb_pos hub_pos hρb_bdd hub_bdd 1 ht.le) hm)
        have hnU : x ∉ initUpperSet ρ₀ u₀ ρ_b u_b 1 t := fun hm ↦ hxR.not_ge (by
          dsimp only [aR]; rw [initCharRight_def]; exact csInf_le (bddBelow_initUpperSet 1 t) hm)
        simp only [mem_initLowerSet_iff, not_and_or, not_or, not_lt] at hnL
        simp only [mem_initUpperSet_iff, not_and_or, not_lt, not_le] at hnU
        have hFG := (hnL.resolve_left (not_le_of_gt hx0)).1
        have hy1 := (hnL.resolve_left (not_le_of_gt hx0)).2
        have hy2 := (hnU.resolve_left (not_le_of_gt hx0)).resolve_left (not_lt_of_ge hFG)
        exact (le_antisymm hy2 hy1) ▸ yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd x t
      have harg1 := hy_one hx1_gt (hx12.trans hx2_lt)
      have harg2 := hy_one (hx1_gt.trans hx12) hx2_lt
      let ε : ℝ := min 1 ((x₂ - x₁) / 2)
      have hε_pos : 0 < ε := lt_min zero_lt_one (half_pos (sub_pos.mpr hx12))
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hε_lt : ε < x₂ - x₁ := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hx12))
      have hle_sub : initPotentialFun ρ₀ u₀ 1 x₁ t ≤ initPotentialFun ρ₀ u₀ (1 - ε) x₁ t :=
        (mem_initArgmin_iff.mp harg1).2.trans_le
          (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (by linarith) x₁ t)
      have hle_add : initPotentialFun ρ₀ u₀ 1 x₂ t ≤ initPotentialFun ρ₀ u₀ (1 + ε) x₂ t :=
        (mem_initArgmin_iff.mp harg2).2.trans_le
          (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (by linarith) x₂ t)
      rw [crossInit_eval zero_le_one, crossInit_eval (by linarith : 0 ≤ 1 - ε),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (1 : ℝ) ≤ 2) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : 1 - ε ≤ 2) h)] at hle_sub
      rw [crossInit_eval zero_le_one, crossInit_eval (by linarith : 0 ≤ 1 + ε),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (1 : ℝ) ≤ 2) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : 1 + ε ≤ 2) h)] at hle_add
      linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ε * (2 * (40 * t + x₁ - 1) + ε))
        hε_pos, nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ε * (2 * (1 - 40 * t - x₂) + ε))
        hε_pos]
    · exact one_ne_zero (mem_bdryExceptionalSetAt_iff.mp hbdry).1
  have hX_11 : initCharCurve ρ₀ u₀ ρ_b u_b 1 (11 / 10) = 0 := by
    rw [initCharCurve_of_pos 1 (by norm_num)]
    refine le_antisymm ?_ (initCharRight_nonneg 1 (11 / 10))
    by_contra! hR_pos
    let x := min (initCharRight ρ₀ u₀ ρ_b u_b 1 (11 / 10) / 2) 2
    have hx_pos : 0 < x := lt_min (half_pos hR_pos) zero_lt_two
    have hx_ltR : x < initCharRight ρ₀ u₀ ρ_b u_b 1 (11 / 10) :=
      (min_le_left _ _).trans_lt (half_lt_self hR_pos)
    have hFG_x : initPotential ρ₀ u₀ x (11 / 10) < bdryPotential ρ_b u_b x (11 / 10) := by
      linarith [crossBdry_zero_elevenTenths_gt, antitone_initPotential_space hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd (11 / 10) hx_pos.le, monotoneOn_bdryPotential_space hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (11 / 10) le_rfl hx_pos.le hx_pos.le]
    have hyMin_x : yMin ρ₀ u₀ x (11 / 10) = 2 := by
      rw [yMin_def, (crossInit_Icc_two hx_pos.le (min_le_right _ _)
        (by norm_num : (1 : ℝ) ≤ 11 / 10)).2, csInf_singleton]
    have hle := csInf_le (bddBelow_initUpperSet 1 (11 / 10))
      (mem_initUpperSet_iff.mpr ⟨hx_pos, hFG_x.le, by linarith⟩)
    rw [← initCharRight_def] at hle; linarith
  obtain ⟨hG_one, hargG_one⟩ := crossBdry_three_Icc (by norm_num) le_rfl
  have hG_one' : bdryPotential ρ_b u_b 1 3 = -240 := by linarith
  have hX_3 : initCharCurve ρ₀ u₀ ρ_b u_b 1 3 = 1 := by
    rw [initCharCurve_of_pos 1 (by norm_num)]
    refine le_antisymm ?_ ?_
    · by_contra! hR_gt
      let x := min ((1 + initCharRight ρ₀ u₀ ρ_b u_b 1 3) / 2) 2
      have hx_gt1 : 1 < x := lt_min (by linarith) one_lt_two
      have hx_ltR : x < initCharRight ρ₀ u₀ ρ_b u_b 1 3 := (min_le_left _ _).trans_lt (by linarith)
      have hF_x := crossInit_Icc_two (zero_le_one.trans hx_gt1.le) (min_le_right _ _)
        (by norm_num : (1 : ℝ) ≤ 3)
      have hFG_x : initPotential ρ₀ u₀ x 3 ≤ bdryPotential ρ_b u_b x 3 := by
        linarith [hF_x.1, monotoneOn_bdryPotential_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
          hub_bdd 3 zero_le_one (zero_le_one.trans hx_gt1.le) hx_gt1.le]
      have hyMin_x : yMin ρ₀ u₀ x 3 = 2 := by rw [yMin_def, hF_x.2, csInf_singleton]
      have hle := csInf_le (bddBelow_initUpperSet 1 3)
        (mem_initUpperSet_iff.mpr ⟨zero_lt_one.trans hx_gt1, hFG_x, by linarith⟩)
      rw [← initCharRight_def] at hle; linarith
    · rw [initCharRight_def]
      refine le_csInf (initUpperSet_nonempty hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd 1 (by norm_num)) fun x hx ↦ ?_
      rw [mem_initUpperSet_iff] at hx; by_contra! hx1
      have hF_x := (crossInit_Icc_two hx.1.le (hx1.le.trans one_le_two)
        (by norm_num : (1 : ℝ) ≤ 3)).1
      have hG_x : bdryPotential ρ_b u_b x 3 ≤ 10 * x - 250 :=
        (bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.1.le zero_le_one 3
          ).trans_eq (by rw [crossBdry_eval zero_le_one]; simp only [le_refl, ↓reduceIte]; ring)
      linarith [hx.2.1]
  have hmem_11 : ((0 : ℝ), (11 / 10 : ℝ)) ∈
      charTriangle ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b 1 (11 / 10)) (11 / 10) := by
    rw [hX_11]; exact self_mem_charTriangle ρ₀ u₀ ρ_b u_b 0 (11 / 10)
  have hnot_3 : ((0 : ℝ), (11 / 10 : ℝ)) ∉
      charTriangle ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b 1 3) 3 := by
    rw [hX_3]
    have hF_one : initPotential ρ₀ u₀ 1 3 = -240 := by
      linarith [(crossInit_Icc_two zero_le_one (by norm_num) (by norm_num : (1 : ℝ) ≤ 3)).1]
    have htauMax_one : tauMax ρ_b u_b 1 3 = 1 := by rw [tauMax_def, hargG_one, csSup_singleton]
    intro hmem
    rcases (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd zero_le_one (by norm_num : (0 : ℝ) < 3)
        (hF_one.trans hG_one'.symm)).mp hmem with
      ⟨y₀, hy₀, u, v, hu, hv, _, hq⟩ | ⟨τ₀, hτ₀, u, v, hu, hv, huv, hq⟩
    · have hx_eq := (Prod.ext_iff.mp hq).1; have ht_eq := (Prod.ext_iff.mp hq).2
      simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
        zero_add] at hx_eq ht_eq
      have hv_pos : 0 < v := by linarith
      nlinarith [mul_nonneg hu hy₀.1]
    · have hx_eq := (Prod.ext_iff.mp hq).1; have ht_eq := (Prod.ext_iff.mp hq).2
      simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
        add_zero] at hx_eq ht_eq
      have hu0 : u = 0 := by linarith
      have hv1 : v = 1 := by linarith
      rw [hu0, hv1, zero_mul, one_mul, zero_add] at ht_eq
      linarith [hτ₀.2, htauMax_one]
  refine ⟨hρ₀_meas, hu₀_meas, hρ₀_pos, hρ₀_bdd, hu₀_bdd, hρb_meas, hub_meas, hρb_pos, hub_pos,
    hρb_bdd, hub_bdd, hnot_ex, hX_11, hX_3, hmem_11, hnot_3, fun hmono ↦ ?_⟩
  exact hnot_3 (hmono (by norm_num : (11 / 10 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (3 : ℝ) ∈ Set.Ici 0) (by norm_num) hmem_11)

end CrossingCounterexamples

end Papers.arxiv_2104_10537
