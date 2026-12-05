module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "Generalized
   Cline's formula and Jacobson's lemma in a ring", arXiv:2110.00922 (v1),
   https://arxiv.org/abs/2110.00922. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00922.JacobsonLemma

import PaperLib.RingTheory.Nilpotent.NilpotencyClass
import Mathlib.Data.Matrix.Basic

/-!
# Generalized Jacobson's Lemma for Algebraic Drazin and Group Inverses

Formalization of the algebraic Drazin inverse, group inverse, and common nonzero Drazin spectrum
results in Section 4 of Chen and Sheibani, *"Generalized Cline's formula and Jacobson's lemma in a
ring"* (`arXiv:2110.00922v1`):

* Jacobson's lemma and generalized Jacobson's lemma for algebraic Drazin inverses under the six
  cubic relations (`isDrazinInvertible_one_sub_mul_comm`,
  `isDrazinInvertible_one_sub_iff_of_cubic_relations`,
  `drazinInverse_one_sub_eq_of_cubic_relations`).
* Jacobson's lemma and generalized Jacobson's lemma for group inverses under the six cubic
  relations (`isGroupInvertible_one_sub_mul_comm`,
  `isGroupInvertible_one_sub_iff_of_cubic_relations`,
  `groupInverse_one_sub_eq_of_cubic_relations`).
* Common nonzero Drazin spectrum $\sigma_D(a c) \setminus \{0\} = \sigma_D(b d) \setminus \{0\}$
  (`drazinSpectrum_sub_singleton_zero_eq_of_cubic_relations`) and a non-degenerate matrix witness in
  $M_3(\mathbb{C})$ (`witnessA`–`witnessD`).

## Source correspondence

* Section 4 (`main.tex`, lines 470–506): `isDrazinInvertible_one_sub_mul_comm`,
  `isDrazinInvertible_one_sub_iff_of_cubic_relations`,
  `drazinInverse_one_sub_eq_of_cubic_relations`, `isGroupInvertible_one_sub_mul_comm`,
  `isGroupInvertible_one_sub_iff_of_cubic_relations`,
  `groupInverse_one_sub_eq_of_cubic_relations`,
  `drazinSpectrum_sub_singleton_zero_eq_of_cubic_relations`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_00922

/-! ### 1. Algebraic Drazin and group inverses under cubic relations -/

section DrazinAndGroupCubic

variable {R : Type*} [Ring R]

/-- **Jacobson's lemma for algebraic Drazin inverses**: in any unital ring $R$,
$1 - x y \in R^D$ if and only if $1 - y x \in R^D$. -/
theorem isDrazinInvertible_one_sub_mul_comm (x y : R) :
    IsDrazinInvertible (1 - x * y) ↔ IsDrazinInvertible (1 - y * x) := by
  have fwd : ∀ u v : R, IsDrazinInvertible (1 - v * u) → IsDrazinInvertible (1 - u * v) := by
    intro u v h
    obtain ⟨hgd, hnil⟩ := isDrazinInvertible_iff_isGDrazinInvertible_and_isNilpotent.mp h
    refine isDrazinInvertible_iff_isGDrazinInvertible_and_isNilpotent.mpr
      ⟨(isGDrazinInvertible_one_sub_mul_comm u v).mpr hgd, ?_⟩
    rw [mul_gDrazinSpectralIdempotent_eq]
    let γ : R := 1 - v * u
    let p₀ : R := gDrazinSpectralIdempotent γ
    let z₀ : R := Ring.inverse (1 - γ * p₀)
    have hz₀_bic : z₀ ∈ bicommutant γ :=
      ringInverse_one_sub_mul_spectralIdempotent_mem_bicommutant γ
    have hcomm_y : Commute (1 - u * v) (gDrazinInverse (1 - u * v)) := commute_gDrazinInverse _
    have hdef : (1 - u * v) - (1 - u * v) ^ 2 * gDrazinInverse (1 - u * v) =
        (u * γ * p₀ * z₀) * v := by
      have huv : (1 - u * v) * u = u * γ := by dsimp [γ]; noncomm_ring
      calc (1 - u * v) - (1 - u * v) ^ 2 * gDrazinInverse (1 - u * v)
          = (1 - u * v) - (1 - u * v) * (gDrazinInverse (1 - u * v) * (1 - u * v)) := by
            rw [sq (1 - u * v), mul_assoc (1 - u * v) (1 - u * v), hcomm_y.eq]
        _ = (1 - u * v) * (1 - gDrazinInverse (1 - u * v) * (1 - u * v)) := by noncomm_ring
        _ = (u * γ * p₀ * z₀) * v := by
            rw [gDrazinInverse_one_sub_mul_comm hgd, ← gDrazinMulCommCandidate_def,
              gDrazinMulCommCandidate_mul_one_sub hgd, sub_sub_cancel]
            simp only [← mul_assoc, huv, γ, p₀, z₀]
    rw [hdef, isNilpotent_mul_comm_iff]
    have hcomm_z : Commute z₀ (γ * p₀) :=
      hz₀_bic _ ((self_mem_commutant γ).mul_left (commute_gDrazinSpectralIdempotent γ).symm)
    have hcyc : v * (u * γ * p₀ * z₀) = γ * p₀ := by
      have h1 : v * u = 1 - γ := by dsimp [γ]; rw [sub_sub_cancel]
      have hz₀_unit : IsUnit (1 - γ * p₀) := by
        simpa only [mul_one] using
          (hgd.isRingQuasinilpotent_mul_gDrazinSpectralIdempotent).isUnit_one_sub
            (Commute.one_left _)
      have hpγ : Commute p₀ γ := (commute_gDrazinSpectralIdempotent γ).symm
      have hp_idem : p₀ * p₀ = p₀ := (isIdempotentElem_gDrazinSpectralIdempotent γ).eq
      have hp₀_gamma : p₀ = (1 - γ) * p₀ * z₀ := by
        have h2 : p₀ * (1 - γ * p₀) = p₀ * (1 - γ) := by
          calc p₀ * (1 - γ * p₀) = p₀ - p₀ * (γ * p₀) := by rw [mul_sub, mul_one]
            _ = p₀ - (p₀ * p₀) * γ := by
                rw [hpγ.symm.eq, ← mul_assoc p₀ p₀ γ]
            _ = p₀ * (1 - γ) := by rw [hp_idem]; noncomm_ring
        calc p₀ = (p₀ * (1 - γ * p₀)) * z₀ := by
              rw [mul_assoc, Ring.mul_inverse_cancel _ hz₀_unit, mul_one]
          _ = (1 - γ) * p₀ * z₀ := by
              rw [h2, (commute_gDrazinSpectralIdempotent_of_commute
                (commute_one_sub_self γ).symm).symm.eq]
      calc v * (u * γ * p₀ * z₀)
          = ((v * u) * γ) * p₀ * z₀ := by simp only [mul_assoc]
        _ = γ * ((1 - γ) * p₀ * z₀) := by
            rw [h1, (commute_one_sub_self γ).symm.eq]; simp only [mul_assoc]
        _ = γ * p₀ := by rw [← hp₀_gamma]
    rw [hcyc]
    exact hnil
  exact ⟨fwd y x, fwd x y⟩

private lemma isDrazinInvertible_one_sub_of_cubic_relations {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsDrazinInvertible (1 - b * d)) :
    IsDrazinInvertible (1 - a * c) := by
  obtain ⟨hα_gd, hα_nil⟩ := isDrazinInvertible_iff_isGDrazinInvertible_and_isNilpotent.mp hα
  have hβ_gd : IsGDrazinInvertible (1 - a * c) :=
    isGDrazinInvertible_one_sub_of_cubic_relations hb2 hb3 hc1 hc2 hc3 hα_gd
  refine isDrazinInvertible_iff_isGDrazinInvertible_and_isNilpotent.mpr ⟨hβ_gd, ?_⟩
  rw [mul_gDrazinSpectralIdempotent_eq]
  let α : R := 1 - b * d
  let p : R := gDrazinSpectralIdempotent α
  let u : R := gDrazinPolyUnit b d
  have hcomm_y : Commute (1 - a * c) (gDrazinInverse (1 - a * c)) := commute_gDrazinInverse _
  have hsq : (1 - a * c) ^ 2 * gDrazinInverse (1 - a * c) =
      (1 - a * c) * gDrazinInverse (1 - a * c) * (1 - a * c) := by
    calc (1 - a * c) ^ 2 * gDrazinInverse (1 - a * c)
        = (1 - a * c) * ((1 - a * c) * gDrazinInverse (1 - a * c)) := by noncomm_ring
      _ = (1 - a * c) * (gDrazinInverse (1 - a * c) * (1 - a * c)) := by rw [hcomm_y.eq]
      _ = (1 - a * c) * gDrazinInverse (1 - a * c) * (1 - a * c) := by noncomm_ring
  rw [hsq, gDrazinInverse_one_sub_eq_of_cubic_relations hb2 hb3 hc1 hc2 hc3 hα_gd,
    ← gDrazinPolyUnit_def, ← gDrazinCandidate_def, one_sub_defect_eq hb2 hb3 hc2 hc3 hα_gd]
  have hrew : a * c * d * α * (b * d) ^ 3 * p * u ^ 2 * b * a * c =
      (a * c * d * α * (b * d) ^ 3 * p * u ^ 2) * (b * a * c) := by simp only [mul_assoc]
  rw [hrew, isNilpotent_mul_comm_iff]
  have hbd_α : Commute (b * d) α := commute_one_sub_self (b * d)
  have hu_bic : u ∈ bicommutant α := gDrazinPolyUnit_mem_bicommutant b d
  have hcomm_nil : Commute ((b * d) ^ 6 * u ^ 2) (α * p) :=
    ((hbd_α.pow_left 6).mul_right
      (commute_gDrazinSpectralIdempotent_of_commute (hbd_α.pow_left 6)).symm).mul_left
      ((hu_bic _ ((self_mem_commutant α).mul_left
        (commute_gDrazinSpectralIdempotent α).symm)).pow_left 2)
  have hcyc : (b * a * c) * (a * c * d * α * (b * d) ^ 3 * p * u ^ 2) =
      ((b * d) ^ 6 * u ^ 2) * (α * p) := by
    calc (b * a * c) * (a * c * d * α * (b * d) ^ 3 * p * u ^ 2)
        = (b * d) ^ 3 * α * (b * d) ^ 3 * p * u ^ 2 := by
          simp only [← mul_assoc]
          rw [bac_mul_ac_sq_mul_d hb3]
      _ = ((b * d) ^ 6 * u ^ 2) * (α * p) := by
          dsimp only [p]
          rw [mul_assoc ((b * d) ^ 3) α ((b * d) ^ 3), (hbd_α.pow_left 3).symm.eq,
            ← mul_assoc ((b * d) ^ 3) ((b * d) ^ 3) α, ← pow_add (b * d) 3 3,
            mul_assoc ((b * d) ^ 6) α (gDrazinSpectralIdempotent α),
            mul_assoc ((b * d) ^ 6) (α * gDrazinSpectralIdempotent α) (u ^ 2),
            ((hu_bic _ ((self_mem_commutant α).mul_left
              (commute_gDrazinSpectralIdempotent α).symm)).pow_left 2).symm.eq]
          simp only [mul_assoc]
  rw [hcyc]
  exact hcomm_nil.isNilpotent_mul_left hα_nil

/-- **Generalized Jacobson's lemma for algebraic Drazin inverses**: under the six cubic
relations $b(ac)^2 = b(ac)(db) = b(db)(ac) = b(db)^2$ and
$c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, $1 - b d \in R^D$ if and only if
$1 - a c \in R^D$. -/
theorem isDrazinInvertible_one_sub_iff_of_cubic_relations {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    IsDrazinInvertible (1 - b * d) ↔ IsDrazinInvertible (1 - a * c) := by
  refine ⟨isDrazinInvertible_one_sub_of_cubic_relations hb2 hb3 hc1 hc2 hc3, fun hac ↦ ?_⟩
  obtain ⟨hb1', hb2', hb3', hc1', hc2', hc3'⟩ :=
    cubic_relations_symm hb1 hb2 hb3 hc1 hc2 hc3
  have hca : IsDrazinInvertible (1 - c * a) := (isDrazinInvertible_one_sub_mul_comm a c).mp hac
  have hdb : IsDrazinInvertible (1 - d * b) :=
    isDrazinInvertible_one_sub_of_cubic_relations hb2' hb3' hc1' hc2' hc3' hca
  exact (isDrazinInvertible_one_sub_mul_comm d b).mp hdb

/-- Under the five cubic relations $b(ac)^2 = b(db)(ac) = b(db)^2$ and
$c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, if $\alpha = 1 - b d \in R^D$, then
$(1 - a c)^D = (1 - a c d \alpha^\pi (1 - \alpha \alpha^\pi (1 + b d + (b d)^2))^{-1} b a c)
(1 + a c + (a c)^2) + a c d \alpha^D b a c$. -/
theorem drazinInverse_one_sub_eq_of_cubic_relations {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsDrazinInvertible (1 - b * d)) :
    let α : R := 1 - b * d
    let p : R := drazinSpectralIdempotent α
    let w : R := 1 - α * p * (1 + b * d + (b * d) ^ 2)
    drazinInverse (1 - a * c) =
      (1 - a * c * d * p * Ring.inverse w * b * a * c) * (1 + a * c + (a * c) ^ 2) +
        a * c * d * drazinInverse α * b * a * c := by
  intro α p w
  dsimp only [α, p, w]
  have hβ : IsDrazinInvertible (1 - a * c) :=
    isDrazinInvertible_one_sub_of_cubic_relations hb2 hb3 hc1 hc2 hc3 hα
  rw [← gDrazinInverse_eq_drazinInverse_of_isDrazinInvertible hβ,
    ← gDrazinInverse_eq_drazinInverse_of_isDrazinInvertible hα,
    ← gDrazinSpectralIdempotent_eq_drazinSpectralIdempotent_of_isDrazinInvertible hα]
  exact gDrazinInverse_one_sub_eq_of_cubic_relations hb2 hb3 hc1 hc2 hc3
    (isGDrazinInvertible_of_isDrazinInvertible hα)

private lemma isGroupInvertible_one_sub_of_cubic_relations {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsGroupInvertible (1 - b * d)) :
    IsGroupInvertible (1 - a * c) := by
  obtain ⟨hα_d, hα_p⟩ :=
    isGroupInvertible_iff_isDrazinInvertible_and_mul_drazinSpectralIdempotent_eq_zero.mp hα
  have hβ_d : IsDrazinInvertible (1 - a * c) :=
    isDrazinInvertible_one_sub_of_cubic_relations hb2 hb3 hc1 hc2 hc3 hα_d
  refine isGroupInvertible_iff_isDrazinInvertible_and_mul_drazinSpectralIdempotent_eq_zero.mpr
    ⟨hβ_d, ?_⟩
  rw [← gDrazinSpectralIdempotent_eq_drazinSpectralIdempotent_of_isDrazinInvertible hβ_d,
    mul_gDrazinSpectralIdempotent_eq]
  have hcomm_y : Commute (1 - a * c) (gDrazinInverse (1 - a * c)) := commute_gDrazinInverse _
  have hsq : (1 - a * c) ^ 2 * gDrazinInverse (1 - a * c) =
      (1 - a * c) * gDrazinInverse (1 - a * c) * (1 - a * c) := by
    calc (1 - a * c) ^ 2 * gDrazinInverse (1 - a * c)
        = (1 - a * c) * ((1 - a * c) * gDrazinInverse (1 - a * c)) := by noncomm_ring
      _ = (1 - a * c) * (gDrazinInverse (1 - a * c) * (1 - a * c)) := by rw [hcomm_y.eq]
      _ = (1 - a * c) * gDrazinInverse (1 - a * c) * (1 - a * c) := by noncomm_ring
  rw [hsq, gDrazinInverse_one_sub_eq_of_cubic_relations hb2 hb3 hc1 hc2 hc3
    (isGDrazinInvertible_of_isDrazinInvertible hα_d),
    ← gDrazinPolyUnit_def, ← gDrazinCandidate_def, one_sub_defect_eq hb2 hb3 hc2 hc3
    (isGDrazinInvertible_of_isDrazinInvertible hα_d),
    gDrazinSpectralIdempotent_eq_drazinSpectralIdempotent_of_isDrazinInvertible hα_d]
  have hcomm_bd : Commute ((b * d) ^ 3) (drazinSpectralIdempotent (1 - b * d)) :=
    (commute_drazinSpectralIdempotent_of_commute
      ((commute_one_sub_self (b * d)).symm.pow_right 3)).symm
  calc a * c * d * (1 - b * d) * (b * d) ^ 3 * drazinSpectralIdempotent (1 - b * d) *
        gDrazinPolyUnit b d ^ 2 * b * a * c
      = a * c * d * ((1 - b * d) * drazinSpectralIdempotent (1 - b * d)) * (b * d) ^ 3 *
          gDrazinPolyUnit b d ^ 2 * b * a * c := by
        rw [mul_assoc (a * c * d * (1 - b * d)) ((b * d) ^ 3), hcomm_bd.eq]; simp only [mul_assoc]
    _ = 0 := by rw [hα_p, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]

/-- **Jacobson's lemma for group inverses**: in any unital ring $R$,
$1 - x y \in R^\#$ if and only if $1 - y x \in R^\#$. -/
theorem isGroupInvertible_one_sub_mul_comm (x y : R) :
    IsGroupInvertible (1 - x * y) ↔ IsGroupInvertible (1 - y * x) := by
  have fwd : ∀ u v : R, IsGroupInvertible (1 - v * u) → IsGroupInvertible (1 - u * v) :=
    fun u v h ↦ isGroupInvertible_one_sub_of_cubic_relations
      (by simp [sq, mul_assoc]) rfl
      (by simp [sq, mul_assoc]) (by simp [sq, mul_assoc]) rfl h
  exact ⟨fwd y x, fwd x y⟩

/-- **Generalized Jacobson's lemma for group inverses**: under the six cubic relations
$b(ac)^2 = b(ac)(db) = b(db)(ac) = b(db)^2$ and
$c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, $1 - a c \in R^\#$ if and only if
$1 - b d \in R^\#$. -/
theorem isGroupInvertible_one_sub_iff_of_cubic_relations {a b c d : R}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    IsGroupInvertible (1 - a * c) ↔ IsGroupInvertible (1 - b * d) := by
  refine ⟨fun hac ↦ ?_, isGroupInvertible_one_sub_of_cubic_relations hb2 hb3 hc1 hc2 hc3⟩
  obtain ⟨hb1', hb2', hb3', hc1', hc2', hc3'⟩ :=
    cubic_relations_symm hb1 hb2 hb3 hc1 hc2 hc3
  have hca : IsGroupInvertible (1 - c * a) := (isGroupInvertible_one_sub_mul_comm a c).mp hac
  have hdb : IsGroupInvertible (1 - d * b) :=
    isGroupInvertible_one_sub_of_cubic_relations hb2' hb3' hc1' hc2' hc3' hca
  exact (isGroupInvertible_one_sub_mul_comm d b).mp hdb

/-- Under the five cubic relations $b(ac)^2 = b(db)(ac) = b(db)^2$ and
$c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, if $\alpha = 1 - b d \in R^\#$, then
$(1 - a c)^\# = (1 - a c d \alpha^\pi b a c) (1 + a c + (a c)^2) + a c d \alpha^\# b a c$. -/
theorem groupInverse_one_sub_eq_of_cubic_relations {a b c d : R}
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2)
    (hα : IsGroupInvertible (1 - b * d)) :
    let α : R := 1 - b * d
    let p : R := drazinSpectralIdempotent α
    drazinInverse (1 - a * c) =
      (1 - a * c * d * p * b * a * c) * (1 + a * c + (a * c) ^ 2) +
        a * c * d * drazinInverse α * b * a * c := by
  intro α p
  have hα_d : IsDrazinInvertible α := hα.isDrazinInvertible
  have hα_p : α * p = 0 := mul_drazinSpectralIdempotent_eq_zero_of_isGroupInvertible hα
  have hw : 1 - α * p * (1 + b * d + (b * d) ^ 2) = 1 := by
    rw [hα_p, zero_mul, sub_zero]
  rw [drazinInverse_one_sub_eq_of_cubic_relations hb2 hb3 hc1 hc2 hc3 hα_d]
  dsimp only [α, p] at hw ⊢
  rw [hw, Ring.inverse_one, mul_one]

end DrazinAndGroupCubic

/-! ### 2. Common nonzero Drazin spectrum -/

section DrazinSpectrum

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- **Common nonzero Drazin spectrum**: under the six cubic relations
$b(ac)^2 = b(ac)(db) = b(db)(ac) = b(db)^2$ and
$c(ac)^2 = c(ac)(db) = c(db)(ac) = c(db)^2$, the nonzero Drazin spectra of $a c$ and $b d$
coincide: $\sigma_D(a c) \setminus \{0\} = \sigma_D(b d) \setminus \{0\}$. -/
theorem drazinSpectrum_sub_singleton_zero_eq_of_cubic_relations {a b c d : A}
    (hb1 : b * (a * c) ^ 2 = b * (a * c) * (d * b))
    (hb2 : b * (a * c) ^ 2 = b * (d * b) * (a * c))
    (hb3 : b * (a * c) ^ 2 = b * (d * b) ^ 2)
    (hc1 : c * (a * c) ^ 2 = c * (a * c) * (d * b))
    (hc2 : c * (a * c) ^ 2 = c * (d * b) * (a * c))
    (hc3 : c * (a * c) ^ 2 = c * (d * b) ^ 2) :
    drazinSpectrum 𝕜 (a * c) \ {0} = drazinSpectrum 𝕜 (b * d) \ {0} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, mem_drazinSpectrum_iff]
  refine and_congr_left fun hz ↦ not_iff_not.mpr ?_
  have hz_u : IsUnit (algebraMap 𝕜 A z) := (Ne.isUnit hz).map (algebraMap 𝕜 A)
  have hz_inv_u : IsUnit (algebraMap 𝕜 A z⁻¹) :=
    (Ne.isUnit (inv_ne_zero hz)).map (algebraMap 𝕜 A)
  have h_unit_mul : ∀ w : A, IsDrazinInvertible (algebraMap 𝕜 A z * w) ↔ IsDrazinInvertible w := by
    intro w
    refine ⟨fun h ↦ ?_, fun h ↦ hz_u.isDrazinInvertible.mul_of_commute h (Algebra.commutes _ _)⟩
    simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz] using
      (hz_inv_u.isDrazinInvertible).mul_of_commute h (Algebra.commutes z⁻¹ _)
  have hneg : ∀ x : A, IsDrazinInvertible (-x) ↔ IsDrazinInvertible x := by
    intro x
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [neg_one_mul, neg_neg] using
        (isUnit_one.neg.isDrazinInvertible).mul_of_commute h (Commute.neg_one_left (-x))
    · simpa only [neg_one_mul] using
        (isUnit_one.neg.isDrazinInvertible).mul_of_commute h (Commute.neg_one_left x)
  have h_fac1 : ∀ u v : A, algebraMap 𝕜 A z - u * v = algebraMap 𝕜 A z * (1 - (z⁻¹ • u) * v) := by
    intro u v
    rw [Algebra.smul_def, mul_assoc, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hz, map_one, one_mul]
  have h_fac2 : ∀ u v : A, algebraMap 𝕜 A z - u * v = algebraMap 𝕜 A z * (1 - u * (z⁻¹ • v)) := by
    intro u v
    rw [Algebra.smul_def, ← mul_assoc, (Algebra.commutes z⁻¹ u).symm, mul_assoc,
      mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul]
  have hsb1 : b * ((z⁻¹ • a) * c) ^ 2 = b * ((z⁻¹ • a) * c) * ((z⁻¹ • d) * b) := by
    simp only [sq, smul_mul_assoc, mul_smul_comm]; rw [← sq (a * c), hb1]
  have hsb2 : b * ((z⁻¹ • a) * c) ^ 2 = b * ((z⁻¹ • d) * b) * ((z⁻¹ • a) * c) := by
    simp only [sq, smul_mul_assoc, mul_smul_comm]; rw [← sq (a * c), hb2]
  have hsb3 : b * ((z⁻¹ • a) * c) ^ 2 = b * ((z⁻¹ • d) * b) ^ 2 := by
    simp only [sq, smul_mul_assoc, mul_smul_comm]; rw [← sq (a * c), ← sq (d * b), hb3]
  have hsc1 : c * ((z⁻¹ • a) * c) ^ 2 = c * ((z⁻¹ • a) * c) * ((z⁻¹ • d) * b) := by
    simp only [sq, smul_mul_assoc, mul_smul_comm]; rw [← sq (a * c), hc1]
  have hsc2 : c * ((z⁻¹ • a) * c) ^ 2 = c * ((z⁻¹ • d) * b) * ((z⁻¹ • a) * c) := by
    simp only [sq, smul_mul_assoc, mul_smul_comm]; rw [← sq (a * c), hc2]
  have hsc3 : c * ((z⁻¹ • a) * c) ^ 2 = c * ((z⁻¹ • d) * b) ^ 2 := by
    simp only [sq, smul_mul_assoc, mul_smul_comm]; rw [← sq (a * c), ← sq (d * b), hc3]
  rw [← neg_sub (algebraMap 𝕜 A z) (a * c), ← neg_sub (algebraMap 𝕜 A z) (b * d),
    hneg, hneg, h_fac1 a c, h_fac2 b d, h_unit_mul, h_unit_mul]
  exact (isDrazinInvertible_one_sub_iff_of_cubic_relations hsb1 hsb2 hsb3 hsc1 hsc2 hsc3).symm

end DrazinSpectrum

/-! ### 3. Non-degenerate matrix witness in $M_3(\mathbb{C})$ -/

section MatrixWitness

/-- First witness matrix $A = E_{0,1} + E_{2,2} \in M_3(\mathbb{C})$. -/
noncomputable def witnessA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0

/-- Second witness matrix $B = E_{2,2} \in M_3(\mathbb{C})$. -/
noncomputable def witnessB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then 1 else 0

/-- Third witness matrix $C = E_{1,1} + E_{2,2} \in M_3(\mathbb{C})$. -/
noncomputable def witnessC : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0

/-- Fourth witness matrix $D = E_{0,2} + E_{2,2} \in M_3(\mathbb{C})$. -/
noncomputable def witnessD : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1 else 0

/-- The witness quadruple $(A, B, C, D) \in M_3(\mathbb{C})^4$ satisfies all six cubic
relations. -/
theorem witness_cubic_relations :
    witnessB * (witnessA * witnessC) ^ 2 =
      witnessB * (witnessA * witnessC) * (witnessD * witnessB) ∧
    witnessB * (witnessA * witnessC) ^ 2 =
      witnessB * (witnessD * witnessB) * (witnessA * witnessC) ∧
    witnessB * (witnessA * witnessC) ^ 2 = witnessB * (witnessD * witnessB) ^ 2 ∧
    witnessC * (witnessA * witnessC) ^ 2 =
      witnessC * (witnessA * witnessC) * (witnessD * witnessB) ∧
    witnessC * (witnessA * witnessC) ^ 2 =
      witnessC * (witnessD * witnessB) * (witnessA * witnessC) ∧
    witnessC * (witnessA * witnessC) ^ 2 = witnessC * (witnessD * witnessB) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, witnessA, witnessB, witnessC, witnessD, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_three]

/-- Non-degeneracy of the witness quadruple: $A C \neq D B$ in $M_3(\mathbb{C})$. -/
theorem witness_ac_ne_db : witnessA * witnessC ≠ witnessD * witnessB := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [witnessA, witnessC, witnessD, witnessB, Matrix.mul_apply, Matrix.of_apply] at h01

/-- In $M_3(\mathbb{C})$, $I - B D$ is Drazin invertible. -/
theorem witness_isDrazinInvertible_one_sub_bd :
    IsDrazinInvertible (1 - witnessB * witnessD) := by
  have hidem : IsIdempotentElem (1 - witnessB * witnessD) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessB, witnessD, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  exact hidem.isDrazinInvertible

/-- In $M_3(\mathbb{C})$, $I - A C$ is Drazin invertible with non-zero Drazin inverse
$(I - A C)^D \neq 0$. -/
theorem witness_drazinInverse_one_sub_ac_ne_zero :
    drazinInverse (1 - witnessA * witnessC) ≠ 0 := by
  obtain ⟨hb1, hb2, hb3, hc1, hc2, hc3⟩ := witness_cubic_relations
  have hac : IsDrazinInvertible (1 - witnessA * witnessC) :=
    (isDrazinInvertible_one_sub_iff_of_cubic_relations hb1 hb2 hb3 hc1 hc2 hc3).mp
      witness_isDrazinInvertible_one_sub_bd
  have hpow_ne : ∀ k : ℕ,
      ((1 - witnessA * witnessC) ^ k) 0 0 = 1 ∧ ((1 - witnessA * witnessC) ^ k) 1 0 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : ∀ j : Fin 3,
          (1 - witnessA * witnessC) 0 j = if j = 0 then 1 else if j = 1 then -1 else 0 := by
        intro j; fin_cases j <;> simp [witnessA, witnessC, Matrix.mul_apply, Matrix.of_apply]
      have h1 : ∀ j : Fin 3,
          (1 - witnessA * witnessC) 1 j = if j = 1 then 1 else 0 := by
        intro j; fin_cases j <;> simp [witnessA, witnessC, Matrix.mul_apply, Matrix.of_apply]
      refine ⟨?_, ?_⟩
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
        simp [h0, ih.1, ih.2]
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_three]
        simp [h1, ih.2]
  intro hd0
  have hk := hac.isDrazinInverseOf_drazinInverse.2.2
  rw [hd0, mul_zero, zero_mul] at hk
  have h00 := congrFun (congrFun hk.symm 0) 0
  rw [(hpow_ne _).1] at h00
  simp at h00

end MatrixWitness

end Papers.arxiv_2110_00922
