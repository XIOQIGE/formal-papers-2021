module

/- Source paper attribution (adapted work):
   Adapted from: Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić,
   and Svetlana Zhilina, "What does Birkhoff-James orthogonality know about the norm?",
   arXiv:2109.09414 (2021-09-20), https://arxiv.org/abs/2109.09414.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint. No endorsement by the original authors is implied. -/

public import PaperLib.Analysis.NormedSpace.BirkhoffPreserver
public import Papers.arxiv_2109_09414.DiOrthograph

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Planar `ℓᵖ` Di-Orthographs: Bilateral Paths, Isomorphism, and Non-Isometry

Formalization of the two-dimensional `ℓᵖ` di-orthograph example from
Arambašić–Guterman–Kuzma–Rajić–Zhilina (*"What does Birkhoff-James orthogonality know about the
norm?"*, `arXiv:2109.09414`): for integers `p ≥ 3`, the Birkhoff–James di-orthographs on
`PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)` are pairwise isomorphic, consisting of bilateral infinite
directed paths with two disjoint symmetric edges, whereas the spaces are pairwise non-isometric
for distinct finite exponents `1 < p, q < ∞`.

## Main declarations

* `Papers.arxiv_2109_09414.hasDerivAt_norm_piLp_fin_two`: norm derivative on
  `PiLp p (fun _ : Fin 2 ↦ ℝ)`.
* `Papers.arxiv_2109_09414.ellPTwoNext`, `Papers.arxiv_2109_09414.ellPTwoNext_def`,
  `Papers.arxiv_2109_09414.ellPTwoNext_mk`: out-neighbor map on
  `ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))`, unfolding, and evaluation.
* `Papers.arxiv_2109_09414.diOrthograph_piLp_fin_two_adj_iff`,
  `Papers.arxiv_2109_09414.existsUnique_outNeighbor_diOrthograph_piLp_fin_two`,
  `Papers.arxiv_2109_09414.ellPTwoNext_bijective`,
  `Papers.arxiv_2109_09414.existsUnique_inNeighbor_diOrthograph_piLp_fin_two`: arc
  characterization, unique out- and in-neighbors, and bijectivity (`2 ≤ p`).
* `Papers.arxiv_2109_09414.ellPTwoNext_iterate`,
  `Papers.arxiv_2109_09414.diOrthograph_piLp_fin_two_cycle_iff`,
  `Papers.arxiv_2109_09414.diOrthograph_piLp_fin_two_symmetric_adj_iff`: 4-periodic iterates,
  fixed points, and the two symmetric edges `{[(1, 0)], [(0, 1)]}` and `{[(1, 1)], [(1, -1)]}`
  (`3 ≤ p`).
* `Papers.arxiv_2109_09414.diOrthographPiLpFinTwoIso`: digraph isomorphism for integers
  `p, q ≥ 3`.
* `Papers.arxiv_2109_09414.isEmpty_linearIsometryEquiv_piLp_fin_two_of_real`,
  `Papers.arxiv_2109_09414.isEmpty_linearIsometryEquiv_piLp_fin_two`: pairwise non-isometry
  (`1 < p, q < ∞`).

## Source correspondence

`BJDOG.tex`, Section 4, Example 4.1 (lines 562–600):
- Differential (line 567): `Papers.arxiv_2109_09414.hasDerivAt_norm_piLp_fin_two`.
- Out-neighbor map & paths (lines 569–578): `Papers.arxiv_2109_09414.ellPTwoNext`,
  `Papers.arxiv_2109_09414.ellPTwoNext_def`, `Papers.arxiv_2109_09414.ellPTwoNext_mk`,
  `Papers.arxiv_2109_09414.diOrthograph_piLp_fin_two_adj_iff`,
  `Papers.arxiv_2109_09414.existsUnique_outNeighbor_diOrthograph_piLp_fin_two`,
  `Papers.arxiv_2109_09414.ellPTwoNext_bijective`,
  `Papers.arxiv_2109_09414.existsUnique_inNeighbor_diOrthograph_piLp_fin_two`.
- Iterates & edges (lines 578–596): `Papers.arxiv_2109_09414.ellPTwoNext_iterate`,
  `Papers.arxiv_2109_09414.diOrthograph_piLp_fin_two_cycle_iff`,
  `Papers.arxiv_2109_09414.diOrthograph_piLp_fin_two_symmetric_adj_iff`.
- Isomorphism (odd `p, q ≥ 3` generalized to all `p, q ≥ 3`) & non-isometry (lines 598–600):
  `Papers.arxiv_2109_09414.diOrthographPiLpFinTwoIso`,
  `Papers.arxiv_2109_09414.isEmpty_linearIsometryEquiv_piLp_fin_two_of_real`,
  `Papers.arxiv_2109_09414.isEmpty_linearIsometryEquiv_piLp_fin_two`.

## Formalization notes

Example 4.1 generalizes the di-orthograph isomorphism to all integer exponents `p, q ≥ 3` and
the non-isometry theorem to all distinct real exponents `1 < p, q < ∞`.
-/

public section

open Filter Set
open scoped ENNReal LinearAlgebra.Projectivization Topology

namespace Papers.arxiv_2109_09414

open NormedSpace

/-! ### Directional norm differential on planar `ℓᵖ` spaces -/

/-- Directional derivative of the `ℓᵖ` norm on `PiLp p (fun _ : Fin 2 ↦ ℝ)` for `1 < p.toReal`
and `x ≠ 0`: `t ↦ ‖x + t • y‖` has derivative at `0` equal to
`‖x‖ ^ (1 - p.toReal) * (s 0 * y 0 + s 1 * y 1)` where
`s i = |x i| ^ (p.toReal - 1) * Real.sign (x i)`. -/
theorem hasDerivAt_norm_piLp_fin_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p.toReal) {x : PiLp p (fun _ : Fin 2 ↦ ℝ)} (hx : x ≠ 0)
    (y : PiLp p (fun _ : Fin 2 ↦ ℝ)) :
    HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖)
      (‖x‖ ^ (1 - p.toReal) *
        (|x 0| ^ (p.toReal - 1) * Real.sign (x 0) * y 0 +
          |x 1| ^ (p.toReal - 1) * Real.sign (x 1) * y 1)) 0 := by
  simpa [Fin.sum_univ_two] using PiLp.hasDerivAt_norm_add_smul hp₁ hx y

/-! ### Signed power helpers and the projective out-neighbor map -/

private noncomputable def signedPow (r t : ℝ) : ℝ := |t| ^ r * Real.sign t

private lemma signedPow_zero (r : ℝ) : signedPow r 0 = 0 := by simp [signedPow]
private lemma signedPow_neg (r t : ℝ) : signedPow r (-t) = -signedPow r t := by
  simp [signedPow, abs_neg, Real.sign_neg, mul_neg]

private lemma signedPow_one (t : ℝ) : signedPow 1 t = t := by
  rw [signedPow, Real.rpow_one]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht, mul_one]
private lemma signedPow_eq_zero_iff {r t : ℝ} : signedPow r t = 0 ↔ t = 0 := by
  rw [signedPow, mul_eq_zero, Real.sign_eq_zero_iff]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ ?_) id, Or.inr⟩
  by_contra ht; exact (Real.rpow_pos_of_pos (abs_pos.mpr ht) r).ne' h1
private lemma signedPow_ne_zero_iff {r t : ℝ} : signedPow r t ≠ 0 ↔ t ≠ 0 :=
  signedPow_eq_zero_iff.not
private lemma signedPow_mul (r c t : ℝ) :
    signedPow r (c * t) = signedPow r c * signedPow r t := by
  have hsign : Real.sign (c * t) = Real.sign c * Real.sign t := by
    rcases lt_trichotomy c 0 with hc | rfl | hc <;> rcases lt_trichotomy t 0 with ht | rfl | ht <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
        mul_neg_of_pos_of_neg, *]
  simp only [signedPow, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg t), hsign]; ring
private lemma abs_signedPow (r t : ℝ) : |signedPow r t| = if t = 0 then 0 else |t| ^ r := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [signedPow_zero]
  · simp only [ht, ↓reduceIte, signedPow, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r)]
    rcases Real.sign_apply_eq_of_ne_zero t ht with hs | hs <;> simp [hs]
private lemma sign_signedPow (r t : ℝ) : Real.sign (signedPow r t) = Real.sign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedPow, Real.sign_of_neg ht, mul_neg_one,
      Real.sign_of_neg (neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) r))]
  · simp [signedPow_zero]
  · rw [signedPow, Real.sign_of_pos ht, mul_one,
      Real.sign_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne') r)]
private lemma signedPow_comp {r₁ r₂ : ℝ} (t : ℝ) :
    signedPow r₂ (signedPow r₁ t) = signedPow (r₁ * r₂) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [signedPow_zero]
  · rw [signedPow, abs_signedPow]; simp only [ht, ↓reduceIte]
    rw [sign_signedPow, ← Real.rpow_mul (abs_nonneg t), signedPow]
private lemma signedPow_inv {r : ℝ} (hr : r ≠ 0) (t : ℝ) : signedPow r⁻¹ (signedPow r t) = t := by
  rw [signedPow_comp, mul_inv_cancel₀ hr, signedPow_one]
private lemma signedPow_def_eq (r t : ℝ) : |t| ^ r * Real.sign t = signedPow r t := rfl

private lemma ellPTwoNextVec_ne_zero (p : ℕ) {x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)}
    (hx : x ≠ 0) :
    WithLp.toLp (p : ℝ≥0∞)
        ![|x 1| ^ (p - 1 : ℝ) * Real.sign (x 1),
          -(|x 0| ^ (p - 1 : ℝ) * Real.sign (x 0))] ≠ 0 := by
  intro h0; apply hx
  have h1 := congrArg (fun v : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ↦ v 1) h0
  have h2 := congrArg (fun v : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h0
  simp only [PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero,
    signedPow_def_eq, signedPow_eq_zero_iff] at h1 h2
  ext i; fin_cases i <;> simp [h1, h2]

private lemma ellPTwoNext_lift_wellDefined (p : ℕ)
    (a b : {v : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) // v ≠ 0}) (t : ℝ) (ht : a.1 = t • b.1) :
    Projectivization.mk ℝ
        (WithLp.toLp (p : ℝ≥0∞)
          ![|a.1 1| ^ (p - 1 : ℝ) * Real.sign (a.1 1),
            -(|a.1 0| ^ (p - 1 : ℝ) * Real.sign (a.1 0))])
        (ellPTwoNextVec_ne_zero p a.2) =
      Projectivization.mk ℝ
        (WithLp.toLp (p : ℝ≥0∞)
          ![|b.1 1| ^ (p - 1 : ℝ) * Real.sign (b.1 1),
            -(|b.1 0| ^ (p - 1 : ℝ) * Real.sign (b.1 0))])
        (ellPTwoNextVec_ne_zero p b.2) := by
  rw [Projectivization.mk_eq_mk_iff']
  have h0 : a.1 0 = t * b.1 0 := by simpa [PiLp.smul_apply] using congrArg (fun v ↦ v 0) ht
  have h1 : a.1 1 = t * b.1 1 := by simpa [PiLp.smul_apply] using congrArg (fun v ↦ v 1) ht
  refine ⟨signedPow (p - 1 : ℝ) t, ?_⟩; ext i; fin_cases i
  · change signedPow (p - 1 : ℝ) t * signedPow (p - 1 : ℝ) (b.1 1) = signedPow (p - 1 : ℝ) (a.1 1)
    rw [h1, signedPow_mul]
  · change signedPow (p - 1 : ℝ) t * -signedPow (p - 1 : ℝ) (b.1 0) = -signedPow (p - 1 : ℝ) (a.1 0)
    rw [h0, signedPow_mul]; ring

/-- The unique out-neighbor map on `ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))` induced by
`(x₀, x₁) ↦ (|x₁| ^ (p - 1) * sign x₁, -(|x₀| ^ (p - 1) * sign x₀))`. -/
@[expose] noncomputable def ellPTwoNext (p : ℕ) :
    ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) →
      ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) :=
  Projectivization.lift
    (fun x ↦ Projectivization.mk ℝ
      (WithLp.toLp (p : ℝ≥0∞)
        ![|x.1 1| ^ (p - 1 : ℝ) * Real.sign (x.1 1),
          -(|x.1 0| ^ (p - 1 : ℝ) * Real.sign (x.1 0))])
      (by exact ellPTwoNextVec_ne_zero p x.2))
    (by exact ellPTwoNext_lift_wellDefined p)

/-- Definitional unfolding of `Papers.arxiv_2109_09414.ellPTwoNext` in terms of
`Projectivization.lift`. -/
theorem ellPTwoNext_def (p : ℕ) :
    ellPTwoNext p =
      Projectivization.lift
        (fun x : {v : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) // v ≠ 0} ↦ Projectivization.mk ℝ
          (WithLp.toLp (p : ℝ≥0∞)
            ![|x.1 1| ^ (p - 1 : ℝ) * Real.sign (x.1 1),
              -(|x.1 0| ^ (p - 1 : ℝ) * Real.sign (x.1 0))])
          (by exact ellPTwoNextVec_ne_zero p x.2))
        (by exact ellPTwoNext_lift_wellDefined p) :=
  rfl

/-- Evaluating `ellPTwoNext p` on `Projectivization.mk ℝ x hx`. -/
@[simp, grind =]
theorem ellPTwoNext_mk (p : ℕ)
    (x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) (hx : x ≠ 0) :
    ellPTwoNext p (Projectivization.mk ℝ x hx) =
      Projectivization.mk ℝ
        (WithLp.toLp (p : ℝ≥0∞)
          ![|x 1| ^ (p - 1 : ℝ) * Real.sign (x 1),
            -(|x 0| ^ (p - 1 : ℝ) * Real.sign (x 0))])
        (by exact ellPTwoNextVec_ne_zero p hx) :=
  rfl

private lemma piLp_fin_two_eq_smul_iff_det {p : ℕ}
    {a b : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ c : ℝ, c • a = b) ↔ a 0 * b 1 = a 1 * b 0 := by
  constructor
  · rintro ⟨c, rfl⟩; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · intro hdet
    rcases eq_or_ne (a 0) 0 with ha0 | ha0
    · have ha1 : a 1 ≠ 0 := fun h ↦ ha (by ext i; fin_cases i <;> simp [ha0, h])
      have hb0 : b 0 = 0 := by
        rw [ha0, zero_mul] at hdet; exact (mul_eq_zero.mp hdet.symm).resolve_left ha1
      refine ⟨b 1 / a 1, ?_⟩; ext i; fin_cases i
      · simp [ha0, hb0]
      · simp [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ha1]
    · refine ⟨b 0 / a 0, ?_⟩; ext i; fin_cases i
      · simp [div_mul_cancel₀ _ ha0]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        change (b 0 / a 0) * a 1 = b 1
        rw [div_mul_eq_mul_div, div_eq_iff ha0, mul_comm (b 0), ← hdet, mul_comm]

/-- Characterization of arcs in `diOrthograph ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))` for
`2 ≤ p`: `u → v` holds if and only if `v = ellPTwoNext p u`. -/
theorem diOrthograph_piLp_fin_two_adj_iff {p : ℕ} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : 2 ≤ p)
    (u v : ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))) :
    (diOrthograph ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))).Adj u v ↔
      v = ellPTwoNext p u := by
  induction u using Projectivization.ind with | h x hx =>
  induction v using Projectivization.ind with | h y hy =>
  have hp1 : (1 : ℝ) < ((p : ℝ≥0∞).toReal) := by
    rw [ENNReal.toReal_natCast]; exact_mod_cast (by omega : 1 < p)
  rw [diOrthograph_adj_mk,
    PiLp.isBirkhoffOrthogonal_iff_of_real hp1 hx y,
    Fin.sum_univ_two, ellPTwoNext_mk, Projectivization.mk_eq_mk_iff',
    piLp_fin_two_eq_smul_iff_det (ellPTwoNextVec_ne_zero p hx) hy, ENNReal.toReal_natCast]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Every line `u` in `PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)` (`2 ≤ p`) has a unique out-neighbor,
namely `ellPTwoNext p u`. -/
theorem existsUnique_outNeighbor_diOrthograph_piLp_fin_two {p : ℕ} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 ≤ p) (u : ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))) :
    ∃! v, (diOrthograph ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))).Adj u v :=
  ⟨ellPTwoNext p u, (diOrthograph_piLp_fin_two_adj_iff hp2 u _).mpr rfl,
    fun _ hv ↦ (diOrthograph_piLp_fin_two_adj_iff hp2 u _).mp hv⟩

/-- For `2 ≤ p`, `ellPTwoNext p` is bijective on `ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))`. -/
theorem ellPTwoNext_bijective {p : ℕ} (hp2 : 2 ≤ p) :
    Function.Bijective (ellPTwoNext p) := by
  have hr : (p - 1 : ℝ) ≠ 0 := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  constructor
  · intro u₁ u₂ h
    induction u₁ using Projectivization.ind with | h x hx =>
    induction u₂ using Projectivization.ind with | h y hy =>
    rw [ellPTwoNext_mk, ellPTwoNext_mk, Projectivization.mk_eq_mk_iff'] at h
    rcases h with ⟨c, hc⟩
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨signedPow (p - 1 : ℝ)⁻¹ c, ?_⟩
    have h0 := congrArg (fun v : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ↦ v 0) hc
    have h1 := congrArg (fun v : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ↦ v 1) hc
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i; fin_cases i
    · have h1' : signedPow (p - 1 : ℝ) (x 0) = c * signedPow (p - 1 : ℝ) (y 0) := by
        dsimp [signedPow]; linarith
      have happ := congrArg (signedPow (p - 1 : ℝ)⁻¹) h1'
      rw [signedPow_inv hr, signedPow_mul, signedPow_inv hr] at happ
      simpa [PiLp.smul_apply, smul_eq_mul] using happ.symm
    · have h0' : c * signedPow (p - 1 : ℝ) (y 1) = signedPow (p - 1 : ℝ) (x 1) := h0
      have happ := congrArg (signedPow (p - 1 : ℝ)⁻¹) h0'
      rw [signedPow_inv hr, signedPow_mul, signedPow_inv hr] at happ
      simpa [PiLp.smul_apply, smul_eq_mul] using happ
  · intro v
    induction v using Projectivization.ind with | h y hy =>
    let x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp (p : ℝ≥0∞) ![signedPow (p - 1 : ℝ)⁻¹ (-(y 1)), signedPow (p - 1 : ℝ)⁻¹ (y 0)]
    have hx : x ≠ 0 := fun h0 ↦ hy <| by
      have h00 := congrArg (fun w : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ↦ w 0) h0
      have h01 := congrArg (fun w : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ↦ w 1) h0
      simp only [x, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        signedPow_eq_zero_iff, neg_eq_zero] at h00 h01
      ext i; fin_cases i <;> simp [h00, h01]
    refine ⟨Projectivization.mk ℝ x hx, ?_⟩
    rw [ellPTwoNext_mk]; congr 1; ext i; fin_cases i
    · change signedPow (p - 1 : ℝ) (signedPow (p - 1 : ℝ)⁻¹ (y 0)) = y 0
      rw [signedPow_comp, inv_mul_cancel₀ hr, signedPow_one]
    · change -(signedPow (p - 1 : ℝ) (signedPow (p - 1 : ℝ)⁻¹ (-(y 1)))) = y 1
      rw [signedPow_comp, inv_mul_cancel₀ hr, signedPow_one, neg_neg]

/-- Every line `v` in `PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)` (`2 ≤ p`) has a unique
in-neighbor. -/
theorem existsUnique_inNeighbor_diOrthograph_piLp_fin_two {p : ℕ} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp2 : 2 ≤ p) (v : ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))) :
    ∃! u, (diOrthograph ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))).Adj u v := by
  obtain ⟨u, hu, huniq⟩ := (ellPTwoNext_bijective hp2).existsUnique v
  exact ⟨u, (diOrthograph_piLp_fin_two_adj_iff hp2 u v).mpr hu.symm,
    fun u' hu' ↦ huniq u' ((diOrthograph_piLp_fin_two_adj_iff hp2 u' v).mp hu').symm⟩

private noncomputable def ellPTwoIterVec (p k : ℕ) (x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) :
    PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp (p : ℝ≥0∞) (
    let s : ℝ := (p - 1 : ℝ) ^ k
    if k % 4 = 0 then ![|x 0| ^ s * Real.sign (x 0), |x 1| ^ s * Real.sign (x 1)]
    else if k % 4 = 1 then ![|x 1| ^ s * Real.sign (x 1), -(|x 0| ^ s * Real.sign (x 0))]
    else if k % 4 = 2 then ![-(|x 0| ^ s * Real.sign (x 0)), -(|x 1| ^ s * Real.sign (x 1))]
    else ![-(|x 1| ^ s * Real.sign (x 1)), |x 0| ^ s * Real.sign (x 0)])

private lemma ellPTwoIterVec_ne_zero (p k : ℕ) {x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)}
    (hx : x ≠ 0) : ellPTwoIterVec p k x ≠ 0 := by
  intro h0; apply hx
  have h00 := congrArg (fun v : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h0
  have h01 := congrArg (fun v : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ↦ v 1) h0
  dsimp [ellPTwoIterVec] at h00 h01
  split_ifs at h00 h01 <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero, signedPow_def_eq,
        signedPow_eq_zero_iff] at h00 h01
      ext i; fin_cases i <;> simp [h00, h01]

private lemma signedPow_neg_abs (r t : ℝ) : |t| ^ r * Real.sign (-t) = -signedPow r t := by
  rw [Real.sign_neg, mul_neg]; rfl

private lemma ellPTwoNextVec_comp_ellPTwoIterVec (p k : ℕ)
    (x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) :
    let v := ellPTwoIterVec p k x
    WithLp.toLp (p : ℝ≥0∞)
        ![|v 1| ^ (p - 1 : ℝ) * Real.sign (v 1),
          -(|v 0| ^ (p - 1 : ℝ) * Real.sign (v 0))] = ellPTwoIterVec p (k + 1) x := by
  have hm : (p - 1 : ℝ) ^ k * (p - 1 : ℝ) = (p - 1 : ℝ) ^ (k + 1) := by ring
  have hpow (t : ℝ) : signedPow (p - 1 : ℝ) (signedPow ((p - 1 : ℝ) ^ k) t) =
      signedPow ((p - 1 : ℝ) ^ (k + 1)) t := by rw [signedPow_comp, hm]
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with hk | hk | hk | hk <;>
    · have hk1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
      ext i; fin_cases i <;>
        simp [ellPTwoIterVec, hk, hk1, signedPow_def_eq, signedPow_neg_abs, hpow]

/-- Explicit 4-periodic iterate formula for `(ellPTwoNext p)^[k]` on
`Projectivization.mk ℝ x hx` for any `p, k : ℕ`. -/
theorem ellPTwoNext_iterate (p : ℕ) (k : ℕ)
    (x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) (hx : x ≠ 0) :
    (ellPTwoNext p)^[k] (Projectivization.mk ℝ x hx) =
      Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) (
        let s : ℝ := (p - 1 : ℝ) ^ k
        if k % 4 = 0 then ![|x 0| ^ s * Real.sign (x 0), |x 1| ^ s * Real.sign (x 1)]
        else if k % 4 = 1 then ![|x 1| ^ s * Real.sign (x 1), -(|x 0| ^ s * Real.sign (x 0))]
        else if k % 4 = 2 then ![-(|x 0| ^ s * Real.sign (x 0)), -(|x 1| ^ s * Real.sign (x 1))]
        else ![-(|x 1| ^ s * Real.sign (x 1)), |x 0| ^ s * Real.sign (x 0)]))
        (by exact ellPTwoIterVec_ne_zero p k hx) := by
  change (ellPTwoNext p)^[k] (Projectivization.mk ℝ x hx) =
    Projectivization.mk ℝ (ellPTwoIterVec p k x) (ellPTwoIterVec_ne_zero p k hx)
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]; congr 1
    ext i; fin_cases i
    · change x 0 = |x 0| ^ (p - 1 : ℝ) ^ 0 * Real.sign (x 0)
      rw [pow_zero, signedPow_def_eq, signedPow_one]
    · change x 1 = |x 1| ^ (p - 1 : ℝ) ^ 0 * Real.sign (x 1)
      rw [pow_zero, signedPow_def_eq, signedPow_one]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ellPTwoNext_mk]
    congr 1; exact ellPTwoNextVec_comp_ellPTwoIterVec p k x

private lemma det_signedPow_self_eq_zero_iff {p : ℕ} {s : ℝ} (hs : 1 < s)
    {x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)} :
    signedPow s (x 0) * x 1 = signedPow s (x 1) * x 0 ↔
      (∃ c : ℝ, c • WithLp.toLp (p : ℝ≥0∞) ![1, 0] = x) ∨
        (∃ c : ℝ, c • WithLp.toLp (p : ℝ≥0∞) ![0, 1] = x) ∨
        (∃ c : ℝ, c • WithLp.toLp (p : ℝ≥0∞) ![1, 1] = x) ∨
        (∃ c : ℝ, c • WithLp.toLp (p : ℝ≥0∞) ![1, -1] = x) := by
  constructor
  · intro hdet
    rcases eq_or_ne (x 0) 0 with hx0 | hx0
    · refine Or.inr (Or.inl ⟨x 1, ?_⟩); ext i; fin_cases i <;> simp [hx0]
    rcases eq_or_ne (x 1) 0 with hx1 | hx1
    · refine Or.inl ⟨x 0, ?_⟩; ext i; fin_cases i <;> simp [hx1]
    have h0 : x 0 = |x 0| * Real.sign (x 0) := by
      simpa [signedPow, Real.rpow_one] using (signedPow_one (x 0)).symm
    have h1 : x 1 = |x 1| * Real.sign (x 1) := by
      simpa [signedPow, Real.rpow_one] using (signedPow_one (x 1)).symm
    have hs0 : signedPow s (x 0) * x 1 =
        |x 0| ^ s * |x 1| * (Real.sign (x 0) * Real.sign (x 1)) := by
      rw [signedPow]; (conv_lhs => rw [h1]); ring
    have hs1 : signedPow s (x 1) * x 0 =
        |x 1| ^ s * |x 0| * (Real.sign (x 0) * Real.sign (x 1)) := by
      rw [signedPow]; (conv_lhs => rw [h0]); ring
    have heq2 : |x 0| ^ s * |x 1| = |x 1| ^ s * |x 0| :=
      mul_right_cancel₀ (mul_ne_zero (Real.sign_eq_zero_iff.not.mpr hx0)
        (Real.sign_eq_zero_iff.not.mpr hx1)) (by linarith)
    have hpow (a : ℝ) (ha : a ≠ 0) : |a| ^ s = |a| ^ (s - 1) * |a| := by
      (conv_lhs => rw [show s = (s - 1) + 1 by ring])
      rw [Real.rpow_add (abs_pos.mpr ha), Real.rpow_one]
    rw [hpow (x 0) hx0, hpow (x 1) hx1] at heq2
    have hpow_eq : |x 1| ^ (s - 1) = |x 0| ^ (s - 1) :=
      (mul_right_cancel₀ (mul_ne_zero (abs_pos.mpr hx0).ne' (abs_pos.mpr hx1).ne')
        (by linarith)).symm
    have hinj := congrArg (fun r : ℝ ↦ r ^ (s - 1)⁻¹) hpow_eq
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
      mul_inv_cancel₀ (by linarith : s - 1 ≠ 0), Real.rpow_one, Real.rpow_one] at hinj
    rcases abs_eq_abs.mp hinj with hpos | hneg
    · refine Or.inr (Or.inr (Or.inl ⟨x 0, ?_⟩)); ext i; fin_cases i <;> simp [hpos]
    · refine Or.inr (Or.inr (Or.inr ⟨x 0, ?_⟩)); ext i; fin_cases i <;> simp [hneg]
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩)
    · simp [PiLp.smul_apply, signedPow_zero]
    · simp [PiLp.smul_apply, signedPow_zero]
    · simp [PiLp.smul_apply, smul_eq_mul]
    · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_neg]
      rw [signedPow_neg]; ring

private lemma det_signedPow_perp_ne_zero {p : ℕ} {s : ℝ}
    {x : PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)} (hx : x ≠ 0) :
    signedPow s (x 1) * x 1 ≠ (-signedPow s (x 0)) * x 0 := by
  intro hdet
  have hpos (t : ℝ) : 0 ≤ signedPow s t * t := by
    rw [signedPow, mul_assoc]
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.sign_mul_nonneg t)
  have h0z : signedPow s (x 0) * x 0 = 0 := by linarith [hpos (x 0), hpos (x 1)]
  have h1z : signedPow s (x 1) * x 1 = 0 := by linarith [hpos (x 0), hpos (x 1)]
  have hx0 : x 0 = 0 := (mul_eq_zero.mp h0z).elim signedPow_eq_zero_iff.mp id
  have hx1 : x 1 = 0 := (mul_eq_zero.mp h1z).elim signedPow_eq_zero_iff.mp id
  exact hx (by ext i; fin_cases i <;> simp [hx0, hx1])

private lemma natCast_sub_one_gt_one {p : ℕ} (hp : 3 ≤ p) : (1 : ℝ) < p - 1 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- For `3 ≤ p` and `k ≥ 1`, an odd iterate `(ellPTwoNext p)^[k]` has no fixed points, while
an even iterate fixes `u` if and only if `u` is one of the four lines `[(1, 0)]`, `[(0, 1)]`,
`[(1, 1)]`, `[(1, -1)]`. -/
theorem diOrthograph_piLp_fin_two_cycle_iff {p : ℕ} (hp3 : 3 ≤ p)
    {k : ℕ} (hk : 1 ≤ k) (u : ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))) :
    (ellPTwoNext p)^[k] u = u ↔
      Even k ∧
        (u = Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![1, 0]) (by
            intro h; have := congrArg (fun w ↦ w 0) h; simp at this) ∨
          u = Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![0, 1]) (by
            intro h; have := congrArg (fun w ↦ w 1) h; simp at this) ∨
          u = Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![1, 1]) (by
            intro h; have := congrArg (fun w ↦ w 0) h; simp at this) ∨
          u = Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![1, -1]) (by
            intro h; have := congrArg (fun w ↦ w 0) h; simp at this)) := by
  induction u using Projectivization.ind with | h x hx =>
  rw [ellPTwoNext_iterate p k x hx, Projectivization.mk_eq_mk_iff',
    piLp_fin_two_eq_smul_iff_det hx (by simpa [ellPTwoIterVec] using ellPTwoIterVec_ne_zero p k hx)]
  let s : ℝ := (p - 1 : ℝ) ^ k
  have hs_gt : 1 < s := one_lt_pow₀ (natCast_sub_one_gt_one hp3) (by omega : k ≠ 0)
  have hdet_eq : (x 0 * signedPow ((p - 1 : ℝ) ^ k) (x 1) =
        x 1 * signedPow ((p - 1 : ℝ) ^ k) (x 0)) ↔
      (signedPow s (x 0) * x 1 = signedPow s (x 1) * x 0) := by
    dsimp only [s]; rw [mul_comm (x 0), mul_comm (x 1), eq_comm]
  have hmod : (k % 4 = 0 ∨ k % 4 = 2) ∨ (k % 4 = 1 ∨ k % 4 = 3) := by omega
  rcases hmod with hk4 | hk4
  · have heven : Even k := ⟨k / 2, by omega⟩
    rcases hk4 with hk4 | hk4 <;>
      simpa [hk4, heven, Projectivization.mk_eq_mk_iff', signedPow_def_eq, hdet_eq] using
        det_signedPow_self_eq_zero_iff (x := x) hs_gt
  · refine iff_of_false (fun hdet ↦ ?_) (fun ⟨⟨m, hm⟩, _⟩ ↦ by omega)
    rcases hk4 with hk4 | hk4 <;>
      (simp [hk4, signedPow_def_eq] at hdet; exact det_signedPow_perp_ne_zero hx (by linarith))

/-- In `diOrthograph ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))` (`3 ≤ p`), the only symmetric
(undirected) edges are the two disjoint pairs `{[(1, 0)], [(0, 1)]}` and
`{[(1, 1)], [(1, -1)]}`. -/
theorem diOrthograph_piLp_fin_two_symmetric_adj_iff {p : ℕ} [Fact (1 ≤ (p : ℝ≥0∞))] (hp3 : 3 ≤ p)
    (u v : ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))) :
    let e0 := Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![1, 0]) (by
      intro h; have := congrArg (fun w ↦ w 0) h; simp at this)
    let e1 := Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![0, 1]) (by
      intro h; have := congrArg (fun w ↦ w 1) h; simp at this)
    let dPlus := Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![1, 1]) (by
      intro h; have := congrArg (fun w ↦ w 0) h; simp at this)
    let dMinus := Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![1, -1]) (by
      intro h; have := congrArg (fun w ↦ w 0) h; simp at this)
    ((diOrthograph ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))).Adj u v ∧
        (diOrthograph ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))).Adj v u) ↔
      ((u = e0 ∧ v = e1) ∨ (u = e1 ∧ v = e0) ∨
        (u = dPlus ∧ v = dMinus) ∨ (u = dMinus ∧ v = dPlus)) := by
  intro e0 e1 dPlus dMinus
  have hp2 : 2 ≤ p := by omega
  have he0_next : ellPTwoNext p e0 = e1 := by
    rw [ellPTwoNext_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp
  have he1_next : ellPTwoNext p e1 = e0 := by
    rw [ellPTwoNext_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp
  have hdP_next : ellPTwoNext p dPlus = dMinus := by
    rw [ellPTwoNext_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp
  have hdM_next : ellPTwoNext p dMinus = dPlus := by
    rw [ellPTwoNext_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [Real.sign_neg]
  rw [diOrthograph_piLp_fin_two_adj_iff hp2, diOrthograph_piLp_fin_two_adj_iff hp2]
  constructor
  · rintro ⟨rfl, hu⟩
    have hfix : (ellPTwoNext p)^[2] u = u := by
      simpa [Function.iterate_succ_apply'] using hu.symm
    rcases ((diOrthograph_piLp_fin_two_cycle_iff hp3 (by norm_num) u).mp hfix).2 with
      rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, he0_next⟩
    · exact Or.inr (Or.inl ⟨rfl, he1_next⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hdP_next⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hdM_next⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨he0_next.symm, he1_next.symm⟩
    · exact ⟨he1_next.symm, he0_next.symm⟩
    · exact ⟨hdP_next.symm, hdM_next.symm⟩
    · exact ⟨hdM_next.symm, hdP_next.symm⟩

/-! ### Di-orthograph isomorphism across integer exponents `p, q ≥ 3` -/

private noncomputable def logConjugate (r t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.sign t * Real.exp (signedPow r (Real.log |t|))

private lemma logConjugate_zero (r : ℝ) : logConjugate r 0 = 0 := by simp [logConjugate]
private lemma logConjugate_ne_zero {r t : ℝ} (ht : t ≠ 0) : logConjugate r t ≠ 0 := by
  simp only [logConjugate, ht, ↓reduceIte]
  exact mul_ne_zero (Real.sign_eq_zero_iff.not.mpr ht) (Real.exp_ne_zero _)
private lemma logConjugate_neg (r t : ℝ) : logConjugate r (-t) = -logConjugate r t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [logConjugate_zero]
  · simp only [logConjugate, ht, ↓reduceIte, neg_ne_zero.mpr ht, abs_neg, Real.sign_neg, neg_mul]

private lemma logConjugate_inv (r t : ℝ) : logConjugate r (t⁻¹) = (logConjugate r t)⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [logConjugate_zero]
  · simp only [logConjugate, ht, ↓reduceIte, inv_ne_zero ht, abs_inv, Real.log_inv,
      signedPow_neg, Real.exp_neg, mul_inv, Real.inv_sign, Real.sign_inv]
private lemma abs_logConjugate {r t : ℝ} (ht : t ≠ 0) :
    |logConjugate r t| = Real.exp (signedPow r (Real.log |t|)) := by
  simp only [logConjugate, ht, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases Real.sign_apply_eq_of_ne_zero t ht with hs | hs <;> simp [hs]
private lemma sign_logConjugate {r t : ℝ} (ht : t ≠ 0) :
    Real.sign (logConjugate r t) = Real.sign t := by
  simp only [logConjugate, ht, ↓reduceIte]
  rcases lt_or_gt_of_ne ht with ht' | ht'
  · rw [Real.sign_of_neg ht', neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr (Real.exp_pos _))]
  · rw [Real.sign_of_pos ht', one_mul, Real.sign_of_pos (Real.exp_pos _)]
private lemma logConjugate_comp {r₁ r₂ : ℝ} (t : ℝ) :
    logConjugate r₂ (logConjugate r₁ t) = logConjugate (r₁ * r₂) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [logConjugate_zero]
  · nth_rw 1 [logConjugate]
    simp only [logConjugate_ne_zero ht, ↓reduceIte, abs_logConjugate ht, sign_logConjugate ht,
      Real.log_exp, signedPow_comp]
    rw [logConjugate]; simp only [ht, ↓reduceIte]
private lemma logConjugate_one (t : ℝ) : logConjugate 1 t = t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [logConjugate_zero]
  · simp only [logConjugate, ht, ↓reduceIte, signedPow_one, Real.exp_log (abs_pos.mpr ht)]
    rcases lt_or_gt_of_ne ht with ht' | ht'
    · rw [Real.sign_of_neg ht', abs_of_neg ht']; ring
    · rw [Real.sign_of_pos ht', abs_of_pos ht', one_mul]

private lemma logConjugate_signedPow {m n : ℝ} (hm : 1 < m) (hn : 1 < n) (t : ℝ) :
    logConjugate (Real.log n / Real.log m) (signedPow m t) =
      signedPow n (logConjugate (Real.log n / Real.log m) t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [signedPow_zero, logConjugate_zero]
  · have hm_pos : 0 < m := by linarith
    let α := Real.log n / Real.log m
    have hm_pow : m ^ α = n := by
      rw [Real.rpow_def_of_pos hm_pos, show Real.log m * α = Real.log n by
        dsimp [α]; field_simp [(Real.log_pos hm).ne']]
      exact Real.exp_log (by linarith)
    have hlog_lhs : Real.log |signedPow m t| = m * Real.log |t| := by
      rw [abs_signedPow]; simp only [ht, ↓reduceIte, Real.log_rpow (abs_pos.mpr ht)]
    have hpow_lhs : signedPow α (m * Real.log |t|) = n * signedPow α (Real.log |t|) := by
      rw [signedPow_mul, show signedPow α m = m ^ α by
        simp [signedPow, abs_of_pos hm_pos, Real.sign_of_pos hm_pos], hm_pow]
    have hne : signedPow m t ≠ 0 := signedPow_ne_zero_iff.mpr ht
    dsimp only [α] at hpow_lhs
    nth_rw 1 [logConjugate]; simp only [hne, ↓reduceIte]
    rw [sign_signedPow, hlog_lhs, hpow_lhs]
    conv_rhs =>
      rw [signedPow, abs_logConjugate ht, sign_logConjugate ht, ← Real.exp_mul, mul_comm _ n]
    exact mul_comm _ _

private noncomputable def lineEquivOption (p : ℕ) :
    ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) ≃ Option ℝ where
  toFun := Projectivization.lift
    (fun x ↦ if x.1 0 = 0 then none else some (x.1 1 / x.1 0))
    (fun a b t ht ↦ by
      have ht_ne : t ≠ 0 := by rintro rfl; exact a.2 (by simpa using ht)
      have h0 : a.1 0 = t * b.1 0 := by simpa [PiLp.smul_apply] using congrArg (fun v ↦ v 0) ht
      have h1 : a.1 1 = t * b.1 1 := by simpa [PiLp.smul_apply] using congrArg (fun v ↦ v 1) ht
      by_cases hb0 : b.1 0 = 0
      · simp [h0, hb0]
      · simp [hb0, h0, h1, ht_ne, mul_div_mul_left _ _ ht_ne])
  invFun
    | none => Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![0, 1]) (by
        intro h; have := congrArg (fun w ↦ w 1) h; simp at this)
    | some t => Projectivization.mk ℝ (WithLp.toLp (p : ℝ≥0∞) ![1, t]) (by
        intro h; have := congrArg (fun w ↦ w 0) h; simp at this)
  left_inv u := by
    induction u using Projectivization.ind with | h x hx =>
    dsimp [Projectivization.lift_mk]
    by_cases hx0 : x 0 = 0
    · simp only [hx0, ↓reduceIte, Projectivization.mk_eq_mk_iff']
      refine ⟨(x 1)⁻¹, ?_⟩
      have hx1 : x 1 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> simp [hx0, h])
      ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, hx0, inv_mul_cancel₀ hx1]
    · simp only [hx0, ↓reduceIte, Projectivization.mk_eq_mk_iff']
      refine ⟨(x 0)⁻¹, ?_⟩
      ext i; fin_cases i
      · simp [PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx0]
      · simp [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  right_inv o := by cases o <;> simp

private lemma lineEquivOption_ellPTwoNext (p : ℕ)
    (u : ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))) :
    lineEquivOption p (ellPTwoNext p u) =
      match lineEquivOption p u with
      | none => some 0
      | some t =>
          if t = 0 then none else some (-(signedPow (p - 1 : ℝ) t)⁻¹) := by
  induction u using Projectivization.ind with | h x hx =>
  rw [ellPTwoNext_mk]
  dsimp only [lineEquivOption, Equiv.coe_fn_mk]
  rw [Projectivization.lift_mk, Projectivization.lift_mk]
  change (if |x 1| ^ (p - 1 : ℝ) * Real.sign (x 1) = 0 then none
      else some (-(|x 0| ^ (p - 1 : ℝ) * Real.sign (x 0)) /
        (|x 1| ^ (p - 1 : ℝ) * Real.sign (x 1)))) =
    match if x 0 = 0 then none else some (x 1 / x 0) with
    | none => some 0
    | some t => if t = 0 then none else some (-(signedPow (p - 1 : ℝ) t)⁻¹)
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> simp [hx0, h])
    simp [hx0, signedPow_def_eq, signedPow_ne_zero_iff.mpr hx1]
  · simp only [hx0, ↓reduceIte]
    by_cases hx1 : x 1 = 0
    · simp [hx1]
    · have hdiv : x 1 / x 0 ≠ 0 := div_ne_zero hx1 hx0
      simp only [signedPow_def_eq, signedPow_ne_zero_iff.mpr hx1, ↓reduceIte, hdiv]
      congr 1
      have hsm : signedPow (p - 1 : ℝ) (x 1) =
          signedPow (p - 1 : ℝ) (x 0) * signedPow (p - 1 : ℝ) (x 1 / x 0) := by
        rw [← signedPow_mul, mul_div_cancel₀ _ hx0]
      rw [hsm, neg_div]
      field_simp [signedPow_ne_zero_iff.mpr hx0, signedPow_ne_zero_iff.mpr hdiv]

/-- For integers `p, q ≥ 3`, the projective Birkhoff–James di-orthographs of
`PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)` and `PiLp (q : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)` are
isomorphic. -/
noncomputable def diOrthographPiLpFinTwoIso {p q : ℕ}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) :
    (diOrthograph ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))).Iso
      (diOrthograph ℝ (PiLp (q : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ))) := by
  have hm : (1 : ℝ) < p - 1 := natCast_sub_one_gt_one hp3
  have hn : (1 : ℝ) < q - 1 := natCast_sub_one_gt_one hq3
  let α : ℝ := Real.log (q - 1 : ℝ) / Real.log (p - 1 : ℝ)
  let β : ℝ := Real.log (p - 1 : ℝ) / Real.log (q - 1 : ℝ)
  have hαβ : α * β = 1 := by dsimp [α, β]; field_simp [(Real.log_pos hm).ne', (Real.log_pos hn).ne']
  let φEquiv : Equiv.Perm ℝ :=
    { toFun := logConjugate α
      invFun := logConjugate β
      left_inv := fun t ↦ by rw [logConjugate_comp, hαβ, logConjugate_one]
      right_inv := fun t ↦ by rw [logConjugate_comp, mul_comm β α, hαβ, logConjugate_one] }
  let vertEquiv :
      ℙ ℝ (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) ≃
        ℙ ℝ (PiLp (q : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) :=
    (lineEquivOption p).trans ((Equiv.optionCongr φEquiv).trans (lineEquivOption q).symm)
  refine ⟨vertEquiv, fun {u v} ↦ ?_⟩
  rw [diOrthograph_piLp_fin_two_adj_iff (by omega : 2 ≤ p),
    diOrthograph_piLp_fin_two_adj_iff (by omega : 2 ≤ q)]
  have hcomm : vertEquiv (ellPTwoNext p u) = ellPTwoNext q (vertEquiv u) := by
    apply (lineEquivOption q).injective
    dsimp [vertEquiv]
    rw [(lineEquivOption q).apply_symm_apply, lineEquivOption_ellPTwoNext q,
      (lineEquivOption q).apply_symm_apply, Equiv.optionCongr_apply, Equiv.optionCongr_apply,
      lineEquivOption_ellPTwoNext p]
    cases hopt : lineEquivOption p u with
    | none => simp [φEquiv, logConjugate_zero]
    | some t =>
      by_cases ht : t = 0
      · subst ht; simp [φEquiv, logConjugate_zero]
      · simp only [ht, ↓reduceIte, Option.map_some, Equiv.coe_fn_mk, φEquiv,
          logConjugate_ne_zero ht]
        congr 1; rw [logConjugate_neg, logConjugate_inv, logConjugate_signedPow hm hn t]
  rw [← hcomm]; exact vertEquiv.apply_eq_iff_eq

/-! ### Pairwise non-isometry of planar `ℓᵖ` spaces -/

private lemma piLp_fin_two_noniso_of_two_eq {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq_pos : 0 < q.toReal) (hq_top : q ≠ ∞) (hq2 : q ≠ 2)
    (T : PiLp (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp q (fun _ : Fin 2 ↦ ℝ)) : False := by
  let x₀ : PiLp q (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp q ![1, 0]
  let x₁ : PiLp q (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp q ![0, 1]
  have hpar : ∀ a b : PiLp (2 : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ),
      ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b ↦ by
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]; ring
  have hpar_q := hpar (T.symm x₀) (T.symm x₁)
  rw [← map_add, ← map_sub, T.symm.norm_map, T.symm.norm_map, T.symm.norm_map,
    T.symm.norm_map] at hpar_q
  have hx0 : ‖x₀‖ = 1 := by
    rw [PiLp.norm_eq_sum hq_pos, Fin.sum_univ_two]; simp [x₀, Real.zero_rpow hq_pos.ne']
  have hx1 : ‖x₁‖ = 1 := by
    rw [PiLp.norm_eq_sum hq_pos, Fin.sum_univ_two]; simp [x₁, Real.zero_rpow hq_pos.ne']
  have hadd : ‖x₀ + x₁‖ = (2 : ℝ) ^ (1 / q.toReal) := by
    rw [PiLp.norm_eq_sum hq_pos, Fin.sum_univ_two]; simp [x₀, x₁]; norm_num
  have hsub : ‖x₀ - x₁‖ = (2 : ℝ) ^ (1 / q.toReal) := by
    rw [PiLp.norm_eq_sum hq_pos, Fin.sum_univ_two]; simp [x₀, x₁]; norm_num
  rw [hx0, hx1, hadd, hsub] at hpar_q
  have hpow : (2 : ℝ) ^ (2 / q.toReal) = (2 : ℝ) ^ (1 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (1 / q.toReal)) ^ 2 = (2 : ℝ) ^ (2 / q.toReal) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; ring
    linarith
  have hdiv : 2 / q.toReal = 1 := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective hpow
  have hq_real : q.toReal = 2 := by rw [div_eq_one_iff_eq hq_pos.ne'] at hdiv; exact hdiv.symm
  exact hq2
    ((ENNReal.toReal_eq_toReal_iff' hq_top ENNReal.ofNat_ne_top).mp (by simpa using hq_real))

private lemma abs_add_mul_eq_of_pos {u v t : ℝ} (hu : u ≠ 0)
    (ht : 0 < |u| + t * (Real.sign u * v)) :
    |u + t * v| = |u| + t * (Real.sign u * v) := by
  rcases lt_or_gt_of_ne hu with h | h
  · have hneg : u + t * v < 0 := by rw [abs_of_neg h, Real.sign_of_neg h] at ht; linarith
    rw [abs_of_neg hneg, abs_of_neg h, Real.sign_of_neg h]; ring
  · have hpos : 0 < u + t * v := by rw [abs_of_pos h, Real.sign_of_pos h] at ht; linarith
    rw [abs_of_pos hpos, abs_of_pos h, Real.sign_of_pos h]; ring

private lemma piLp_fin_two_noniso_zero_coord {rp rq : ℝ} (hrp_pos : 0 < rp) (hrq1 : 1 < rq)
    (hrpq : rp ≠ rq) (u0 u1 v0 v1 : ℝ)
    (hsum_u : |u0| ^ rq + |u1| ^ rq = 1) (hsum_v : |v0| ^ rq + |v1| ^ rq = 1)
    (huv_eq : |u0| ^ (rq - 1) * Real.sign u0 * v0 + |u1| ^ (rq - 1) * Real.sign u1 * v1 = 0)
    (hmatch1 : |u0 + v0| ^ rq + |u1 + v1| ^ rq = (2 : ℝ) ^ (rq / rp))
    (hu0 : u0 = 0) : False := by
  have hrq_pos : 0 < rq := zero_lt_one.trans hrq1
  have hu1_abs : |u1| = 1 := by
    rw [hu0, abs_zero, Real.zero_rpow hrq_pos.ne', zero_add] at hsum_u
    simpa [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hrq_pos.ne'] using
      congrArg (fun r : ℝ ↦ r ^ rq⁻¹) hsum_u
  have hu1_ne : u1 ≠ 0 := fun h ↦ by simp [h] at hu1_abs
  simp only [hu0, abs_zero, Real.zero_rpow (by linarith : rq - 1 ≠ 0), Real.sign_zero,
    zero_mul, zero_add] at huv_eq
  have hv1 : v1 = 0 := (mul_eq_zero.mp huv_eq).resolve_left <|
    mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hu1_ne) _).ne'
      (Real.sign_eq_zero_iff.not.mpr hu1_ne)
  have hv0_abs : |v0| = 1 := by
    rw [hv1, abs_zero, Real.zero_rpow hrq_pos.ne', add_zero] at hsum_v
    simpa [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hrq_pos.ne'] using
      congrArg (fun r : ℝ ↦ r ^ rq⁻¹) hsum_v
  have h2eq : (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (rq / rp) := by
    simpa [hu0, hv1, hv0_abs, hu1_abs, one_add_one_eq_two] using hmatch1
  have hdiv : 1 = rq / rp := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h2eq
  rw [eq_div_iff hrp_pos.ne', one_mul] at hdiv
  exact hrpq hdiv

private lemma tendsto_const_mul_rpow_nhdsGT_zero (c : ℝ) {e : ℝ} (he : 0 < e) :
    Tendsto (fun t : ℝ ↦ c * t ^ e) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ c * t ^ e) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr he.le))
  simpa [Real.zero_rpow he.ne'] using
    hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private lemma rpow_one_add_rpow_bounds {rp rq : ℝ} (hrp : 0 < rp) (hrq : 0 < rq) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      rq / (2 * rp) * t ^ rp < (1 + t ^ rp) ^ (rq / rp) - 1 ∧
        (1 + t ^ rp) ^ (rq / rp) - 1 < 2 * rq / rp * t ^ rp := by
  have hL_deriv : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (rq / rp)) (rq / rp) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    convert hlin.rpow_const (p := rq / rp) (Or.inl (by norm_num)) using 1; simp
  have ht_rpow_lim : Tendsto (fun t : ℝ ↦ t ^ rp) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [Real.zero_rpow hrp.ne'] using
          (continuousAt_id.rpow_const (Or.inr hrp.le)).tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0),
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ Real.rpow_pos_of_pos ht rp⟩
  have hlim : Tendsto (fun s : ℝ ↦ ((1 + s) ^ (rq / rp) - 1) / s) (𝓝[>] 0) (𝓝 (rq / rp)) := by
    refine hL_deriv.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s); simp [div_eq_inv_mul]
  have hlim' := hlim.comp ht_rpow_lim
  have hlt1 : rq / (2 * rp) < rq / rp := by rw [div_lt_div_iff₀ (by positivity) hrp]; nlinarith
  have hlt2 : rq / rp < 2 * rq / rp := by rw [div_lt_div_iff₀ hrp hrp]; nlinarith
  filter_upwards [self_mem_nhdsWithin, hlim'.eventually (Ioi_mem_nhds hlt1),
    hlim'.eventually (Iio_mem_nhds hlt2)] with t (ht : 0 < t) h1 h2
  have htp : 0 < t ^ rp := Real.rpow_pos_of_pos ht rp
  exact ⟨(lt_div_iff₀ htp).mp h1, (div_lt_iff₀ htp).mp h2⟩

private lemma piLp_fin_two_noniso_asymptotic {rp rq : ℝ}
    (hrp1 : 1 < rp) (hrp2 : rp ≠ 2) (hrq1 : 1 < rq)
    {u0 u1 v0 v1 : ℝ} (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0) (hv01 : 0 < v0 ^ 2 + v1 ^ 2)
    (hsum_u : |u0| ^ rq + |u1| ^ rq = 1)
    (huv_eq : |u0| ^ (rq - 1) * Real.sign u0 * v0 + |u1| ^ (rq - 1) * Real.sign u1 * v1 = 0)
    (hmatch : ∀ t : ℝ, 0 ≤ t → |u0 + t * v0| ^ rq + |u1 + t * v1| ^ rq = (1 + t ^ rp) ^ (rq / rp)) :
    False := by
  have hrp_pos : 0 < rp := zero_lt_one.trans hrp1
  have hrq_pos : 0 < rq := zero_lt_one.trans hrq1
  let a₀ : ℝ := |u0|; let a₁ : ℝ := |u1|
  let b₀ : ℝ := Real.sign u0 * v0; let b₁ : ℝ := Real.sign u1 * v1
  have ha₀ : 0 < a₀ := abs_pos.mpr hu0
  have ha₁ : 0 < a₁ := abs_pos.mpr hu1
  have hb_pos : 0 < b₀ ^ 2 * a₀ ^ (rq - 2) + b₁ ^ 2 * a₁ ^ (rq - 2) := by
    have hbb : b₀ ^ 2 + b₁ ^ 2 = v0 ^ 2 + v1 ^ 2 := by
      have hs (z : ℝ) (hz : z ≠ 0) : Real.sign z ^ 2 = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero z hz with h | h <;> simp [h]
      dsimp [b₀, b₁]; rw [mul_pow, mul_pow, hs u0 hu0, hs u1 hu1, one_mul, one_mul]
    have h0 : 0 ≤ b₀ ^ 2 * a₀ ^ (rq - 2) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ha₀.le _)
    have h1 : 0 ≤ b₁ ^ 2 * a₁ ^ (rq - 2) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ha₁.le _)
    refine lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm fun hz ↦ ?_)
    have hb0_z : b₀ = 0 := sq_eq_zero_iff.mp <| (mul_eq_zero.mp
      (by linarith : b₀ ^ 2 * a₀ ^ (rq - 2) = 0)).resolve_right (Real.rpow_pos_of_pos ha₀ _).ne'
    have hb1_z : b₁ = 0 := sq_eq_zero_iff.mp <| (mul_eq_zero.mp
      (by linarith : b₁ ^ 2 * a₁ ^ (rq - 2) = 0)).resolve_right (Real.rpow_pos_of_pos ha₁ _).ne'
    rw [hb0_z, hb1_z] at hbb; linarith
  let L2 : ℝ := rq * (rq - 1) * (b₀ ^ 2 * a₀ ^ (rq - 2) + b₁ ^ 2 * a₁ ^ (rq - 2))
  have hL2_pos : 0 < L2 := mul_pos (mul_pos hrq_pos (sub_pos.mpr hrq1)) hb_pos
  let R : ℝ → ℝ := fun t ↦ (a₀ + t * b₀) ^ rq + (a₁ + t * b₁) ^ rq - 1
  let R' : ℝ → ℝ := fun t ↦ rq * b₀ * (a₀ + t * b₀) ^ (rq - 1) + rq * b₁ * (a₁ + t * b₁) ^ (rq - 1)
  have hR0 : R 0 = 0 := by simp only [R, a₀, a₁, zero_mul, add_zero, hsum_u, sub_self]
  have hR'0 : R' 0 = 0 := by
    have heq : rq * b₀ * a₀ ^ (rq - 1) + rq * b₁ * a₁ ^ (rq - 1) =
        rq * (|u0| ^ (rq - 1) * Real.sign u0 * v0 + |u1| ^ (rq - 1) * Real.sign u1 * v1) := by
      dsimp [a₀, a₁, b₀, b₁]; ring
    simp only [R', zero_mul, add_zero, heq, huv_eq, mul_zero]
  have hev_ab : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a₀ + t * b₀ ∧ 0 < a₁ + t * b₁ :=
    ((by fun_prop : ContinuousAt (fun t : ℝ ↦ a₀ + t * b₀) 0).eventually
      (Ioi_mem_nhds (by simpa using ha₀))).and
      ((by fun_prop : ContinuousAt (fun t : ℝ ↦ a₁ + t * b₁) 0).eventually
        (Ioi_mem_nhds (by simpa using ha₁)))
  have hR_deriv : ∀ t : ℝ, 0 < a₀ + t * b₀ → 0 < a₁ + t * b₁ → HasDerivAt R (R' t) t := by
    intro t ht0 ht1
    have hd (a b : ℝ) (hab : 0 < a + t * b) :
        HasDerivAt (fun x : ℝ ↦ (a + x * b) ^ rq) (rq * b * (a + t * b) ^ (rq - 1)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ a + x * b) b t := by
        simpa using (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).mul_const b)
      convert hlin.rpow_const (p := rq) (Or.inl hab.ne') using 1; ring
    simpa [R, R'] using ((hd a₀ b₀ ht0).fun_add (hd a₁ b₁ ht1)).fun_sub (hasDerivAt_const t 1)
  have hR'_deriv : HasDerivAt R' L2 0 := by
    have hd (a b : ℝ) (ha : 0 < a) :
        HasDerivAt (fun x : ℝ ↦ rq * b * (a + x * b) ^ (rq - 1))
          (rq * (rq - 1) * (b ^ 2 * a ^ (rq - 2))) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ a + x * b) b 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const b)
      convert (hlin.rpow_const (p := rq - 1) (Or.inl (by simpa using ha.ne'))).const_mul
        (rq * b) using 1
      simp only [zero_mul, add_zero, show rq - 1 - 1 = rq - 2 by ring]; ring
    convert (hd a₀ b₀ ha₀).fun_add (hd a₁ b₁ ha₁) using 1; dsimp [L2]; ring
  have hev_slope_R' : ∀ᶠ s in 𝓝[>] (0 : ℝ), L2 / 2 < R' s / s ∧ R' s / s < 3 * L2 / 2 := by
    have hlim : Tendsto (fun s : ℝ ↦ R' s / s) (𝓝[>] 0) (𝓝 L2) := by
      refine hR'_deriv.tendsto_slope_zero_right.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s); simp [hR'0, div_eq_inv_mul]
    exact (hlim.eventually (Ioi_mem_nhds (by linarith : L2 / 2 < L2))).and
      (hlim.eventually (Iio_mem_nhds (by linarith : L2 < 3 * L2 / 2)))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.mem_nhds_iff.mp hev_ab
  obtain ⟨ε, hε_pos, hε_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_slope_R'
  have hev_R_bounds : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      L2 / 4 * t ^ 2 < R t ∧ R t < 3 * L2 / 4 * t ^ 2 ∧
        R t = (1 + t ^ rp) ^ (rq / rp) - 1 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos hε_pos)] with t ht
    have ht_pos : 0 < t := ht.1
    have hball {s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
      exact hst.trans_lt (ht.2.trans_le (min_le_left _ _))
    have hcontR : ContinuousOn R (Set.Icc 0 t) := fun s hs ↦
      (hR_deriv s (hδ_prop (hball hs.1 hs.2)).1
        (hδ_prop (hball hs.1 hs.2)).2).continuousAt.continuousWithinAt
    have hderivR : ∀ s ∈ Set.Ioo 0 t, HasDerivAt R (R' s) s := fun s hs ↦
      hR_deriv s (hδ_prop (hball hs.1.le hs.2.le)).1 (hδ_prop (hball hs.1.le hs.2.le)).2
    have hsq (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      convert (hasDerivAt_id s).fun_mul (hasDerivAt_id s) using 1
      · ext x; simp [sq]
      · simp [two_mul]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R R' ht_pos hcontR
      hderivR (fun s ↦ s ^ 2) (fun s ↦ 2 * s) (continuous_pow 2).continuousOn (fun s _ ↦ hsq s)
    have hc_bounds := hε_prop ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      exact hc_mem.2.trans (ht.2.trans_le (min_le_right _ _)), hc_mem.1⟩
    have hR_eq_slope : R t = (R' c / c) * (t ^ 2 / 2) := by
      rw [hR0, sub_zero] at hc_eq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hc_eq
      field_simp [hc_mem.1.ne'] at hc_eq ⊢; linarith
    have ht01 := hδ_prop (hball ht_pos.le le_rfl)
    have hmatch_t := hmatch t ht_pos.le
    rw [abs_add_mul_eq_of_pos hu0 ht01.1, abs_add_mul_eq_of_pos hu1 ht01.2] at hmatch_t
    refine ⟨?_, ?_, by dsimp [R]; linarith⟩
    · rw [hR_eq_slope]; nlinarith [hc_bounds.1, show (0 : ℝ) < t ^ 2 / 2 by positivity]
    · rw [hR_eq_slope]; nlinarith [hc_bounds.2, show (0 : ℝ) < t ^ 2 / 2 by positivity]
  have hev_L_bounds := rpow_one_add_rpow_bounds hrp_pos hrq_pos
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hrp2 with hp_lt | hp_gt
  · have hev_small := (tendsto_const_mul_rpow_nhdsGT_zero (3 * L2 / 4)
        (by linarith : 0 < 2 - rp)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < rq / (2 * rp)))
    obtain ⟨t, ht_pos, hR_b, hL_b, hsmall⟩ :=
      (hev_pos.and (hev_R_bounds.and (hev_L_bounds.and hev_small))).exists
    have hlt_pow : (3 * L2 / 4) * t ^ 2 < (rq / (2 * rp)) * t ^ rp := by
      rw [show t ^ 2 = t ^ (2 - rp) * t ^ rp by
        rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_two], ← mul_assoc]
      exact mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos ht_pos rp)
    exact absurd hR_b.2.1 (not_lt.mpr (hR_b.2.2 ▸ (hL_b.1.trans' hlt_pow)).le)
  · have hev_small := (tendsto_const_mul_rpow_nhdsGT_zero (2 * rq / rp)
        (by linarith : 0 < rp - 2)).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < L2 / 4))
    obtain ⟨t, ht_pos, hR_b, hL_b, hsmall⟩ :=
      (hev_pos.and (hev_R_bounds.and (hev_L_bounds.and hev_small))).exists
    have hlt_pow : (2 * rq / rp) * t ^ rp < (L2 / 4) * t ^ 2 := by
      rw [show t ^ rp = t ^ (rp - 2) * t ^ 2 by
        rw [← Real.rpow_two, ← Real.rpow_add ht_pos, sub_add_cancel], ← mul_assoc]
      exact mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos ht_pos)
    exact absurd hR_b.1 (not_lt.mpr (hR_b.2.2 ▸ (hL_b.2.trans hlt_pow)).le)

private lemma piLp_fin_two_noniso_of_ne_two {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (hp2 : p.toReal ≠ 2)
    (hq1 : 1 < q.toReal) (hq_top : q ≠ ∞) (hpq : p ≠ q)
    (T : PiLp p (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp q (fun _ : Fin 2 ↦ ℝ)) : False := by
  let rp := p.toReal; let rq := q.toReal
  have hrp_pos : 0 < rp := zero_lt_one.trans hp1
  have hrq_pos : 0 < rq := zero_lt_one.trans hq1
  have hrpq : rp ≠ rq := fun h ↦ hpq ((ENNReal.toReal_eq_toReal_iff' hp_top hq_top).mp h)
  let e₀ : PiLp p (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp p ![1, 0]
  let e₁ : PiLp p (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp p ![0, 1]
  let u : PiLp q (fun _ : Fin 2 ↦ ℝ) := T e₀
  let v : PiLp q (fun _ : Fin 2 ↦ ℝ) := T e₁
  have he0_norm : ‖e₀‖ = 1 := by
    rw [PiLp.norm_eq_sum hrp_pos, Fin.sum_univ_two]
    simp [e₀, Real.zero_rpow (zero_lt_one.trans hp1).ne']
  have he1_norm : ‖e₁‖ = 1 := by
    rw [PiLp.norm_eq_sum hrp_pos, Fin.sum_univ_two]
    simp [e₁, Real.zero_rpow (zero_lt_one.trans hp1).ne']
  have hu_norm : ‖u‖ = 1 := by simpa [u] using (T.norm_map e₀).trans he0_norm
  have hv_norm : ‖v‖ = 1 := by simpa [v] using (T.norm_map e₁).trans he1_norm
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have he_orth : IsBirkhoffOrthogonal ℝ e₀ e₁ := by
    rw [PiLp.isBirkhoffOrthogonal_iff_of_real hp1 (fun h ↦ by simp [h] at he0_norm),
      Fin.sum_univ_two]
    simp [e₀, e₁]
  have huv_orth : IsBirkhoffOrthogonal ℝ u v := by
    simpa [u, v] using T.toLinearIsometry.isBirkhoffOrthogonal_iff.mpr he_orth
  have hnorm_match : ∀ t : ℝ, 0 ≤ t →
      |u 0 + t * v 0| ^ rq + |u 1 + t * v 1| ^ rq = (1 + t ^ rp) ^ (rq / rp) := by
    intro t ht
    have hnorm_t : ‖e₀ + t • e₁‖ = (1 + t ^ rp) ^ (1 / rp) := by
      rw [PiLp.norm_eq_sum hrp_pos, Fin.sum_univ_two]
      simp [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg ht, rp]
    have hnorm_u : ‖u + t • v‖ = (|u 0 + t * v 0| ^ rq + |u 1 + t * v 1| ^ rq) ^ (1 / rq) := by
      rw [PiLp.norm_eq_sum hrq_pos, Fin.sum_univ_two]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, rq]
    have heq_norm : ‖u + t • v‖ = ‖e₀ + t • e₁‖ := by
      simpa [u, v, map_add, map_smul] using T.norm_map (e₀ + t • e₁)
    rw [hnorm_u, hnorm_t] at heq_norm
    have happ := congrArg (fun r : ℝ ↦ r ^ rq) heq_norm
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)),
      ← Real.rpow_mul (add_nonneg zero_le_one (Real.rpow_nonneg ht _)),
      one_div_mul_cancel hrq_pos.ne', Real.rpow_one, one_div_mul_eq_div] at happ
    exact happ
  have hsum_u : |u 0| ^ rq + |u 1| ^ rq = 1 := by
    simpa [Real.zero_rpow hrp_pos.ne'] using hnorm_match 0 le_rfl
  have hsum_v : |v 0| ^ rq + |v 1| ^ rq = 1 := by
    have hv' := congrArg (fun r : ℝ ↦ r ^ rq) hv_norm
    rw [PiLp.norm_eq_sum hrq_pos, Fin.sum_univ_two] at hv'
    simp only [Real.norm_eq_abs] at hv'
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)),
      one_div_mul_cancel hrq_pos.ne', Real.rpow_one, Real.one_rpow] at hv'
    exact hv'
  have huv_eq := (PiLp.isBirkhoffOrthogonal_iff_of_real hq1 hu_ne v).mp huv_orth
  rw [Fin.sum_univ_two] at huv_eq
  have h1_match : |u 0 + v 0| ^ rq + |u 1 + v 1| ^ rq = (2 : ℝ) ^ (rq / rp) := by
    simpa [one_add_one_eq_two] using hnorm_match 1 zero_le_one
  by_cases hu0 : u 0 = 0
  · exact piLp_fin_two_noniso_zero_coord hrp_pos hq1 hrpq (u 0) (u 1) (v 0) (v 1)
      hsum_u hsum_v huv_eq h1_match hu0
  by_cases hu1 : u 1 = 0
  · exact piLp_fin_two_noniso_zero_coord hrp_pos hq1 hrpq (u 1) (u 0) (v 1) (v 0)
      (by linarith [hsum_u]) (by linarith [hsum_v]) (by linarith [huv_eq])
      (by linarith [h1_match]) hu1
  have hv01 : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle; have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    exact hv_ne (by ext i; fin_cases i <;> simp [sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (v 0), sq_nonneg (v 1)] : v 0 ^ 2 = 0), sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (v 0), sq_nonneg (v 1)] : v 1 ^ 2 = 0)])
  exact piLp_fin_two_noniso_asymptotic hp1 hp2 hq1 hu0 hu1 hv01 hsum_u huv_eq hnorm_match

/-- For all `p, q : ℝ≥0∞` with `1 < p.toReal`, `1 < q.toReal`, and `p ≠ q`, there exists no
linear isometric equivalence
`PiLp p (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp q (fun _ : Fin 2 ↦ ℝ)`. -/
theorem isEmpty_linearIsometryEquiv_piLp_fin_two_of_real {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p.toReal) (hq1 : 1 < q.toReal) (hpq : p ≠ q) :
    IsEmpty (PiLp p (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp q (fun _ : Fin 2 ↦ ℝ)) := by
  have hp_top : p ≠ ∞ := fun h ↦ by simp [h] at hp1; linarith
  have hq_top : q ≠ ∞ := fun h ↦ by simp [h] at hq1; linarith
  refine ⟨fun T ↦ ?_⟩
  by_cases hp2 : p.toReal = 2
  · have hp_eq2 : p = 2 :=
      (ENNReal.toReal_eq_toReal_iff' hp_top ENNReal.ofNat_ne_top).mp (by simpa using hp2)
    subst hp_eq2
    exact piLp_fin_two_noniso_of_two_eq (zero_lt_one.trans hq1) hq_top hpq.symm T
  · exact piLp_fin_two_noniso_of_ne_two hp1 hp_top hp2 hq1 hq_top hpq T

/-- For distinct integers `p, q ≥ 2`, there exists no linear isometric equivalence
`PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp (q : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)`. -/
theorem isEmpty_linearIsometryEquiv_piLp_fin_two {p q : ℕ}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))]
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hpq : p ≠ q) :
    IsEmpty (PiLp (p : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp (q : ℝ≥0∞) (fun _ : Fin 2 ↦ ℝ)) :=
  isEmpty_linearIsometryEquiv_piLp_fin_two_of_real
    (by rw [ENNReal.toReal_natCast]; exact_mod_cast (by omega : 1 < p))
    (by rw [ENNReal.toReal_natCast]; exact_mod_cast (by omega : 1 < q))
    (Nat.cast_injective.ne hpq)

end Papers.arxiv_2109_09414
