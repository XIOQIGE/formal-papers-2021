module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09047.GeneralizedSep

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Int.Order.Basic

/-!
# Section 3 (continued): Helly Bounds for `(1, 2)`- and `(1, ∞)`-Separability (`arXiv:2105.09047`)

This module formalizes Lemma 3, Lemma 4, and Corollary 1 of Section 3 of
*Obstructing Classification via Projection* (`arXiv:2105.09047`):

## Main results

- `lem_notonetwo`: **Lemma 3** (`lem:notonetwo`), `(1, 2)`-separability does not have the
  Helly-type property in dimension `d ≥ 2`.
- `lem_one_infty_yes`: **Lemma 4** (`lem:one_infty_yes`), `(1, ∞)`-separability has exact Helly
  number `2 * d + 2` in dimension `d ≥ 1`.
- `cor_one_infty`: **Corollary 1** (`cor:one_infty`), eliminating `(1, ∞)`-separability using at
  most `min k (d - k + 1)` separation-preserving projections.
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset

section NotOneTwo

private noncomputable def vec2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma vec2_norm (θ : ℝ) : ‖vec2 θ‖ = 1 := by
  have hsq : ‖vec2 θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, vec2, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (vec2 θ)]

private lemma inner_vec2 (α β : ℝ) : inner ℝ (vec2 α) (vec2 β) = Real.cos (β - α) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [vec2, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  rw [Real.cos_sub]

private lemma vec2_periodic (θ : ℝ) (k : ℤ) : vec2 (θ + k * (2 * Real.pi)) = vec2 θ := by
  ext i
  fin_cases i
  · simp [vec2]
  · simp [vec2]

/-- Sum of `n` equally spaced unit vectors on the circle (with `n ≥ 3`) is zero. -/
private lemma sum_vec2_eq_zero {n : ℕ} (hn : 3 ≤ n) (φ : ℝ) :
    ∑ i : Fin n, vec2 (φ + (i.1 : ℝ) * (2 * Real.pi / n)) = 0 := by
  let θ : ℝ := 2 * Real.pi / n
  let s : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin n, vec2 (φ + (i.1 : ℝ) * θ)
  let rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2
        ![Real.cos θ * v.ofLp 0 - Real.sin θ * v.ofLp 1,
          Real.sin θ * v.ofLp 0 + Real.cos θ * v.ofLp 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hrot_vec2 : ∀ α : ℝ, rot (vec2 α) = vec2 (α + θ) := by
    intro α
    ext i
    fin_cases i
    · simp [rot, vec2, Real.cos_add]; ring
    · simp [rot, vec2, Real.sin_add]; ring
  have hshift_bij : Function.Bijective
      (fun i : Fin n ↦ (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := by
    refine Finite.injective_iff_bijective.mp fun a b hab ↦ ?_
    have h1 : (a.1 + 1) % n = (b.1 + 1) % n := congr_arg Fin.val hab
    ext
    by_cases ha : a.1 + 1 < n <;> by_cases hb : b.1 + 1 < n
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
    · have hbe : b.1 + 1 = n := by omega
      rw [Nat.mod_eq_of_lt ha, hbe, Nat.mod_self] at h1; omega
    · have hae : a.1 + 1 = n := by omega
      rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb] at h1; omega
    · omega
  have hrot_s : rot s = s := by
    simp only [s, map_sum, hrot_vec2]
    refine Finset.sum_equiv (Equiv.ofBijective _ hshift_bij) (fun _ ↦ by simp) fun i _ ↦ ?_
    by_cases hi : i.1 + 1 < n
    · have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt hi
      simp only [Equiv.ofBijective_apply, hmod]
      congr 1; push_cast; ring
    · have hie : i.1 + 1 = n := by omega
      have hmod : (i.1 + 1) % n = 0 := by rw [hie, Nat.mod_self]
      simp only [Equiv.ofBijective_apply, hmod, Nat.cast_zero, zero_mul, add_zero]
      have heq : φ + (i.1 : ℝ) * θ + θ = φ + (1 : ℤ) * (2 * Real.pi) := by
        have hcast : ((i.1 : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hie
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        calc φ + (i.1 : ℝ) * θ + θ = φ + ((i.1 : ℝ) + 1) * (2 * Real.pi / n) := by ring
          _ = φ + (n : ℝ) * (2 * Real.pi / n) := by rw [hcast]
          _ = φ + (1 : ℤ) * (2 * Real.pi) := by field_simp; ring
      rw [heq]
      exact vec2_periodic φ 1
  have hcos_lt : Real.cos θ < 1 := by
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt : θ < Real.pi := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [θ]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    calc Real.cos θ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
          ⟨hθ_pos.le, hθ_lt.le⟩ hθ_pos
      _ = 1 := Real.cos_zero
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hrot_s
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hrot_s
  simp only [rot, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have hdet : (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 > 0 := by
    have : 0 < (1 - Real.cos θ) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith [sq_nonneg (Real.sin θ)]
  have hs0 : s.ofLp 0 = 0 := by
    have heq : ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * s.ofLp 0 = 0 := by
      linear_combination (1 - Real.cos θ) * h0.symm - Real.sin θ * h1.symm
    exact (mul_eq_zero.mp heq).resolve_left hdet.ne'
  have hs1 : s.ofLp 1 = 0 := by
    have heq : ((1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2) * s.ofLp 1 = 0 := by
      linear_combination Real.sin θ * h0.symm + (1 - Real.cos θ) * h1.symm
    exact (mul_eq_zero.mp heq).resolve_left hdet.ne'
  ext i; fin_cases i
  · exact hs0
  · exact hs1

/-- For `n ≥ 5`, `θ = 2π/n`, and `0 < r < cos (π / n)`, the closed disk of radius `r` around `0`
lies inside the convex hull of the regular `n`-gon `p i = vec2 (i * θ)`. -/
private lemma notonetwo_ball_sub_CHP {n : ℕ} (hn5 : 5 ≤ n) {r : ℝ}
    (hr_lt_cos : r < Real.cos (Real.pi / n)) :
    let θ : ℝ := 2 * Real.pi / n
    let p : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ vec2 ((i.1 : ℝ) * θ)
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image p
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro θ p P x hx
  have hn_pos : (0 : ℝ) < n := by positivity
  have hθ_pos : 0 < θ := by positivity
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  by_contra hxnot
  have hcl : IsClosed (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (P.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, c, hfc, hfx⟩ :=
    geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) hcl hxnot
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![f e0, f e1]
  have hz : ∀ y, inner ℝ z y = f y := by
    intro y
    have hy_decomp : y = y.ofLp 0 • e0 + y.ofLp 1 • e1 := by
      ext j; fin_cases j <;> simp [e0, e1]
    have hfy : f y = y.ofLp 0 * f e0 + y.ofLp 1 * f e1 := by
      conv_lhs => rw [hy_decomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hfy, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, z, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz_ne : z ≠ 0 := by
    intro h0
    have hp0 : p ⟨0, by omega⟩ ∈ convexHull ℝ (P : Set _) :=
      subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have h1 : f (p ⟨0, by omega⟩) = 0 := by rw [← hz, h0, inner_zero_left]
    have h2 : f x = 0 := by rw [← hz, h0, inner_zero_left]
    linarith [hfc _ hp0]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let v : EuclideanSpace ℝ (Fin 2) := ‖z‖⁻¹ • z
  have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, hzn.ne']
  have hvc : ∀ i : Fin n, inner ℝ v (p i) < r := by
    intro i
    have hpi : p i ∈ convexHull ℝ (P : Set _) :=
      subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hlt : f (p i) < f x := lt_trans (hfc _ hpi) hfx
    have hvx : inner ℝ v x ≤ r := by
      calc inner ℝ v x ≤ ‖v‖ * ‖x‖ := real_inner_le_norm v x
        _ = ‖x‖ := by rw [hv1, one_mul]
        _ ≤ r := hx
    have hlt' : inner ℝ v (p i) < inner ℝ v x := by
      dsimp [v]
      rw [real_inner_smul_left, real_inner_smul_left, hz, hz]
      exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hzn)
    linarith
  have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv1, one_pow, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have hv0_le : -1 ≤ v.ofLp 0 ∧ v.ofLp 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (v.ofLp 1)]
  let φ : ℝ := if 0 ≤ v.ofLp 1 then Real.arccos (v.ofLp 0) else -Real.arccos (v.ofLp 0)
  have hφ : v = vec2 φ := by
    have hsin_arccos : Real.sin (Real.arccos (v.ofLp 0)) = |v.ofLp 1| := by
      rw [Real.sin_arccos, show 1 - v.ofLp 0 ^ 2 = v.ofLp 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    ext j; fin_cases j
    · change v.ofLp 0 = Real.cos φ
      dsimp [φ]
      split_ifs <;> simp [Real.cos_arccos hv0_le.1 hv0_le.2]
    · change v.ofLp 1 = Real.sin φ
      dsimp [φ]
      split_ifs with h1
      · rw [hsin_arccos, abs_of_nonneg h1]
      · rw [Real.sin_neg, hsin_arccos, abs_of_neg (not_le.mp h1), neg_neg]
  let kZ : ℤ := ⌊φ / θ + 1 / 2⌋
  have hdist : |(kZ : ℝ) * θ - φ| ≤ Real.pi / n := by
    have hfl := Int.floor_le (φ / θ + 1 / 2)
    have hlt := Int.lt_floor_add_one (φ / θ + 1 / 2)
    have h1 : |(kZ : ℝ) - φ / θ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have h2 : |(kZ : ℝ) * θ - φ| = |(kZ : ℝ) - φ / θ| * θ := by
      rw [show (kZ : ℝ) * θ - φ = ((kZ : ℝ) - φ / θ) * θ by field_simp, abs_mul, abs_of_pos hθ_pos]
    rw [h2]
    calc |(kZ : ℝ) - φ / θ| * θ ≤ (1 / 2) * (2 * Real.pi / n) :=
          mul_le_mul_of_nonneg_right h1 hθ_pos.le
      _ = Real.pi / n := by ring
  let i0 : Fin n := ⟨(kZ % (n : ℤ)).toNat, by
    have hmod_nn : 0 ≤ kZ % (n : ℤ) := Int.emod_nonneg kZ (by positivity)
    have hmod_lt : kZ % (n : ℤ) < n := Int.emod_lt_of_pos kZ (by positivity)
    omega⟩
  have hi0_eq : p i0 = vec2 ((kZ : ℝ) * θ) := by
    have hmod_nn : 0 ≤ kZ % (n : ℤ) := Int.emod_nonneg kZ (by positivity)
    have hdiv : ((i0.1 : ℕ) : ℤ) = kZ - (n : ℤ) * (kZ / (n : ℤ)) := by
      have h1 : ((i0.1 : ℕ) : ℤ) = kZ % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
      have h2 := Int.mul_ediv_add_emod kZ (n : ℤ)
      linarith
    have hcast : (i0.1 : ℝ) = (kZ : ℝ) - (n : ℝ) * ((kZ / (n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    have harg : (i0.1 : ℝ) * θ = (kZ : ℝ) * θ + (-(kZ / (n : ℤ)) : ℤ) * (2 * Real.pi) := by
      rw [hcast]
      dsimp [θ]
      push_cast
      field_simp
      ring
    simpa [p, harg] using vec2_periodic ((kZ : ℝ) * θ) (-(kZ / (n : ℤ)))
  have hge : Real.cos (Real.pi / n) ≤ inner ℝ v (p i0) := by
    rw [hφ, hi0_eq, inner_vec2, ← Real.cos_abs ((kZ : ℝ) * θ - φ)]
    refine Real.antitoneOn_cos ⟨abs_nonneg _, ?_⟩
      ⟨by positivity, by
        have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
        rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]⟩ hdist
    have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    calc |(kZ : ℝ) * θ - φ| ≤ Real.pi / n := hdist
      _ ≤ Real.pi := by rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
  linarith [hvc i0, hr_lt_cos]

/-- Arc-separation helper for Lemma 3: any `m` consecutive vertices of the regular `(2m + 1)`-gon
lie strictly on one side of a half-plane at distance `r < sin (3π / (2n))` from the origin. -/
private lemma notonetwo_arc_sep {m : ℕ} (hm2 : 2 ≤ m) {r : ℝ}
    (hr_lt_sin3 : r < Real.sin (3 * Real.pi / (2 * ((2 * m + 1 : ℕ) : ℝ)))) :
    let n : ℕ := 2 * m + 1
    let θ : ℝ := 2 * Real.pi / n
    let p : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ vec2 ((i.1 : ℝ) * θ)
    ∀ s : Fin n, ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧
      ∀ t : ℕ, t < m →
        r < inner ℝ w (p ⟨(s.1 + t) % n, Nat.mod_lt _ (by omega)⟩) := by
  intro n θ p s
  have hn5 : 5 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hθ_pos : 0 < θ := by positivity
  have hπ_2n_pos : 0 < Real.pi / (2 * n) := by positivity
  have h3π_2n_pos : 0 < 3 * Real.pi / (2 * n) := by positivity
  have h3π_2n_lt : 3 * Real.pi / (2 * n) < Real.pi / 2 := by
    have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  let γ : ℝ := ((s.1 : ℝ) + ((m : ℝ) - 1) / 2) * θ
  refine ⟨vec2 γ, vec2_norm γ, fun t ht ↦ ?_⟩
  have hpt : p ⟨(s.1 + t) % n, Nat.mod_lt _ (by omega)⟩ = vec2 (((s.1 : ℝ) + t) * θ) := by
    by_cases hlt : s.1 + t < n
    · simp [p, Nat.mod_eq_of_lt hlt]
    · have hsub : (s.1 + t) % n = s.1 + t - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hcast : (((s.1 + t) % n : ℕ) : ℝ) = (s.1 : ℝ) + t - n := by
        rw [hsub, Nat.cast_sub (by omega)]; push_cast; ring
      have heq : (((s.1 + t) % n : ℕ) : ℝ) * θ =
          ((s.1 : ℝ) + t) * θ + (-1 : ℤ) * (2 * Real.pi) := by
        rw [hcast]; dsimp [θ]; field_simp; ring
      simpa [p, heq] using vec2_periodic (((s.1 : ℝ) + t) * θ) (-1)
  rw [hpt, inner_vec2, ← Real.cos_abs]
  have hdiff : |((s.1 : ℝ) + t) * θ - γ| ≤ Real.pi / 2 - 3 * Real.pi / (2 * n) := by
    have ht_le : (t : ℝ) ≤ (m : ℝ) - 1 := by
      have : t + 1 ≤ m := ht
      have hcast : (t : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith
    have h1 : |(t : ℝ) - ((m : ℝ) - 1) / 2| ≤ ((m : ℝ) - 1) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |((s.1 : ℝ) + t) * θ - γ| = |(t : ℝ) - ((m : ℝ) - 1) / 2| * θ := by
      rw [show ((s.1 : ℝ) + t) * θ - γ = ((t : ℝ) - ((m : ℝ) - 1) / 2) * θ by dsimp [γ]; ring,
        abs_mul, abs_of_pos hθ_pos]
    have h3 : (((m : ℝ) - 1) / 2) * θ = Real.pi / 2 - 3 * Real.pi / (2 * n) := by
      have hnm : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
      dsimp [θ]; field_simp; nlinarith [hnm]
    rw [h2, ← h3]
    exact mul_le_mul_of_nonneg_right h1 hθ_pos.le
  have hcos_ge : Real.sin (3 * Real.pi / (2 * n)) ≤
      Real.cos |((s.1 : ℝ) + t) * θ - γ| := by
    rw [← Real.cos_pi_div_two_sub]
    refine Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [h3π_2n_pos, h3π_2n_lt, Real.pi_pos]⟩
      ⟨by linarith [h3π_2n_lt], by linarith [Real.pi_pos, h3π_2n_pos]⟩ hdiff
  linarith [hr_lt_sin3]

/-- Deleting one inner point `q k` from `Q` makes `(P', Q')` `(1, 2)`-separable. -/
private lemma notonetwo_delQ_sep {m : ℕ} (hm2 : 2 ≤ m) {r : ℝ}
    (hr_pos : 0 < r)
    (hr_lt_div : r < Real.sin (Real.pi / (2 * ((2 * m + 1 : ℕ) : ℝ))) /
      Real.cos (2 * Real.pi / ((2 * m + 1 : ℕ) : ℝ)))
    (hr_lt_sin3 : r < Real.sin (3 * Real.pi / (2 * ((2 * m + 1 : ℕ) : ℝ)))) :
    let n : ℕ := 2 * m + 1
    let θ : ℝ := 2 * Real.pi / n
    let p : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ vec2 ((i.1 : ℝ) * θ)
    let α : Fin n → ℝ := fun i ↦ (i.1 : ℝ) * θ + Real.pi / 2 - Real.pi / (2 * n)
    let q : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ r • vec2 (α i)
    ∀ (P' Q' : Finset (EuclideanSpace ℝ (Fin 2))),
      P' ⊆ Finset.univ.image p → Q' ⊆ Finset.univ.image q →
      (∃ k : Fin n, q k ∉ Q') →
      IsBCSeparable 1 2 (P' : Set (EuclideanSpace ℝ (Fin 2)))
        (Q' : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro n θ p α q P' Q' hP' hQ' ⟨k, hk⟩
  have hn5 : 5 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hθ_pos : 0 < θ := by positivity
  let r₀ : ℝ := Real.sin (Real.pi / (2 * n))
  let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ vec2 (α i)
  have hπ_2n_pos : 0 < Real.pi / (2 * n) := by positivity
  have h3π_2n_lt : 3 * Real.pi / (2 * n) < Real.pi / 2 := by
    have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have h2π_n_lt : 2 * Real.pi / n < Real.pi / 2 := by
    have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    rw [div_lt_div_iff₀ hn_pos two_pos]
    nlinarith [Real.pi_pos]
  have hcosθ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2π_n_lt⟩
  obtain ⟨w₂, hw₂, hsep₂⟩ :=
    notonetwo_arc_sep hm2 hr_lt_sin3 ⟨(k.1 + m + 1) % n, Nat.mod_lt _ (by omega)⟩
  rw [isBCSeparable_iff]; right; rw [isOrderedBCSeparable_iff]
  let T0 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | inner ℝ (u k) y < r₀} ∩ Metric.closedBall 0 r
  refine ⟨![{x | r₀ ≤ inner ℝ (u k) x}, {x | r < inner ℝ w₂ x}],
    fun _ ↦ T0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact convex_halfSpace_ge (innerSL ℝ (u k)).toLinearMap.isLinear r₀
    · exact convex_halfSpace_gt (innerSL ℝ w₂).toLinearMap.isLinear r
  · intro _
    exact (convex_halfSpace_lt (innerSL ℝ (u k)).toLinearMap.isLinear r₀).inter
      (convex_closedBall 0 r)
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hP' hx)
    let diff : ℕ := (j.1 + n - k.1) % n
    have hdiff_lt : diff < n := Nat.mod_lt _ (by omega)
    have hj_eq : j = ⟨(k.1 + diff) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext
      dsimp [diff]
      rw [Nat.add_mod_mod]
      have : k.1 + (j.1 + n - k.1) = j.1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    by_cases hhalf : diff ≤ m
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      have hpj : p j = vec2 (((k.1 : ℝ) + diff) * θ) := by
        rw [hj_eq]
        by_cases hlt : k.1 + diff < n
        · simp [p, Nat.mod_eq_of_lt hlt]
        · have hsub : (k.1 + diff) % n = k.1 + diff - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hcast : (((k.1 + diff) % n : ℕ) : ℝ) = (k.1 : ℝ) + diff - n := by
            rw [hsub, Nat.cast_sub (by omega)]; push_cast; ring
          have heq : (((k.1 + diff) % n : ℕ) : ℝ) * θ =
              ((k.1 : ℝ) + diff) * θ + (-1 : ℤ) * (2 * Real.pi) := by
            rw [hcast]; dsimp [θ]; field_simp; ring
          simpa [p, heq] using vec2_periodic (((k.1 : ℝ) + diff) * θ) (-1)
      simp only [Matrix.cons_val_zero, Set.mem_ofPred_eq]
      rw [hpj, inner_vec2, ← Real.cos_abs]
      have hangle : |((k.1 : ℝ) + diff) * θ - α k| ≤ Real.pi / 2 - Real.pi / (2 * n) := by
        have hnm : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
        have hdiff_le : (diff : ℝ) ≤ m := by exact_mod_cast hhalf
        have heq : ((k.1 : ℝ) + diff) * θ - α k = ((diff : ℝ) - (m : ℝ) / 2) * θ := by
          dsimp [α, θ]; field_simp; nlinarith [hnm]
        have hbound : ((m : ℝ) / 2) * θ = Real.pi / 2 - Real.pi / (2 * n) := by
          dsimp [θ]; field_simp; nlinarith [hnm]
        rw [heq, abs_mul, abs_of_pos hθ_pos, ← hbound]
        refine mul_le_mul_of_nonneg_right ?_ hθ_pos.le
        rw [abs_le]; constructor <;> linarith
      have hcos_ge : r₀ ≤ Real.cos |((k.1 : ℝ) + diff) * θ - α k| := by
        dsimp [r₀]
        rw [← Real.cos_pi_div_two_sub]
        have hπ_2n_lt : Real.pi / (2 * n) < Real.pi / 2 := by
          have : 3 * Real.pi / (2 * n) = 3 * (Real.pi / (2 * n)) := by ring
          linarith
        exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos, hπ_2n_pos]⟩
          ⟨by linarith [hπ_2n_lt], by linarith [Real.pi_pos, hπ_2n_pos]⟩ hangle
      exact hcos_ge
    · refine mem_iUnion.mpr ⟨1, ?_⟩
      have h2 := hsep₂ (diff - m - 1) (by omega)
      have hidx : (⟨((k.1 + m + 1) % n + (diff - m - 1)) % n, Nat.mod_lt _ (by omega)⟩ :
          Fin n) = j := by
        rw [hj_eq]; apply Fin.ext; dsimp only
        rw [Nat.mod_add_mod]
        congr 1; omega
      change r < inner ℝ w₂ (p ⟨((k.1 + m + 1) % n + (diff - m - 1)) % n, _⟩) at h2
      rwa [hidx] at h2
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hQ' hy)
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hy)
    refine mem_iUnion.mpr ⟨0, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, q, real_inner_smul_right, u, inner_vec2]
      have hαdiff : α j - α k = ((j.1 : ℝ) - k.1) * θ := by dsimp [α]; ring
      rw [hαdiff]
      let diff : ℕ := (j.1 + n - k.1) % n
      have hdiff_pos : 1 ≤ diff := by
        by_contra h0
        have hmod : (j.1 + n - k.1) % n = 0 := by dsimp [diff] at h0; omega
        apply hjk; ext
        by_cases hle : k.1 ≤ j.1
        · have : j.1 + n - k.1 = n + (j.1 - k.1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      have hdiff_le : diff ≤ n - 1 := by
        have := Nat.mod_lt (j.1 + n - k.1) (show 0 < n by omega); omega
      have hcos_eq : Real.cos (((j.1 : ℝ) - k.1) * θ) = Real.cos ((diff : ℝ) * θ) := by
        by_cases hle : k.1 ≤ j.1
        · have h1 : diff = j.1 - k.1 := by
            have : j.1 + n - k.1 = n + (j.1 - k.1) := by omega
            dsimp [diff]; rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hcast : (diff : ℝ) = (j.1 : ℝ) - k.1 := by rw [h1, Nat.cast_sub hle]
          rw [hcast]
        · have h1 : diff = j.1 + n - k.1 := by dsimp [diff]; exact Nat.mod_eq_of_lt (by omega)
          have hcast : (diff : ℝ) = (j.1 : ℝ) - k.1 + n := by
            rw [h1, Nat.cast_sub (by omega)]; push_cast; ring
          have heq : (diff : ℝ) * θ = ((j.1 : ℝ) - k.1) * θ + (1 : ℤ) * (2 * Real.pi) := by
            rw [hcast]; dsimp [θ]; field_simp; ring
          rw [heq, Real.cos_add_int_mul_two_pi]
      rw [hcos_eq]
      have hcos_le : Real.cos ((diff : ℝ) * θ) ≤ Real.cos θ := by
        by_cases hdπ : (diff : ℝ) * θ ≤ Real.pi
        · exact Real.antitoneOn_cos ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
            ⟨by positivity, hdπ⟩ (by
              have : (1 : ℝ) ≤ diff := by exact_mod_cast hdiff_pos
              nlinarith)
        · push Not at hdπ
          rw [← Real.cos_two_pi_sub]
          have hle1 : (diff : ℝ) ≤ (n : ℝ) - 1 := by
            have : diff + 1 ≤ n := by omega
            have hcast : (diff : ℝ) + 1 ≤ n := by exact_mod_cast this
            linarith
          have hgeθ : θ ≤ 2 * Real.pi - (diff : ℝ) * θ := by
            have h1 : (n : ℝ) * θ = 2 * Real.pi := by dsimp [θ]; field_simp
            nlinarith
          exact Real.antitoneOn_cos ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
            ⟨by linarith, by linarith⟩ hgeθ
      have hmul : r * Real.cos ((diff : ℝ) * θ) ≤ r * Real.cos θ :=
        mul_le_mul_of_nonneg_left hcos_le hr_pos.le
      have hlt_r₀ : r * Real.cos θ < r₀ := (lt_div_iff₀ hcosθ_pos).mp hr_lt_div
      linarith
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr_pos, vec2_norm, mul_one]
  · rw [Set.disjoint_left]
    intro x hxS hxT
    obtain ⟨_, hxT0⟩ := mem_iUnion.mp hxT
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
    fin_cases i
    · change r₀ ≤ inner ℝ (u k) x at hxi
      have h1 : inner ℝ (u k) x < r₀ := hxT0.1
      linarith
    · change r < inner ℝ w₂ x at hxi
      have h2 : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hxT0.2
      have hle : inner ℝ w₂ x ≤ r := by
        calc inner ℝ w₂ x ≤ ‖w₂‖ * ‖x‖ := real_inner_le_norm _ _
          _ = ‖x‖ := by rw [hw₂, one_mul]
          _ ≤ r := h2
      linarith

/-- **Lemma 3** (`lem:notonetwo`): in dimension `d ≥ 2`, `(1, 2)`-separability does not have the
Helly-type property. -/
theorem lem_notonetwo {d : ℕ} (hd : 2 ≤ d) : ¬ HasHellyProperty (IsBCSeparable 1 2) d := by
  classical
  have h2 : ¬ HasHellyProperty (IsBCSeparable 1 2) 2 := by
    rw [hasHellyProperty_iff]
    rintro ⟨M, hM⟩
    rw [hasHellyBound_iff] at hM
    let m : ℕ := M + 2
    let n : ℕ := 2 * m + 1
    have hn5 : 5 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    let θ : ℝ := 2 * Real.pi / n
    have hθ_pos : 0 < θ := by positivity
    let r₀ : ℝ := Real.sin (Real.pi / (2 * n))
    have hπ_2n_pos : 0 < Real.pi / (2 * n) := by positivity
    have h3π_2n_pos : 0 < 3 * Real.pi / (2 * n) := by positivity
    have h3π_2n_lt : 3 * Real.pi / (2 * n) < Real.pi / 2 := by
      have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hπ_2n_lt : Real.pi / (2 * n) < Real.pi / 2 := by
      have h3 : 3 * Real.pi / (2 * n) = 3 * (Real.pi / (2 * n)) := by ring
      linarith
    have h2π_n_lt : 2 * Real.pi / n < Real.pi / 2 := by
      have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      rw [div_lt_div_iff₀ hn_pos two_pos]
      nlinarith [Real.pi_pos]
    have hr₀_pos : 0 < r₀ := Real.sin_pos_of_pos_of_lt_pi hπ_2n_pos (by linarith [Real.pi_pos])
    have hcosθ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2π_n_lt⟩
    have hcosθ_lt1 : Real.cos θ < 1 := by
      calc Real.cos θ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
            ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩ hθ_pos
        _ = 1 := Real.cos_zero
    have hr₀_lt_div : r₀ < r₀ / Real.cos θ := by
      rw [lt_div_iff₀ hcosθ_pos]; nlinarith
    have hr₀_lt_sin3 : r₀ < Real.sin (3 * Real.pi / (2 * n)) := by
      refine Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hπ_2n_lt.le⟩
        ⟨by linarith [Real.pi_pos], h3π_2n_lt.le⟩ ?_
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin3_le_cos : Real.sin (3 * Real.pi / (2 * n)) ≤ Real.cos (Real.pi / n) := by
      rw [← Real.sin_pi_div_two_sub]
      refine Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], h3π_2n_lt.le⟩
        ⟨by
          have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
          have : Real.pi / n ≤ Real.pi / 2 := by
            rw [div_le_div_iff₀ hn_pos two_pos]; nlinarith [Real.pi_pos]
          linarith,
          by linarith [show 0 < Real.pi / n by positivity]⟩ ?_
      have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      have h1 : 3 * Real.pi / (2 * n) + Real.pi / n = 5 * Real.pi / (2 * n) := by ring
      have h2 : 5 * Real.pi / (2 * n) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
      linarith
    let upper : ℝ := min (r₀ / Real.cos θ) (Real.sin (3 * Real.pi / (2 * n)))
    have hr₀_lt_upper : r₀ < upper := lt_min hr₀_lt_div hr₀_lt_sin3
    let r : ℝ := (r₀ + upper) / 2
    have hr₀_lt_r : r₀ < r := by dsimp only [r]; linarith
    have hr_lt_upper : r < upper := by dsimp only [r]; linarith
    have hr_lt_div : r < r₀ / Real.cos θ := lt_of_lt_of_le hr_lt_upper (min_le_left _ _)
    have hr_lt_sin3 : r < Real.sin (3 * Real.pi / (2 * n)) :=
      lt_of_lt_of_le hr_lt_upper (min_le_right _ _)
    have hr_lt_cos : r < Real.cos (Real.pi / n) := lt_of_lt_of_le hr_lt_sin3 hsin3_le_cos
    have hr_pos : 0 < r := lt_trans hr₀_pos hr₀_lt_r
    let p : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ vec2 ((i.1 : ℝ) * θ)
    let α : Fin n → ℝ := fun i ↦ (i.1 : ℝ) * θ + Real.pi / 2 - Real.pi / (2 * n)
    let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ vec2 (α i)
    let q : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ r • u i
    have hp_inj : Function.Injective p := by
      intro i j hij
      have h1 : Real.cos ((j.1 : ℝ) * θ - (i.1 : ℝ) * θ) = 1 := by
        rw [← inner_vec2, show vec2 ((i.1 : ℝ) * θ) = p i from rfl,
          show vec2 ((j.1 : ℝ) * θ) = p j from rfl, hij, real_inner_self_eq_norm_sq, vec2_norm,
          one_pow]
      by_contra hne
      have hlt_abs : |((j.1 : ℝ) - (i.1 : ℝ)) * θ| < 2 * Real.pi := by
        have hi : (i.1 : ℝ) < n := by exact_mod_cast i.2
        have hj : (j.1 : ℝ) < n := by exact_mod_cast j.2
        rw [abs_mul, abs_of_pos hθ_pos]
        have habs : |(j.1 : ℝ) - (i.1 : ℝ)| < n := by rw [abs_lt]; constructor <;> linarith
        calc |(j.1 : ℝ) - (i.1 : ℝ)| * (2 * Real.pi / n)
            < n * (2 * Real.pi / n) := mul_lt_mul_of_pos_right habs hθ_pos
          _ = 2 * Real.pi := by field_simp
      have hpos_abs : 0 < |((j.1 : ℝ) - (i.1 : ℝ)) * θ| := by
        have hne' : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := by
          intro h0; apply hne; ext; exact_mod_cast (sub_eq_zero.mp h0).symm
        exact abs_pos.mpr (mul_ne_zero hne' hθ_pos.ne')
      have hcos_eq : Real.cos |((j.1 : ℝ) - (i.1 : ℝ)) * θ| = 1 := by
        rw [Real.cos_abs]; simpa [sub_mul] using h1
      by_cases hle : |((j.1 : ℝ) - (i.1 : ℝ)) * θ| ≤ Real.pi
      · have hlt := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hpos_abs.le, hle⟩ hpos_abs
        rw [Real.cos_zero] at hlt; linarith
      · push Not at hle
        have h2 : Real.cos (2 * Real.pi - |((j.1 : ℝ) - (i.1 : ℝ)) * θ|) = 1 := by
          rw [Real.cos_two_pi_sub, hcos_eq]
        have hlt := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
          ⟨by linarith, by linarith⟩
          (show 0 < 2 * Real.pi - |((j.1 : ℝ) - (i.1 : ℝ)) * θ| by linarith)
        rw [Real.cos_zero] at hlt; linarith
    have hq_inj : Function.Injective q := by
      intro i j hij
      have hu_eq : u i = u j := smul_right_injective _ hr_pos.ne' hij
      have hcos1 : Real.cos (((j.1 : ℝ) - (i.1 : ℝ)) * θ) = 1 := by
        have h1 : inner ℝ (u i) (u j) = 1 := by
          rw [hu_eq, real_inner_self_eq_norm_sq, vec2_norm, one_pow]
        have h2 : inner ℝ (u i) (u j) = Real.cos (α j - α i) := inner_vec2 _ _
        have h3 : α j - α i = ((j.1 : ℝ) - (i.1 : ℝ)) * θ := by dsimp [α]; ring
        linarith [h3 ▸ h2]
      have hp_eq : p i = p j := by
        have : inner ℝ (p i) (p j) = 1 := by
          rw [inner_vec2]; simpa [sub_mul] using hcos1
        have hnorm : ‖p i - p j‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, vec2_norm, vec2_norm, this]; ring
        have h0 : ‖p i - p j‖ = 0 := sq_eq_zero_iff.mp hnorm
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      exact hp_inj hp_eq
    let P : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image p
    let Q : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image q
    have hP_card : P.card = n := by rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
    have hQ_card : Q.card = n := by rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
    have h0_mem_Q : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Q : Set _) := by
      rw [Finset.convexHull_eq]
      refine ⟨fun _ ↦ (n : ℝ)⁻¹, fun _ _ ↦ by positivity, ?_, ?_⟩
      · rw [Finset.sum_const, hQ_card, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
      · rw [Finset.centerMass_eq_of_sum_1 _ _ (by
          rw [Finset.sum_const, hQ_card, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])]
        simp only [id_eq]
        rw [Finset.sum_image (fun a _ b _ h ↦ hq_inj h), ← Finset.smul_sum]
        have hsum_q : ∑ i : Fin n, q i = 0 := by
          simp only [q, ← Finset.smul_sum, u, α]
          have hshift : ∀ i : Fin n,
              vec2 ((i.1 : ℝ) * θ + Real.pi / 2 - Real.pi / (2 * n)) =
              vec2 ((Real.pi / 2 - Real.pi / (2 * n)) + (i.1 : ℝ) * (2 * Real.pi / n)) := by
            intro i; congr 1; dsimp [θ]; ring
          simp_rw [hshift]
          rw [sum_vec2_eq_zero (by omega), smul_zero]
        rw [hsum_q, smul_zero]
    have hmid : ∀ i : Fin n,
        (1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p ⟨(i.1 + m) % n, Nat.mod_lt _ (by omega)⟩ =
          r₀ • u i := by
      intro i
      have hmod_vec : p ⟨(i.1 + m) % n, Nat.mod_lt _ (by omega)⟩ =
          vec2 (((i.1 : ℝ) + m) * θ) := by
        by_cases hlt : i.1 + m < n
        · simp [p, Nat.mod_eq_of_lt hlt]
        · have hsub : (i.1 + m) % n = i.1 + m - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hcast : (((i.1 + m) % n : ℕ) : ℝ) = (i.1 : ℝ) + m - n := by
            rw [hsub, Nat.cast_sub (by omega)]; push_cast; ring
          have heq : (((i.1 + m) % n : ℕ) : ℝ) * θ =
              ((i.1 : ℝ) + m) * θ + (-1 : ℤ) * (2 * Real.pi) := by
            rw [hcast]; dsimp [θ]; field_simp; ring
          simpa [p, heq] using vec2_periodic (((i.1 : ℝ) + m) * θ) (-1)
      rw [hmod_vec]
      have hβ : ((i.1 : ℝ) + m) * θ = α i + (Real.pi / 2 - Real.pi / (2 * n)) := by
        have hnm : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
        dsimp [α, θ]
        field_simp
        nlinarith [hnm]
      have hα : (i.1 : ℝ) * θ = α i - (Real.pi / 2 - Real.pi / (2 * n)) := by
        dsimp [α]; ring
      ext coord
      fin_cases coord
      · change (1 / 2 : ℝ) * Real.cos ((i.1 : ℝ) * θ) +
            (1 / 2 : ℝ) * Real.cos (((i.1 : ℝ) + m) * θ) = r₀ * Real.cos (α i)
        dsimp [r₀]
        rw [hα, hβ, Real.cos_sub, Real.cos_add, Real.cos_pi_div_two_sub]
        ring
      · change (1 / 2 : ℝ) * Real.sin ((i.1 : ℝ) * θ) +
            (1 / 2 : ℝ) * Real.sin (((i.1 : ℝ) + m) * θ) = r₀ * Real.sin (α i)
        dsimp [r₀]
        rw [hα, hβ, Real.sin_sub, Real.sin_add, Real.cos_pi_div_two_sub]
        ring
    have hmid_mem_Q :
        ∀ i : Fin n, r₀ • u i ∈ convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro i
      have heq : r₀ • u i = (r₀ / r) • q i + (1 - r₀ / r) • (0 : EuclideanSpace ℝ (Fin 2)) := by
        simp only [q, smul_zero, add_zero, smul_smul]
        congr 1; field_simp
      rw [heq]
      exact (convex_convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        h0_mem_Q (div_nonneg hr₀_pos.le hr_pos.le)
        (sub_nonneg.mpr ((div_le_one hr_pos).mpr hr₀_lt_r.le)) (by ring)
    have hball_sub_CHP : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
        convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) :=
      notonetwo_ball_sub_CHP hn5 hr_lt_cos
    have hPQ_not : ¬ IsBCSeparable 1 2 (P : Set (EuclideanSpace ℝ (Fin 2)))
        (Q : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [isBCSeparable_iff, isOrderedBCSeparable_iff, isOrderedBCSeparable_iff]
      rintro (⟨S, T, hS, _, hP, hQ, hdisj⟩ | ⟨S, T, hS, hT, hP, hQ, hdisj⟩)
      · have hP0 : (P : Set _) ⊆ S 0 := by
          intro x hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hP hx)
          rwa [Subsingleton.elim i 0] at hi
        have hq0_S : q ⟨0, by omega⟩ ∈ S 0 :=
          convexHull_min hP0 (hS 0) (hball_sub_CHP (by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos hr_pos, vec2_norm, mul_one]))
        have hq0_T : q ⟨0, by omega⟩ ∈ ⋃ j, T j :=
          hQ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        exact Set.disjoint_left.mp hdisj (mem_iUnion.mpr ⟨0, hq0_S⟩) hq0_T
      · have hQ0 : (Q : Set _) ⊆ T 0 := by
          intro x hx
          obtain ⟨j, hj⟩ := mem_iUnion.mp (hQ hx)
          rwa [Subsingleton.elim j 0] at hj
        have hCHQ : convexHull ℝ (Q : Set _) ⊆ T 0 := convexHull_min hQ0 (hT 0)
        let col : Fin n → Bool := fun i ↦ decide (p i ∈ S 0)
        have hstep : ∀ i : Fin n, col ⟨(i.1 + m) % n, Nat.mod_lt _ (by omega)⟩ = !(col i) := by
          intro i
          let j : Fin n := ⟨(i.1 + m) % n, Nat.mod_lt _ (by omega)⟩
          have hmid_T : (1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p j ∈ T 0 := by
            rw [hmid i]; exact hCHQ (hmid_mem_Q i)
          have hpi_cov : p i ∈ S 0 ∨ p i ∈ S 1 := by
            obtain ⟨idx, hidx⟩ := mem_iUnion.mp (hP (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
            fin_cases idx
            · exact Or.inl hidx
            · exact Or.inr hidx
          have hpj_cov : p j ∈ S 0 ∨ p j ∈ S 1 := by
            obtain ⟨idx, hidx⟩ := mem_iUnion.mp (hP (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
            fin_cases idx
            · exact Or.inl hidx
            · exact Or.inr hidx
          by_cases hci : p i ∈ S 0
          · have hcj_not : p j ∉ S 0 := fun hcj ↦
              Set.disjoint_left.mp hdisj
                (mem_iUnion.mpr ⟨0, hS 0 hci hcj (by norm_num) (by norm_num) (by norm_num)⟩)
                (mem_iUnion.mpr ⟨0, hmid_T⟩)
            simp only [col, hci, decide_true, Bool.not_true, decide_eq_false_iff_not]
            exact hcj_not
          · have hci1 : p i ∈ S 1 := hpi_cov.resolve_left hci
            have hcj1_not : p j ∉ S 1 := fun hcj1 ↦
              Set.disjoint_left.mp hdisj
                (mem_iUnion.mpr ⟨1, hS 1 hci1 hcj1 (by norm_num) (by norm_num) (by norm_num)⟩)
                (mem_iUnion.mpr ⟨0, hmid_T⟩)
            have hcj0 : p j ∈ S 0 := hpj_cov.resolve_right hcj1_not
            simp only [col, hci, decide_false, Bool.not_false, decide_eq_true_eq]
            exact hcj0
        have hwalk : ∀ t : ℕ, col ⟨(t * m) % n, Nat.mod_lt _ (by omega)⟩ =
            if t % 2 = 0 then col ⟨0, by omega⟩ else !(col ⟨0, by omega⟩) := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            have hmod : ((t + 1) * m) % n = ((t * m) % n + m) % n := by
              rw [add_mul, one_mul, Nat.mod_add_mod]
            have hfin : (⟨((t + 1) * m) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
                ⟨((t * m) % n + m) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
            rw [hfin, hstep ⟨(t * m) % n, Nat.mod_lt _ (by omega)⟩, ih]
            by_cases ht : t % 2 = 0
            · have hsucc : (t + 1) % 2 ≠ 0 := by omega
              simp [ht, hsucc]
            · have hsucc : (t + 1) % 2 = 0 := by omega
              simp [ht, hsucc]
        have hn_walk := hwalk n
        have hnm : (n * m) % n = 0 := Nat.mul_mod_right n m
        have hn_odd : n % 2 ≠ 0 := by omega
        simp only [hnm, hn_odd, ↓reduceIte] at hn_walk
        cases hc0 : col ⟨0, by omega⟩ <;> simp at hn_walk
    obtain ⟨P', Q', hP', hQ', hnot', hcard'⟩ := hM P Q hPQ_not
    have hstrict : P'.card < n ∨ Q'.card < n := by omega
    have harc_sep : ∀ s : Fin n,
        ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧
          ∀ t : ℕ, t < m →
            r < inner ℝ w (p ⟨(s.1 + t) % n, Nat.mod_lt _ (by omega)⟩) :=
      notonetwo_arc_sep (by omega) hr_lt_sin3
    apply hnot'
    rcases hstrict with hPlt | hQlt
    · have hex : ∃ k : Fin n, p k ∉ P' := by
        by_contra hall; push Not at hall
        have hsub : P ⊆ P' := by
          intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hall k
        have := Finset.card_le_card hsub; omega
      obtain ⟨k, hk⟩ := hex
      obtain ⟨w₁, hw₁, hsep₁⟩ := harc_sep ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      obtain ⟨w₂, hw₂, hsep₂⟩ := harc_sep ⟨(k.1 + m + 1) % n, Nat.mod_lt _ (by omega)⟩
      rw [isBCSeparable_iff]; right; rw [isOrderedBCSeparable_iff]
      refine ⟨![{x | r < inner ℝ w₁ x}, {x | r < inner ℝ w₂ x}],
        fun _ ↦ Metric.closedBall 0 r, ?_, fun _ ↦ convex_closedBall 0 r, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact convex_halfSpace_gt (innerSL ℝ w₁).toLinearMap.isLinear r
        · exact convex_halfSpace_gt (innerSL ℝ w₂).toLinearMap.isLinear r
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hP' hx)
        have hjk : j ≠ k := fun h ↦ hk (h ▸ hx)
        let diff : ℕ := (j.1 + n - k.1) % n
        have hdiff_pos : 0 < diff := by
          by_contra h0
          have h0' : diff = 0 := by omega
          have hmod : (j.1 + n - k.1) % n = 0 := h0'
          apply hjk; ext
          by_cases hle : k.1 ≤ j.1
          · have : j.1 + n - k.1 = n + (j.1 - k.1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
        have hdiff_lt : diff < n := Nat.mod_lt _ (by omega)
        have hj_eq : j = ⟨(k.1 + diff) % n, Nat.mod_lt _ (by omega)⟩ := by
          ext
          dsimp [diff]
          rw [Nat.add_mod_mod]
          have : k.1 + (j.1 + n - k.1) = j.1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        by_cases hhalf : diff ≤ m
        · refine mem_iUnion.mpr ⟨0, ?_⟩
          have h1 := hsep₁ (diff - 1) (by omega)
          have hidx : (⟨((k.1 + 1) % n + (diff - 1)) % n, Nat.mod_lt _ (by omega)⟩ :
              Fin n) = j := by
            rw [hj_eq]; apply Fin.ext; dsimp only
            rw [Nat.mod_add_mod]
            congr 1; omega
          rwa [hidx] at h1
        · refine mem_iUnion.mpr ⟨1, ?_⟩
          have h2 := hsep₂ (diff - m - 1) (by omega)
          have hidx : (⟨((k.1 + m + 1) % n + (diff - m - 1)) % n, Nat.mod_lt _ (by omega)⟩ :
              Fin n) = j := by
            rw [hj_eq]; apply Fin.ext; dsimp only
            rw [Nat.mod_add_mod]
            congr 1; omega
          rwa [hidx] at h2
      · intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hQ' hy)
        refine mem_iUnion.mpr ⟨0, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr_pos, vec2_norm, mul_one]
      · rw [Set.disjoint_left]
        intro x hxS hxT
        obtain ⟨_, hxT0⟩ := mem_iUnion.mp hxT
        rw [Metric.mem_closedBall, dist_zero_right] at hxT0
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
        fin_cases i
        · have hle : inner ℝ w₁ x ≤ r := by
            calc inner ℝ w₁ x ≤ ‖w₁‖ * ‖x‖ := real_inner_le_norm _ _
              _ = ‖x‖ := by rw [hw₁, one_mul]
              _ ≤ r := hxT0
          exact absurd hxi (not_lt.mpr hle)
        · have hle : inner ℝ w₂ x ≤ r := by
            calc inner ℝ w₂ x ≤ ‖w₂‖ * ‖x‖ := real_inner_le_norm _ _
              _ = ‖x‖ := by rw [hw₂, one_mul]
              _ ≤ r := hxT0
          exact absurd hxi (not_lt.mpr hle)
    · have hex : ∃ k : Fin n, q k ∉ Q' := by
        by_contra hall; push Not at hall
        have hsub : Q ⊆ Q' := by
          intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hall k
        have := Finset.card_le_card hsub; omega
      exact notonetwo_delQ_sep (by omega) hr_pos hr_lt_div hr_lt_sin3 P' Q' hP' hQ' hex
  intro hd_helly
  apply h2
  rw [hasHellyProperty_iff] at hd_helly ⊢
  obtain ⟨m, hm⟩ := hd_helly
  rw [hasHellyBound_iff] at hm
  refine ⟨m, ?_⟩
  rw [hasHellyBound_iff]
  intro P Q hnot
  let embL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin d ↦
        if hj : j.1 < 2 then x.ofLp ⟨j.1, hj⟩ else 0
      map_add' := fun x y ↦ by ext j; simp; split_ifs <;> simp
      map_smul' := fun c x ↦ by ext j; simp }
  let A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) := embL.toAffineMap
  have hA_inj : Function.Injective A := by
    intro x y hxy
    ext j
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp ⟨j.1, by omega⟩) hxy
    dsimp [A, embL] at h1
    simpa [j.2] using h1
  have hnot_img : ¬ IsBCSeparable 1 2
      ((P.image A : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))
      ((Q.image A : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Finset.coe_image, Finset.coe_image]
    intro hsep
    exact hnot (((isBCSeparable_wellBehaved 1 2).affine_invariant A hA_inj _ _).mpr hsep)
  obtain ⟨P'', Q'', hP'', hQ'', hnot'', hcard''⟩ := hm (P.image A) (Q.image A) hnot_img
  let P' : Finset (EuclideanSpace ℝ (Fin 2)) := P.filter (fun x ↦ A x ∈ P'')
  let Q' : Finset (EuclideanSpace ℝ (Fin 2)) := Q.filter (fun y ↦ A y ∈ Q'')
  have hP'_img : P'.image A = P'' := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, P']
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hP'' hz)
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
  have hQ'_img : Q'.image A = Q'' := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Q']
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hQ'' hz)
      exact ⟨x, ⟨hx, hz⟩, rfl⟩
  refine ⟨P', Q', Finset.filter_subset _ P, Finset.filter_subset _ Q, ?_, ?_⟩
  · intro hsep
    apply hnot''
    rw [← hP'_img, ← hQ'_img, Finset.coe_image, Finset.coe_image]
    exact ((isBCSeparable_wellBehaved 1 2).affine_invariant A hA_inj _ _).mp hsep
  · rw [← Finset.card_image_of_injective P' hA_inj, ← Finset.card_image_of_injective Q' hA_inj,
      hP'_img, hQ'_img]
    exact hcard''

end NotOneTwo

section OneInfty

/-- Pointed Carathéodory theorem: if `p₀ ∈ S` and `q ∈ CH(S)` for a finite `S ⊆ ℝ^d`, then there
exists `T ⊆ S` with `p₀ ∈ T`, `q ∈ CH(T)`, and `|T| ≤ d + 1`. -/
private lemma pointed_caratheodory {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    {p₀ q : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ S)
    (hq : q ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      T ⊆ S ∧ p₀ ∈ T ∧ q ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) ∧
      T.card ≤ d + 1 := by
  classical
  have hmain : ∀ n : ℕ, ∀ (T : Finset (EuclideanSpace ℝ (Fin d))),
      T.card = n → p₀ ∈ T → q ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin d))) →
      ∃ T' : Finset (EuclideanSpace ℝ (Fin d)),
        T' ⊆ T ∧ p₀ ∈ T' ∧ q ∈ convexHull ℝ (T' : Set (EuclideanSpace ℝ (Fin d))) ∧
        T'.card ≤ d + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard hp₀T hqT
      by_cases hle : T.card ≤ d + 1
      · exact ⟨T, Finset.Subset.refl _, hp₀T, hqT, hle⟩
      · let T' : Finset (EuclideanSpace ℝ (Fin d)) := T.erase p₀
        have hT'_card : d < T'.card := by
          have h1 : T'.card = T.card - 1 := Finset.card_erase_of_mem hp₀T
          omega
        have hnot_li : ¬ LinearIndependent ℝ (fun x : T' ↦ x.1 - p₀) := by
          intro hli
          have hle_d := hli.fintype_card_le_finrank
          rw [Fintype.card_coe, finrank_euclideanSpace_fin] at hle_d
          omega
        rw [Fintype.not_linearIndependent_iff] at hnot_li
        obtain ⟨g, hg_sum, x₁, hx₁_ne⟩ := hnot_li
        let a₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
          if h : x ∈ T' then g ⟨x, h⟩ else if x = p₀ then -∑ y : T', g y else 0
        have ha₀_sum : ∑ x ∈ T, a₀ x = 0 := by
          rw [← Finset.add_sum_erase _ _ hp₀T]
          have hp₀_not : p₀ ∉ T' := Finset.notMem_erase p₀ T
          have h1 : a₀ p₀ = -∑ y : T', g y := by simp [a₀, hp₀_not]
          have h2 : ∑ x ∈ T', a₀ x = ∑ y : T', g y := by
            rw [← Finset.sum_coe_sort T']
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp [a₀, y.2]
          rw [show T.erase p₀ = T' from rfl, h1, h2, neg_add_cancel]
        have ha₀_vec : ∑ x ∈ T, a₀ x • x = 0 := by
          rw [← Finset.add_sum_erase _ _ hp₀T]
          have hp₀_not : p₀ ∉ T' := Finset.notMem_erase p₀ T
          have h1 : a₀ p₀ • p₀ = (-∑ y : T', g y) • p₀ := by simp [a₀, hp₀_not]
          have h2 : ∑ x ∈ T', a₀ x • x = ∑ y : T', g y • y.1 := by
            rw [← Finset.sum_coe_sort T']
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp [a₀, y.2]
          rw [show T.erase p₀ = T' from rfl, h1, h2]
          have hsub : ∑ y : T', g y • y.1 + (-∑ y : T', g y) • p₀ =
              ∑ y : T', g y • (y.1 - p₀) := by
            simp only [smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
            abel
          rw [add_comm, hsub, hg_sum]
        let sgn : ℝ := if a₀ p₀ ≤ 0 then 1 else -1
        let a : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ sgn * a₀ x
        have ha_p0 : a p₀ ≤ 0 := by
          dsimp [a, sgn]; split_ifs with h <;> linarith
        have ha_sum : ∑ x ∈ T, a x = 0 := by
          simp only [a, ← Finset.mul_sum, ha₀_sum, mul_zero]
        have ha_vec : ∑ x ∈ T, a x • x = 0 := by
          have : ∑ x ∈ T, (sgn * a₀ x) • x = sgn • ∑ x ∈ T, a₀ x • x := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ ↦ mul_smul _ _ _
          rw [show (fun x ↦ a x • x) = (fun x ↦ (sgn * a₀ x) • x) from rfl, this, ha₀_vec,
            smul_zero]
        have hpos_ne : (T.filter (fun x ↦ 0 < a x)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall_le : ∀ x ∈ T, a x ≤ 0 := by
            intro x hx
            by_contra hpos
            push Not at hpos
            have : x ∈ T.filter (fun x ↦ 0 < a x) := Finset.mem_filter.mpr ⟨hx, hpos⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          have hall_zero : ∀ x ∈ T, a x = 0 := by
            intro x hx
            have hsum_neg : ∑ y ∈ T, (-a y) = 0 := by
              simp only [Finset.sum_neg_distrib, ha_sum, neg_zero]
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg
              (fun y hy ↦ neg_nonneg.mpr (hall_le y hy))).mp hsum_neg x hx
            linarith
          have hx1T : x₁.1 ∈ T := Finset.mem_of_mem_erase x₁.2
          have hax1 : a x₁.1 = 0 := hall_zero x₁.1 hx1T
          have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
          have ha0x1 : a₀ x₁.1 = 0 := (mul_eq_zero.mp hax1).resolve_left hsgn_ne
          have hgx1 : g x₁ = 0 := by simpa [a₀, x₁.2] using ha0x1
          exact hx₁_ne hgx1
        rw [Finset.convexHull_eq] at hqT
        obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hqT
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hw_eq
        simp only [id_eq] at hw_eq
        obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
          Finset.exists_min_image (T.filter (fun x ↦ 0 < a x)) (fun x ↦ w x / a x) hpos_ne
        have hx₀T : x₀ ∈ T := (Finset.mem_filter.mp hx₀_mem).1
        have hax₀ : 0 < a x₀ := (Finset.mem_filter.mp hx₀_mem).2
        have hx₀_ne : x₀ ≠ p₀ := fun h ↦ by linarith [h ▸ hax₀, ha_p0]
        let ρ : ℝ := w x₀ / a x₀
        have hρ_nn : 0 ≤ ρ := div_nonneg (hw_nn x₀ hx₀T) hax₀.le
        let w' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ w x - ρ * a x
        have hw'_x0 : w' x₀ = 0 := by dsimp [w', ρ]; field_simp; ring
        have hw'_nn : ∀ x ∈ T.erase x₀, 0 ≤ w' x := by
          intro x hx
          have hxT : x ∈ T := Finset.mem_of_mem_erase hx
          by_cases hax : 0 < a x
          · have hmin := hx₀_min x (Finset.mem_filter.mpr ⟨hxT, hax⟩)
            have hle' : ρ * a x ≤ w x := (le_div_iff₀ hax).mp hmin
            dsimp [w']; linarith
          · push Not at hax
            have h1 : ρ * a x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ_nn hax
            dsimp [w']; linarith [hw_nn x hxT]
        have hw'_sum : ∑ x ∈ T.erase x₀, w' x = 1 := by
          have hfull : ∑ x ∈ T, w' x = 1 := by
            simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, ha_sum, mul_zero,
              sub_zero]
          rw [← Finset.add_sum_erase _ _ hx₀T, hw'_x0, zero_add] at hfull
          exact hfull
        have hw'_vec : ∑ x ∈ T.erase x₀, w' x • x = q := by
          have hfull : ∑ x ∈ T, w' x • x = q := by
            have hsplit : ∑ x ∈ T, w' x • x = ∑ x ∈ T, w x • x - ρ • ∑ x ∈ T, a x • x := by
              simp only [w', sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
              congr 1; refine Finset.sum_congr rfl fun x _ ↦ mul_smul _ _ _
            rw [hsplit, hw_eq, ha_vec, smul_zero, sub_zero]
          rw [← Finset.add_sum_erase _ _ hx₀T, hw'_x0, zero_smul, zero_add] at hfull
          exact hfull
        have hq_er :
            q ∈ convexHull ℝ ((T.erase x₀ : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [Finset.convexHull_eq]
          exact ⟨w', hw'_nn, hw'_sum, by
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw'_sum]; simpa using hw'_vec⟩
        have hcard_lt : (T.erase x₀).card < n := by
          rw [Finset.card_erase_of_mem hx₀T, hcard]
          have : 0 < T.card := Finset.card_pos.mpr ⟨x₀, hx₀T⟩
          omega
        obtain ⟨T'', hT''_sub, hp₀'', hq'', hcard''⟩ :=
          ih (T.erase x₀).card hcard_lt (T.erase x₀) rfl (Finset.mem_erase.mpr ⟨hx₀_ne.symm, hp₀T⟩)
            hq_er
        exact ⟨T'', hT''_sub.trans (Finset.erase_subset _ _), hp₀'', hq'', hcard''⟩
  exact hmain S.card S rfl hp₀ hq

/-- **Lemma 4** (`lem:one_infty_yes`): in dimension `d ≥ 1`, `(1, ∞)`-separability has exact Helly
number `2 * d + 2`. -/
theorem lem_one_infty_yes {d : ℕ} (hd : 1 ≤ d) :
    HasHellyBound IsOneInftySeparable d (2 * d + 2) ∧
      ¬ HasHellyBound IsOneInftySeparable d (2 * d + 1) := by
  classical
  constructor
  · rw [hasHellyBound_iff]
    intro P Q hnot
    rw [isOneInftySeparable_iff, not_or] at hnot
    rcases hnot with ⟨h1, h2⟩
    rw [Set.not_disjoint_iff] at h1 h2
    obtain ⟨q₀, hq₀_CH, hq₀_Q⟩ := h1
    obtain ⟨p₀, hp₀_P, hp₀_CH⟩ := h2
    obtain ⟨P', hP'_sub, hp₀_P', hq₀_CHP', hP'_card⟩ :=
      pointed_caratheodory P (Finset.mem_coe.mp hp₀_P) hq₀_CH
    obtain ⟨Q', hQ'_sub, hq₀_Q', hp₀_CHQ', hQ'_card⟩ :=
      pointed_caratheodory Q (Finset.mem_coe.mp hq₀_Q) hp₀_CH
    refine ⟨P', Q', hP'_sub, hQ'_sub, ?_, by omega⟩
    rw [isOneInftySeparable_iff, not_or]
    exact ⟨Set.not_disjoint_iff.mpr ⟨q₀, hq₀_CHP', Finset.mem_coe.mpr hq₀_Q'⟩,
      Set.not_disjoint_iff.mpr ⟨p₀, Finset.mem_coe.mpr hp₀_P', hp₀_CHQ'⟩⟩
  · intro hsmall
    rw [hasHellyBound_iff] at hsmall
    let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.basisFun (Fin d) ℝ i
    let q₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    let p_vert : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ ((d : ℝ) + 1) • e i
    let q_vert : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ q₀ - ((d : ℝ) + 1) • e i
    let P : Finset (EuclideanSpace ℝ (Fin d)) := insert 0 (Finset.univ.image p_vert)
    let Q : Finset (EuclideanSpace ℝ (Fin d)) := insert q₀ (Finset.univ.image q_vert)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hp_inj : Function.Injective p_vert := by
      intro i j hij
      have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hij
      by_contra hne
      simp [p_vert, e, hne] at h1
      linarith
    have hq_inj : Function.Injective q_vert := by
      intro i j hij
      apply hp_inj
      have : q₀ - p_vert i = q₀ - p_vert j := hij
      exact sub_right_inj.mp this
    have h0_not_img : (0 : EuclideanSpace ℝ (Fin d)) ∉ Finset.univ.image p_vert := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hi
      simp [p_vert, e] at h1
      linarith
    have hq0_not_img : q₀ ∉ Finset.univ.image q_vert := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hi
      simp [q_vert, q₀, e] at h1
      linarith
    have hP_card : P.card = d + 1 := by
      rw [Finset.card_insert_of_notMem h0_not_img, Finset.card_image_of_injective _ hp_inj,
        Finset.card_fin]
    have hQ_card : Q.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hq0_not_img, Finset.card_image_of_injective _ hq_inj,
        Finset.card_fin]
    have hq0_CHP : q₀ ∈ convexHull ℝ (P : Set _) := by
      rw [Finset.convexHull_eq]
      refine ⟨fun _ ↦ ((d : ℝ) + 1)⁻¹, fun _ _ ↦ by positivity, ?_, ?_⟩
      · rw [Finset.sum_const, hP_card, nsmul_eq_mul]
        push_cast; exact mul_inv_cancel₀ hd1_pos.ne'
      · rw [Finset.centerMass_eq_of_sum_1 _ _ (by
          rw [Finset.sum_const, hP_card, nsmul_eq_mul]; push_cast
          exact mul_inv_cancel₀ hd1_pos.ne')]
        simp only [id_eq]
        rw [Finset.sum_insert h0_not_img, smul_zero, zero_add,
          Finset.sum_image (fun a _ b _ h ↦ hp_inj h)]
        ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, p_vert, e, q₀, EuclideanSpace.basisFun_apply]
        rw [Finset.sum_eq_single j]
        · simp [hd1_pos.ne']
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
    have h0_CHQ : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Q : Set _) := by
      rw [Finset.convexHull_eq]
      refine ⟨fun _ ↦ ((d : ℝ) + 1)⁻¹, fun _ _ ↦ by positivity, ?_, ?_⟩
      · rw [Finset.sum_const, hQ_card, nsmul_eq_mul]
        push_cast; exact mul_inv_cancel₀ hd1_pos.ne'
      · rw [Finset.centerMass_eq_of_sum_1 _ _ (by
          rw [Finset.sum_const, hQ_card, nsmul_eq_mul]; push_cast
          exact mul_inv_cancel₀ hd1_pos.ne')]
        simp only [id_eq]
        rw [Finset.sum_insert hq0_not_img, Finset.sum_image (fun a _ b _ h ↦ hq_inj h)]
        ext j
        simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, q_vert, q₀, e,
          EuclideanSpace.basisFun_apply, WithLp.ofLp_zero, Pi.zero_apply]
        have hsum : ∑ i : Fin d, ((d : ℝ) + 1)⁻¹ *
              (1 - ((d : ℝ) + 1) * (EuclideanSpace.single i (1 : ℝ)).ofLp j) =
            (d : ℝ) * ((d : ℝ) + 1)⁻¹ - 1 := by
          have h1 : ∀ i : Fin d,
              ((d : ℝ) + 1)⁻¹ * (1 - ((d : ℝ) + 1) * (EuclideanSpace.single i (1 : ℝ)).ofLp j) =
              ((d : ℝ) + 1)⁻¹ - (EuclideanSpace.single i (1 : ℝ)).ofLp j := by
            intro i; field_simp
          simp_rw [h1]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum]
        field_simp
        ring
    have hnot : ¬ IsOneInftySeparable (P : Set (EuclideanSpace ℝ (Fin d)))
        (Q : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [isOneInftySeparable_iff, not_or]
      exact ⟨Set.not_disjoint_iff.mpr
          ⟨q₀, hq0_CHP, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩,
        Set.not_disjoint_iff.mpr ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), h0_CHQ⟩⟩
    obtain ⟨P', Q', hP', hQ', hnot', hcard'⟩ := hsmall P Q hnot
    have hqi_not_CHP : ∀ i : Fin d, q_vert i ∉ convexHull ℝ (P : Set _) := by
      intro i hmem
      have hcoord : ∀ x ∈ P, 0 ≤ x.ofLp i := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · simp
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
          simp only [p_vert, e, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            EuclideanSpace.basisFun_apply]
          by_cases hij : i = j
          · subst hij; simp only [PiLp.single_eq_same, mul_one]; positivity
          · simp [hij]
      have hge : 0 ≤ (q_vert i).ofLp i := by
        have hhalf : convexHull ℝ (P : Set _) ⊆ {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x.ofLp i} :=
          convexHull_min (fun x hx ↦ hcoord x hx)
            (convex_halfSpace_ge (EuclideanSpace.proj i).isLinear 0)
        exact hhalf hmem
      simp [q_vert, q₀, e] at hge
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hpi_not_CHQ : ∀ i : Fin d, p_vert i ∉ convexHull ℝ (Q : Set _) := by
      intro i hmem
      have hcoord : ∀ y ∈ Q, y.ofLp i ≤ 1 := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | h
        · simp [q₀]
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
          simp only [q_vert, q₀, e, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, EuclideanSpace.basisFun_apply]
          by_cases hij : i = j
          · subst hij; simp only [PiLp.single_eq_same, mul_one]; linarith
          · simp [hij]
      have hle : (p_vert i).ofLp i ≤ 1 := by
        have hhalf : convexHull ℝ (Q : Set _) ⊆ {x : EuclideanSpace ℝ (Fin d) | x.ofLp i ≤ 1} :=
          convexHull_min (fun y hy ↦ hcoord y hy)
            (convex_halfSpace_le (EuclideanSpace.proj i).isLinear 1)
        exact hhalf hmem
      simp [p_vert, e] at hle
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    apply hnot'
    rw [isOneInftySeparable_iff]
    by_cases hPlt : P'.card < d + 1
    · left
      rw [Set.disjoint_left]
      intro y hyP' hyQ'
      have hyQ : y ∈ Q := hQ' hyQ'
      rcases Finset.mem_insert.mp hyQ with rfl | h
      · have hex : ∃ x₀ ∈ P, x₀ ∉ P' := by
          by_contra hall; push Not at hall
          have := Finset.card_le_card hall; omega
        obtain ⟨x₀, hx₀P, hx₀_not⟩ := hex
        rcases Finset.mem_insert.mp hx₀P with rfl | h
        · let sumL : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ q₀).toLinearMap
          have hsub : convexHull ℝ (P' : Set _) ⊆ {x | (d : ℝ) + 1 ≤ sumL x} := by
            refine convexHull_min (fun x hx ↦ ?_) (convex_halfSpace_ge sumL.isLinear ((d : ℝ) + 1))
            have hxP := hP' hx
            rcases Finset.mem_insert.mp hxP with rfl | hximg
            · exact absurd hx hx₀_not
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hximg
              change (d : ℝ) + 1 ≤ inner ℝ q₀ (((d : ℝ) + 1) • e i)
              rw [real_inner_smul_right, real_inner_comm]
              simp only [e, EuclideanSpace.basisFun_inner, q₀, mul_one, le_refl]
          have hq0_ge : (d : ℝ) + 1 ≤ inner ℝ q₀ q₀ := hsub hyP'
          have hq0_sq : inner ℝ q₀ q₀ = (d : ℝ) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp [q₀]
          linarith
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
          have hsub : convexHull ℝ (P' : Set _) ⊆
              {x : EuclideanSpace ℝ (Fin d) | x.ofLp i ≤ 0} := by
            refine convexHull_min (fun x hx ↦ ?_)
              (convex_halfSpace_le (EuclideanSpace.proj i).isLinear 0)
            have hxP := hP' hx
            rcases Finset.mem_insert.mp hxP with rfl | hximg
            · simp
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hximg
              have hji : j ≠ i := fun hjeq ↦ hx₀_not (hjeq ▸ hx)
              simp [p_vert, e, hji.symm]
          have hq0_le := hsub hyP'
          simp [q₀] at hq0_le
          norm_num at hq0_le
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact hqi_not_CHP i (convexHull_mono (Finset.coe_subset.mpr hP') hyP')
    · right
      have hQlt : Q'.card < d + 1 := by omega
      rw [Set.disjoint_left]
      intro x hxP' hxQ'
      have hxP : x ∈ P := hP' hxP'
      rcases Finset.mem_insert.mp hxP with rfl | h
      · have hex : ∃ y₀ ∈ Q, y₀ ∉ Q' := by
          by_contra hall; push Not at hall
          have := Finset.card_le_card hall; omega
        obtain ⟨y₀, hy₀Q, hy₀_not⟩ := hex
        rcases Finset.mem_insert.mp hy₀Q with rfl | h
        · let sumL : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ q₀).toLinearMap
          have hsub : convexHull ℝ (Q' : Set _) ⊆ {y | sumL y ≤ -1} := by
            refine convexHull_min (fun y hy ↦ ?_) (convex_halfSpace_le sumL.isLinear (-1))
            have hyQ := hQ' hy
            rcases Finset.mem_insert.mp hyQ with rfl | hyimg
            · exact absurd hy hy₀_not
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyimg
              change inner ℝ q₀ (q₀ - ((d : ℝ) + 1) • e i) ≤ -1
              rw [inner_sub_right, real_inner_smul_right, real_inner_comm (e i) q₀]
              have hq0_sq : inner ℝ q₀ q₀ = (d : ℝ) := by
                rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
                simp [q₀]
              simp only [hq0_sq, e, EuclideanSpace.basisFun_inner, q₀, mul_one]
              linarith
          have h0_le : inner ℝ q₀ 0 ≤ -1 := hsub hxQ'
          rw [inner_zero_right] at h0_le
          linarith
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
          have hsub : convexHull ℝ (Q' : Set _) ⊆
              {y : EuclideanSpace ℝ (Fin d) | 1 ≤ y.ofLp i} := by
            refine convexHull_min (fun y hy ↦ ?_)
              (convex_halfSpace_ge (EuclideanSpace.proj i).isLinear 1)
            have hyQ := hQ' hy
            rcases Finset.mem_insert.mp hyQ with rfl | hyimg
            · simp [q₀]
            · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyimg
              have hji : j ≠ i := fun hjeq ↦ hy₀_not (hjeq ▸ hy)
              simp [q_vert, q₀, e, hji.symm]
          have h0_ge := hsub hxQ'
          simp at h0_ge
          norm_num at h0_ge
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact hpi_not_CHQ i (convexHull_mono (Finset.coe_subset.mpr hQ') hxQ')

/-- Helly bound `2` for `(1, ∞)`-separability in dimension `0`. -/
private lemma one_infty_helly_zero : HasHellyBound IsOneInftySeparable 0 2 := by
  rw [hasHellyBound_iff]
  intro P Q hnot
  rw [isOneInftySeparable_iff, not_or] at hnot
  obtain ⟨q₀, _, hq₀⟩ := Set.not_disjoint_iff.mp hnot.1
  obtain ⟨p₀, hp₀, _⟩ := Set.not_disjoint_iff.mp hnot.2
  have hpq : p₀ = q₀ := Subsingleton.elim p₀ q₀
  refine ⟨{p₀}, {q₀}, Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hp₀),
    Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hq₀), ?_, by simp⟩
  rw [isOneInftySeparable_iff, hpq]
  simp [convexHull_singleton]

/-- **Corollary 1** (`cor:one_infty`): for a finite point set `P ⊆ ℝ^d` with `k` properties
(`1 ≤ k ≤ d`) and linearly independent separating normals `(H i).normal` (`i ≠ 0`), either we can
use at most `min k (d - k + 1)` separation-preserving projections to eliminate
`(1, ∞)`-separability of `a_1`, or this cannot be achieved with any number of separation-preserving
projections. -/
theorem cor_one_infty {d k : ℕ} (hk : 1 ≤ k) (hdk : k ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool)
    (H : Fin k → Hyperplane d)
    (hli : LinearIndependent ℝ (fun i : {i : Fin k // i.1 ≠ 0} ↦ (H i.1).normal)) :
    let Pneg : Set (EuclideanSpace ℝ (Fin d)) := negSet (P : Set _) (a ⟨0, by omega⟩)
    let Ppos : Set (EuclideanSpace ℝ (Fin d)) := posSet (P : Set _) (a ⟨0, by omega⟩)
    (∃ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin d)),
      r ≤ min k (d - k + 1) ∧
      IsMultiSeparationPreserving H w ∧
      ¬ IsOneInftySeparable (projAlongFamily w '' Pneg) (projAlongFamily w '' Ppos)) ∨
    (∀ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin d)),
      IsMultiSeparationPreserving H w →
      IsOneInftySeparable (projAlongFamily w '' Pneg) (projAlongFamily w '' Ppos)) := by
  intro Pneg Ppos
  let m : ℕ → ℕ := fun j ↦ 2 * j + 2
  have hm : ∀ j ≤ k - 1, HasHellyBound IsOneInftySeparable j (m j) := by
    intro j _
    by_cases hj : j = 0
    · subst hj; exact one_infty_helly_zero
    · exact (lem_one_infty_yes (by omega)).1
  have hmono : ∀ j ≤ k - 1, m j - j - 1 ≤ m (k - 1) - k := by
    intro j hj; dsimp [m]; omega
  have hres := thm_helly hk hdk P a H hli isOneInftySeparable_wellBehaved hm hmono
  have hmk : m (k - 1) - k = k := by dsimp [m]; omega
  simpa only [hmk] using hres

end OneInfty

end Papers.arxiv_2105_09047

end
