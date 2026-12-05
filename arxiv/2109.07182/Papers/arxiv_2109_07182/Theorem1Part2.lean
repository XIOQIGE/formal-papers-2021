module

public import Papers.arxiv_2109_07182.Defs
public import Papers.arxiv_2109_07182.Perturbation
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1(2) ($d = 4$): Connectedness of $A(\sigma_\bullet, (2, 0))$

This module formalizes the $d = 4$ case of Theorem 1(2) (`\label{tmbasic}` (2)) of Kostov
(`arXiv:2109.07182`) and its proof in Section 3, Part F:

- **Part F (`discriminantSlicePoly4`, `hasSignPattern_discriminantSlicePoly4_iff`,
  `isPathConnected_realizationSet_deg4`, `theorem1_part2_deg4`)**: Proves the explicit
  discriminant-slice parameterization $(x - 1)^2 (x^2 + A x + B)$ of $A^*_0(\sigma_\bullet)$ for
  $d = 4$, establishes the root-quadratic representation $(x - r_1)(x - r_2)(x^2 + p x + q)$ of
  every polynomial in $A(\sigma_\bullet, (2, 0))$, and proves that $A(\sigma_\bullet, (2, 0))$ is
  path-connected and hence connected.

(The $d = 5$ case `theorem1_part2_deg5` and combined `theorem1_part2` live in
`Papers/arxiv-2109.07182/Theorem1Part2Deg5.lean`.)

## Main declarations

- `discriminantSlicePoly4`, `hasSignPattern_discriminantSlicePoly4_iff`: discriminant-slice
  polynomial $(X - 1)^2 (X^2 + A X + B)$ and its sign-pattern inequalities for $d = 4$.
- `isPathConnected_realizationSet_deg4`, `theorem1_part2_deg4`: path-connectedness and
  connectedness of $A(\sigma_\bullet, (2, 0))$.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`, CC0 1.0):
  Theorem 1(2) (`\label{tmbasic}`, lines 238–239) and Section 3 Part F
  (`\label{secprtmbasic}`, lines 700–748).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Polynomial scaling and root-factorization helpers -/

private noncomputable def scalePoly (d : ℕ) (h : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (h⁻¹ ^ d) * P.comp (C h * X)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi _ => simp [Finset.sum_insert hi]

private lemma coeff_comp_C_mul_X (P : ℝ[X]) (h : ℝ) (k : ℕ) :
    (P.comp (C h * X)).coeff k = h ^ k * P.coeff k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum, coeff_finset_sum]
  have hterm : ∀ b : ℕ, (C (P.coeff b) * (C h * X) ^ b).coeff k =
      if b = k then h ^ b * P.coeff b else 0 := by
    intro b
    have hmul : C (P.coeff b) * (C h * X) ^ b = C (P.coeff b * h ^ b) * X ^ b := by
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    rw [hmul, coeff_C_mul, coeff_X_pow]
    split_ifs with hkb hbk
    · subst hbk
      ring
    · omega
    · omega
    · simp
  simp_rw [hterm]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk]
    · intro hmem
      exact False.elim (hmem hk)
  · rw [Finset.sum_eq_zero]
    · simp only [mem_support_iff, not_not] at hk
      simp [hk]
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [hbk]

private lemma coeff_scalePoly (d : ℕ) (h : ℝ) (P : ℝ[X]) (k : ℕ) :
    (scalePoly d h P).coeff k = h⁻¹ ^ d * (h ^ k * P.coeff k) := by
  rw [scalePoly, coeff_C_mul, coeff_comp_C_mul_X]

private lemma natDegree_scalePoly {d : ℕ} {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = d) :
    (scalePoly d h P).natDegree = d := by
  have hlc : P.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [coeff_scalePoly, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_scalePoly, hlc, mul_one, ← mul_pow, inv_mul_cancel₀ hh, one_pow]
    exact one_ne_zero

private lemma monic_scalePoly {d : ℕ} {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]} (hmon : P.Monic)
    (hdeg : P.natDegree = d) :
    (scalePoly d h P).Monic := by
  have hlc : P.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  rw [Monic, leadingCoeff, natDegree_scalePoly hh hmon hdeg, coeff_scalePoly, hlc, mul_one,
    ← mul_pow, inv_mul_cancel₀ hh, one_pow]

private lemma eval_scalePoly (d : ℕ) (h : ℝ) (P : ℝ[X]) (x : ℝ) :
    (scalePoly d h P).eval x = h⁻¹ ^ d * P.eval (h * x) := by
  simp [scalePoly, eval_comp]

private lemma continuous_coeffsOf_poly {d : ℕ} {α : Type*} [TopologicalSpace α]
    (f : α → ℝ[X]) (hf : ∀ j : Fin d, Continuous fun x ↦ (f x).coeff j.val) :
    Continuous fun x ↦ coeffsOf d (f x) :=
  continuous_pi fun j ↦ hf j

private lemma quad_pos_of_disc_neg {p q : ℝ} (hdisc : p ^ 2 < 4 * q) (x : ℝ) :
    0 < x ^ 2 + p * x + q := by
  have hsq : 0 ≤ (x + p / 2) ^ 2 := sq_nonneg _
  linarith [show x ^ 2 + p * x + q = (x + p / 2) ^ 2 + (q - p ^ 2 / 4) by ring]

private lemma quad_roots_card_zero_of_disc_neg {p q : ℝ} (hdisc : p ^ 2 < 4 * q) :
    (X ^ 2 + C p * X + C q : ℝ[X]).roots.card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have hne : (X ^ 2 + C p * X + C q : ℝ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : ℝ[X] ↦ P.coeff 2) h0
    simp [coeff_X_pow] at hc
  have hev := (mem_roots hne).mp hr
  rw [IsRoot.def] at hev
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at hev
  linarith [quad_pos_of_disc_neg hdisc r]

private lemma quad_nonneg_imp_disc_le {p q : ℝ}
    (hnonneg : ∀ x : ℝ, 0 ≤ x ^ 2 + p * x + q) :
    p ^ 2 ≤ 4 * q := by
  have h := hnonneg (-p / 2)
  linarith [show (-p / 2) ^ 2 + p * (-p / 2) + q = q - p ^ 2 / 4 by ring]

private lemma multiset_pos_eq_pair {s : Multiset ℝ} (hnodup : s.Nodup)
    (hcard : s.card = 2) (hpos : ∀ r ∈ s, 0 < r) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ s = {r₁, r₂} := by
  obtain ⟨a, b, hs⟩ := Multiset.card_eq_two.mp hcard
  subst hs
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have hne : a ≠ b := by
    simpa [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton] using hnodup
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b, ha, hlt, rfl⟩
  · exact ⟨b, a, hb, hgt, Multiset.pair_comm a b⟩

private lemma exists_interior_min_Icc (P : ℝ[X]) {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    (hr₁ : P.eval r₁ = 0) (hr₂ : P.eval r₂ = 0)
    (hneg : ∀ x ∈ Ioo r₁ r₂, P.eval x < 0) :
    ∃ x₀ ∈ Ioo r₁ r₂, ∀ x ∈ Icc r₁ r₂, P.eval x₀ ≤ P.eval x := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr.le) P.continuous.continuousOn
  have hmid : (r₁ + r₂) / 2 ∈ Ioo r₁ r₂ := ⟨by linarith, by linarith⟩
  have hx₀_lt : P.eval x₀ < 0 :=
    lt_of_le_of_lt (hx₀_min ⟨hmid.1.le, hmid.2.le⟩) (hneg _ hmid)
  have hne1 : x₀ ≠ r₁ := fun h ↦ by subst h; linarith
  have hne2 : x₀ ≠ r₂ := fun h ↦ by subst h; linarith
  refine ⟨x₀, ⟨lt_of_le_of_ne hx₀_mem.1 hne1.symm, lt_of_le_of_ne hx₀_mem.2 hne2⟩, fun x hx ↦ ?_⟩
  exact hx₀_min hx

private lemma dvd_sq_of_nonneg_near (P : ℝ[X]) {x₀ a b : ℝ} (hax : a < x₀) (hxb : x₀ < b)
    (hx₀ : P.eval x₀ = 0) (hnonneg : ∀ x ∈ Ioo a b, 0 ≤ P.eval x) :
    (X - C x₀) ^ 2 ∣ P := by
  have hdvd1 : X - C x₀ ∣ P := dvd_iff_isRoot.mpr hx₀
  rcases hdvd1 with ⟨S, rfl⟩
  suffices hS : S.eval x₀ = 0 by
    obtain ⟨T, rfl⟩ := dvd_iff_isRoot.mpr hS
    exact ⟨T, by ring⟩
  by_contra hne
  rcases lt_trichotomy (S.eval x₀) 0 with hlt | h0 | hgt
  · obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp S.continuous.continuousAt (-S.eval x₀ / 2)
        (half_pos (neg_pos.mpr hlt))
    let x := x₀ + min ((b - x₀) / 2) (δ / 2)
    have hx_gt : x₀ < x := by
      dsimp [x]; linarith [lt_min (half_pos (sub_pos.mpr hxb)) (half_pos hδ_pos)]
    have hx_lt : x < b := by
      dsimp [x]
      have h1 : min ((b - x₀) / 2) (δ / 2) ≤ (b - x₀) / 2 := min_le_left _ _
      linarith
    have hx_dist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_gt)]
      dsimp [x]
      have h1 : min ((b - x₀) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      linarith
    have hSx : S.eval x < 0 := by
      have h1 := hδ hx_dist
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hPx : ((X - C x₀) * S).eval x < 0 := by
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hx_gt) hSx
    linarith [hnonneg x ⟨hax.trans hx_gt, hx_lt⟩]
  · exact hne h0
  · obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp S.continuous.continuousAt (S.eval x₀ / 2) (half_pos hgt)
    let x := x₀ - min ((x₀ - a) / 2) (δ / 2)
    have hx_lt : x < x₀ := by
      dsimp [x]; linarith [lt_min (half_pos (sub_pos.mpr hax)) (half_pos hδ_pos)]
    have hx_gt : a < x := by
      dsimp [x]
      have h1 : min ((x₀ - a) / 2) (δ / 2) ≤ (x₀ - a) / 2 := min_le_left _ _
      linarith
    have hx_dist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
      dsimp [x]
      have h1 : min ((x₀ - a) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      linarith
    have hSx : 0 < S.eval x := by
      have h1 := hδ hx_dist
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hPx : ((X - C x₀) * S).eval x < 0 := by
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hx_lt) hSx
    linarith [hnonneg x ⟨hx_gt, hx_lt.trans hxb⟩]

/-! ### Part F: Degree $d = 4$ ($A(\sigma_\bullet, (2, 0))$) -/

/-- The degree-$4$ discriminant-slice polynomial $(X - 1)^2 (X^2 + A X + B)$ on
$A^*_0(\sigma_\bullet)$ (Section 3, Part F). -/
@[expose]
noncomputable def discriminantSlicePoly4 (A B : ℝ) : ℝ[X] :=
  (X - 1) ^ 2 * (X ^ 2 + C A * X + C B)

theorem discriminantSlicePoly4_def (A B : ℝ) :
    discriminantSlicePoly4 A B = (X - 1) ^ 2 * (X ^ 2 + C A * X + C B) :=
  rfl

private lemma discriminantSlicePoly4_expanded (A B : ℝ) :
    discriminantSlicePoly4 A B =
      X ^ 4 + C (A - 2) * X ^ 3 + C (B - 2 * A + 1) * X ^ 2 + C (A - 2 * B) * X + C B := by
  rw [discriminantSlicePoly4_def]
  apply eq_of_sub_eq_zero
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one]
  ring

private lemma coeff_discriminantSlicePoly4 (A B : ℝ) (k : ℕ) :
    (discriminantSlicePoly4 A B).coeff k =
      match k with
      | 0 => B
      | 1 => A - 2 * B
      | 2 => B - 2 * A + 1
      | 3 => A - 2
      | 4 => 1
      | _ => 0 := by
  rw [discriminantSlicePoly4_expanded]
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_X_pow, coeff_X, coeff_C,
      mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]

/-- Characterization of the coefficient sign pattern $\sigma_\bullet$ for
$(X - 1)^2 (X^2 + A X + B)$ (Section 3, Part F). -/
theorem hasSignPattern_discriminantSlicePoly4_iff (A B : ℝ) :
    HasSignPattern (coeffsOf 4 (discriminantSlicePoly4 A B)) (sigmaBullet 4 (by omega)) ↔
      A < 2 ∧ 2 * A - 1 < B ∧ A / 2 < B ∧ 0 < B := by
  rw [hasSignPattern_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [coeffsOf_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      coeff_discriminantSlicePoly4] at h0 h1 h2 h3
    change B ≠ 0 ∧ decide (0 < B) = (sigmaBullet 4 (by omega)).signs 0 at h0
    change A - 2 * B ≠ 0 ∧ decide (0 < A - 2 * B) =
      (sigmaBullet 4 (by omega)).signs ⟨1, by omega⟩ at h1
    change B - 2 * A + 1 ≠ 0 ∧ decide (0 < B - 2 * A + 1) =
      (sigmaBullet 4 (by omega)).signs ⟨2, by omega⟩ at h2
    change A - 2 ≠ 0 ∧ decide (0 < A - 2) =
      (sigmaBullet 4 (by omega)).signs ⟨3, by omega⟩ at h3
    rw [sigmaBullet_signs_zero] at h0
    rw [sigmaBullet_signs_one] at h1
    rw [sigmaBullet_signs_mid 4 (by omega) (by omega) (by omega)] at h2
    rw [sigmaBullet_signs_pred 4 (by omega)] at h3
    have hB : 0 < B := of_decide_eq_true h0.2
    have hAB1 : A - 2 * B < 0 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h1.2)) h1.1
    have hBA : 0 < B - 2 * A + 1 := of_decide_eq_true h2.2
    have hA : A - 2 < 0 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h3.2)) h3.1
    exact ⟨by linarith, by linarith, by linarith, hB⟩
  · rintro ⟨hA, hBA, hAB, hB⟩ j
    fin_cases j <;>
      simp only [coeffsOf_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one, Fin.val_two, coeff_discriminantSlicePoly4]
    · change B ≠ 0 ∧ decide (0 < B) = (sigmaBullet 4 (by omega)).signs 0
      rw [sigmaBullet_signs_zero]
      exact ⟨hB.ne', decide_eq_true hB⟩
    · change A - 2 * B ≠ 0 ∧ decide (0 < A - 2 * B) =
        (sigmaBullet 4 (by omega)).signs ⟨1, by omega⟩
      rw [sigmaBullet_signs_one]
      have hneg : A - 2 * B < 0 := by linarith
      exact ⟨hneg.ne, decide_eq_false (not_lt.mpr hneg.le)⟩
    · change B - 2 * A + 1 ≠ 0 ∧ decide (0 < B - 2 * A + 1) =
        (sigmaBullet 4 (by omega)).signs ⟨2, by omega⟩
      rw [sigmaBullet_signs_mid 4 (by omega) (by omega) (by omega)]
      have hpos : 0 < B - 2 * A + 1 := by linarith
      exact ⟨hpos.ne', decide_eq_true hpos⟩
    · change A - 2 ≠ 0 ∧ decide (0 < A - 2) =
        (sigmaBullet 4 (by omega)).signs ⟨3, by omega⟩
      rw [sigmaBullet_signs_pred 4 (by omega)]
      have hneg : A - 2 < 0 := by linarith
      exact ⟨hneg.ne, decide_eq_false (not_lt.mpr hneg.le)⟩

private noncomputable def poly4OfRootsQuad (r₁ r₂ p q : ℝ) : ℝ[X] :=
  (X - C r₁) * (X - C r₂) * (X ^ 2 + C p * X + C q)

private lemma poly4OfRootsQuad_expanded (r₁ r₂ p q : ℝ) :
    let s := r₁ + r₂
    let pi := r₁ * r₂
    poly4OfRootsQuad r₁ r₂ p q =
      X ^ 4 + C (p - s) * X ^ 3 + C (q - s * p + pi) * X ^ 2 +
        C (pi * p - s * q) * X + C (pi * q) := by
  dsimp only [poly4OfRootsQuad]
  apply eq_of_sub_eq_zero
  simp only [map_add, map_sub, map_mul]
  ring

private lemma coeff_poly4OfRootsQuad (r₁ r₂ p q : ℝ) (k : ℕ) :
    let s := r₁ + r₂
    let pi := r₁ * r₂
    (poly4OfRootsQuad r₁ r₂ p q).coeff k =
      match k with
      | 0 => pi * q
      | 1 => pi * p - s * q
      | 2 => q - s * p + pi
      | 3 => p - s
      | 4 => 1
      | _ => 0 := by
  dsimp only
  rw [poly4OfRootsQuad_expanded]
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_X_pow, coeff_X, coeff_C,
      mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]

private lemma natDegree_poly4OfRootsQuad (r₁ r₂ p q : ℝ) :
    (poly4OfRootsQuad r₁ r₂ p q).natDegree = 4 := by
  rw [poly4OfRootsQuad_expanded]
  compute_degree!

private lemma monic_poly4OfRootsQuad (r₁ r₂ p q : ℝ) :
    (poly4OfRootsQuad r₁ r₂ p q).Monic := by
  rw [Monic, leadingCoeff, natDegree_poly4OfRootsQuad, coeff_poly4OfRootsQuad]
  rfl

private def paramDomain4 : Set (ℝ × ℝ × ℝ × ℝ) :=
  {t | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.2.1 ^ 2 < 4 * t.2.2.2 ∧
    t.2.2.1 < t.1 + t.2.1 ∧
    (t.1 + t.2.1) * t.2.2.1 - t.1 * t.2.1 < t.2.2.2 ∧
    t.1 * t.2.1 * t.2.2.1 < (t.1 + t.2.1) * t.2.2.2 ∧
    0 < t.1 * t.2.1 * t.2.2.2}

private lemma mem_realizationSet_deg4_of_paramDomain4 {r₁ r₂ p q : ℝ}
    (h : (r₁, r₂, p, q) ∈ paramDomain4) :
    coeffsOf 4 (poly4OfRootsQuad r₁ r₂ p q) ∈ realizationSet (sigmaBullet 4 (by omega)) 2 0 := by
  rcases h with ⟨hr₁, hr₁₂, hdisc, ha3, ha2, ha1, ha0⟩
  have hpoly : polyOf (coeffsOf 4 (poly4OfRootsQuad r₁ r₂ p q)) = poly4OfRootsQuad r₁ r₂ p q :=
    polyOf_coeffsOf (monic_poly4OfRootsQuad r₁ r₂ p q) (natDegree_poly4OfRootsQuad r₁ r₂ p q)
  have hsign : HasSignPattern (coeffsOf 4 (poly4OfRootsQuad r₁ r₂ p q))
      (sigmaBullet 4 (by omega)) := by
    rw [hasSignPattern_iff]
    intro j
    fin_cases j <;>
      simp only [coeffsOf_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one, Fin.val_two, coeff_poly4OfRootsQuad]
    · change r₁ * r₂ * q ≠ 0 ∧ decide (0 < r₁ * r₂ * q) = (sigmaBullet 4 (by omega)).signs 0
      rw [sigmaBullet_signs_zero]
      exact ⟨ha0.ne', decide_eq_true ha0⟩
    · change r₁ * r₂ * p - (r₁ + r₂) * q ≠ 0 ∧
        decide (0 < r₁ * r₂ * p - (r₁ + r₂) * q) = (sigmaBullet 4 (by omega)).signs ⟨1, by omega⟩
      rw [sigmaBullet_signs_one]
      have hneg : r₁ * r₂ * p - (r₁ + r₂) * q < 0 := by linarith
      exact ⟨hneg.ne, decide_eq_false (not_lt.mpr hneg.le)⟩
    · change q - (r₁ + r₂) * p + r₁ * r₂ ≠ 0 ∧
        decide (0 < q - (r₁ + r₂) * p + r₁ * r₂) =
          (sigmaBullet 4 (by omega)).signs ⟨2, by omega⟩
      rw [sigmaBullet_signs_mid 4 (by omega) (by omega) (by omega)]
      have hpos : 0 < q - (r₁ + r₂) * p + r₁ * r₂ := by linarith
      exact ⟨hpos.ne', decide_eq_true hpos⟩
    · change p - (r₁ + r₂) ≠ 0 ∧
        decide (0 < p - (r₁ + r₂)) = (sigmaBullet 4 (by omega)).signs ⟨3, by omega⟩
      rw [sigmaBullet_signs_pred 4 (by omega)]
      have hneg : p - (r₁ + r₂) < 0 := by linarith
      exact ⟨hneg.ne, decide_eq_false (not_lt.mpr hneg.le)⟩
  rw [mem_realizationSet_iff]
  refine realizes_of_bounds hsign ?_ {r₁, r₂} (Finset.card_pair hr₁₂.ne) ?_ ∅ Finset.card_empty
    (by simp)
  · rw [hpoly, poly4OfRootsQuad]
    have h1 : X - C r₁ ≠ 0 := X_sub_C_ne_zero r₁
    have h2 : X - C r₂ ≠ 0 := X_sub_C_ne_zero r₂
    have h3 : (X ^ 2 + C p * X + C q : ℝ[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun P : ℝ[X] ↦ P.coeff 2) h0
      simp [coeff_X_pow] at hc
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2),
      Multiset.card_add, Multiset.card_add, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      quad_roots_card_zero_of_disc_neg hdisc]
    simp
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · refine ⟨hr₁, ?_⟩
      rw [IsRoot.def, hpoly, poly4OfRootsQuad]
      simp
    · refine ⟨hr₁.trans hr₁₂, ?_⟩
      rw [IsRoot.def, hpoly, poly4OfRootsQuad]
      simp

private lemma exists_paramDomain4_of_mem_realizationSet {a : Fin 4 → ℝ}
    (ha : a ∈ realizationSet (sigmaBullet 4 (by omega)) 2 0) :
    ∃ r₁ r₂ p q : ℝ, (r₁, r₂, p, q) ∈ paramDomain4 ∧
      a = coeffsOf 4 (poly4OfRootsQuad r₁ r₂ p q) := by
  rw [mem_realizationSet_iff, realizes_iff, mem_R3_iff] at ha
  rcases ha with ⟨⟨hmult, _⟩, hsign, hpos_cnt, hneg_cnt⟩
  set P := polyOf a
  have hP_ne : P ≠ 0 := polyOf_ne_zero a
  have hP0 : P.eval 0 ≠ 0 := by
    rw [eval_polyOf, Fin.sum_univ_four]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    simpa using (hasSignPattern_iff.mp hsign 0).1
  have hcard : P.roots.card = 2 := by
    rw [roots_card_eq_posRoots_add_negRoots hP_ne hP0, hpos_cnt, hneg_cnt]
  have hnodup : P.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r ↦ by
    rw [count_roots]
    exact hmult r
  have hall_pos : ∀ r ∈ P.roots, 0 < r := by
    intro r hr
    by_contra hle
    push Not at hle
    have hne0 : r ≠ 0 := fun h ↦ hP0 (h ▸ ((mem_roots hP_ne).mp hr).eq_zero)
    have hlt0 : r < 0 := lt_of_le_of_ne hle hne0
    have hfilt : r ∈ P.roots.filter (· < 0) := Multiset.mem_filter.mpr ⟨hr, hlt0⟩
    have h1 : 1 ≤ negRoots P := by
      rw [negRoots_def, Multiset.countP_eq_card_filter]
      exact Multiset.card_le_card (Multiset.singleton_le.mpr hfilt)
    omega
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hroots⟩ := multiset_pos_eq_pair hnodup hcard hall_pos
  have hdvd₁ : X - C r₁ ∣ P := dvd_iff_isRoot.mpr ((mem_roots hP_ne).mp (hroots ▸ by simp))
  rcases hdvd₁ with ⟨Q₁, hQ₁⟩
  have hQ₁_ne : Q₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ₁; exact hP_ne hQ₁
  have hr₂_root : Q₁.IsRoot r₂ := by
    have h0 : P.eval r₂ = 0 := ((mem_roots hP_ne).mp (hroots ▸ by simp)).eq_zero
    rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hr₁₂.ne')
  rcases dvd_iff_isRoot.mpr hr₂_root with ⟨Q₂, hQ₂⟩
  have hQ₂_ne : Q₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ₂; exact hQ₁_ne hQ₂
  have hP_eq : P = (X - C r₁) * (X - C r₂) * Q₂ := by rw [hQ₁, hQ₂, mul_assoc]
  have hQ₂_deg : Q₂.natDegree = 2 := by
    have hdeg := natDegree_polyOf a
    change P.natDegree = 4 at hdeg
    rw [hP_eq, Polynomial.natDegree_mul (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂))
      hQ₂_ne, Polynomial.natDegree_mul (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hQ₂_mon : Q₂.Monic := by
    have hmon : P.Monic := monic_polyOf a
    rw [hP_eq] at hmon
    exact ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).of_mul_monic_left hmon
  let p := Q₂.coeff 1
  let q := Q₂.coeff 0
  have hQ₂_eq : Q₂ = X ^ 2 + C p * X + C q := by
    ext k
    rcases k with _ | _ | _ | k
    · simp [q]
    · simp [p]
    · have hc2 : Q₂.coeff 2 = 1 := by rw [← hQ₂_deg]; exact hQ₂_mon.leadingCoeff
      simp [hc2]
    · simp [coeff_eq_zero_of_natDegree_lt (by omega : Q₂.natDegree < k + 3)]
  have hP_fac : P = poly4OfRootsQuad r₁ r₂ p q := by rw [hP_eq, hQ₂_eq, poly4OfRootsQuad]
  have ha_eq : a = coeffsOf 4 (poly4OfRootsQuad r₁ r₂ p q) := by
    rw [← hP_fac]
    exact (coeffsOf_polyOf a).symm
  have hdisc : p ^ 2 < 4 * q := by
    by_contra hle
    push Not at hle
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d ^ 2 = p ^ 2 - 4 * q := ⟨Real.sqrt (p ^ 2 - 4 * q),
      Real.sq_sqrt (sub_nonneg.mpr hle)⟩
    let r₃ := (-p + d) / 2
    have hQ₂_root : Q₂.IsRoot r₃ := by
      rw [IsRoot.def, hQ₂_eq]
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
      linear_combination (1 / 4 : ℝ) * hd
    have hP_root : P.IsRoot r₃ := by
      rw [hP_eq, IsRoot.def, eval_mul, hQ₂_root.eq_zero, mul_zero]
    have hr₃_mem : r₃ ∈ P.roots := (mem_roots hP_ne).mpr hP_root
    rw [hroots] at hr₃_mem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr₃_mem
    have hmult_le := hmult r₃
    obtain ⟨T, hT⟩ := dvd_iff_isRoot.mpr hQ₂_root
    have hdvd_sq : (X - C r₃) ^ 2 ∣ P := by
      rcases hr₃_mem with rfl | rfl
      · exact ⟨(X - C r₂) * T, by rw [hP_eq, hT]; ring⟩
      · exact ⟨(X - C r₁) * T, by rw [hP_eq, hT]; ring⟩
    have hmult_ge : 2 ≤ P.rootMultiplicity r₃ :=
      (Polynomial.le_rootMultiplicity_iff hP_ne).mpr hdvd_sq
    omega
  have ha0 : 0 < r₁ * r₂ * q := by
    have h0 := (hasSignPattern_iff.mp hsign 0).2
    rw [ha_eq] at h0
    simp only [coeffsOf_apply, Fin.val_zero, coeff_poly4OfRootsQuad] at h0
    change decide (0 < r₁ * r₂ * q) = (sigmaBullet 4 (by omega)).signs 0 at h0
    rw [sigmaBullet_signs_zero] at h0
    exact of_decide_eq_true h0
  have ha1 : r₁ * r₂ * p - (r₁ + r₂) * q < 0 := by
    have h1 := (hasSignPattern_iff.mp hsign 1)
    rw [ha_eq] at h1
    simp only [coeffsOf_apply, Fin.val_one, coeff_poly4OfRootsQuad] at h1
    change r₁ * r₂ * p - (r₁ + r₂) * q ≠ 0 ∧
      decide (0 < r₁ * r₂ * p - (r₁ + r₂) * q) =
        (sigmaBullet 4 (by omega)).signs ⟨1, by omega⟩ at h1
    rw [sigmaBullet_signs_one] at h1
    exact lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h1.2)) h1.1
  have ha2 : 0 < q - (r₁ + r₂) * p + r₁ * r₂ := by
    have h2 := (hasSignPattern_iff.mp hsign 2).2
    rw [ha_eq] at h2
    simp only [coeffsOf_apply, Fin.val_two, coeff_poly4OfRootsQuad] at h2
    change decide (0 < q - (r₁ + r₂) * p + r₁ * r₂) =
      (sigmaBullet 4 (by omega)).signs ⟨2, by omega⟩ at h2
    rw [sigmaBullet_signs_mid 4 (by omega) (by omega) (by omega)] at h2
    exact of_decide_eq_true h2
  have ha3 : p - (r₁ + r₂) < 0 := by
    have h3 := (hasSignPattern_iff.mp hsign 3)
    rw [ha_eq] at h3
    simp only [coeffsOf_apply, coeff_poly4OfRootsQuad] at h3
    change p - (r₁ + r₂) ≠ 0 ∧
      decide (0 < p - (r₁ + r₂)) = (sigmaBullet 4 (by omega)).signs ⟨3, by omega⟩ at h3
    rw [sigmaBullet_signs_pred 4 (by omega)] at h3
    exact lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h3.2)) h3.1
  refine ⟨r₁, r₂, p, q, ?_, ha_eq⟩
  exact ⟨hr₁, hr₁₂, hdisc, by linarith, by linarith, by linarith, ha0⟩

private lemma convex_lt {t a₁ a₂ b₁ b₂ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a₁ < b₁) (hb : a₂ < b₂) :
    (1 - t) * a₁ + t * a₂ < (1 - t) * b₁ + t * b₂ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simpa using ha
  · nlinarith [mul_pos ht0' (sub_pos.mpr hb), mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr ha).le]

private lemma isPathConnected_paramDomain4 : IsPathConnected paramDomain4 := by
  have hbase : ((1 / 2 : ℝ), (2 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ paramDomain4 := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  refine ⟨((1 / 2 : ℝ), (2 : ℝ), (0 : ℝ), (1 : ℝ)), hbase, ?_⟩
  rintro ⟨r₁, r₂, p, q⟩ hx
  rcases hx with ⟨hr₁, hr₁₂, hdisc, ha3, ha2, ha1, ha0⟩
  dsimp only at hr₁ hr₁₂ hdisc ha3 ha2 ha1 ha0
  have hpi : 0 < r₁ * r₂ := mul_pos hr₁ (hr₁.trans hr₁₂)
  have hq_pos : 0 < q := (mul_pos_iff_of_pos_left hpi).mp ha0
  have hj1 : JoinedIn paramDomain4 (r₁, r₂, p, q) (r₁, r₂, 0, 1) := by
    refine ⟨⟨⟨fun t : unitInterval ↦
        (r₁, r₂, (1 - (t : ℝ)) * p, (1 - (t : ℝ)) * q + (t : ℝ)), by fun_prop⟩,
      by simp, by simp⟩, fun t ↦ ?_⟩
    dsimp only [ContinuousMap.coe_mk, Path.coe_mk']
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have ht1_nn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
    have hdisc_t : ((1 - (t : ℝ)) * p) ^ 2 < 4 * ((1 - (t : ℝ)) * q + (t : ℝ)) := by
      have hsq : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) * p ^ 2 :=
        mul_nonneg (mul_nonneg ht0 ht1_nn) (sq_nonneg p)
      have h1 : ((1 - (t : ℝ)) * p) ^ 2 ≤ (1 - (t : ℝ)) * p ^ 2 := by
        linarith [show (1 - (t : ℝ)) * p ^ 2 - ((1 - (t : ℝ)) * p) ^ 2 =
          (t : ℝ) * (1 - (t : ℝ)) * p ^ 2 by ring]
      have h2 := convex_lt ht0 ht1 hdisc (by norm_num : (0 : ℝ) < 4)
      linarith
    refine ⟨hr₁, hr₁₂, hdisc_t, ?_, ?_, ?_, ?_⟩
    · dsimp only
      have h1 := convex_lt ht0 ht1 ha3 (by linarith : (0 : ℝ) < r₁ + r₂)
      linarith
    · dsimp only
      have h2 := convex_lt ht0 ht1 ha2 (by linarith : (r₁ + r₂) * 0 - r₁ * r₂ < 1)
      linarith
    · dsimp only
      have h3 := convex_lt ht0 ht1 ha1 (by linarith : r₁ * r₂ * 0 < (r₁ + r₂) * 1)
      linarith
    · dsimp only
      have h4 := convex_lt ht0 ht1 ha0 hpi
      linarith
  have hj2 : JoinedIn paramDomain4 (r₁, r₂, 0, 1) (1 / 2, 2, 0, 1) := by
    refine ⟨⟨⟨fun t : unitInterval ↦
        ((1 - (t : ℝ)) * r₁ + (t : ℝ) * (1 / 2),
          (1 - (t : ℝ)) * r₂ + (t : ℝ) * 2, 0, 1), by fun_prop⟩,
      by simp, by simp⟩, fun t ↦ ?_⟩
    dsimp only [ContinuousMap.coe_mk, Path.coe_mk']
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hr₁_t : 0 < (1 - (t : ℝ)) * r₁ + (t : ℝ) * (1 / 2) := by
      have h1 := convex_lt ht0 ht1 hr₁ (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hr₁₂_t : (1 - (t : ℝ)) * r₁ + (t : ℝ) * (1 / 2) <
        (1 - (t : ℝ)) * r₂ + (t : ℝ) * 2 :=
      convex_lt ht0 ht1 hr₁₂ (by norm_num)
    have hr₂_t : 0 < (1 - (t : ℝ)) * r₂ + (t : ℝ) * 2 := hr₁_t.trans hr₁₂_t
    refine ⟨hr₁_t, hr₁₂_t, by norm_num, ?_, ?_, ?_, ?_⟩
    · dsimp only; linarith
    · dsimp only
      have hpi_t : 0 < ((1 - (t : ℝ)) * r₁ + (t : ℝ) * (1 / 2)) *
          ((1 - (t : ℝ)) * r₂ + (t : ℝ) * 2) := mul_pos hr₁_t hr₂_t
      linarith
    · dsimp only; linarith
    · dsimp only
      have hpi_t : 0 < ((1 - (t : ℝ)) * r₁ + (t : ℝ) * (1 / 2)) *
          ((1 - (t : ℝ)) * r₂ + (t : ℝ) * 2) := mul_pos hr₁_t hr₂_t
      linarith
  exact (hj1.trans hj2).symm

/-- **Theorem 1(2) ($d = 4$, path-connectedness)**: The realization set $A(\sigma_\bullet, (2, 0))$
is path-connected (Section 3, Part F). -/
theorem isPathConnected_realizationSet_deg4 :
    IsPathConnected (realizationSet (sigmaBullet 4 (by omega)) 2 0) := by
  let f : ℝ × ℝ × ℝ × ℝ → Fin 4 → ℝ :=
    fun t ↦ coeffsOf 4 (poly4OfRootsQuad t.1 t.2.1 t.2.2.1 t.2.2.2)
  have hf_cont : Continuous f := by
    refine continuous_coeffsOf_poly _ fun j ↦ ?_
    fin_cases j <;> simp only [coeff_poly4OfRootsQuad] <;> fun_prop
  have himg : f '' paramDomain4 = realizationSet (sigmaBullet 4 (by omega)) 2 0 := by
    ext a
    simp only [mem_image, f]
    constructor
    · rintro ⟨⟨r₁, r₂, p, q⟩, ht, rfl⟩
      exact mem_realizationSet_deg4_of_paramDomain4 ht
    · intro ha
      obtain ⟨r₁, r₂, p, q, ht, rfl⟩ := exists_paramDomain4_of_mem_realizationSet ha
      exact ⟨(r₁, r₂, p, q), ht, rfl⟩
  rw [← himg]
  exact isPathConnected_paramDomain4.image hf_cont

/-- **Theorem 1(2) ($d = 4$)**: For $d = 4$, the set $A(\sigma_\bullet, (2, 0))$ is connected
(`\label{tmbasic}` (2)). -/
theorem theorem1_part2_deg4 :
    IsConnected (realizationSet (sigmaBullet 4 (by omega)) 2 0) :=
  isPathConnected_realizationSet_deg4.isConnected

end

end Papers.arxiv_2109_07182
