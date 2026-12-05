module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projections onto hyperbolas or bilinear constraint sets in Hilbert spaces",
   arXiv:2112.02181, https://arxiv.org/abs/2112.02181. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02181.Defs

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Projections onto Hyperbolas in Real Inner Product Spaces

Existence, KKT optimality conditions, multiplier bounds, secular equation characterization, and
complete closed-form projection formulas onto the hyperbolas $\tilde{C}_1$ and $\tilde{C}_\gamma$
($\gamma > 0$) in an arbitrary real inner product space $X$. All proofs are formalized under
standard Lean axioms.

## Main declarations

- `nonempty_projSet_hyperbolaSet`: **Proposition 3.3**, nonemptiness of
  $P_{\tilde{C}_\gamma}(\tilde{u}_0, \tilde{v}_0)$ for $\gamma > 0$ in a nontrivial space.
- `exists_kkt_of_mem_projSet_hyperbolaSet_one`: necessity of KKT system `(15)-(17)` for
  $(\tilde{P}_1)$.
- `abs_lt_one_of_kkt_of_mem_projSet_hyperbolaSet_one`: **Lemma 3.4**,
  strict multiplier bound $|\lambda| < 1$ when $u_0 \neq 0, v_0 \neq 0$.
- `kkt_formulas_of_mem_projSet_hyperbolaSet_one`: **Proposition 3.5**,
  closed-form expressions for $(u, v)$, optimal value, and $H(\lambda) = 0$.
- `projSet_hyperbolaSet_one_of_ne_zero`: **Theorem 3.6**, singleton
  projection onto $\tilde{C}_1$ when $u_0 \neq 0$ and $v_0 \neq 0$.
- `projSet_hyperbolaSet_one_zero_left`, `projSet_hyperbolaSet_one_zero_right_of_ge`,
  `projSet_hyperbolaSet_one_zero_right_of_lt`: **Theorem 3.7**,
  boundary cases $u_0 = 0$ or $v_0 = 0$ for $\tilde{C}_1$.
- `projSet_hyperbolaSet_pos_of_ne_zero`, `projSet_hyperbolaSet_pos_zero_left`,
  `projSet_hyperbolaSet_pos_zero_right_of_ge`, `projSet_hyperbolaSet_pos_zero_right_of_lt`:
  **Theorem 3.8**, complete projection formulas onto $\tilde{C}_\gamma$
  ($\gamma > 0$).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2112_02181

/-! ### Auxiliary Identities and Perturbation Helpers -/

section Helpers

private lemma exists_unit_vector (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Nontrivial X] : ∃ e : X, ‖e‖ = 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hnorm : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  refine ⟨‖x - y‖⁻¹ • (x - y), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hnorm]

private lemma norm_half_smul_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : X) : ‖(2 : ℝ)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / 4 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), mul_pow]; ring

private lemma norm_sqrt_smul_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {c : ℝ} (hc : 0 ≤ c) (e : X) (he : ‖e‖ = 1) : ‖√c • e‖ ^ 2 = c := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c),
    Real.sq_sqrt hc]

private lemma norm_inv_sqrt_smul_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {γ : ℝ} (hγ : 0 < γ) (x : X) : ‖(√γ)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / γ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hγ)), mul_pow,
    inv_pow, Real.sq_sqrt hγ.le]; ring

private lemma norm_sub_norm_sq_le {X : Type*} [NormedAddCommGroup X] (u u₀ : X) :
    (‖u‖ - ‖u₀‖) ^ 2 ≤ ‖u - u₀‖ ^ 2 :=
  sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact abs_norm_sub_norm_le u u₀)

private lemma quadObj_expand_zero_left {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (v₀ u v : X) : quadObj 0 v₀ u v =
      (‖u‖ ^ 2 - ‖v‖ ^ 2 - 2) + (2 + ‖v₀‖ ^ 2 / 2) + 2 * ‖v - (2 : ℝ)⁻¹ • v₀‖ ^ 2 := by
  rw [quadObj_apply, sub_zero, norm_sub_sq_real v v₀, norm_sub_sq_real v ((2 : ℝ)⁻¹ • v₀),
    real_inner_smul_right, norm_half_smul_sq]; ring

private lemma quadObj_expand_zero_right_ge {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (u₀ u v : X) : quadObj u₀ 0 u v =
      (‖v‖ ^ 2 - (‖u‖ ^ 2 - 2)) + (‖u₀‖ ^ 2 / 2 - 2) + 2 * ‖u - (2 : ℝ)⁻¹ • u₀‖ ^ 2 := by
  rw [quadObj_apply, sub_zero, norm_sub_sq_real u u₀, norm_sub_sq_real u ((2 : ℝ)⁻¹ • u₀),
    real_inner_smul_right, norm_half_smul_sq]; ring

private lemma quadObj_expand_zero_right_lt {X : Type*} [NormedAddCommGroup X] (u₀ u v : X) :
    quadObj u₀ 0 u v - (‖u₀‖ - √2) ^ 2 =
      (‖v‖ ^ 2 - (‖u‖ ^ 2 - 2)) + (‖u - u₀‖ ^ 2 - (‖u‖ - ‖u₀‖) ^ 2) +
        2 * (‖u‖ - √2) * (‖u‖ + √2 - ‖u₀‖) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [quadObj_apply, sub_zero]; linear_combination h2

private lemma norm_sub_sq_eq_abs_sub_sq_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u u₀ : X} (hu₀ : u₀ ≠ 0) :
    ‖u - u₀‖ ^ 2 = (‖u‖ - ‖u₀‖) ^ 2 ↔ u = (‖u‖ / ‖u₀‖) • u₀ := by
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hu₀_ne : ‖u₀‖ ≠ 0 := hu₀_pos.ne'
  constructor
  · intro h
    rw [norm_sub_sq_real] at h
    have hinner : ⟪u, u₀⟫_ℝ = ‖u‖ * ‖u₀‖ := by linarith
    have hdiff : ‖‖u₀‖ • u - ‖u‖ • u₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg u₀), abs_of_nonneg (norm_nonneg u), real_inner_smul_left,
        real_inner_smul_right, hinner]; ring
    have hvec : ‖u₀‖ • u = ‖u‖ • u₀ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    calc u = ‖u₀‖⁻¹ • (‖u₀‖ • u) := by rw [smul_smul, inv_mul_cancel₀ hu₀_ne, one_smul]
      _ = ‖u₀‖⁻¹ • (‖u‖ • u₀) := by rw [hvec]
      _ = (‖u‖ / ‖u₀‖) • u₀ := by rw [smul_smul, div_eq_inv_mul, mul_comm]
  · intro hu_eq
    rw [hu_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg u) hu₀_pos.le),
      div_mul_cancel₀ _ hu₀_ne, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hu₀_ne]; ring

private lemma eq_zero_of_mul_le_sq_near_zero {A C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : ∀ t : ℝ, |t| < δ → t * A ≤ C * t ^ 2) : A = 0 := by
  by_contra hA
  have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  let m : ℝ := min (δ / 2) (|A| / (2 * (C + 1)))
  have hm_pos : 0 < m := lt_min (half_pos hδ) (div_pos (abs_pos.mpr hA) (by positivity))
  let t : ℝ := m * (if 0 < A then 1 else -1)
  have ht_abs : |t| = m := by
    dsimp only [t]; rw [abs_mul, abs_of_pos hm_pos]; split_ifs <;> simp
  have ht_lt_δ : |t| < δ := by
    rw [ht_abs]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have htA : t * A = m * |A| := by
    dsimp only [t]; split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · rw [abs_of_nonpos (le_of_not_gt hpos)]; ring
  have hle := h t ht_lt_δ
  rw [htA, ← sq_abs t, ht_abs] at hle
  have hm_mul : m * (2 * (C + 1)) ≤ |A| := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hC_lt : C * m ^ 2 < m * |A| := by
    have : C * m ^ 2 ≤ (C + 1) * m * m := by nlinarith
    nlinarith [abs_pos.mpr hA]
  linarith

private lemma exists_smul_eq_of_orth_inner_eq_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u y : X} (hu : u ≠ 0)
    (horth : ∀ w : X, ⟪w, u⟫_ℝ = 0 → ⟪y, w⟫_ℝ = 0) : ∃ c : ℝ, c • u = y := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  let c : ℝ := ⟪y, u⟫_ℝ / ‖u‖ ^ 2
  let w : X := y - c • u
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    simp only [w, c, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hu2, sub_self]
  have hww : ⟪w, w⟫_ℝ = 0 := by
    rw [show ⟪w, w⟫_ℝ = ⟪y, w⟫_ℝ - c * ⟪u, w⟫_ℝ by
      dsimp only [w]; rw [inner_sub_left, real_inner_smul_left], horth w hwu, real_inner_comm, hwu]
    ring
  exact ⟨c, (sub_eq_zero.mp (inner_self_eq_zero.mp hww)).symm⟩

private lemma sqrt_diff_div_mul_le {r s q d : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hsq : s ^ 2 - r ^ 2 = q) : ((s - r) / r) * d ≤ q * |d| / (2 * r ^ 2) := by
  have hq_nonneg : 0 ≤ q := by nlinarith
  have hsr : s - r ≤ q / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [show (s - r) * (s + r) = q by linarith]
  have hdiv : (s - r) / r ≤ q / (2 * r ^ 2) := by
    have := div_le_div_of_nonneg_right hsr hr.le
    have : (q / (2 * r)) / r = q / (2 * r ^ 2) := by ring
    linarith
  calc ((s - r) / r) * d ≤ ((s - r) / r) * |d| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (sub_nonneg.mpr hrs) hr.le)
    _ ≤ (q / (2 * r ^ 2)) * |d| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
    _ = q * |d| / (2 * r ^ 2) := by ring

private lemma sqrt_one_add_quad_bound {s : ℝ} (hs : -1 < s) (c : ℝ) :
    (√(1 + s) - (1 + c)) ^ 2 - c ^ 2 ≤ (1 + 2 * |c|) * s ^ 2 - c * s := by
  have hsq : √(1 + s) ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  have hpos : 0 < √(1 + s) + 1 := by linarith [Real.sqrt_nonneg (1 + s)]
  have hid1 : √(1 + s) - 1 = s / (√(1 + s) + 1) := by rw [eq_div_iff hpos.ne']; linarith
  have hid2 : 2 + s - 2 * √(1 + s) = (√(1 + s) - 1) ^ 2 := by linarith
  have habs_sub : |√(1 + s) - 1| ≤ |s| := by
    rw [hid1, abs_div, abs_of_pos hpos]
    exact div_le_self (abs_nonneg s) (by linarith [Real.sqrt_nonneg (1 + s)])
  have hb1 : 2 + s - 2 * √(1 + s) ≤ s ^ 2 := by
    rw [hid2, ← sq_abs, ← sq_abs s]; exact sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
  have hb2 : |1 - √(1 + s) + s / 2| ≤ s ^ 2 := by
    rw [show 1 - √(1 + s) + s / 2 = (2 + s - 2 * √(1 + s)) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by rw [hid2]; exact sq_nonneg _)]
    linarith [sq_nonneg s]
  have hid : (√(1 + s) - (1 + c)) ^ 2 - c ^ 2 =
      (2 + s - 2 * √(1 + s)) + 2 * c * (1 - √(1 + s) + s / 2) - c * s := by linear_combination hsq
  have hlin : 2 * c * (1 - √(1 + s) + s / 2) ≤ 2 * |c| * s ^ 2 := by
    calc 2 * c * (1 - √(1 + s) + s / 2) ≤ |2 * c * (1 - √(1 + s) + s / 2)| := le_abs_self _
      _ = 2 * |c| * |1 - √(1 + s) + s / 2| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |c| * s ^ 2 := mul_le_mul_of_nonneg_left hb2 (by positivity)
  linarith

end Helpers

/-! ### Theorem 3.7 and Boundary Cases of Theorem 3.8 -/

section BoundaryCases

/-- **Theorem 3.7(i)**:
$P_{\tilde{C}_1}(0, v_0) = \{(u, \frac{1}{2} v_0) \mid \|u\|^2 = 2 + \frac{1}{4}\|v_0\|^2\}$. -/
theorem projSet_hyperbolaSet_one_zero_left {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (v₀ : X) :
    projSet (hyperbolaSet 1) (0, v₀) =
      {p : X × X | p.2 = (2 : ℝ)⁻¹ • v₀ ∧ ‖p.1‖ ^ 2 = 2 + ‖v₀‖ ^ 2 / 4} := by
  ext ⟨u, v⟩
  simp only [mem_projSet_iff, mem_hyperbolaSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨huv, hmin⟩
    have hu_ne : u ≠ 0 := by intro hu0; rw [hu0, norm_zero] at huv; nlinarith [sq_nonneg ‖v‖]
    have hnt : Nontrivial X := ⟨⟨u, 0, hu_ne⟩⟩
    obtain ⟨e, he⟩ := exists_unit_vector X
    let r : ℝ := √(2 + ‖v₀‖ ^ 2 / 4)
    have hr2 : ‖r • e‖ ^ 2 = 2 + ‖v₀‖ ^ 2 / 4 := norm_sqrt_smul_sq (by positivity) e he
    have hq_mem : ‖r • e‖ ^ 2 - ‖(2 : ℝ)⁻¹ • v₀‖ ^ 2 = 2 * 1 := by
      rw [hr2, norm_half_smul_sq]; ring
    have hle := hmin (r • e, (2 : ℝ)⁻¹ • v₀) hq_mem
    rw [quadObj_expand_zero_left, quadObj_expand_zero_left, hq_mem, sub_self, norm_zero] at hle
    have hv_eq : v = (2 : ℝ)⁻¹ • v₀ := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
      nlinarith [sq_nonneg ‖v - (2 : ℝ)⁻¹ • v₀‖]
    refine ⟨hv_eq, ?_⟩
    rw [hv_eq, norm_half_smul_sq] at huv; linarith
  · rintro ⟨rfl, hu2⟩
    refine ⟨by rw [norm_half_smul_sq]; linarith, ?_⟩
    rintro ⟨u', v'⟩ hq'
    rw [quadObj_expand_zero_left, quadObj_expand_zero_left, hq', sub_self, norm_zero,
      norm_half_smul_sq]
    have : 0 ≤ 2 * ‖v' - (2 : ℝ)⁻¹ • v₀‖ ^ 2 := by positivity
    linarith

/-- **Theorem 3.7(ii)(a)**: When $\|u_0\| \ge 2\sqrt{2}$,
$P_{\tilde{C}_1}(u_0, 0) = \{(\frac{1}{2} u_0, v) \mid \|v\|^2 = \frac{1}{4}\|u_0\|^2 - 2\}$. -/
theorem projSet_hyperbolaSet_one_zero_right_of_ge {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u₀ : X} (hu₀ : 2 * √2 ≤ ‖u₀‖) :
    projSet (hyperbolaSet 1) (u₀, 0) =
      {p : X × X | p.1 = (2 : ℝ)⁻¹ • u₀ ∧ ‖p.2‖ ^ 2 = ‖u₀‖ ^ 2 / 4 - 2} := by
  have hu₀_pos : 0 < ‖u₀‖ := lt_of_lt_of_le (by positivity) hu₀
  have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp hu₀_pos
  have h8 : 8 ≤ ‖u₀‖ ^ 2 := by have := Real.sq_sqrt zero_le_two; nlinarith [Real.sqrt_nonneg 2]
  ext ⟨u, v⟩
  simp only [mem_projSet_iff, mem_hyperbolaSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨huv, hmin⟩
    have hnt : Nontrivial X := ⟨⟨u₀, 0, hu₀_ne⟩⟩
    obtain ⟨e, he⟩ := exists_unit_vector X
    let r : ℝ := √(‖u₀‖ ^ 2 / 4 - 2)
    have hr2 : ‖r • e‖ ^ 2 = ‖u₀‖ ^ 2 / 4 - 2 := norm_sqrt_smul_sq (by linarith) e he
    have hq_mem : ‖(2 : ℝ)⁻¹ • u₀‖ ^ 2 - ‖r • e‖ ^ 2 = 2 * 1 := by
      rw [hr2, norm_half_smul_sq]; ring
    have hle := hmin ((2 : ℝ)⁻¹ • u₀, r • e) hq_mem
    rw [quadObj_expand_zero_right_ge, quadObj_expand_zero_right_ge, sub_self, norm_zero] at hle
    have hu_eq : u = (2 : ℝ)⁻¹ • u₀ := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
      nlinarith [sq_nonneg ‖u - (2 : ℝ)⁻¹ • u₀‖]
    refine ⟨hu_eq, ?_⟩
    rw [hu_eq, norm_half_smul_sq] at huv; linarith
  · rintro ⟨rfl, hv2⟩
    refine ⟨by rw [norm_half_smul_sq]; linarith, ?_⟩
    rintro ⟨u', v'⟩ hq'
    rw [quadObj_expand_zero_right_ge, quadObj_expand_zero_right_ge, sub_self, norm_zero,
      norm_half_smul_sq]
    have : 0 ≤ 2 * ‖u' - (2 : ℝ)⁻¹ • u₀‖ ^ 2 := by positivity
    linarith

/-- **Theorem 3.7(ii)(b)**: When $0 < \|u_0\| < 2\sqrt{2}$,
$P_{\tilde{C}_1}(u_0, 0) = \{(\sqrt{2}\,\frac{u_0}{\|u_0\|}, 0)\}$. -/
theorem projSet_hyperbolaSet_one_zero_right_of_lt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u₀ : X} (hu₀_pos : 0 < ‖u₀‖) (hu₀_lt : ‖u₀‖ < 2 * √2) :
    projSet (hyperbolaSet 1) (u₀, 0) = {((√2 / ‖u₀‖) • u₀, 0)} := by
  have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp hu₀_pos
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0_mem : ((√2 / ‖u₀‖) • u₀, (0 : X)) ∈ hyperbolaSet 1 := by
    rw [mem_hyperbolaSet_iff, norm_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hu₀_pos.le),
      div_mul_cancel₀ _ hu₀_pos.ne', h2]; ring
  have h0_val : quadObj u₀ 0 ((√2 / ‖u₀‖) • u₀) 0 = (‖u₀‖ - √2) ^ 2 := by
    rw [quadObj_apply, sub_zero, norm_zero]
    have hsub : (√2 / ‖u₀‖) • u₀ - u₀ = ((√2 - ‖u₀‖) / ‖u₀‖) • u₀ := by
      rw [sub_div, div_self hu₀_pos.ne', sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hu₀_pos,
      div_mul_cancel₀ _ hu₀_pos.ne', sq_abs]; ring
  ext ⟨u, v⟩
  simp only [mem_projSet_iff, mem_hyperbolaSet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨huv, hmin⟩
    have hle := hmin _ h0_mem
    rw [h0_val] at hle
    have hu_ge : √2 ≤ ‖u‖ := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg u), h2]; linarith [sq_nonneg ‖v‖]
    have htri : 0 ≤ ‖u - u₀‖ ^ 2 - (‖u‖ - ‖u₀‖) ^ 2 := sub_nonneg.mpr (norm_sub_norm_sq_le u u₀)
    have hdiff := quadObj_expand_zero_right_lt u₀ u v
    have hprod_nonneg : 0 ≤ 2 * (‖u‖ - √2) * (‖u‖ + √2 - ‖u₀‖) := by nlinarith
    have hprod_zero : 2 * (‖u‖ - √2) * (‖u‖ + √2 - ‖u₀‖) = 0 := by linarith
    have hu_norm : ‖u‖ = √2 := by
      have : ‖u‖ - √2 = 0 := by rcases mul_eq_zero.mp hprod_zero with h | h <;> linarith
      linarith
    have hv_zero : v = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]; rw [hu_norm, h2] at huv; linarith
    have htri_zero : ‖u - u₀‖ ^ 2 = (‖u‖ - ‖u₀‖) ^ 2 := by linarith
    exact ⟨by rw [(norm_sub_sq_eq_abs_sub_sq_iff hu₀_ne).mp htri_zero, hu_norm], hv_zero⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨h0_mem, ?_⟩
    rintro ⟨u', v'⟩ hq'
    rw [h0_val]
    have hu'_ge : √2 ≤ ‖u'‖ := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg u'), h2]; linarith [sq_nonneg ‖v'‖]
    have htri := norm_sub_norm_sq_le u' u₀
    have hprod : 0 ≤ 2 * (‖u'‖ - √2) * (‖u'‖ + √2 - ‖u₀‖) := by nlinarith
    have hdiff := quadObj_expand_zero_right_lt u₀ u' v'
    linarith

/-- **Theorem 3.8(ii)**: For $\gamma > 0$,
$P_{\tilde{C}_\gamma}(0, \tilde{v}_0) = \{(\tilde{u}, \frac{1}{2}\tilde{v}_0) \mid
\|\tilde{u}\|^2 = 2\gamma + \frac{1}{4}\|\tilde{v}_0\|^2\}$. -/
theorem projSet_hyperbolaSet_pos_zero_left {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) (v₀ : X) :
    projSet (hyperbolaSet γ) (0, v₀) =
      {p : X × X | p.2 = (2 : ℝ)⁻¹ • v₀ ∧ ‖p.1‖ ^ 2 = 2 * γ + ‖v₀‖ ^ 2 / 4} := by
  have hs_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hs_ne : √γ ≠ 0 := hs_pos.ne'
  have hs2 : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
  rw [projSet_hyperbolaSet_eq_smul hγ (0, v₀), smul_zero, projSet_hyperbolaSet_one_zero_left]
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u', v'⟩, ⟨hv', hu'⟩, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hv', smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hs_ne, one_mul]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs2, hu',
        norm_inv_sqrt_smul_sq hγ]; field_simp [hγ.ne']
  · rintro ⟨rfl, hu2⟩
    refine ⟨((√γ)⁻¹ • u, (2 : ℝ)⁻¹ • ((√γ)⁻¹ • v₀)), ⟨rfl, ?_⟩, ?_, ?_⟩
    · rw [norm_inv_sqrt_smul_sq hγ, norm_inv_sqrt_smul_sq hγ, hu2]; field_simp [hγ.ne']
    · rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    · rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hs_ne, one_mul]

/-- **Theorem 3.8(iii)(a)**: For $\gamma > 0$ and
$\|\tilde{u}_0\| \ge 2\sqrt{2\gamma}$,
$P_{\tilde{C}_\gamma}(\tilde{u}_0, 0) = \{(\frac{1}{2}\tilde{u}_0, \tilde{v}) \mid
\|\tilde{v}\|^2 = \frac{1}{4}\|\tilde{u}_0\|^2 - 2\gamma\}$. -/
theorem projSet_hyperbolaSet_pos_zero_right_of_ge {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) {u₀ : X} (hu₀ : 2 * √(2 * γ) ≤ ‖u₀‖) :
    projSet (hyperbolaSet γ) (u₀, 0) =
      {p : X × X | p.1 = (2 : ℝ)⁻¹ • u₀ ∧ ‖p.2‖ ^ 2 = ‖u₀‖ ^ 2 / 4 - 2 * γ} := by
  have hs_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hs_ne : √γ ≠ 0 := hs_pos.ne'
  have hs2 : √γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hge' : 2 * √2 ≤ ‖(√γ)⁻¹ • u₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), ← div_eq_inv_mul,
      le_div_iff₀ hs_pos, mul_assoc, ← Real.sqrt_mul zero_le_two γ]
    exact hu₀
  rw [projSet_hyperbolaSet_eq_smul hγ (u₀, 0), smul_zero,
    projSet_hyperbolaSet_one_zero_right_of_ge hge']
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hu', smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hs_ne, one_mul]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs2, hv',
        norm_inv_sqrt_smul_sq hγ]; field_simp [hγ.ne']
  · rintro ⟨rfl, hv2⟩
    refine ⟨((2 : ℝ)⁻¹ • ((√γ)⁻¹ • u₀), (√γ)⁻¹ • v), ⟨rfl, ?_⟩, ?_, ?_⟩
    · rw [norm_inv_sqrt_smul_sq hγ, norm_inv_sqrt_smul_sq hγ, hv2]; field_simp [hγ.ne']
    · rw [smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hs_ne, one_mul]
    · rw [smul_smul, mul_inv_cancel₀ hs_ne, one_smul]

/-- **Theorem 3.8(iii)(b)**: For $\gamma > 0$ and
$0 < \|\tilde{u}_0\| < 2\sqrt{2\gamma}$,
$P_{\tilde{C}_\gamma}(\tilde{u}_0, 0) =
\{(\sqrt{2\gamma}\,\frac{\tilde{u}_0}{\|\tilde{u}_0\|}, 0)\}$. -/
theorem projSet_hyperbolaSet_pos_zero_right_of_lt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) {u₀ : X}
    (hu₀_pos : 0 < ‖u₀‖) (hu₀_lt : ‖u₀‖ < 2 * √(2 * γ)) :
    projSet (hyperbolaSet γ) (u₀, 0) = {((√(2 * γ) / ‖u₀‖) • u₀, 0)} := by
  have hs_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hs_ne : √γ ≠ 0 := hs_pos.ne'
  have hnorm' : ‖(√γ)⁻¹ • u₀‖ = (√γ)⁻¹ * ‖u₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
  have hpos' : 0 < ‖(√γ)⁻¹ • u₀‖ := by rw [hnorm']; exact mul_pos (inv_pos.mpr hs_pos) hu₀_pos
  have hlt' : ‖(√γ)⁻¹ • u₀‖ < 2 * √2 := by
    rw [hnorm', ← div_eq_inv_mul, div_lt_iff₀ hs_pos, mul_assoc, ← Real.sqrt_mul zero_le_two γ]
    exact hu₀_lt
  rw [projSet_hyperbolaSet_eq_smul hγ (u₀, 0), smul_zero,
    projSet_hyperbolaSet_one_zero_right_of_lt hpos' hlt', Set.image_singleton]
  simp only [smul_zero, hnorm']
  rw [smul_smul, smul_smul]
  refine congrArg (fun a : ℝ ↦ ({(a • u₀, (0 : X))} : Set (X × X))) ?_
  have hmul : √2 * √γ = √(2 * γ) := (Real.sqrt_mul zero_le_two γ).symm
  field_simp [hs_ne, hu₀_pos.ne']
  linarith

end BoundaryCases

/-! ### Proposition 3.3: Existence of Projections onto Hyperbolas -/

section Existence

private lemma nonempty_projSet_hyperbolaSet_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) {u₀ v₀ : X} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) :
    (projSet (hyperbolaSet γ) (u₀, v₀)).Nonempty := by
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let S₂ : Set (ℝ × ℝ) :=
    {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 ^ 2 * ‖u₀‖ ^ 2 - z.2 ^ 2 * ‖v₀‖ ^ 2 = 2 * γ}
  let g : ℝ × ℝ → ℝ := fun z ↦ (1 - z.1) ^ 2 * ‖u₀‖ ^ 2 + (1 - z.2) ^ 2 * ‖v₀‖ ^ 2
  let z₀ : ℝ × ℝ := (√(2 * γ) / ‖u₀‖, 0)
  have hz₀_mem : z₀ ∈ S₂ := by
    refine ⟨div_nonneg (Real.sqrt_nonneg _) hu₀_pos.le, le_rfl, ?_⟩
    dsimp only [z₀]
    rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (pow_ne_zero 2 hu₀_pos.ne')]; ring
  have hS₂_closed : IsClosed S₂ :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq (by continuity) continuous_const))
  let R : ℝ := √(2 * γ) / ‖u₀‖ + √(g z₀) / ‖u₀‖ + √(g z₀) / ‖v₀‖ + 2
  let K : Set (ℝ × ℝ) := S₂ ∩ Metric.closedBall (0 : ℝ × ℝ) R
  have hz₀_K : z₀ ∈ K := by
    refine ⟨hz₀_mem, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have : 0 ≤ √(g z₀) / ‖u₀‖ := div_nonneg (Real.sqrt_nonneg _) hu₀_pos.le
    have : 0 ≤ √(g z₀) / ‖v₀‖ := div_nonneg (Real.sqrt_nonneg _) hv₀_pos.le
    refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg hz₀_mem.1]; dsimp only [z₀, R]; linarith
    · simp only [z₀, norm_zero]; dsimp only [R]; positivity
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℝ × ℝ) R).inter_left hS₂_closed
  obtain ⟨z, hzK, hz_min⟩ :=
    hK_compact.exists_isMinOn ⟨z₀, hz₀_K⟩ (by continuity : Continuous g).continuousOn
  have hz_global : ∀ w ∈ S₂, g z ≤ g w := by
    intro w hw
    by_cases hwK : w ∈ K
    · exact hz_min hwK
    · have hw_ball : R < ‖w‖ := by
        rw [← dist_zero_right, ← not_le, ← Metric.mem_closedBall]
        exact fun hb ↦ hwK ⟨hw, hb⟩
      have hgz_le : g z ≤ g z₀ := hz_min hz₀_K
      have hgt : g z₀ < g w := by
        by_contra hle
        push Not at hle
        have h1 : |1 - w.1| ≤ √(g z₀) / ‖u₀‖ := by
          rw [le_div_iff₀ hu₀_pos, ← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _),
            Real.sq_sqrt (by positivity), mul_pow, sq_abs]
          have : 0 ≤ (1 - w.2) ^ 2 * ‖v₀‖ ^ 2 := by positivity
          dsimp only [g] at hle; linarith
        have h2 : |1 - w.2| ≤ √(g z₀) / ‖v₀‖ := by
          rw [le_div_iff₀ hv₀_pos, ← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _),
            Real.sq_sqrt (by positivity), mul_pow, sq_abs]
          have : 0 ≤ (1 - w.1) ^ 2 * ‖u₀‖ ^ 2 := by positivity
          dsimp only [g] at hle; linarith
        have habs : ∀ x : ℝ, |x| ≤ |1 - x| + 1 := fun x ↦ by
          have := abs_sub_abs_le_abs_sub x 1; rw [abs_one, abs_sub_comm] at this; linarith
        have : 0 ≤ √(2 * γ) / ‖u₀‖ := div_nonneg (Real.sqrt_nonneg _) hu₀_pos.le
        have : 0 ≤ √(g z₀) / ‖u₀‖ := div_nonneg (Real.sqrt_nonneg _) hu₀_pos.le
        have : 0 ≤ √(g z₀) / ‖v₀‖ := div_nonneg (Real.sqrt_nonneg _) hv₀_pos.le
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hw_ball
        have := habs w.1; have := habs w.2; dsimp only [R] at hw_ball
        rcases hw_ball with hlt1 | hlt2 <;> linarith
      linarith
  refine ⟨(z.1 • u₀, z.2 • v₀), mem_projSet_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_hyperbolaSet_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hzK.1.1, abs_of_nonneg hzK.1.2.1, mul_pow, mul_pow]
    exact hzK.1.2.2
  · rintro ⟨u, v⟩ hq
    rw [mem_hyperbolaSet_iff] at hq
    let w : ℝ × ℝ := (‖u‖ / ‖u₀‖, ‖v‖ / ‖v₀‖)
    have hwS : w ∈ S₂ := by
      refine ⟨div_nonneg (norm_nonneg u) hu₀_pos.le, div_nonneg (norm_nonneg v) hv₀_pos.le, ?_⟩
      dsimp only [w]
      rw [div_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hu₀_pos.ne'),
        div_mul_cancel₀ _ (pow_ne_zero 2 hv₀_pos.ne')]
      exact hq
    have hp_val : quadObj u₀ v₀ (z.1 • u₀) (z.2 • v₀) = g z := by
      rw [quadObj_apply]
      have hsub1 : z.1 • u₀ - u₀ = (z.1 - 1) • u₀ := by module
      have hsub2 : z.2 • v₀ - v₀ = (z.2 - 1) • v₀ := by module
      rw [hsub1, hsub2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]; dsimp only [g]; ring
    have hgw_le : g w ≤ quadObj u₀ v₀ u v := by
      have h1 : (1 - w.1) * ‖u₀‖ = ‖u₀‖ - ‖u‖ := by
        dsimp only [w]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hu₀_pos.ne']
      have h2 : (1 - w.2) * ‖v₀‖ = ‖v₀‖ - ‖v‖ := by
        dsimp only [w]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hv₀_pos.ne']
      have hcs1 : ⟪u, u₀⟫_ℝ ≤ ‖u‖ * ‖u₀‖ := real_inner_le_norm u u₀
      have hcs2 : ⟪v, v₀⟫_ℝ ≤ ‖v‖ * ‖v₀‖ := real_inner_le_norm v v₀
      dsimp only [g]
      rw [← mul_pow, ← mul_pow, h1, h2, quadObj_apply, norm_sub_sq_real u u₀,
        norm_sub_sq_real v v₀]; linarith
    linarith [hz_global w hwS]

/-- **Proposition 3.3**: For every $\gamma > 0$ and every
$(\tilde{u}_0, \tilde{v}_0) \in X \times X$ in a nontrivial real inner product space $X$,
the hyperbola projection set $P_{\tilde{C}_\gamma}(\tilde{u}_0, \tilde{v}_0)$ is nonempty. -/
theorem nonempty_projSet_hyperbolaSet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Nontrivial X] {γ : ℝ} (hγ : 0 < γ) (p₀ : X × X) :
    (projSet (hyperbolaSet γ) p₀).Nonempty := by
  rcases p₀ with ⟨u₀, v₀⟩
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    obtain ⟨e, he⟩ := exists_unit_vector X
    rw [projSet_hyperbolaSet_pos_zero_left hγ]
    exact ⟨(√(2 * γ + ‖v₀‖ ^ 2 / 4) • e, (2 : ℝ)⁻¹ • v₀),
      rfl, norm_sqrt_smul_sq (by positivity) e he⟩
  · by_cases hv₀ : v₀ = 0
    · subst hv₀
      by_cases hge : 2 * √(2 * γ) ≤ ‖u₀‖
      · obtain ⟨e, he⟩ := exists_unit_vector X
        have h8γ : 8 * γ ≤ ‖u₀‖ ^ 2 := by
          have := Real.sq_sqrt (show 0 ≤ 2 * γ by positivity)
          nlinarith [Real.sqrt_nonneg (2 * γ)]
        rw [projSet_hyperbolaSet_pos_zero_right_of_ge hγ hge]
        exact ⟨((2 : ℝ)⁻¹ • u₀, √(‖u₀‖ ^ 2 / 4 - 2 * γ) • e),
          rfl, norm_sqrt_smul_sq (by linarith) e he⟩
      · push Not at hge
        rw [projSet_hyperbolaSet_pos_zero_right_of_lt hγ (norm_pos_iff.mpr hu₀) hge]
        exact Set.singleton_nonempty _
    · exact nonempty_projSet_hyperbolaSet_of_ne_zero hγ hu₀ hv₀

end Existence

/-! ### KKT Optimality System `(15)-(17)` for $(\tilde{P}_1)$ -/

section KKT

private lemma orth_u_of_mem_projSet_hyperbolaSet_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u₀ v₀ u v : X}
    (hopt : (u, v) ∈ projSet (hyperbolaSet 1) (u₀, v₀))
    {w : X} (hw : ⟪w, u⟫_ℝ = 0) : ⟪u - u₀, w⟫_ℝ = 0 := by
  rw [mem_projSet_iff, mem_hyperbolaSet_iff] at hopt
  obtain ⟨huv, hmin⟩ := hopt
  set r : ℝ := ‖u‖
  have hr2 : r ^ 2 = 2 + ‖v‖ ^ 2 := by linarith
  have hr_pos : 0 < r := by
    have : 0 < r ^ 2 := by linarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg u]
  have hwu' : ⟪u, w⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hbound : ∀ t : ℝ, t * ⟪w, u₀⟫_ℝ ≤
      (‖w‖ ^ 2 * |⟪u, u₀⟫_ℝ| / (2 * r ^ 2)) * t ^ 2 := by
    intro t
    let s : ℝ := ‖u + t • w‖
    have hs2 : s ^ 2 = r ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
      dsimp only [s, r]
      rw [norm_add_sq_real, real_inner_smul_right, hwu', norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring
    have hs_ge : r ≤ s := by
      rw [← sq_le_sq₀ hr_pos.le (norm_nonneg _), hs2]
      have : 0 ≤ t ^ 2 * ‖w‖ ^ 2 := by positivity
      linarith
    have hs_pos : 0 < s := hr_pos.trans_le hs_ge
    let ut : X := (r / s) • (u + t • w)
    have hut_norm : ‖ut‖ = r := by
      dsimp only [ut]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hs_pos),
        div_mul_cancel₀ _ hs_pos.ne']
    have hle := hmin (ut, v) (by rw [mem_hyperbolaSet_iff, hut_norm]; linarith)
    rw [quadObj_apply, quadObj_apply, norm_sub_sq_real u u₀, norm_sub_sq_real ut u₀,
      hut_norm] at hle
    have hut_inner : ⟪ut, u₀⟫_ℝ = (r / s) * (⟪u, u₀⟫_ℝ + t * ⟪w, u₀⟫_ℝ) := by
      dsimp only [ut]; rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
    have hinner_le : (r / s) * (⟪u, u₀⟫_ℝ + t * ⟪w, u₀⟫_ℝ) ≤ ⟪u, u₀⟫_ℝ := by linarith
    have hmul : ⟪u, u₀⟫_ℝ + t * ⟪w, u₀⟫_ℝ ≤ (s / r) * ⟪u, u₀⟫_ℝ := by
      have h1 := mul_le_mul_of_nonneg_left hinner_le (div_pos hs_pos hr_pos).le
      have hcancel : (s / r) * ((r / s) * (⟪u, u₀⟫_ℝ + t * ⟪w, u₀⟫_ℝ)) =
          ⟪u, u₀⟫_ℝ + t * ⟪w, u₀⟫_ℝ := by field_simp [hs_pos.ne', hr_pos.ne']
      linarith
    have hdiff : (s / r) * ⟪u, u₀⟫_ℝ - ⟪u, u₀⟫_ℝ = ((s - r) / r) * ⟪u, u₀⟫_ℝ := by
      field_simp [hr_pos.ne']
    have hbd := sqrt_diff_div_mul_le hr_pos hs_ge (d := ⟪u, u₀⟫_ℝ)
      (by linarith : s ^ 2 - r ^ 2 = t ^ 2 * ‖w‖ ^ 2)
    have hrw : t ^ 2 * ‖w‖ ^ 2 * |⟪u, u₀⟫_ℝ| / (2 * r ^ 2) =
        (‖w‖ ^ 2 * |⟪u, u₀⟫_ℝ| / (2 * r ^ 2)) * t ^ 2 := by ring
    linarith
  have hwu₀ : ⟪w, u₀⟫_ℝ = 0 :=
    eq_zero_of_mul_le_sq_near_zero (by positivity) zero_lt_one (fun t _ ↦ hbound t)
  rw [inner_sub_left, hwu', real_inner_comm, hwu₀, sub_zero]

private lemma orth_v_of_mem_projSet_hyperbolaSet_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u₀ v₀ u v : X}
    (hopt : (u, v) ∈ projSet (hyperbolaSet 1) (u₀, v₀))
    {z : X} (hz : ⟪z, v⟫_ℝ = 0) : ⟪v - v₀, z⟫_ℝ = 0 := by
  rw [mem_projSet_iff, mem_hyperbolaSet_iff] at hopt
  obtain ⟨huv, hmin⟩ := hopt
  set r : ℝ := ‖u‖
  have hr2 : r ^ 2 = 2 + ‖v‖ ^ 2 := by linarith
  have hr_pos : 0 < r := by
    have : 0 < r ^ 2 := by linarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg u]
  have hzv' : ⟪v, z⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hbound : ∀ t : ℝ, t * ⟪z, v₀⟫_ℝ ≤
      (‖z‖ ^ 2 + ‖z‖ ^ 2 * |⟪u, u₀⟫_ℝ| / (2 * r ^ 2)) * t ^ 2 := by
    intro t
    let vt : X := v + t • z
    have hvt2 : ‖vt‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 * ‖z‖ ^ 2 := by
      dsimp only [vt]
      rw [norm_add_sq_real, real_inner_smul_right, hzv', norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]; ring
    set rt : ℝ := √(2 + ‖vt‖ ^ 2)
    have hrt2 : rt ^ 2 = 2 + ‖vt‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hrt_ge : r ≤ rt := by
      rw [← sq_le_sq₀ hr_pos.le (Real.sqrt_nonneg _), hrt2, hvt2, hr2]
      have : 0 ≤ t ^ 2 * ‖z‖ ^ 2 := by positivity
      linarith
    have hrt_pos : 0 < rt := hr_pos.trans_le hrt_ge
    let ut : X := (rt / r) • u
    have hut_norm : ‖ut‖ = rt := by
      dsimp only [ut]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hrt_pos hr_pos),
        div_mul_cancel₀ _ hr_pos.ne']
    have hle := hmin (ut, vt) (by rw [mem_hyperbolaSet_iff, hut_norm, hrt2]; ring)
    rw [quadObj_apply, quadObj_apply, norm_sub_sq_real u u₀, norm_sub_sq_real ut u₀,
      norm_sub_sq_real v v₀, norm_sub_sq_real vt v₀, hut_norm, hrt2, hvt2, hr2] at hle
    have hut_inner : ⟪ut, u₀⟫_ℝ = (rt / r) * ⟪u, u₀⟫_ℝ := by
      dsimp only [ut]; rw [real_inner_smul_left]
    have hvt_inner : ⟪vt, v₀⟫_ℝ = ⟪v, v₀⟫_ℝ + t * ⟪z, v₀⟫_ℝ := by
      dsimp only [vt]; rw [inner_add_left, real_inner_smul_left]
    rw [hut_inner, hvt_inner] at hle
    have hdiff2 : 2 * (rt / r * ⟪u, u₀⟫_ℝ) - 2 * ⟪u, u₀⟫_ℝ =
        2 * (((rt - r) / r) * ⟪u, u₀⟫_ℝ) := by field_simp [hr_pos.ne']
    have hbd := sqrt_diff_div_mul_le hr_pos hrt_ge (d := -⟪u, u₀⟫_ℝ)
      (by linarith : rt ^ 2 - r ^ 2 = t ^ 2 * ‖z‖ ^ 2)
    have hcomb : 2 * (t * ⟪z, v₀⟫_ℝ) ≤
        2 * (t ^ 2 * ‖z‖ ^ 2) + 2 * (t ^ 2 * ‖z‖ ^ 2 * |⟪u, u₀⟫_ℝ| / (2 * r ^ 2)) := by
      rw [abs_neg] at hbd; linear_combination hle - hdiff2 + 2 * hbd
    have hrhs : 2 * (t ^ 2 * ‖z‖ ^ 2) + 2 * (t ^ 2 * ‖z‖ ^ 2 * |⟪u, u₀⟫_ℝ| / (2 * r ^ 2)) =
        2 * ((‖z‖ ^ 2 + ‖z‖ ^ 2 * |⟪u, u₀⟫_ℝ| / (2 * r ^ 2)) * t ^ 2) := by ring
    linarith
  have hzv₀ : ⟪z, v₀⟫_ℝ = 0 :=
    eq_zero_of_mul_le_sq_near_zero (by positivity) zero_lt_one (fun t _ ↦ hbound t)
  rw [inner_sub_left, hzv', real_inner_comm, hzv₀, sub_zero]

/-- **KKT System `(15)-(17)` for $(\tilde{P}_1)$**: Every optimal solution $(u, v) \in
P_{\tilde{C}_1}(u_0, v_0)$ admits a Lagrange multiplier $\lambda \in \mathbb{R}$ satisfying
$(1 + \lambda) u = u_0$, $(1 - \lambda) v = v_0$, and $\|u\|^2 - \|v\|^2 = 2$. -/
theorem exists_kkt_of_mem_projSet_hyperbolaSet_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u₀ v₀ u v : X}
    (hopt : (u, v) ∈ projSet (hyperbolaSet 1) (u₀, v₀)) :
    ∃ lam : ℝ, (1 + lam) • u = u₀ ∧ (1 - lam) • v = v₀ ∧ ‖u‖ ^ 2 - ‖v‖ ^ 2 = 2 := by
  have hopt' := hopt
  rw [mem_projSet_iff, mem_hyperbolaSet_iff] at hopt'
  obtain ⟨huv, hmin⟩ := hopt'
  have hu_ne : u ≠ 0 := by intro hu0; rw [hu0, norm_zero] at huv; nlinarith [sq_nonneg ‖v‖]
  obtain ⟨c₁, hc₁⟩ := exists_smul_eq_of_orth_inner_eq_zero hu_ne
    (fun w hw ↦ orth_u_of_mem_projSet_hyperbolaSet_one hopt hw)
  let lam : ℝ := -c₁
  have h1 : (1 + lam) • u = u₀ := by
    have : (1 + lam) • u = u - c₁ • u := by dsimp only [lam]; module
    rw [this, hc₁, sub_sub_cancel]
  by_cases hv : v = 0
  · subst hv
    have hv₀ : v₀ = 0 := by
      have hz : ⟪(0 : X) - v₀, v₀⟫_ℝ = 0 :=
        orth_v_of_mem_projSet_hyperbolaSet_one hopt (inner_zero_right v₀)
      rw [zero_sub, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at hz
      exact hz
    exact ⟨lam, h1, by simp [hv₀], by linarith⟩
  · obtain ⟨c₂, hc₂⟩ := exists_smul_eq_of_orth_inner_eq_zero hv
      (fun z hz ↦ orth_v_of_mem_projSet_hyperbolaSet_one hopt hz)
    have h2μ : (1 - c₂) • v = v₀ := by
      have : (1 - c₂) • v = v - c₂ • v := by module
      rw [this, hc₂, sub_sub_cancel]
    set a : ℝ := ‖u‖ ^ 2
    set b : ℝ := ‖v‖ ^ 2
    have ha_pos : 0 < a := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_ne)
    have hb_pos : 0 < b := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
    let δ : ℝ := b / (2 * a)
    have hδ_pos : 0 < δ := div_pos hb_pos (by positivity)
    let C : ℝ := (1 + 2 * |lam|) * a + (1 + 2 * |c₂|) * (a ^ 2 / b)
    have hscale : ∀ t : ℝ, |t| < δ → t * ((lam - c₂) * a) ≤ C * t ^ 2 := by
      intro t ht
      have ht_bounds := abs_lt.mp ht
      have h1t : -1 < t := by
        have hδ1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
        linarith [ht_bounds.1]
      let s₂ : ℝ := (a / b) * t
      have h1s₂ : -1 < s₂ := by
        dsimp only [s₂, δ] at *
        have hprod_lt : -(b / (2 * a)) * (a / b) < t * (a / b) :=
          mul_lt_mul_of_pos_right ht_bounds.1 (div_pos ha_pos hb_pos)
        have hhalf : -(b / (2 * a)) * (a / b) = -1 / 2 := by field_simp [ha_pos.ne', hb_pos.ne']
        linarith
      let ut : X := √(1 + t) • u
      let vt : X := √(1 + s₂) • v
      have hut2 : ‖ut‖ ^ 2 = (1 + t) * a := by
        dsimp only [ut, a]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by linarith)]
      have hvt2 : ‖vt‖ ^ 2 = (1 + s₂) * b := by
        dsimp only [vt, b]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (by linarith)]
      have hmem : (ut, vt) ∈ hyperbolaSet 1 := by
        rw [mem_hyperbolaSet_iff, hut2, hvt2]; dsimp only [s₂]
        have : (1 + a / b * t) * b = b + a * t := by field_simp [hb_pos.ne']
        linarith
      have hle := hmin (ut, vt) hmem
      have hu_sub : u - u₀ = (-lam) • u := by rw [← h1]; module
      have hv_sub : v - v₀ = c₂ • v := by rw [← h2μ]; module
      have hut_sub : ut - u₀ = (√(1 + t) - (1 + lam)) • u := by rw [← h1]; dsimp only [ut]; module
      have hvt_sub : vt - v₀ = (√(1 + s₂) - (1 - c₂)) • v := by rw [← h2μ]; dsimp only [vt]; module
      rw [quadObj_apply, quadObj_apply, hu_sub, hv_sub, hut_sub, hvt_sub, norm_smul, norm_smul,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs] at hle
      change (-lam) ^ 2 * a + c₂ ^ 2 * b ≤
        (√(1 + t) - (1 + lam)) ^ 2 * a + (√(1 + s₂) - (1 - c₂)) ^ 2 * b at hle
      have hquad_u : ((√(1 + t) - (1 + lam)) ^ 2 - (-lam) ^ 2) * a ≤
          (1 + 2 * |lam|) * a * t ^ 2 - lam * a * t := by
        rw [neg_sq]
        calc ((√(1 + t) - (1 + lam)) ^ 2 - lam ^ 2) * a
            ≤ ((1 + 2 * |lam|) * t ^ 2 - lam * t) * a :=
              mul_le_mul_of_nonneg_right (sqrt_one_add_quad_bound h1t lam) ha_pos.le
          _ = (1 + 2 * |lam|) * a * t ^ 2 - lam * a * t := by ring
      have hquad_v : ((√(1 + s₂) - (1 - c₂)) ^ 2 - c₂ ^ 2) * b ≤
          (1 + 2 * |c₂|) * (a ^ 2 / b) * t ^ 2 + c₂ * a * t := by
        have hb_eq : (√(1 + s₂) - (1 + (-c₂))) ^ 2 - (-c₂) ^ 2 =
            (√(1 + s₂) - (1 - c₂)) ^ 2 - c₂ ^ 2 := by ring
        have hmul_b : ((1 + 2 * |-c₂|) * s₂ ^ 2 - (-c₂) * s₂) * b =
            (1 + 2 * |c₂|) * (a ^ 2 / b) * t ^ 2 + c₂ * a * t := by
          rw [abs_neg]; dsimp only [s₂]; field_simp [hb_pos.ne']; ring
        calc ((√(1 + s₂) - (1 - c₂)) ^ 2 - c₂ ^ 2) * b
            ≤ ((1 + 2 * |-c₂|) * s₂ ^ 2 - (-c₂) * s₂) * b :=
              mul_le_mul_of_nonneg_right (hb_eq ▸ sqrt_one_add_quad_bound h1s₂ (-c₂)) hb_pos.le
          _ = (1 + 2 * |c₂|) * (a ^ 2 / b) * t ^ 2 + c₂ * a * t := hmul_b
      dsimp only [C]; linarith
    have heq0 : (lam - c₂) * a = 0 := eq_zero_of_mul_le_sq_near_zero (by positivity) hδ_pos hscale
    have hlam_c₂ : lam = c₂ := sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_right ha_pos.ne')
    exact ⟨lam, h1, hlam_c₂ ▸ h2μ, by linarith⟩

end KKT

/-! ### Lemma 3.4, Proposition 3.5, Theorem 3.6, and Theorem 3.8(i) -/

section MainTheorems

/-- **Lemma 3.4**: If $u_0 \neq 0$, $v_0 \neq 0$, and $(u, v, \lambda)$
satisfies the KKT system `(15)-(17)` at a minimizer $(u, v) \in P_{\tilde{C}_1}(u_0, v_0)$, then
$|\lambda| < 1$. -/
theorem abs_lt_one_of_kkt_of_mem_projSet_hyperbolaSet_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u₀ v₀ u v : X} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hopt : (u, v) ∈ projSet (hyperbolaSet 1) (u₀, v₀)) {lam : ℝ}
    (h1 : (1 + lam) • u = u₀) (h2 : (1 - lam) • v = v₀) :
    |lam| < 1 := by
  rw [mem_projSet_iff, mem_hyperbolaSet_iff] at hopt
  obtain ⟨huv, hmin⟩ := hopt
  have hle_u := hmin (-u, v) (by rw [mem_hyperbolaSet_iff, norm_neg]; exact huv)
  have hle_v := hmin (u, -v) (by rw [mem_hyperbolaSet_iff, norm_neg]; exact huv)
  rw [quadObj_apply, quadObj_apply] at hle_u hle_v
  have hu_inner : 0 ≤ ⟪u, u₀⟫_ℝ := by
    have hsub : -u - u₀ = -(u + u₀) := by abel
    rw [hsub, norm_neg, norm_sub_sq_real u u₀, norm_add_sq_real u u₀] at hle_u; linarith
  have hv_inner : 0 ≤ ⟪v, v₀⟫_ℝ := by
    have hsub : -v - v₀ = -(v + v₀) := by abel
    rw [hsub, norm_neg, norm_sub_sq_real v v₀, norm_add_sq_real v v₀] at hle_v; linarith
  have hu₀_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀)
  have hv₀_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₀)
  have hu_id : ‖u₀‖ ^ 2 = (1 + lam) * ⟪u, u₀⟫_ℝ := by
    calc ‖u₀‖ ^ 2 = ⟪u₀, u₀⟫_ℝ := (real_inner_self_eq_norm_sq u₀).symm
      _ = ⟪(1 + lam) • u, u₀⟫_ℝ := by rw [h1]
      _ = (1 + lam) * ⟪u, u₀⟫_ℝ := real_inner_smul_left _ _ _
  have hv_id : ‖v₀‖ ^ 2 = (1 - lam) * ⟪v, v₀⟫_ℝ := by
    calc ‖v₀‖ ^ 2 = ⟪v₀, v₀⟫_ℝ := (real_inner_self_eq_norm_sq v₀).symm
      _ = ⟪(1 - lam) • v, v₀⟫_ℝ := by rw [h2]
      _ = (1 - lam) * ⟪v, v₀⟫_ℝ := real_inner_smul_left _ _ _
  have h1p : 0 < 1 + lam := by by_contra hle; push Not at hle; nlinarith
  have h1m : 0 < 1 - lam := by by_contra hle; push Not at hle; nlinarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Proposition 3.5**: For $u_0 \neq 0, v_0 \neq 0$, any optimal KKT
triple $(u, v, \lambda)$ for $(\tilde{P}_1)$ satisfies $u = \frac{u_0}{1+\lambda}$,
$v = \frac{v_0}{1-\lambda}$, $(1-\lambda)^2\|u_0\|^2 - (1+\lambda)^2\|v_0\|^2 = 2(1-\lambda^2)^2$,
$f_1(u, v) = \lambda^2(\|u_0\|^2/(1+\lambda)^2 + \|v_0\|^2/(1-\lambda)^2)$, and $\lambda$ is the
unique root in $(-1, 1)$ of $H(\lambda) = 0$. -/
theorem kkt_formulas_of_mem_projSet_hyperbolaSet_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u₀ v₀ u v : X} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hopt : (u, v) ∈ projSet (hyperbolaSet 1) (u₀, v₀)) {lam : ℝ}
    (h1 : (1 + lam) • u = u₀) (h2 : (1 - lam) • v = v₀) :
    u = (1 + lam)⁻¹ • u₀ ∧ v = (1 - lam)⁻¹ • v₀ ∧
    (1 - lam) ^ 2 * ‖u₀‖ ^ 2 - (1 + lam) ^ 2 * ‖v₀‖ ^ 2 = 2 * (1 - lam ^ 2) ^ 2 ∧
    quadObj u₀ v₀ u v = lam ^ 2 * (‖u₀‖ ^ 2 / (1 + lam) ^ 2 + ‖v₀‖ ^ 2 / (1 - lam) ^ 2) ∧
    lam ∈ Set.Ioo (-1) 1 ∧
    secularFun (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) 1 lam = 0 ∧
    lam = secularRoot (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) 1 := by
  have hlam_ioo : lam ∈ Set.Ioo (-1) 1 :=
    abs_lt.mp (abs_lt_one_of_kkt_of_mem_projSet_hyperbolaSet_one hu₀ hv₀ hopt h1 h2)
  have h1p : 1 + lam ≠ 0 := by linarith [hlam_ioo.1]
  have h1m : 1 - lam ≠ 0 := by linarith [hlam_ioo.2]
  have hu_eq : u = (1 + lam)⁻¹ • u₀ := by rw [← h1, smul_smul, inv_mul_cancel₀ h1p, one_smul]
  have hv_eq : v = (1 - lam)⁻¹ • v₀ := by rw [← h2, smul_smul, inv_mul_cancel₀ h1m, one_smul]
  rw [mem_projSet_iff, mem_hyperbolaSet_iff] at hopt
  have hhyp := hopt.1
  rw [hu_eq, hv_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, inv_pow, inv_pow] at hhyp
  have hquartic : (1 - lam) ^ 2 * ‖u₀‖ ^ 2 - (1 + lam) ^ 2 * ‖v₀‖ ^ 2 = 2 * (1 - lam ^ 2) ^ 2 := by
    have h1p2 : (1 + lam) ^ 2 ≠ 0 := pow_ne_zero 2 h1p
    have h1m2 : (1 - lam) ^ 2 ≠ 0 := pow_ne_zero 2 h1m
    have hmul := congrArg (fun x ↦ x * ((1 + lam) ^ 2 * (1 - lam) ^ 2)) hhyp
    have hlhs : ((1 + lam) ^ 2)⁻¹ * ‖u₀‖ ^ 2 - ((1 - lam) ^ 2)⁻¹ * ‖v₀‖ ^ 2 =
        ((1 - lam) ^ 2 * ‖u₀‖ ^ 2 - (1 + lam) ^ 2 * ‖v₀‖ ^ 2) /
          ((1 + lam) ^ 2 * (1 - lam) ^ 2) := by field_simp [h1p2, h1m2]
    rw [hlhs, div_mul_cancel₀ _ (mul_ne_zero h1p2 h1m2)] at hmul
    linarith [show 2 * 1 * ((1 + lam) ^ 2 * (1 - lam) ^ 2) = 2 * (1 - lam ^ 2) ^ 2 by ring]
  have hobj : quadObj u₀ v₀ u v =
      lam ^ 2 * (‖u₀‖ ^ 2 / (1 + lam) ^ 2 + ‖v₀‖ ^ 2 / (1 - lam) ^ 2) := by
    rw [quadObj_apply, hu_eq, hv_eq]
    have hsub1 : (1 + lam)⁻¹ • u₀ - u₀ = (-lam / (1 + lam)) • u₀ := by
      calc (1 + lam)⁻¹ • u₀ - u₀ = ((1 + lam)⁻¹ - 1) • u₀ := by rw [sub_smul, one_smul]
        _ = (-lam / (1 + lam)) • u₀ := by congr 1; field_simp [h1p]; ring
    have hsub2 : (1 - lam)⁻¹ • v₀ - v₀ = (lam / (1 - lam)) • v₀ := by
      calc (1 - lam)⁻¹ • v₀ - v₀ = ((1 - lam)⁻¹ - 1) • v₀ := by rw [sub_smul, one_smul]
        _ = (lam / (1 - lam)) • v₀ := by congr 1; field_simp [h1m]; ring
    rw [hsub1, hsub2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]; field_simp [h1p, h1m]
  have hsec : secularFun (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) 1 lam = 0 := by
    rw [secularFun_eq_zero_iff_of_mem_Ioo hlam_ioo]
    linarith [show (lam ^ 2 + 1) * (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) - 2 * lam * (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) =
      (1 - lam) ^ 2 * ‖u₀‖ ^ 2 - (1 + lam) ^ 2 * ‖v₀‖ ^ 2 by ring]
  have hpq : |‖u₀‖ ^ 2 - ‖v₀‖ ^ 2| < ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 := abs_lt.mpr
    ⟨by linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀)],
     by linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₀)]⟩
  exact ⟨hu_eq, hv_eq, hquartic, hobj, hlam_ioo, hsec, eq_secularRoot_of_mem_Ioo hpq hlam_ioo hsec⟩

/-- **Theorem 3.6**: When $u_0 \neq 0$ and $v_0 \neq 0$,
$P_{\tilde{C}_1}(u_0, v_0) = \{((1 + \lambda)^{-1} u_0, (1 - \lambda)^{-1} v_0)\}$, where
$\lambda \in (-1, 1)$ is the unique root of $H(\lambda) = 0$. -/
theorem projSet_hyperbolaSet_one_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {u₀ v₀ : X} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) :
    projSet (hyperbolaSet 1) (u₀, v₀) =
      {let lam := secularRoot (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) 1;
       ((1 + lam)⁻¹ • u₀, (1 - lam)⁻¹ • v₀)} := by
  have hnt : Nontrivial X := ⟨⟨u₀, 0, hu₀⟩⟩
  obtain ⟨p, hp⟩ := nonempty_projSet_hyperbolaSet zero_lt_one (u₀, v₀)
  have huniq : ∀ q ∈ projSet (hyperbolaSet 1) (u₀, v₀),
      q = (let lam := secularRoot (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) 1;
           ((1 + lam)⁻¹ • u₀, (1 - lam)⁻¹ • v₀)) := by
    rintro ⟨u, v⟩ hq
    obtain ⟨lam, h1, h2, _⟩ := exists_kkt_of_mem_projSet_hyperbolaSet_one hq
    obtain ⟨hu_eq, hv_eq, _, _, _, _, hroot⟩ :=
      kkt_formulas_of_mem_projSet_hyperbolaSet_one hu₀ hv₀ hq h1 h2
    ext <;> simp only <;> rw [← hroot] <;> assumption
  ext q; simp only [Set.mem_singleton_iff]; exact ⟨huniq q, fun hq ↦ hq ▸ (huniq p hp ▸ hp)⟩

/-- **Theorem 3.8(i)**: For $\gamma > 0$, $\tilde{u}_0 \neq 0$, and
$\tilde{v}_0 \neq 0$,
$P_{\tilde{C}_\gamma}(\tilde{u}_0, \tilde{v}_0) = \{((1 + \lambda)^{-1}\tilde{u}_0,
(1 - \lambda)^{-1}\tilde{v}_0)\}$, where $\lambda \in (-1, 1)$ is the unique root of
$H(\lambda) = 0$. -/
theorem projSet_hyperbolaSet_pos_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) {u₀ v₀ : X} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) :
    projSet (hyperbolaSet γ) (u₀, v₀) =
      {let lam := secularRoot (‖u₀‖ ^ 2 - ‖v₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) γ;
       ((1 + lam)⁻¹ • u₀, (1 - lam)⁻¹ • v₀)} := by
  have hs_ne : √γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  let u₀' : X := (√γ)⁻¹ • u₀
  let v₀' : X := (√γ)⁻¹ • v₀
  have hu₀' : u₀' ≠ 0 := smul_ne_zero (inv_ne_zero hs_ne) hu₀
  have hv₀' : v₀' ≠ 0 := smul_ne_zero (inv_ne_zero hs_ne) hv₀
  set p : ℝ := ‖u₀‖ ^ 2 - ‖v₀‖ ^ 2
  set q : ℝ := ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2
  have hp' : ‖u₀'‖ ^ 2 - ‖v₀'‖ ^ 2 = p / γ := by
    dsimp only [u₀', v₀', p]; rw [norm_inv_sqrt_smul_sq hγ, norm_inv_sqrt_smul_sq hγ]; ring
  have hq' : ‖u₀'‖ ^ 2 + ‖v₀'‖ ^ 2 = q / γ := by
    dsimp only [u₀', v₀', q]; rw [norm_inv_sqrt_smul_sq hγ, norm_inv_sqrt_smul_sq hγ]; ring
  have hpq : |p| < q := abs_lt.mpr
    ⟨by dsimp only [p, q]; linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀)],
     by dsimp only [p, q]; linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₀)]⟩
  have hpq' : |p / γ| < q / γ := by
    rw [abs_div, abs_of_pos hγ]; exact div_lt_div_of_pos_right hpq hγ
  set lam' : ℝ := secularRoot (p / γ) (q / γ) 1
  obtain ⟨hlam'_ioo, hlam'_sec⟩ := secularRoot_spec hpq' 1
  have hlam'_sec_γ : secularFun p q γ lam' = 0 := by
    rw [secularFun_eq_zero_iff_of_mem_Ioo hlam'_ioo] at hlam'_sec ⊢
    have hmul := congrArg (fun x ↦ x * γ) hlam'_sec
    have hlhs : ((lam' ^ 2 + 1) * (p / γ) - 2 * lam' * (q / γ)) * γ =
        (lam' ^ 2 + 1) * p - 2 * lam' * q := by field_simp [hγ.ne']
    linarith [show 2 * 1 * (1 - lam' ^ 2) ^ 2 * γ = 2 * γ * (1 - lam' ^ 2) ^ 2 by ring]
  have hlam_eq : lam' = secularRoot p q γ := eq_secularRoot_of_mem_Ioo hpq hlam'_ioo hlam'_sec_γ
  rw [projSet_hyperbolaSet_eq_smul hγ (u₀, v₀)]
  change (fun r : X × X ↦ (√γ • r.1, √γ • r.2)) '' projSet (hyperbolaSet 1) (u₀', v₀') = _
  rw [projSet_hyperbolaSet_one_of_ne_zero hu₀' hv₀', Set.image_singleton]
  simp only [hp', hq']
  have hc1 : √γ • ((1 + lam')⁻¹ • u₀') = (1 + secularRoot p q γ)⁻¹ • u₀ := by
    dsimp only [u₀']
    rw [← hlam_eq, smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hs_ne, one_mul]
  have hc2 : √γ • ((1 - lam')⁻¹ • v₀') = (1 - secularRoot p q γ)⁻¹ • v₀ := by
    dsimp only [v₀']
    rw [← hlam_eq, smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hs_ne, one_mul]
  exact congrArg Set.singleton (Prod.ext hc1 hc2)

end MainTheorems

end Papers.arxiv_2112_02181
