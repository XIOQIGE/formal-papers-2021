module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Lassak, "A note on some
   generalizations of Monge's theorem", arXiv:2104.06343, https://arxiv.org/abs/2104.06343.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06343.Defs

import Papers.arxiv_2104_06343.Euclidean

/-!
# Uniqueness for Bounded Sets, Unbounded Polygon Examples, and Half-Space Remarks

This module formalizes the remarks, uniqueness criterion, and explicit examples following the
Main Theorem in Section 2 of Marek Lassak's note *A note on some generalizations of Monge's
theorem* (`arXiv:2104.06343`):

* `unique_homothety_of_bounded_nontrivial`: if $A, B \subset E$ are bounded and $B$ has at least
  two points, then any positive-ratio homothety mapping $B$ onto $A$ is unique.
* `singleton_homothety_nonunique`, `singleton_not_existsUnique_homothety`: for singleton sets
  $\{q\}$ and $\{p\}$ (bounded and nonempty, but having only one point), every ratio $r > 1$ yields
  a homothety mapping $\{q\}$ onto $\{p\}$, so no unique ratio-$> 1$ homothety exists.
* `unboundedPolygonC`, `unboundedPolygonC_not_isBounded`, `unbounded_polygon_example_distinct`:
  the explicit unbounded planar family
  $C_i = \{(x, y) \in \mathbb{R}^2 \mid x \ge 0,\; y \ge 1/i,\; x + y \ge 4 - i\}$ ($i = 1, 2, 3$)
  admits unique homotheties of ratios $> 1$ whose centers $(0, -1), (0, 1/5), (0, 0)$ are pairwise
  distinct and lie on the line $x = 0$.
* `unboundedPolygonC'`, `unboundedPolygonC'_not_isBounded`, `unbounded_polygon_example_coincident`:
  replacing $y \ge 1/i$ by $y \ge 0$ yields unbounded sets with unique homotheties of ratios $> 1$
  whose centers all coincide at $(0, 0)$ on $x = 0$.
* `halfspace_translates_nonunique`, `halfspace_translates_not_existsUnique`,
  `halfspace_translates_not_coplanar`: translates of a half-space do not have unique homotheties,
  and in dimension $n \ge 2$ there exist choices of homotheties of ratio $> 1$ between $n + 1$
  half-space translates whose centers do not lie in any single hyperplane.
* `exists_hyperplane_homotheties_of_exists` (Reader's exercise, Section 2): if for every $i < j$
  there exists at least one homothety of ratio $> 1$ mapping $C_j$ onto $C_i$, then there is a
  choice of such homotheties whose $n(n+1)/2$ centers lie in a single hyperplane.

## Main declarations

* `Papers.arxiv_2104_06343.unique_homothety_of_bounded_nontrivial`
* `Papers.arxiv_2104_06343.singleton_homothety_nonunique`
* `Papers.arxiv_2104_06343.singleton_not_existsUnique_homothety`
* `Papers.arxiv_2104_06343.unboundedPolygonC`
* `Papers.arxiv_2104_06343.unboundedPolygonC_not_isBounded`
* `Papers.arxiv_2104_06343.unbounded_polygon_example_distinct`
* `Papers.arxiv_2104_06343.unboundedPolygonC'`
* `Papers.arxiv_2104_06343.unboundedPolygonC'_not_isBounded`
* `Papers.arxiv_2104_06343.unbounded_polygon_example_coincident`
* `Papers.arxiv_2104_06343.halfspace_translates_nonunique`
* `Papers.arxiv_2104_06343.halfspace_translates_not_existsUnique`
* `Papers.arxiv_2104_06343.halfspace_translates_not_coplanar`
* `Papers.arxiv_2104_06343.exists_hyperplane_homotheties_of_exists`

## Source correspondence

* `MongeV2.TEX`, Section 2, remarks and examples after Theorem
  (including the singleton counterexample and non-triviality repair for bounded-set uniqueness
  documented in `Papers/arxiv_2104_06343/README.md`).
-/

public section

noncomputable section

open Metric Set Filter
open scoped Affine RealInnerProductSpace

namespace Papers.arxiv_2104_06343

/-! ### Uniqueness of Homotheties for Bounded Sets -/

section BoundedUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iterate_vadd_eq (v : E) (x : E) :
    ∀ m : ℕ, (fun z : E ↦ z + v)^[m] x = x + (m : ℝ) • v
  | 0 => by simp
  | m + 1 => by
      rw [Function.iterate_succ_apply', iterate_vadd_eq v x m, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul, add_assoc]

/-- **Uniqueness for bounded sets** (Lassak, `arXiv:2104.06343`, Section 2):
If $B \subset E$ is bounded and contains at least two distinct points, then any two positive-ratio
homotheties mapping $B$ onto the same set $A$ must be equal. -/
theorem unique_homothety_of_bounded_nontrivial {A B : Set E} (hB_bdd : Bornology.IsBounded B)
    (hB_ntriv : ∃ x₀ ∈ B, ∃ y₀ ∈ B, x₀ ≠ y₀)
    {c₁ c₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hmap₁ : (AffineMap.homothety c₁ r₁) '' B = A)
    (hmap₂ : (AffineMap.homothety c₂ r₂) '' B = A) :
    AffineMap.homothety c₁ r₁ = AffineMap.homothety c₂ r₂ := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hB_ntriv
  obtain ⟨R, _, hR⟩ := hB_bdd.exists_pos_norm_le
  let g : E →ᵃ[ℝ] E := (AffineMap.homothety c₂ r₂⁻¹).comp (AffineMap.homothety c₁ r₁)
  have hg_inv2 : ∀ z : E, AffineMap.homothety c₂ r₂⁻¹ (AffineMap.homothety c₂ r₂ z) = z := by
    intro z
    rw [← AffineMap.homothety_mul_apply, inv_mul_cancel₀ hr₂.ne', AffineMap.homothety_one,
      AffineMap.id_apply]
  have hg_maps : MapsTo g B B := by
    intro z hz
    have hzA : AffineMap.homothety c₁ r₁ z ∈ A := hmap₁ ▸ ⟨z, hz, rfl⟩
    rw [← hmap₂] at hzA
    obtain ⟨w, hw, hw_eq⟩ := hzA
    change AffineMap.homothety c₂ r₂⁻¹ (AffineMap.homothety c₁ r₁ z) ∈ B
    rw [← hw_eq, hg_inv2]
    exact hw
  let ginv : E →ᵃ[ℝ] E := (AffineMap.homothety c₁ r₁⁻¹).comp (AffineMap.homothety c₂ r₂)
  have hg_inv1 : ∀ z : E, AffineMap.homothety c₁ r₁⁻¹ (AffineMap.homothety c₁ r₁ z) = z := by
    intro z
    rw [← AffineMap.homothety_mul_apply, inv_mul_cancel₀ hr₁.ne', AffineMap.homothety_one,
      AffineMap.id_apply]
  have hginv_maps : MapsTo ginv B B := by
    intro z hz
    have hzA : AffineMap.homothety c₂ r₂ z ∈ A := hmap₂ ▸ ⟨z, hz, rfl⟩
    rw [← hmap₁] at hzA
    obtain ⟨w, hw, hw_eq⟩ := hzA
    change AffineMap.homothety c₁ r₁⁻¹ (AffineMap.homothety c₂ r₂ z) ∈ B
    rw [← hw_eq, hg_inv1]
    exact hw
  have hg_form : ∀ z : E, g z = (r₁ / r₂) • z + ((1 - r₂⁻¹) • c₂ + (r₂⁻¹ * (1 - r₁)) • c₁) := by
    intro z
    simp only [g, AffineMap.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    have hcomm : r₁ / r₂ = r₂⁻¹ * r₁ := by ring
    rw [hcomm]
    module
  have hr_eq : r₁ = r₂ := by
    have hnot_gt : ¬ (1 < r₁ / r₂) := by
      intro hgt
      have hiter : ∀ m : ℕ, g^[m] y₀ - g^[m] x₀ = (r₁ / r₂) ^ m • (y₀ - x₀) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hg_form, hg_form]
            have hlin : ((r₁ / r₂) • g^[m] y₀ + ((1 - r₂⁻¹) • c₂ + (r₂⁻¹ * (1 - r₁)) • c₁)) -
                ((r₁ / r₂) • g^[m] x₀ + ((1 - r₂⁻¹) • c₂ + (r₂⁻¹ * (1 - r₁)) • c₁)) =
                (r₁ / r₂) • (g^[m] y₀ - g^[m] x₀) := by module
            rw [hlin, ih, smul_smul, pow_succ']
      have hnorm_pos : 0 < ‖y₀ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀.symm)
      obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually
        (eventually_gt_atTop ((2 * R) / ‖y₀ - x₀‖)) |>.exists
      have hxm : g^[m] x₀ ∈ B := hg_maps.iterate m hx₀
      have hym : g^[m] y₀ ∈ B := hg_maps.iterate m hy₀
      have hbd : ‖g^[m] y₀ - g^[m] x₀‖ ≤ 2 * R := by
        calc ‖g^[m] y₀ - g^[m] x₀‖
            ≤ ‖g^[m] y₀‖ + ‖g^[m] x₀‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hR _ hym) (hR _ hxm)
          _ = 2 * R := by ring
      rw [hiter m, norm_smul, Real.norm_of_nonneg (pow_nonneg (div_nonneg hr₁.le hr₂.le) m)] at hbd
      have hgt' : 2 * R < (r₁ / r₂) ^ m * ‖y₀ - x₀‖ := (div_lt_iff₀ hnorm_pos).mp hm
      linarith
    have hnot_lt : ¬ (r₁ / r₂ < 1) := by
      intro hlt
      have hgt2 : 1 < r₂ / r₁ := (one_lt_div hr₁).mpr ((div_lt_one hr₂).mp hlt)
      have hginv_form : ∀ z : E,
          ginv z = (r₂ / r₁) • z + ((1 - r₁⁻¹) • c₁ + (r₁⁻¹ * (1 - r₂)) • c₂) := by
        intro z
        simp only [ginv, AffineMap.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
        have hcomm : r₂ / r₁ = r₁⁻¹ * r₂ := by ring
        rw [hcomm]
        module
      have hiter : ∀ m : ℕ, ginv^[m] y₀ - ginv^[m] x₀ = (r₂ / r₁) ^ m • (y₀ - x₀) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hginv_form, hginv_form]
            have hlin : ((r₂ / r₁) • ginv^[m] y₀ + ((1 - r₁⁻¹) • c₁ + (r₁⁻¹ * (1 - r₂)) • c₂)) -
                ((r₂ / r₁) • ginv^[m] x₀ + ((1 - r₁⁻¹) • c₁ + (r₁⁻¹ * (1 - r₂)) • c₂)) =
                (r₂ / r₁) • (ginv^[m] y₀ - ginv^[m] x₀) := by module
            rw [hlin, ih, smul_smul, pow_succ']
      have hnorm_pos : 0 < ‖y₀ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀.symm)
      obtain ⟨m, hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt2).eventually
        (eventually_gt_atTop ((2 * R) / ‖y₀ - x₀‖)) |>.exists
      have hxm : ginv^[m] x₀ ∈ B := hginv_maps.iterate m hx₀
      have hym : ginv^[m] y₀ ∈ B := hginv_maps.iterate m hy₀
      have hbd : ‖ginv^[m] y₀ - ginv^[m] x₀‖ ≤ 2 * R := by
        calc ‖ginv^[m] y₀ - ginv^[m] x₀‖
            ≤ ‖ginv^[m] y₀‖ + ‖ginv^[m] x₀‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hR _ hym) (hR _ hxm)
          _ = 2 * R := by ring
      rw [hiter m, norm_smul, Real.norm_of_nonneg (pow_nonneg (div_nonneg hr₂.le hr₁.le) m)] at hbd
      have hgt' : 2 * R < (r₂ / r₁) ^ m * ‖y₀ - x₀‖ := (div_lt_iff₀ hnorm_pos).mp hm
      linarith
    have hdiv1 : r₁ / r₂ = 1 := le_antisymm (not_lt.mp hnot_gt) (not_lt.mp hnot_lt)
    exact (div_eq_one_iff_eq hr₂.ne').mp hdiv1
  subst hr_eq
  let v : E := (r₁⁻¹ * (1 - r₁)) • (c₁ - c₂)
  have hg_trans : ∀ z : E, g z = z + v := by
    intro z
    rw [hg_form, div_self hr₁.ne']
    have hinv : 1 - r₁⁻¹ = -(r₁⁻¹ * (1 - r₁)) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ hr₁.ne', neg_sub]
    rw [hinv]
    dsimp only [v]
    module
  have hv0 : v = 0 := by
    by_contra hv_ne
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    obtain ⟨m, hm⟩ := exists_nat_gt ((2 * R) / ‖v‖)
    have hxm : g^[m] x₀ ∈ B := hg_maps.iterate m hx₀
    have heq_it : g^[m] x₀ = x₀ + (m : ℝ) • v := by
      have hfun : (g : E → E) = fun z ↦ z + v := funext hg_trans
      rw [hfun, iterate_vadd_eq]
    have hbd : ‖(m : ℝ) • v‖ ≤ 2 * R := by
      calc ‖(m : ℝ) • v‖
          = ‖g^[m] x₀ - x₀‖ := by rw [heq_it, add_sub_cancel_left]
        _ ≤ ‖g^[m] x₀‖ + ‖x₀‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hR _ hxm) (hR _ hx₀)
        _ = 2 * R := by ring
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)] at hbd
    have hgt' : 2 * R < (m : ℝ) * ‖v‖ := (div_lt_iff₀ hnorm_pos).mp hm
    linarith
  ext z
  have hgz : g z = z := by rw [hg_trans, hv0, add_zero]
  have happ := congrArg (AffineMap.homothety c₂ r₁) hgz
  change AffineMap.homothety c₂ r₁ (AffineMap.homothety c₂ r₁⁻¹ (AffineMap.homothety c₁ r₁ z)) =
    AffineMap.homothety c₂ r₁ z at happ
  rw [← AffineMap.homothety_mul_apply, mul_inv_cancel₀ hr₁.ne', AffineMap.homothety_one,
    AffineMap.id_apply] at happ
  exact happ

/-- **Singleton non-uniqueness** (Lassak, `arXiv:2104.06343`, Section 2):
For singleton sets $\{q\}$ and $\{p\}$ (which are bounded and nonempty, but consist of a single
point), every ratio $r > 1$ yields a homothety of center $(1 - r)^{-1}(p - r q)$ mapping $\{q\}$
onto $\{p\}$, showing why uniqueness requires at least two points. -/
theorem singleton_homothety_nonunique (p q : E) {r : ℝ} (hr : 1 < r) :
    let c : E := (1 - r)⁻¹ • (p - r • q)
    (AffineMap.homothety c r) '' ({q} : Set E) = {p} := by
  intro c
  rw [Set.image_singleton]
  congr 1
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.ne
  have hsc : (1 - r) * (1 - r)⁻¹ = 1 := mul_inv_cancel₀ h1
  dsimp only [c]
  calc r • (q - (1 - r)⁻¹ • (p - r • q)) + (1 - r)⁻¹ • (p - r • q)
      = r • q + ((1 - r) * (1 - r)⁻¹) • (p - r • q) := by module
    _ = r • q + (p - r • q) := by rw [hsc, one_smul]
    _ = p := by module

/-- **Failure of unique homothety for singletons** (Lassak, `arXiv:2104.06343`, Section 2):
Singleton sets `{q}` and `{p}` in a nontrivial normed space admit distinct homotheties of
ratios `2` and `3` (`> 1`) mapping `{q}` onto `{p}`, so `∃!` fails. -/
theorem singleton_not_existsUnique_homothety [Nontrivial E] (p q : E) :
    ¬ ∃! h : E →ᵃ[ℝ] E, IsGtOneHomothety h ∧ h '' ({q} : Set E) = {p} := by
  rintro ⟨h, _, hunique⟩
  let c₂ : E := (1 - (2 : ℝ))⁻¹ • (p - (2 : ℝ) • q)
  let c₃ : E := (1 - (3 : ℝ))⁻¹ • (p - (3 : ℝ) • q)
  have h₂ : AffineMap.homothety c₂ 2 = h :=
    hunique (AffineMap.homothety c₂ 2)
      ⟨⟨c₂, 2, by norm_num, rfl⟩, singleton_homothety_nonunique p q (by norm_num)⟩
  have h₃ : AffineMap.homothety c₃ 3 = h :=
    hunique (AffineMap.homothety c₃ 3)
      ⟨⟨c₃, 3, by norm_num, rfl⟩, singleton_homothety_nonunique p q (by norm_num)⟩
  have hrat : (2 : ℝ) = 3 := homothety_ratio_eq_of_eq (h₂.trans h₃.symm)
  norm_num at hrat

end BoundedUniqueness

/-! ### Unbounded Polygon Examples in $E^2$ -/

section UnboundedPolygons

/-- Two-dimensional Euclidean space $\mathbb{R}^2$. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a point $(x, y) \in \mathbb{R}^2$. -/
def mkE2 (x y : ℝ) : E2 := !₂[x, y]

@[simp]
private lemma mkE2_zero (x y : ℝ) : (mkE2 x y) 0 = x := rfl

@[simp]
private lemma mkE2_one (x y : ℝ) : (mkE2 x y) 1 = y := rfl

/-- The unbounded planar sets $C_i = \{(x, y) \in \mathbb{R}^2 \mid x \ge 0,\; y \ge 1/i,\;
x + y \ge 4 - i\}$ for $i \in \{1, 2, 3\}$ (`Fin 3` indexed by $0, 1, 2$). -/
def unboundedPolygonC (i : Fin 3) : Set E2 :=
  {p : E2 | 0 ≤ p 0 ∧ (1 : ℝ) / ((i.1 : ℝ) + 1) ≤ p 1 ∧ 4 - ((i.1 : ℝ) + 1) ≤ p 0 + p 1}

/-- The modified unbounded planar sets $C'_i = \{(x, y) \in \mathbb{R}^2 \mid x \ge 0,\; y \ge 0,\;
x + y \ge 4 - i\}$ for $i \in \{1, 2, 3\}$ (`Fin 3` indexed by $0, 1, 2$). -/
def unboundedPolygonC' (i : Fin 3) : Set E2 :=
  {p : E2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 4 - ((i.1 : ℝ) + 1) ≤ p 0 + p 1}

/-- Each planar set `unboundedPolygonC i` (`i : Fin 3`) is unbounded in `E2`. -/
theorem unboundedPolygonC_not_isBounded (i : Fin 3) :
    ¬ Bornology.IsBounded (unboundedPolygonC i) := by
  intro hbdd
  obtain ⟨R, _, hR⟩ := hbdd.exists_pos_norm_le
  let p : E2 := mkE2 (R + 4) 1
  have hp0 : p 0 = R + 4 := rfl
  have hp1 : p 1 = 1 := rfl
  have hp_mem : p ∈ unboundedPolygonC i := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hp0]; linarith
    · rw [hp1]; fin_cases i <;> norm_num
    · rw [hp0, hp1]; fin_cases i <;> norm_num <;> linarith
  have hnorm : R + 4 ≤ ‖p‖ := by
    have h0 : |p 0| ≤ ‖p‖ := PiLp.norm_apply_le p 0
    rw [hp0, abs_of_pos (by linarith)] at h0
    exact h0
  linarith [hR p hp_mem]

/-- Each planar set `unboundedPolygonC' i` (`i : Fin 3`) is unbounded in `E2`. -/
theorem unboundedPolygonC'_not_isBounded (i : Fin 3) :
    ¬ Bornology.IsBounded (unboundedPolygonC' i) := by
  intro hbdd
  obtain ⟨R, _, hR⟩ := hbdd.exists_pos_norm_le
  let p : E2 := mkE2 (R + 4) 0
  have hp0 : p 0 = R + 4 := rfl
  have hp1 : p 1 = 0 := rfl
  have hp_mem : p ∈ unboundedPolygonC' i := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hp0]; linarith
    · rw [hp1]
    · rw [hp0, hp1]; fin_cases i <;> norm_num <;> linarith
  have hnorm : R + 4 ≤ ‖p‖ := by
    have h0 : |p 0| ≤ ‖p‖ := PiLp.norm_apply_le p 0
    rw [hp0, abs_of_pos (by linarith)] at h0
    exact h0
  linarith [hR p hp_mem]

private noncomputable def polyRatio (i j : Fin 3) : ℝ :=
  (4 - ((i.1 : ℝ) + 1) - 1 / ((i.1 : ℝ) + 1)) / (4 - ((j.1 : ℝ) + 1) - 1 / ((j.1 : ℝ) + 1))

private noncomputable def polyCenter (i j : Fin 3) : E2 :=
  mkE2 0 ((polyRatio i j * (4 - ((j.1 : ℝ) + 1)) - (4 - ((i.1 : ℝ) + 1))) / (polyRatio i j - 1))

private lemma polyRatio_gt_one {i j : Fin 3} (hij : i < j) : 1 < polyRatio i j := by
  fin_cases i <;> fin_cases j <;> simp_all [polyRatio] <;> norm_num

private lemma polyCenter_coord {i j : Fin 3} (hij : i < j) :
    (i = 0 ∧ j = 1 ∧ polyCenter i j = mkE2 0 (-1)) ∨
    (i = 1 ∧ j = 2 ∧ polyCenter i j = mkE2 0 (1 / 5)) ∨
    (i = 0 ∧ j = 2 ∧ polyCenter i j = mkE2 0 0) := by
  fin_cases i <;> fin_cases j <;> simp_all [polyCenter, polyRatio, mkE2] <;> norm_num

private lemma homothety_unboundedPolygonC {i j : Fin 3} (hij : i < j) :
    (AffineMap.homothety (polyCenter i j) (polyRatio i j)) '' unboundedPolygonC j =
      unboundedPolygonC i := by
  have hr_gt : 1 < polyRatio i j := polyRatio_gt_one hij
  have hr_pos : 0 < polyRatio i j := zero_lt_one.trans hr_gt
  have h1 : polyRatio i j - 1 ≠ 0 := sub_ne_zero.mpr hr_gt.ne'
  have hy_eq : ∀ y : ℝ,
      polyRatio i j * (y - (polyCenter i j) 1) + (polyCenter i j) 1 - 1 / ((i.1 : ℝ) + 1) =
        polyRatio i j * (y - 1 / ((j.1 : ℝ) + 1)) := by
    intro y
    fin_cases i <;> fin_cases j <;> simp_all [polyCenter, polyRatio, mkE2] <;> ring
  have hsum_eq : ∀ x y : ℝ,
      (polyRatio i j * x +
        (polyRatio i j * (y - (polyCenter i j) 1) + (polyCenter i j) 1)) -
        (4 - ((i.1 : ℝ) + 1)) =
        polyRatio i j * (x + y - (4 - ((j.1 : ℝ) + 1))) := by
    intro x y
    fin_cases i <;> fin_cases j <;> simp_all [polyCenter, polyRatio, mkE2] <;> ring
  rw [Set.ext_iff]
  intro p
  simp only [Set.mem_image, unboundedPolygonC, Set.mem_ofPred_eq, AffineMap.homothety_apply,
    vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨q, ⟨hq0, hq1, hqsum⟩, rfl⟩
    have hc0 : (polyCenter i j) 0 = 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc0, sub_zero, add_zero,
        smul_eq_mul]
      exact mul_nonneg hr_pos.le hq0
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linarith [hy_eq (q 1), mul_nonneg hr_pos.le (sub_nonneg.mpr hq1)]
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc0, sub_zero, add_zero,
        smul_eq_mul]
      linarith [hsum_eq (q 0) (q 1), mul_nonneg hr_pos.le (sub_nonneg.mpr hqsum)]
  · rintro ⟨hp0, hp1, hpsum⟩
    let q : E2 := mkE2 ((polyRatio i j)⁻¹ * p 0)
      ((polyRatio i j)⁻¹ * (p 1 - (polyCenter i j) 1) + (polyCenter i j) 1)
    have hq_img : polyRatio i j • (q - polyCenter i j) + polyCenter i j = p := by
      ext k
      fin_cases k
      · simp [q, polyCenter, mkE2, mul_inv_cancel_left₀ hr_pos.ne']
      · simp [q, polyCenter, mkE2, mul_inv_cancel_left₀ hr_pos.ne']
    refine ⟨q, ⟨?_, ?_, ?_⟩, hq_img⟩
    · simp only [q, mkE2_zero]
      exact mul_nonneg (inv_nonneg.mpr hr_pos.le) hp0
    · have hyq := hy_eq (q 1)
      have hq1_val : polyRatio i j * (q 1 - (polyCenter i j) 1) + (polyCenter i j) 1 = p 1 := by
        have := congrArg (fun z : E2 ↦ z 1) hq_img
        simpa [AffineMap.homothety_apply] using this
      rw [hq1_val] at hyq
      nlinarith
    · have hsq := hsum_eq (q 0) (q 1)
      have hq0_val : polyRatio i j * q 0 = p 0 := by
        have := congrArg (fun z : E2 ↦ z 0) hq_img
        simpa [AffineMap.homothety_apply, polyCenter, mkE2] using this
      have hq1_val : polyRatio i j * (q 1 - (polyCenter i j) 1) + (polyCenter i j) 1 = p 1 := by
        have := congrArg (fun z : E2 ↦ z 1) hq_img
        simpa [AffineMap.homothety_apply] using this
      rw [hq0_val, hq1_val] at hsq
      nlinarith

/-- **Unbounded polygon example with distinct collinear centers** (Lassak, `arXiv:2104.06343`,
Section 2):
For $C_i = \{(x, y) \in \mathbb{R}^2 \mid x \ge 0,\; y \ge 1/i,\; x + y \ge 4 - i\}$
($i = 1, 2, 3$), there exist unique homotheties of ratios $> 1$ mapping $C_j$ onto $C_i$ for all
$i < j$, and their three centers $(0, -1), (0, 1/5), (0, 0)$ are pairwise distinct and lie on the
line $x = 0$. -/
theorem unbounded_polygon_example_distinct :
    ∃ (b : ∀ (i j : Fin 3), i < j → E2) (lam : ∀ (i j : Fin 3), i < j → ℝ),
      (∀ (i j : Fin 3) (hij : i < j), 1 < lam i j hij) ∧
      (∀ (i j : Fin 3) (hij : i < j),
        (AffineMap.homothety (b i j hij) (lam i j hij)) '' unboundedPolygonC j =
          unboundedPolygonC i) ∧
      (∀ (i j : Fin 3) (hij : i < j) (c' : E2) (r' : ℝ),
        1 < r' → (AffineMap.homothety c' r') '' unboundedPolygonC j = unboundedPolygonC i →
        AffineMap.homothety c' r' = AffineMap.homothety (b i j hij) (lam i j hij)) ∧
      (b 0 1 (by decide) ≠ b 1 2 (by decide) ∧
       b 0 1 (by decide) ≠ b 0 2 (by decide) ∧
       b 1 2 (by decide) ≠ b 0 2 (by decide)) ∧
      (∀ (i j : Fin 3) (hij : i < j), (b i j hij) 0 = 0) := by
  refine ⟨fun i j _ ↦ polyCenter i j, fun i j _ ↦ polyRatio i j,
    fun _ _ hij ↦ polyRatio_gt_one hij, fun _ _ hij ↦ homothety_unboundedPolygonC hij,
    ?_, ?_, fun _ _ _ ↦ rfl⟩
  · intro i j hij c' r' hr' himg
    have hr'_pos : 0 < r' := zero_lt_one.trans hr'
    let v₁ : Fin 3 → E2 := fun k ↦ mkE2 0 (4 - ((k.1 : ℝ) + 1))
    let v₂ : Fin 3 → E2 := fun k ↦ mkE2 (4 - ((k.1 : ℝ) + 1) - 1 / ((k.1 : ℝ) + 1))
      (1 / ((k.1 : ℝ) + 1))
    have hv₁_mem : ∀ k : Fin 3, v₁ k ∈ unboundedPolygonC k := by
      intro k; fin_cases k <;> simp [unboundedPolygonC, v₁, mkE2] <;> norm_num
    have hv₂_mem : ∀ k : Fin 3, v₂ k ∈ unboundedPolygonC k := by
      intro k; fin_cases k <;> simp [unboundedPolygonC, v₂, mkE2] <;> norm_num
    have hv₁_ext : ∀ k : Fin 3, ∀ p ∈ unboundedPolygonC k, p 0 = 0 →
        p 0 + p 1 = 4 - ((k.1 : ℝ) + 1) → p = v₁ k := by
      intro k p ⟨_, _, _⟩ hp0 hps
      ext m; fin_cases m
      · exact hp0
      · simp [v₁, mkE2]; linarith
    have hv₂_ext : ∀ k : Fin 3, ∀ p ∈ unboundedPolygonC k, p 1 = 1 / ((k.1 : ℝ) + 1) →
        p 0 + p 1 = 4 - ((k.1 : ℝ) + 1) → p = v₂ k := by
      intro k p ⟨_, _, _⟩ hp1 hps
      ext m; fin_cases m
      · change p 0 = (v₂ k) 0
        rw [hp1] at hps
        simp only [v₂, mkE2_zero]
        linarith
      · exact hp1.trans (by simp [v₂, mkE2])
    have himg_v₁ : AffineMap.homothety c' r' (v₁ j) ∈ unboundedPolygonC i :=
      himg ▸ ⟨v₁ j, hv₁_mem j, rfl⟩
    have himg_v₂ : AffineMap.homothety c' r' (v₂ j) ∈ unboundedPolygonC i :=
      himg ▸ ⟨v₂ j, hv₂_mem j, rfl⟩
    obtain ⟨w₁, hw₁, hw₁_eq⟩ : ∃ w₁ ∈ unboundedPolygonC j,
        AffineMap.homothety c' r' w₁ = v₁ i := by
      have : v₁ i ∈ unboundedPolygonC i := hv₁_mem i
      rwa [← himg] at this
    obtain ⟨w₂, hw₂, hw₂_eq⟩ : ∃ w₂ ∈ unboundedPolygonC j,
        AffineMap.homothety c' r' w₂ = v₂ i := by
      have : v₂ i ∈ unboundedPolygonC i := hv₂_mem i
      rwa [← himg] at this
    have hc'0 : c' 0 = 0 := by
      have h1 : r' * (v₁ j 0 - c' 0) + c' 0 ≥ 0 := by
        simpa [AffineMap.homothety_apply] using himg_v₁.1
      have h2 : r' * (w₁ 0 - c' 0) + c' 0 = 0 := by
        have := congrArg (fun z : E2 ↦ z 0) hw₁_eq
        simpa [AffineMap.homothety_apply, v₁, mkE2] using this
      have hv1j0 : v₁ j 0 = 0 := rfl
      rw [hv1j0] at h1
      have hw10 : 0 ≤ w₁ 0 := hw₁.1
      nlinarith
    have hc'1 : r' * (v₂ j 1 - c' 1) + c' 1 = 1 / ((i.1 : ℝ) + 1) := by
      have h1 : (1 : ℝ) / ((i.1 : ℝ) + 1) ≤ r' * (v₂ j 1 - c' 1) + c' 1 := by
        simpa [AffineMap.homothety_apply] using himg_v₂.2.1
      have h2 : r' * (w₂ 1 - c' 1) + c' 1 = 1 / ((i.1 : ℝ) + 1) := by
        have := congrArg (fun z : E2 ↦ z 1) hw₂_eq
        simpa [AffineMap.homothety_apply, v₂, mkE2] using this
      have hv2j1 : v₂ j 1 = 1 / ((j.1 : ℝ) + 1) := rfl
      have hw21 : 1 / ((j.1 : ℝ) + 1) ≤ w₂ 1 := hw₂.2.1
      nlinarith
    have hsum_rel : r' * (v₁ j 0 + v₁ j 1 - (c' 0 + c' 1)) + (c' 0 + c' 1) =
        4 - ((i.1 : ℝ) + 1) := by
      have h1 : 4 - ((i.1 : ℝ) + 1) ≤
          (r' * (v₁ j 0 - c' 0) + c' 0) + (r' * (v₁ j 1 - c' 1) + c' 1) := by
        simpa [AffineMap.homothety_apply] using himg_v₁.2.2
      have h2 : (r' * (w₁ 0 - c' 0) + c' 0) + (r' * (w₁ 1 - c' 1) + c' 1) =
          4 - ((i.1 : ℝ) + 1) := by
        have h0 := congrArg (fun z : E2 ↦ z 0) hw₁_eq
        have h1' := congrArg (fun z : E2 ↦ z 1) hw₁_eq
        simp only [AffineMap.homothety_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          vsub_eq_sub, vadd_eq_add, smul_eq_mul, v₁, mkE2_zero, mkE2_one] at h0 h1'
        linarith
      have hv1_s : v₁ j 0 + v₁ j 1 = 4 - ((j.1 : ℝ) + 1) := by simp [v₁, mkE2]
      have hw1_s : 4 - ((j.1 : ℝ) + 1) ≤ w₁ 0 + w₁ 1 := hw₁.2.2
      nlinarith
    have hmap_v1 : AffineMap.homothety c' r' (v₁ j) = v₁ i := by
      apply hv₁_ext i _ himg_v₁
      · simp [AffineMap.homothety_apply, hc'0, v₁, mkE2]
      · simp only [AffineMap.homothety_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          vsub_eq_sub, vadd_eq_add, smul_eq_mul]
        linarith [hsum_rel]
    have hmap_v2 : AffineMap.homothety c' r' (v₂ j) = v₂ i := by
      apply hv₂_ext i _ himg_v₂
      · simpa [AffineMap.homothety_apply] using hc'1
      · have hv2_s : v₂ j 0 + v₂ j 1 = v₁ j 0 + v₁ j 1 := by simp [v₁, v₂, mkE2]
        have h2s : (r' * (v₂ j 0 - c' 0) + c' 0) + (r' * (v₂ j 1 - c' 1) + c' 1) =
            r' * (v₂ j 0 + v₂ j 1 - (c' 0 + c' 1)) + (c' 0 + c' 1) := by ring
        rw [hv2_s] at h2s
        simp only [AffineMap.homothety_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          vsub_eq_sub, vadd_eq_add, smul_eq_mul]
        exact h2s.trans hsum_rel
    have hr_match : r' = polyRatio i j := by
      have hv2_0 := congrArg (fun z : E2 ↦ z 0) hmap_v2
      simp only [AffineMap.homothety_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        vsub_eq_sub, vadd_eq_add, smul_eq_mul, hc'0, sub_zero, add_zero, v₂, mkE2_zero] at hv2_0
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (simp [polyRatio] at hv2_0 ⊢; linarith)
    have hc1_match : c' 1 = (polyCenter i j) 1 := by
      have hv1_1 := congrArg (fun z : E2 ↦ z 1) hmap_v1
      simp only [AffineMap.homothety_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        vsub_eq_sub, vadd_eq_add, smul_eq_mul, hr_match, v₁, mkE2_one] at hv1_1
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) |
          (simp [polyCenter, polyRatio, mkE2] at hv1_1 ⊢; linarith)
    have hc_eq : c' = polyCenter i j := by
      ext k; fin_cases k
      · exact hc'0
      · exact hc1_match
    rw [hr_match, hc_eq]
  · obtain ⟨_, _, h01⟩ | ⟨h0, _, _⟩ | ⟨_, h1, _⟩ := polyCenter_coord (i := 0) (j := 1) (by decide)
    · obtain ⟨h1, _, _⟩ | ⟨_, _, h12⟩ | ⟨h1, _, _⟩ := polyCenter_coord (i := 1) (j := 2) (by decide)
      · exact absurd h1 (by decide)
      · obtain ⟨_, _, h02⟩ | ⟨h0, _, _⟩ | ⟨_, _, h02⟩ :=
            polyCenter_coord (i := 0) (j := 2) (by decide)
        · exact absurd ‹(2 : Fin 3) = 1› (by decide)
        · exact absurd h0 (by decide)
        · dsimp only
          rw [h01, h12, h02]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
          · have := congrArg (fun z : E2 ↦ z 1) h; simp [mkE2] at this; norm_num at this
          · have := congrArg (fun z : E2 ↦ z 1) h; simp [mkE2] at this
          · have := congrArg (fun z : E2 ↦ z 1) h; simp [mkE2] at this
      · exact absurd h1 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)

/-- **Unbounded polygon example with coincident centers** (Lassak, `arXiv:2104.06343`, Section 2):
Replacing $y \ge 1/i$ by $y \ge 0$ in `unboundedPolygonC` yields unique homotheties of ratios
$> 1$ whose three centers all coincide at $(0, 0)$ on the line $x = 0$. -/
theorem unbounded_polygon_example_coincident :
    ∃ (b : ∀ (i j : Fin 3), i < j → E2) (lam : ∀ (i j : Fin 3), i < j → ℝ),
      (∀ (i j : Fin 3) (hij : i < j), 1 < lam i j hij) ∧
      (∀ (i j : Fin 3) (hij : i < j),
        (AffineMap.homothety (b i j hij) (lam i j hij)) '' unboundedPolygonC' j =
          unboundedPolygonC' i) ∧
      (∀ (i j : Fin 3) (hij : i < j) (c' : E2) (r' : ℝ),
        1 < r' → (AffineMap.homothety c' r') '' unboundedPolygonC' j = unboundedPolygonC' i →
        AffineMap.homothety c' r' = AffineMap.homothety (b i j hij) (lam i j hij)) ∧
      (∀ (i j : Fin 3) (hij : i < j), b i j hij = mkE2 0 0) := by
  let lam' : ∀ (i j : Fin 3), i < j → ℝ := fun i j _ ↦
    (4 - ((i.1 : ℝ) + 1)) / (4 - ((j.1 : ℝ) + 1))
  have hlam'_gt : ∀ (i j : Fin 3) (hij : i < j), 1 < lam' i j hij := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (simp [lam']; norm_num)
  refine ⟨fun _ _ _ ↦ mkE2 0 0, lam', hlam'_gt, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · intro i j hij
    have hr_pos : 0 < lam' i j hij := zero_lt_one.trans (hlam'_gt i j hij)
    have hmul : lam' i j hij * (4 - ((j.1 : ℝ) + 1)) = 4 - ((i.1 : ℝ) + 1) := by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (simp [lam']; norm_num)
    rw [Set.ext_iff]
    intro p
    simp only [Set.mem_image, unboundedPolygonC', Set.mem_ofPred_eq, AffineMap.homothety_apply,
      vsub_eq_sub, vadd_eq_add]
    constructor
    · rintro ⟨q, ⟨hq0, hq1, hqsum⟩, rfl⟩
      have hc0 : (mkE2 0 0) 0 = 0 := rfl
      have hc1 : (mkE2 0 0) 1 = 0 := rfl
      refine ⟨?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc0, sub_zero, add_zero,
          smul_eq_mul]
        exact mul_nonneg hr_pos.le hq0
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc1, sub_zero, add_zero,
          smul_eq_mul]
        exact mul_nonneg hr_pos.le hq1
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc0, hc1, sub_zero, add_zero,
          smul_eq_mul]
        nlinarith
    · rintro ⟨hp0, hp1, hpsum⟩
      let q : E2 := mkE2 ((lam' i j hij)⁻¹ * p 0) ((lam' i j hij)⁻¹ * p 1)
      have hq_img : lam' i j hij • (q - mkE2 0 0) + mkE2 0 0 = p := by
        ext k; fin_cases k <;> simp [q, mkE2, mul_inv_cancel_left₀ hr_pos.ne']
      refine ⟨q, ⟨?_, ?_, ?_⟩, hq_img⟩
      · simp only [q, mkE2_zero]; exact mul_nonneg (inv_nonneg.mpr hr_pos.le) hp0
      · simp only [q, mkE2_one]; exact mul_nonneg (inv_nonneg.mpr hr_pos.le) hp1
      · simp only [q, mkE2_zero, mkE2_one]
        have hinv : (lam' i j hij)⁻¹ * (4 - ((i.1 : ℝ) + 1)) = 4 - ((j.1 : ℝ) + 1) := by
          rw [← hmul, inv_mul_cancel_left₀ hr_pos.ne']
        nlinarith [inv_nonneg.mpr hr_pos.le]
  · intro i j hij c' r' hr' himg
    have hr'_pos : 0 < r' := zero_lt_one.trans hr'
    let v₁ : Fin 3 → E2 := fun k ↦ mkE2 0 (4 - ((k.1 : ℝ) + 1))
    let v₂ : Fin 3 → E2 := fun k ↦ mkE2 (4 - ((k.1 : ℝ) + 1)) 0
    have hv₁_mem : ∀ k : Fin 3, v₁ k ∈ unboundedPolygonC' k := by
      intro k; fin_cases k <;> simp [unboundedPolygonC', v₁, mkE2] <;> norm_num
    have hv₂_mem : ∀ k : Fin 3, v₂ k ∈ unboundedPolygonC' k := by
      intro k; fin_cases k <;> simp [unboundedPolygonC', v₂, mkE2] <;> norm_num
    have himg_v₁ : AffineMap.homothety c' r' (v₁ j) ∈ unboundedPolygonC' i :=
      himg ▸ ⟨v₁ j, hv₁_mem j, rfl⟩
    have himg_v₂ : AffineMap.homothety c' r' (v₂ j) ∈ unboundedPolygonC' i :=
      himg ▸ ⟨v₂ j, hv₂_mem j, rfl⟩
    obtain ⟨w₁, hw₁, hw₁_eq⟩ : ∃ w₁ ∈ unboundedPolygonC' j,
        AffineMap.homothety c' r' w₁ = v₁ i := by
      have : v₁ i ∈ unboundedPolygonC' i := hv₁_mem i
      rwa [← himg] at this
    obtain ⟨w₂, hw₂, hw₂_eq⟩ : ∃ w₂ ∈ unboundedPolygonC' j,
        AffineMap.homothety c' r' w₂ = v₂ i := by
      have : v₂ i ∈ unboundedPolygonC' i := hv₂_mem i
      rwa [← himg] at this
    have hc'0 : c' 0 = 0 := by
      have h1 : r' * (v₁ j 0 - c' 0) + c' 0 ≥ 0 := by
        simpa [AffineMap.homothety_apply] using himg_v₁.1
      have h2 : r' * (w₁ 0 - c' 0) + c' 0 = 0 := by
        have := congrArg (fun z : E2 ↦ z 0) hw₁_eq
        simpa [AffineMap.homothety_apply, v₁, mkE2] using this
      have hv1j0 : v₁ j 0 = 0 := rfl
      rw [hv1j0] at h1
      have hw10 : 0 ≤ w₁ 0 := hw₁.1
      nlinarith
    have hc'1 : c' 1 = 0 := by
      have h1 : r' * (v₂ j 1 - c' 1) + c' 1 ≥ 0 := by
        simpa [AffineMap.homothety_apply] using himg_v₂.2.1
      have h2 : r' * (w₂ 1 - c' 1) + c' 1 = 0 := by
        have := congrArg (fun z : E2 ↦ z 1) hw₂_eq
        simpa [AffineMap.homothety_apply, v₂, mkE2] using this
      have hv2j1 : v₂ j 1 = 0 := rfl
      rw [hv2j1] at h1
      have hw21 : 0 ≤ w₂ 1 := hw₂.2.1
      nlinarith
    have hc_eq : c' = mkE2 0 0 := by
      ext k; fin_cases k <;> simp [mkE2, hc'0, hc'1]
    have hr_match : r' = lam' i j hij := by
      have h2 := congrArg (fun z : E2 ↦ z 1) hw₁_eq
      simp only [AffineMap.homothety_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        vsub_eq_sub, vadd_eq_add, smul_eq_mul, hc'1, sub_zero, add_zero, v₁, mkE2_one] at h2
      have h1 : 4 - ((i.1 : ℝ) + 1) ≤ r' * (4 - ((j.1 : ℝ) + 1)) := by
        have h1' := himg_v₁.2.2
        simp only [AffineMap.homothety_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          vsub_eq_sub, vadd_eq_add, smul_eq_mul, hc'0, hc'1, sub_zero, add_zero, v₁, mkE2_zero,
          mkE2_one] at h1'
        linarith
      have hw1_0 : w₁ 0 = 0 := by
        have h0 := congrArg (fun z : E2 ↦ z 0) hw₁_eq
        simp only [AffineMap.homothety_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          vsub_eq_sub, vadd_eq_add, smul_eq_mul, hc'0, sub_zero, add_zero, v₁, mkE2_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hr'_pos.ne'
      have hw1_ge : 4 - ((j.1 : ℝ) + 1) ≤ w₁ 1 := by
        have := hw₁.2.2
        linarith
      have hw1_eq_val : w₁ 1 = 4 - ((j.1 : ℝ) + 1) := by
        refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) hw1_ge
        have hmul_lt := mul_lt_mul_of_pos_left hgt hr'_pos
        linarith
      rw [hw1_eq_val] at h2
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (simp [lam'] at h2 ⊢; linarith)
    rw [hc_eq, hr_match]

end UnboundedPolygons

/-! ### Half-Space Translates and Reader's Exercise -/

section HalfSpacesAndExercise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For parallel half-spaces $H_i = \{x \in E \mid t_i \le \langle x, u \rangle\}$ ($\|u\| = 1$),
every $r > 1$ and every $v \perp u$ yields a homothety of ratio $r$ and center
$((t_i - r t_j)/(1 - r)) u + v$ mapping $H_j$ onto $H_i$, so uniqueness fails. -/
theorem halfspace_translates_nonunique {u : E} (hu : ‖u‖ = 1) (t₁ t₂ : ℝ)
    {r : ℝ} (hr : 1 < r) (v : E) (hv : ⟪v, u⟫ = 0) :
    let H : ℝ → Set E := fun t ↦ {x : E | t ≤ ⟪x, u⟫}
    let c : E := ((t₁ - r * t₂) / (1 - r)) • u + v
    (AffineMap.homothety c r) '' H t₂ = H t₁ := by
  intro H c
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.ne
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hcu : ⟪c, u⟫ = (t₁ - r * t₂) / (1 - r) := by
    dsimp only [c]
    rw [inner_add_left, real_inner_smul_left, huu, hv, mul_one, add_zero]
  have hrel : r * (t₂ - ⟪c, u⟫) + ⟪c, u⟫ = t₁ := by
    rw [hcu]
    field_simp
    ring
  ext y
  simp only [H, Set.mem_image, Set.mem_ofPred_eq, AffineMap.homothety_apply, vsub_eq_sub,
    vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [inner_add_left, real_inner_smul_left, inner_sub_left]
    nlinarith
  · intro hy
    refine ⟨r⁻¹ • (y - c) + c, ?_, ?_⟩
    · rw [inner_add_left, real_inner_smul_left, inner_sub_left]
      have h1' : t₁ - ⟪c, u⟫ ≤ ⟪y, u⟫ - ⟪c, u⟫ := sub_le_sub_right hy _
      have h2' : r⁻¹ * (t₁ - ⟪c, u⟫) = t₂ - ⟪c, u⟫ := by
        rw [inv_mul_eq_div, div_eq_iff hr_pos.ne']
        linarith
      nlinarith [inv_nonneg.mpr hr_pos.le]
    · rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, sub_add_cancel]

/-- **Failure of unique homothety for half-space translates** (Lassak, `arXiv:2104.06343`,
Section 2): for any unit vector `u` and any family `t : Fin (n + 1) → ℝ` of half-space
translates, no pair `i < j` admits a unique homothety of ratio `> 1` mapping
`{x : E | t j ≤ ⟪x, u⟫}` onto `{x : E | t i ≤ ⟪x, u⟫}`. -/
theorem halfspace_translates_not_existsUnique {u : E} (hu : ‖u‖ = 1) {n : ℕ}
    (t : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (_hij : i < j) :
    ¬ ∃! h : E →ᵃ[ℝ] E, IsGtOneHomothety h ∧
      h '' {x : E | t j ≤ ⟪x, u⟫} = {x : E | t i ≤ ⟪x, u⟫} := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  have hntriv : Nontrivial E := ⟨⟨u, 0, hu_ne⟩⟩
  rintro ⟨h, _, hunique⟩
  let c₂ : E := ((t i - (2 : ℝ) * t j) / (1 - (2 : ℝ))) • u + 0
  let c₃ : E := ((t i - (3 : ℝ) * t j) / (1 - (3 : ℝ))) • u + 0
  have himg₂ : (AffineMap.homothety c₂ (2 : ℝ)) '' {x : E | t j ≤ ⟪x, u⟫} =
      {x : E | t i ≤ ⟪x, u⟫} :=
    halfspace_translates_nonunique hu (t i) (t j) (r := (2 : ℝ)) (by norm_num) 0
      (inner_zero_left u)
  have himg₃ : (AffineMap.homothety c₃ (3 : ℝ)) '' {x : E | t j ≤ ⟪x, u⟫} =
      {x : E | t i ≤ ⟪x, u⟫} :=
    halfspace_translates_nonunique hu (t i) (t j) (r := (3 : ℝ)) (by norm_num) 0
      (inner_zero_left u)
  have h₂ : AffineMap.homothety c₂ (2 : ℝ) = h :=
    hunique (AffineMap.homothety c₂ (2 : ℝ)) ⟨⟨c₂, (2 : ℝ), by norm_num, rfl⟩, himg₂⟩
  have h₃ : AffineMap.homothety c₃ (3 : ℝ) = h :=
    hunique (AffineMap.homothety c₃ (3 : ℝ)) ⟨⟨c₃, (3 : ℝ), by norm_num, rfl⟩, himg₃⟩
  have hrat : (2 : ℝ) = 3 := homothety_ratio_eq_of_eq (h₂.trans h₃.symm)
  norm_num at hrat

/-- **Non-coplanar centers for half-space translates** (Lassak, `arXiv:2104.06343`, Section 2):
In any $n$-dimensional Euclidean space ($n \ge 2$), there exist $n + 1$ nested translates of a
half-space and homotheties of ratios $> 1$ mapping each translate onto each preceding one whose
$n(n + 1)/2$ centers do not lie in any single hyperplane. -/
theorem halfspace_translates_not_coplanar [FiniteDimensional ℝ E] {n : ℕ} (hn : 2 ≤ n)
    (hdim : Module.finrank ℝ E = n) :
    ∃ (u : E) (t : Fin (n + 1) → ℝ)
      (b : ∀ (i j : Fin (n + 1)), i < j → E) (lam : ∀ (i j : Fin (n + 1)), i < j → ℝ),
      ‖u‖ = 1 ∧ StrictAnti t ∧
      (∀ (i j : Fin (n + 1)) (hij : i < j), 1 < lam i j hij) ∧
      (∀ (i j : Fin (n + 1)) (hij : i < j),
        (AffineMap.homothety (b i j hij) (lam i j hij)) '' {x : E | t j ≤ ⟪x, u⟫} =
          {x : E | t i ≤ ⟪x, u⟫}) ∧
      ¬ ∃ H : AffineSubspace ℝ E, H.IsHyperplane ∧
        ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ H := by
  let b_orth : OrthonormalBasis (Fin n) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let i0_n : Fin n := ⟨0, by omega⟩
  let u : E := b_orth i0_n
  have hu : ‖u‖ = 1 := b_orth.orthonormal.1 i0_n
  let t : Fin (n + 1) → ℝ := fun i ↦ -(i.1 : ℝ)
  let lam : ∀ (i j : Fin (n + 1)), i < j → ℝ := fun _ _ _ ↦ 2
  let v : ∀ (i j : Fin (n + 1)), i < j → E := fun i j _ ↦
    if h : i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ n - 1 then b_orth ⟨j.1, by omega⟩ else 0
  let b : ∀ (i j : Fin (n + 1)), i < j → E := fun i j hij ↦
    ((t i - 2 * t j) / (1 - 2)) • u + v i j hij
  refine ⟨u, t, b, lam, hu, fun _ _ hij ↦ neg_lt_neg (Nat.cast_lt.mpr hij),
    fun _ _ _ ↦ by dsimp only [lam]; norm_num, fun i j hij ↦ ?_, ?_⟩
  · refine halfspace_translates_nonunique hu (t i) (t j) (by norm_num) (v i j hij) ?_
    dsimp only [v]
    split_ifs with h
    · refine b_orth.orthonormal.2 fun heq ↦ ?_
      have := congrArg Fin.val heq; dsimp only [i0_n] at this; omega
    · exact inner_zero_left u
  · rintro ⟨H, hH, hbH⟩
    let i0 : Fin (n + 1) := ⟨0, by omega⟩
    let i1 : Fin (n + 1) := ⟨1, by omega⟩
    let in_ : Fin (n + 1) := ⟨n, by omega⟩
    have h0n : i0 < in_ := Fin.lt_def.mpr (by dsimp only [i0, in_]; omega)
    have h1n : i1 < in_ := Fin.lt_def.mpr (by dsimp only [i1, in_]; omega)
    have hb0n : b i0 in_ h0n = (-2 * (n : ℝ)) • u := by
      have hnot : ¬ (i0.1 = 0 ∧ 1 ≤ in_.1 ∧ in_.1 ≤ n - 1) := by
        dsimp only [i0, in_]; omega
      have hv0n : v i0 in_ h0n = 0 := by
        simp only [v, hnot, ↓reduceDIte]
      have hsc : ((t i0 - 2 * t in_) / (1 - 2)) = -2 * (n : ℝ) := by
        dsimp only [t, i0, in_]; simp only [Nat.cast_zero]; ring
      dsimp only [b]; rw [hv0n, add_zero, hsc]
    have hb1n : b i1 in_ h1n = (1 - 2 * (n : ℝ)) • u := by
      have hnot : ¬ (i1.1 = 0 ∧ 1 ≤ in_.1 ∧ in_.1 ≤ n - 1) := by
        dsimp only [i1, in_]; omega
      have hv1n : v i1 in_ h1n = 0 := by
        simp only [v, hnot, ↓reduceDIte]
      have hsc : ((t i1 - 2 * t in_) / (1 - 2)) = 1 - 2 * (n : ℝ) := by
        dsimp only [t, i1, in_]; simp only [Nat.cast_one]; ring
      dsimp only [b]; rw [hv1n, add_zero, hsc]
    have hu_mem : u ∈ H.direction := by
      have hdiff : b i1 in_ h1n -ᵥ b i0 in_ h0n ∈ H.direction :=
        AffineSubspace.vsub_mem_direction (hbH i1 in_ h1n) (hbH i0 in_ h0n)
      rw [vsub_eq_sub, hb1n, hb0n] at hdiff
      have heq : (1 - 2 * (n : ℝ)) • u - (-2 * (n : ℝ)) • u = u := by module
      rwa [heq] at hdiff
    have hb_orth_mem : ∀ k : Fin n, b_orth k ∈ H.direction := by
      intro k
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = i0_n := Fin.ext hk0
        exact hk_eq ▸ hu_mem
      · let jk : Fin (n + 1) := ⟨k.1, by omega⟩
        have h0k : i0 < jk := Fin.lt_def.mpr (by dsimp only [i0, jk]; omega)
        have hbk : b i0 jk h0k = (-2 * (k.1 : ℝ)) • u + b_orth k := by
          have hvk : v i0 jk h0k = b_orth k := by
            have hcond : i0.1 = 0 ∧ 1 ≤ jk.1 ∧ jk.1 ≤ n - 1 :=
              ⟨rfl, by dsimp only [jk]; omega, by dsimp only [jk]; omega⟩
            dsimp only [v]
            rw [dite_eq_left_of_eq_true (eq_true hcond)]
          have hsc : ((t i0 - 2 * t jk) / (1 - 2)) = -2 * (k.1 : ℝ) := by
            dsimp only [t, i0, jk]
            simp only [Nat.cast_zero]
            ring
          dsimp only [b]
          rw [hvk, hsc]
        have hdiff : b i0 jk h0k -ᵥ b i0 in_ h0n ∈ H.direction :=
          AffineSubspace.vsub_mem_direction (hbH i0 jk h0k) (hbH i0 in_ h0n)
        rw [vsub_eq_sub, hbk, hb0n] at hdiff
        have hsub := Submodule.sub_mem _ hdiff
          (Submodule.smul_mem _ (2 * (n : ℝ) - 2 * (k.1 : ℝ)) hu_mem)
        have heq : ((-2 * (k.1 : ℝ)) • u + b_orth k - (-2 * (n : ℝ)) • u) -
            (2 * (n : ℝ) - 2 * (k.1 : ℝ)) • u = b_orth k := by module
        rwa [heq] at hsub
    have hdir_top : H.direction = ⊤ := by
      rw [eq_top_iff, ← b_orth.toBasis.span_eq, Submodule.span_le]
      rintro _ ⟨k, rfl⟩; exact hb_orth_mem k
    exact hH.isCoatom_direction.1 hdir_top

/-- **Reader's exercise** (Lassak, `arXiv:2104.06343`, Section 2, final sentence):
Even without assuming uniqueness of homotheties, if sets $C_1, \dots, C_{n+1} \subset E^n$
(`1 ≤ n`) admit *some* homothety of ratio $> 1$ mapping $C_j$ onto $C_i$ for every $i < j$,
then there exists a choice of homotheties $h_{ij}$ of ratios $> 1$ mapping $C_j$ onto $C_i$
whose $n(n+1)/2$ centers lie in a single hyperplane of $E^n$. -/
theorem exists_hyperplane_homotheties_of_exists {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AffineSpace V P] [FiniteDimensional ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ V = n) (C : Fin (n + 1) → Set P)
    (hex : ∀ (i j : Fin (n + 1)) (_hij : i < j),
      ∃ (c : P) (r : ℝ), 1 < r ∧ (AffineMap.homothety c r) '' C j = C i) :
    ∃ (b : ∀ (i j : Fin (n + 1)), i < j → P) (lam : ∀ (i j : Fin (n + 1)), i < j → ℝ),
      (∀ (i j : Fin (n + 1)) (hij : i < j), 1 < lam i j hij) ∧
      (∀ (i j : Fin (n + 1)) (hij : i < j),
        (AffineMap.homothety (b i j hij) (lam i j hij)) '' C j = C i) ∧
      ∃ H : AffineSubspace ℝ P, H.IsHyperplane ∧
        ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ∈ H := by
  have hntriv : Nontrivial V := (Module.finrank_pos_iff (R := ℝ) (M := V)).mp (by omega)
  have hneP : Nonempty P := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨v₀, v₁, hv01⟩ := hntriv
    exact hv01 (False.elim (h.false (Classical.arbitrary _)))
  obtain ⟨o_last⟩ := hneP
  let step : ℕ → P × ℝ := fun k ↦
    if hk : k < n then
      let hexk := hex ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ (Nat.lt_succ_self k)
      (hexk.choose, hexk.choose_spec.choose)
    else (o_last, 2)
  have hstep_prop : ∀ (k : ℕ) (hk : k < n),
      1 < (step k).2 ∧
        (AffineMap.homothety (step k).1 (step k).2) ''
          C ⟨k + 1, Nat.succ_lt_succ hk⟩ = C ⟨k, Nat.lt_succ_of_lt hk⟩ := by
    intro k hk
    simp only [step, hk, ↓reduceDIte]
    exact (hex ⟨k, Nat.lt_succ_of_lt hk⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩
      (Nat.lt_succ_self k)).choose_spec.choose_spec
  let chain : ℕ → ℕ → P × ℝ := Nat.rec step fun _ ih k ↦
    let s := step k
    let t := ih (k + 1)
    if hprod : s.2 * t.2 ≠ 1 then
      ((homothety_comp_homothety s.1 t.1 hprod).choose, s.2 * t.2)
    else (o_last, 2)
  have hchain_zero : ∀ k : ℕ, chain 0 k = step k := fun _ ↦ rfl
  have hchain_succ : ∀ d k : ℕ,
      1 < (step k).2 → 1 < (chain d (k + 1)).2 →
      ∃ c₃ : P,
        (AffineMap.homothety (step k).1 (step k).2).comp
          (AffineMap.homothety (chain d (k + 1)).1 (chain d (k + 1)).2) =
        AffineMap.homothety c₃ ((step k).2 * (chain d (k + 1)).2) ∧
        chain (d + 1) k = (c₃, (step k).2 * (chain d (k + 1)).2) := by
    intro d k hs ht
    have hprod : (step k).2 * (chain d (k + 1)).2 ≠ 1 := by nlinarith
    refine ⟨(homothety_comp_homothety (step k).1 (chain d (k + 1)).1 hprod).choose,
      (homothety_comp_homothety (step k).1 (chain d (k + 1)).1 hprod).choose_spec, ?_⟩
    change (if h : (step k).2 * (chain d (k + 1)).2 ≠ 1 then
      ((homothety_comp_homothety (step k).1 (chain d (k + 1)).1 h).choose,
        (step k).2 * (chain d (k + 1)).2)
      else (o_last, 2)) = _
    split_ifs
    rfl
  have hchain_prop : ∀ (d k : ℕ) (hdk : k + (d + 1) ≤ n),
      1 < (chain d k).2 ∧
        (AffineMap.homothety (chain d k).1 (chain d k).2) ''
          C ⟨k + (d + 1), by omega⟩ = C ⟨k, by omega⟩ := by
    intro d
    induction d with
    | zero =>
        intro k hk
        rw [hchain_zero]
        simpa using hstep_prop k (by omega)
    | succ d ih =>
        intro k hk
        obtain ⟨hs_gt, hs_map⟩ := hstep_prop k (by omega)
        obtain ⟨ht_gt, ht_map⟩ := ih (k + 1) (by omega)
        obtain ⟨c₃, hc₃, hdef⟩ := hchain_succ d k hs_gt ht_gt
        rw [hdef]
        refine ⟨by nlinarith, ?_⟩
        have hidx : (⟨k + 1 + (d + 1), by omega⟩ : Fin (n + 1)) =
            ⟨k + (d + 1 + 1), by omega⟩ := by
          ext; dsimp only; omega
        rw [← hc₃, AffineMap.coe_comp, Set.image_comp, ← hidx, ht_map, hs_map]
  have hcomp_chain : ∀ (d₁ d₂ k : ℕ) (hsum : k + (d₁ + d₂ + 2) ≤ n),
      (AffineMap.homothety (chain d₁ k).1 (chain d₁ k).2).comp
        (AffineMap.homothety (chain d₂ (k + (d₁ + 1))).1 (chain d₂ (k + (d₁ + 1))).2) =
      AffineMap.homothety (chain (d₁ + d₂ + 1) k).1 (chain (d₁ + d₂ + 1) k).2 := by
    intro d₁
    induction d₁ with
    | zero =>
        intro d₂ k hsum
        obtain ⟨hs_gt, _⟩ := hstep_prop k (by omega)
        obtain ⟨ht_gt, _⟩ := hchain_prop d₂ (k + 1) (by omega)
        obtain ⟨c₃, hc₃, hdef⟩ := hchain_succ d₂ k hs_gt ht_gt
        have h0d : 0 + d₂ + 1 = d₂ + 1 := by omega
        rw [hchain_zero, h0d, hdef]
        exact hc₃
    | succ d₁ ih =>
        intro d₂ k hsum
        obtain ⟨hs_gt, _⟩ := hstep_prop k (by omega)
        obtain ⟨ht1_gt, _⟩ := hchain_prop d₁ (k + 1) (by omega)
        obtain ⟨ht2_gt, _⟩ := hchain_prop (d₁ + d₂ + 1) (k + 1) (by omega)
        obtain ⟨c₁, hc₁, hdef₁⟩ := hchain_succ d₁ k hs_gt ht1_gt
        obtain ⟨c₂, hc₂, hdef₂⟩ := hchain_succ (d₁ + d₂ + 1) k hs_gt ht2_gt
        have hassoc : d₁ + 1 + d₂ + 1 = (d₁ + d₂ + 1) + 1 := by omega
        have hk_idx : k + (d₁ + 1 + 1) = (k + 1) + (d₁ + 1) := by omega
        rw [hdef₁, hassoc, hdef₂, hk_idx, ← hc₁, ← hc₂, AffineMap.comp_assoc,
          ih d₂ (k + 1) (by omega)]
  let b : ∀ (i j : Fin (n + 1)), i < j → P := fun i j _ ↦ (chain (j.1 - i.1 - 1) i.1).1
  let lam : ∀ (i j : Fin (n + 1)), i < j → ℝ := fun i j _ ↦ (chain (j.1 - i.1 - 1) i.1).2
  have hlam_gt : ∀ (i j : Fin (n + 1)) (hij : i < j), 1 < lam i j hij := fun i j hij ↦
    (hchain_prop (j.1 - i.1 - 1) i.1 (by omega)).1
  have hmap : ∀ (i j : Fin (n + 1)) (hij : i < j),
      (AffineMap.homothety (b i j hij) (lam i j hij)) '' C j = C i := by
    intro i j hij
    have hm := (hchain_prop (j.1 - i.1 - 1) i.1 (by omega)).2
    have hidx : (⟨i.1 + (j.1 - i.1 - 1 + 1), by omega⟩ : Fin (n + 1)) = j := by
      ext; dsimp only; omega
    have hi_idx : (⟨i.1, by omega⟩ : Fin (n + 1)) = i := by
      ext; rfl
    rw [hidx, hi_idx] at hm
    exact hm
  have hcomp_eq : ∀ (p q r : Fin (n + 1)) (hpq : p < q) (hqr : q < r),
      (AffineMap.homothety (b p q hpq) (lam p q hpq)).comp
        (AffineMap.homothety (b q r hqr) (lam q r hqr)) =
      AffineMap.homothety (b p r (hpq.trans hqr)) (lam p r (hpq.trans hqr)) := by
    intro p q r hpq hqr
    have hc := hcomp_chain (q.1 - p.1 - 1) (r.1 - q.1 - 1) p.1 (by omega)
    have hq_idx : p.1 + (q.1 - p.1 - 1 + 1) = q.1 := by omega
    have hr_idx : (q.1 - p.1 - 1) + (r.1 - q.1 - 1) + 1 = r.1 - p.1 - 1 := by omega
    rw [hq_idx, hr_idx] at hc
    exact hc
  refine ⟨b, lam, hlam_gt, hmap, ?_⟩
  have hcoc : ∀ (p q r : Fin (n + 1)) (hpq : p < q) (hqr : q < r),
      (lam p q hpq)⁻¹ * lam p r (hpq.trans hqr) * (lam q r hqr)⁻¹ = 1 := by
    intro p q r hpq hqr
    have hprod_gt : 1 < lam p q hpq * lam q r hqr := by
      nlinarith [hlam_gt p q hpq, hlam_gt q r hqr]
    obtain ⟨c₃, hc₃⟩ := homothety_comp_homothety (b p q hpq) (b q r hqr) hprod_gt.ne'
    have heq := hc₃.symm.trans (hcomp_eq p q r hpq hqr)
    have hrat : lam p q hpq * lam q r hqr = lam p r (hpq.trans hqr) :=
      homothety_ratio_eq_of_eq heq
    have hpq0 : lam p q hpq ≠ 0 := (zero_lt_one.trans (hlam_gt p q hpq)).ne'
    have hqr0 : lam q r hqr ≠ 0 := (zero_lt_one.trans (hlam_gt q r hqr)).ne'
    rw [← hrat]
    field_simp
  let o : Fin (n + 1) → P := fun i ↦
    if h : i < Fin.last n then
      AffineMap.homothety (b i (Fin.last n) h) (lam i (Fin.last n) h) o_last
    else o_last
  have ho_last : o (Fin.last n) = o_last := by
    simp only [o, lt_irrefl, ↓reduceDIte]
  have ho_map : ∀ (i j : Fin (n + 1)) (hij : i < j),
      AffineMap.homothety (b i j hij) (lam i j hij) (o j) = o i := by
    intro i j hij
    have hi_lt : i < Fin.last n := lt_of_lt_of_le hij (Fin.le_last j)
    have hoi : o i =
        AffineMap.homothety (b i (Fin.last n) hi_lt) (lam i (Fin.last n) hi_lt) o_last := by
      simp only [o, hi_lt, ↓reduceDIte]
    rcases eq_or_lt_of_le (Fin.le_last j) with hj_eq | hj_lt
    · subst hj_eq
      rw [ho_last, hoi]
    · have hoj : o j =
          AffineMap.homothety (b j (Fin.last n) hj_lt) (lam j (Fin.last n) hj_lt) o_last := by
        simp only [o, hj_lt, ↓reduceDIte]
      rw [hoj, hoi, ← AffineMap.comp_apply, hcomp_eq i j (Fin.last n) hij hj_lt]
  by_cases ha : AffineIndependent ℝ o
  · have hb_ne_left : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ o i := by
      intro i j hij hbi
      have hfix := ho_map i j hij
      rw [hbi] at hfix
      have hfix' : AffineMap.homothety (o i) (lam i j hij) (o j) =
          AffineMap.homothety (o i) (lam i j hij) (o i) :=
        hfix.trans (AffineMap.homothety_apply_same (o i) (lam i j hij)).symm
      have hoji : o j = o i :=
        AffineMap.homothety_injective (o i) (zero_lt_one.trans (hlam_gt i j hij)).ne' hfix'
      exact ha.injective.ne hij.ne hoji.symm
    have hb_ne_right : ∀ (i j : Fin (n + 1)) (hij : i < j), b i j hij ≠ o j := by
      intro i j hij hbj
      have hfix := ho_map i j hij
      rw [hbj, AffineMap.homothety_apply_same] at hfix
      exact ha.injective.ne hij.ne hfix.symm
    exact (proposition_1 hn hdim ha hb_ne_left hb_ne_right ho_map).mpr hcoc
  · refine proposition_1_dependent_if hn hdim ha fun i j hij ↦ ?_
    have hmem := homothety_center_mem_line (hlam_gt i j hij).ne' (ho_map i j hij)
    rwa [Set.pair_comm] at hmem

end HalfSpacesAndExercise

end Papers.arxiv_2104_06343
