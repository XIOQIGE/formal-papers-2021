module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabil Mlaiki, Nihal Özgür, and Nihal Taş,
   "New fixed-circle results related to $F_{c}$-contractive and $F_{c}$-expanding mappings on
   metric spaces", arXiv:2101.10770 (v1), https://arxiv.org/abs/2101.10770. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2101_10770.Defs
public import PaperLib.Topology.FixedPoint.FixedCircle

/-!
# $F_c$-Expanding Mappings and Fixed-Circle Theorem (`arXiv:2101.10770`, Section 3 Part 2)

Formalization of Section 3 Part 2 (lines 994–1093) of Mlaiki, Özgür, and Taş
(`Fixed_disc_first.tex`, `arXiv:2101.10770v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- the projection, congruence, and strict distance-expansion API for `IsFCircleExpandingAt` and
  `IsFCircleExpanding` (Definition 3.9, imported from `Papers.arxiv_2101_10770.Defs`);
- the fixed-disc and fixed-circle theorem (Theorem 3.10) for surjective $F_c$-expanding
  mappings via right inverses, including center fixation and sub-radius circle fixation;
- the five-point surjective $F_c$-expanding example `exampleF11` on `Example34Space` (Example
  3.11) fixing $C_{4, 1} = \{3, 5\}$, and the four-point non-surjective sharpness example
  `exampleF12` on `Example35Space` (Remark 3.12) failing to fix $C_{4, 1}$.
-/

namespace Papers.arxiv_2101_10770

public section

section FCircleExpandingAPI

open Set

variable {X : Type*} [PseudoMetricSpace X] {F : ℝ → ℝ} {t : ℝ} {u₀ : X} {f : X → X}

/-- The control function $F$ of an $(F, t)$-circle expanding map belongs to Wardowski's family
$\mathcal{F}$. -/
lemma IsFCircleExpandingAt.isWardowskiFunction (h : IsFCircleExpandingAt F t u₀ f) :
    IsWardowskiFunction F :=
  (isFCircleExpandingAt_iff.mp h).1

/-- The shift constant $t$ of an $(F, t)$-circle expanding map is strictly negative. -/
lemma IsFCircleExpandingAt.t_neg (h : IsFCircleExpandingAt F t u₀ f) : t < 0 :=
  (isFCircleExpandingAt_iff.mp h).2.1

/-- For an $(F, t)$-circle expanding map at $u_0$, every non-fixed point $u$ satisfies
$d(u_0, fu) > 0$. -/
lemma IsFCircleExpandingAt.dist_center_apply_pos (h : IsFCircleExpandingAt F t u₀ f) {u : X}
    (hu : 0 < dist u (f u)) : 0 < dist u₀ (f u) :=
  ((isFCircleExpandingAt_iff.mp h).2.2 u hu).1

/-- Expanding shift inequality $F(d(u, fu)) \le F(d(u_0, fu)) + t$ whenever $d(u, fu) > 0$. -/
lemma IsFCircleExpandingAt.le_add_t (h : IsFCircleExpandingAt F t u₀ f) {u : X}
    (hu : 0 < dist u (f u)) : F (dist u (f u)) ≤ F (dist u₀ (f u)) + t :=
  ((isFCircleExpandingAt_iff.mp h).2.2 u hu).2

/-- Congruence of `IsFCircleExpandingAt` under pointwise agreement of $F_1, F_2$ on
$(0, \infty)$. -/
theorem IsFCircleExpandingAt.congr {F₁ F₂ : ℝ → ℝ} (h : IsFCircleExpandingAt F₁ t u₀ f)
    (heq : EqOn F₁ F₂ (Ioi 0)) : IsFCircleExpandingAt F₂ t u₀ f := by
  refine isFCircleExpandingAt_iff.mpr ⟨h.isWardowskiFunction.congr heq, h.t_neg, fun u hu ↦ ?_⟩
  have hpos := h.dist_center_apply_pos hu
  have hle := h.le_add_t hu
  rw [heq hu, heq hpos] at hle
  exact ⟨hpos, hle⟩

/-- Two functions agreeing on $(0, \infty)$ define the same $(F, t)$-circle expanding maps. -/
theorem isFCircleExpandingAt_congr {F₁ F₂ : ℝ → ℝ} (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsFCircleExpandingAt F₁ t u₀ f ↔ IsFCircleExpandingAt F₂ t u₀ f :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Witness constructor from `IsFCircleExpandingAt` to `IsFCircleExpanding`. -/
lemma IsFCircleExpandingAt.isFCircleExpanding (h : IsFCircleExpandingAt F t u₀ f) :
    IsFCircleExpanding u₀ f :=
  isFCircleExpanding_iff.mpr ⟨F, t, h⟩

/-- Every $(F, t)$-circle expanding map satisfies $d(u, fu) < d(u_0, fu)$ whenever
$d(u, fu) > 0$. -/
lemma IsFCircleExpandingAt.dist_lt_dist_center_apply (h : IsFCircleExpandingAt F t u₀ f) {u : X}
    (hu : 0 < dist u (f u)) : dist u (f u) < dist u₀ (f u) :=
  h.isWardowskiFunction.lt_of_add_le (neg_pos.mpr h.t_neg) (by linarith [h.le_add_t hu])
    hu (h.dist_center_apply_pos hu)

/-- Every $F_c$-expanding map satisfies $d(u, fu) < d(u_0, fu)$ whenever $d(u, fu) > 0$. -/
lemma IsFCircleExpanding.dist_lt_dist_center_apply (h : IsFCircleExpanding u₀ f) {u : X}
    (hu : 0 < dist u (f u)) : dist u (f u) < dist u₀ (f u) :=
  let ⟨_, _, hFt⟩ := isFCircleExpanding_iff.mp h
  hFt.dist_lt_dist_center_apply hu

end FCircleExpandingAPI

section Theorem32

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {F : ℝ → ℝ} {t : ℝ} {u₀ : X} {f : X → X}

/-- Any right inverse $g$ of an $(F, t)$-circle expanding map $f$ centered at $u_0$ is an
$(F, -t)$-circle contraction centered at $u_0$. -/
theorem IsFCircleExpandingAt.isFCircleContractionAt_rightInverse
    (h : IsFCircleExpandingAt F t u₀ f) {g : X → X} (hg : Function.RightInverse g f) :
    IsFCircleContractionAt F (-t) u₀ g := by
  refine isFCircleContractionAt_iff.mpr
    ⟨h.isWardowskiFunction, neg_pos.mpr h.t_neg, fun u hu ↦ ?_⟩
  have hgu_pos : 0 < dist (g u) (f (g u)) := by rwa [hg u, dist_comm]
  have hcenter : 0 < dist u₀ u := by
    simpa only [hg u] using h.dist_center_apply_pos hgu_pos
  have hle : -t + F (dist u (g u)) ≤ F (dist u₀ u) := by
    have hstep := h.le_add_t hgu_pos
    rw [hg u, dist_comm (g u) u] at hstep
    linarith
  exact ⟨hcenter, hle⟩

/-- Any right inverse of an $F_c$-expanding map centered at $u_0$ is an $F_c$-contraction
centered at $u_0$. -/
theorem IsFCircleExpanding.isFCircleContraction_rightInverse (h : IsFCircleExpanding u₀ f)
    {g : X → X} (hg : Function.RightInverse g f) : IsFCircleContraction u₀ g :=
  let ⟨_, _, hFt⟩ := isFCircleExpanding_iff.mp h
  (hFt.isFCircleContractionAt_rightInverse hg).isFCircleContraction

end Pseudo

section Metric

variable {X : Type*} [MetricSpace X] {F : ℝ → ℝ} {t : ℝ} {u₀ : X} {f : X → X}

/-- On a metric space, an $(F, t)$-circle expanding map admitting a right inverse fixes its
center $u_0$. -/
theorem IsFCircleExpandingAt.apply_center_of_rightInverse (h : IsFCircleExpandingAt F t u₀ f)
    {g : X → X} (hg : Function.RightInverse g f) : f u₀ = u₀ := by
  have hg₀ : g u₀ = u₀ := (h.isFCircleContractionAt_rightInverse hg).apply_center
  calc f u₀ = f (g u₀) := by rw [hg₀]
    _ = u₀ := hg u₀

/-- On a metric space, every surjective $F_c$-expanding map centered at $u_0$ fixes its center
$u_0$. -/
theorem IsFCircleExpanding.apply_center_of_surjective (h : IsFCircleExpanding u₀ f)
    (hsurj : f.Surjective) : f u₀ = u₀ :=
  let ⟨_, _, hFt⟩ := isFCircleExpanding_iff.mp h
  hFt.apply_center_of_rightInverse (Function.rightInverse_surjInv hsurj)

/-- On a metric space, an $(F, t)$-circle expanding map fixes the closed disc of radius
`fixedCircleRadius g` centered at $u_0$ for any right inverse $g$ of $f$. -/
theorem IsFCircleExpandingAt.isFixedDisc_rightInverse (h : IsFCircleExpandingAt F t u₀ f)
    {g : X → X} (hg : Function.RightInverse g f) :
    Function.IsFixedDisc f u₀ (fixedCircleRadius g) := by
  rw [Function.isFixedDisc_iff]
  intro v hv
  have hgv : g v = v :=
    (h.isFCircleContractionAt_rightInverse hg).isFixedDisc_fixedCircleRadius.apply_eq hv
  calc f v = f (g v) := by rw [hgv]
    _ = v := hg v

/-- On a metric space, an $(F, t)$-circle expanding map fixes the circle of radius
`fixedCircleRadius g` centered at $u_0$ for any right inverse $g$ of $f$. -/
theorem IsFCircleExpandingAt.isFixedCircle_rightInverse (h : IsFCircleExpandingAt F t u₀ f)
    {g : X → X} (hg : Function.RightInverse g f) :
    Function.IsFixedCircle f u₀ (fixedCircleRadius g) :=
  (h.isFixedDisc_rightInverse hg).isFixedCircle

/-- On a metric space, an $(F, t)$-circle expanding map fixes every circle centered at $u_0$
of radius $\rho < \mathrm{fixedCircleRadius}(g)$ for any right inverse $g$ of $f$. -/
theorem IsFCircleExpandingAt.isFixedCircle_of_lt_rightInverse
    (h : IsFCircleExpandingAt F t u₀ f) {g : X → X} (hg : Function.RightInverse g f)
    {ρ : ℝ} (hρ : ρ < fixedCircleRadius g) :
    Function.IsFixedCircle f u₀ ρ :=
  (h.isFixedDisc_rightInverse hg).isFixedCircle_of_le hρ.le

/-- On a metric space, every surjective $F_c$-expanding map centered at $u_0$ fixes a closed disc
and its boundary circle centered at $u_0$ of nonnegative radius. -/
theorem IsFCircleExpanding.isFixedCircle_of_surjective (h : IsFCircleExpanding u₀ f)
    (hsurj : f.Surjective) :
    ∃ ρ ≥ 0, Function.IsFixedDisc f u₀ ρ ∧ Function.IsFixedCircle f u₀ ρ := by
  obtain ⟨F, t, hFt⟩ := isFCircleExpanding_iff.mp h
  let g := Function.surjInv hsurj
  have hg : Function.RightInverse g f := Function.rightInverse_surjInv hsurj
  exact ⟨fixedCircleRadius g, fixedCircleRadius_nonneg g,
    hFt.isFixedDisc_rightInverse hg, hFt.isFixedCircle_rightInverse hg⟩

/-- On a metric space, every surjective $F_c$-expanding map centered at $u_0$ admits a radius
$\sigma \ge 0$ such that $f$ fixes $C_{u_0, \sigma}$ as well as every sub-radius circle
$C_{u_0, r}$ with $r < \sigma$. -/
theorem IsFCircleExpanding.isFixedCircle_exists_and_forall_lt_of_surjective
    (h : IsFCircleExpanding u₀ f) (hsurj : f.Surjective) :
    ∃ σ ≥ 0, Function.IsFixedCircle f u₀ σ ∧ ∀ r < σ, Function.IsFixedCircle f u₀ r := by
  obtain ⟨F, t, hFt⟩ := isFCircleExpanding_iff.mp h
  let g := Function.surjInv hsurj
  have hg : Function.RightInverse g f := Function.rightInverse_surjInv hsurj
  exact ⟨fixedCircleRadius g, fixedCircleRadius_nonneg g,
    hFt.isFixedCircle_rightInverse hg,
    fun _ hr ↦ hFt.isFixedCircle_of_lt_rightInverse hg hr⟩

end Metric

end Theorem32

section Example34AndRemark

private lemma fixedCircleRadius_eq_of_const_dist {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {c : ℝ} (hne : ∃ x : X, f x ≠ x) (hconst : ∀ x : X, f x ≠ x → dist x (f x) = c) :
    fixedCircleRadius f = c := by
  refine le_antisymm ?_ ((le_fixedCircleRadius_iff_of_exists_ne hne).mpr fun x hx ↦
    (hconst x hx).ge)
  obtain ⟨x, hx⟩ := hne
  exact (fixedCircleRadius_le_dist_of_ne hx).trans_eq (hconst x hx)

/-- Five-point subspace $\{1, 2, 3, 4, 5\} \subset \mathbb{R}$ with the induced Euclidean
metric. -/
abbrev Example34Space := ({1, 2, 3, 4, 5} : Set ℝ)

/-- Surjective involution on `Example34Space` swapping $1 \leftrightarrow 2$ and fixing
$3, 4, 5$. -/
@[expose] noncomputable def exampleF11 (u : Example34Space) : Example34Space :=
  @ite _ (u.1 = 1) (Classical.propDecidable _) ⟨2, by simp⟩
    (@ite _ (u.1 = 2) (Classical.propDecidable _) ⟨1, by simp⟩ u)

/-- Unfolding identity for `exampleF11`. -/
lemma exampleF11_def (u : Example34Space) :
    exampleF11 u = @ite _ (u.1 = 1) (Classical.propDecidable _) ⟨2, by simp⟩
      (@ite _ (u.1 = 2) (Classical.propDecidable _) ⟨1, by simp⟩ u) := rfl

/-- Evaluation of `exampleF11` at $1$. -/
@[simp]
lemma exampleF11_one : exampleF11 ⟨1, by simp⟩ = ⟨2, by simp⟩ := by
  rw [exampleF11_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `exampleF11` at $2$. -/
@[simp]
lemma exampleF11_two : exampleF11 ⟨2, by simp⟩ = ⟨1, by simp⟩ := by
  rw [exampleF11_def, ite_eq_right_iff.mpr (by norm_num)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- `exampleF11` fixes every point of `Example34Space` other than $1$ and $2$. -/
lemma exampleF11_of_ne {u : Example34Space} (h1 : u.1 ≠ 1) (h2 : u.1 ≠ 2) :
    exampleF11 u = u := by
  rw [exampleF11_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h h2)

/-- `exampleF11` is its own right inverse on `Example34Space`. -/
lemma rightInverse_exampleF11 : Function.RightInverse exampleF11 exampleF11 := by
  intro u
  by_cases h1 : u.1 = 1
  · rw [show u = ⟨1, by simp⟩ from Subtype.ext h1, exampleF11_one, exampleF11_two]
  · by_cases h2 : u.1 = 2
    · rw [show u = ⟨2, by simp⟩ from Subtype.ext h2, exampleF11_two, exampleF11_one]
    · rw [exampleF11_of_ne h1 h2, exampleF11_of_ne h1 h2]

/-- `exampleF11` is surjective on `Example34Space`. -/
theorem surjective_exampleF11 : exampleF11.Surjective := fun u ↦
  ⟨exampleF11 u, rightInverse_exampleF11 u⟩

/-- `exampleF11` is an $F_c$-expanding map centered at $4$ with $F = \ln$ and $t = -\ln 2$. -/
theorem isFCircleExpandingAt_exampleF11 :
    IsFCircleExpandingAt Real.log (-Real.log 2) ⟨4, by simp⟩ exampleF11 := by
  refine isFCircleExpandingAt_iff.mpr
    ⟨isWardowskiFunction_real_log, neg_lt_zero.mpr (Real.log_pos one_lt_two), fun u hu ↦ ?_⟩
  by_cases h1 : u.1 = 1
  · have hu1 : u = ⟨1, by simp⟩ := Subtype.ext h1
    subst hu1
    rw [exampleF11_one, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  · by_cases h2 : u.1 = 2
    · have hu2 : u = ⟨2, by simp⟩ := Subtype.ext h2
      subst hu2
      rw [exampleF11_two, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      norm_num [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)]
    · rw [exampleF11_of_ne h1 h2, dist_self] at hu
      exact absurd hu (lt_irrefl 0)

/-- The minimal non-fixed displacement radius of `exampleF11` is $1$. -/
theorem fixedCircleRadius_exampleF11 : fixedCircleRadius exampleF11 = 1 := by
  refine fixedCircleRadius_eq_of_const_dist ⟨⟨1, by simp⟩, fun hEq ↦ ?_⟩ fun u hu ↦ ?_
  · have hval := congrArg Subtype.val hEq
    rw [exampleF11_one] at hval
    norm_num at hval
  · by_cases h1 : u.1 = 1
    · rw [show u = ⟨1, by simp⟩ from Subtype.ext h1, exampleF11_one, Subtype.dist_eq, Real.dist_eq]
      norm_num
    · by_cases h2 : u.1 = 2
      · rw [show u = ⟨2, by simp⟩ from Subtype.ext h2, exampleF11_two, Subtype.dist_eq,
          Real.dist_eq]
        norm_num
      · exact absurd (exampleF11_of_ne h1 h2) hu

/-- Identification of the sphere of radius $1$ around $4$ in `Example34Space` as $\{3, 5\}$. -/
theorem sphere_example34 :
    Metric.sphere (⟨4, by simp⟩ : Example34Space) 1 = {⟨3, by simp⟩, ⟨5, by simp⟩} := by
  ext u
  rw [Metric.mem_sphere, Subtype.dist_eq, Real.dist_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hdist ↦ ?_, ?_⟩
  · rcases u.2 with h | h | h | h | h
    · rw [h] at hdist; norm_num at hdist
    · rw [h] at hdist; norm_num at hdist
    · exact Or.inl (Subtype.ext h)
    · rw [h] at hdist; norm_num at hdist
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl) <;> norm_num

/-- `exampleF11` fixes the circle of radius $1$ centered at $4$ in `Example34Space`. -/
theorem isFixedCircle_exampleF11 :
    Function.IsFixedCircle exampleF11 ⟨4, by simp⟩ 1 := by
  simpa only [fixedCircleRadius_exampleF11] using
    isFCircleExpandingAt_exampleF11.isFixedCircle_rightInverse rightInverse_exampleF11

/-- Four-point subspace $\{1, 2, 3, 4\} \subset \mathbb{R}$ with the induced Euclidean metric. -/
abbrev Example35Space := ({1, 2, 3, 4} : Set ℝ)

/-- Non-surjective self-map on `Example35Space` sending $1 \mapsto 2$, $3 \mapsto 2$,
$2 \mapsto 1$, and $4 \mapsto 4$. -/
@[expose] noncomputable def exampleF12 (u : Example35Space) : Example35Space :=
  @ite _ (u.1 = 1 ∨ u.1 = 3) (Classical.propDecidable _) ⟨2, by simp⟩
    (@ite _ (u.1 = 2) (Classical.propDecidable _) ⟨1, by simp⟩ u)

/-- Unfolding identity for `exampleF12`. -/
lemma exampleF12_def (u : Example35Space) :
    exampleF12 u = @ite _ (u.1 = 1 ∨ u.1 = 3) (Classical.propDecidable _) ⟨2, by simp⟩
      (@ite _ (u.1 = 2) (Classical.propDecidable _) ⟨1, by simp⟩ u) := rfl

/-- Evaluation of `exampleF12` at $1$. -/
@[simp]
lemma exampleF12_one : exampleF12 ⟨1, by simp⟩ = ⟨2, by simp⟩ := by
  rw [exampleF12_def]
  split_ifs with h1 <;> first | rfl | exact absurd (Or.inl rfl) h1

/-- Evaluation of `exampleF12` at $2$. -/
@[simp]
lemma exampleF12_two : exampleF12 ⟨2, by simp⟩ = ⟨1, by simp⟩ := by
  rw [exampleF12_def]
  split_ifs with h1 h2
  · norm_num at h1
  · rfl
  · exact absurd rfl h2

/-- Evaluation of `exampleF12` at $3$. -/
@[simp]
lemma exampleF12_three : exampleF12 ⟨3, by simp⟩ = ⟨2, by simp⟩ := by
  rw [exampleF12_def]
  split_ifs with h1 <;> first | rfl | exact absurd (Or.inr rfl) h1

/-- Evaluation of `exampleF12` at $4$. -/
@[simp]
lemma exampleF12_four : exampleF12 ⟨4, by simp⟩ = ⟨4, by simp⟩ := by
  rw [exampleF12_def]
  split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h2
  · rfl

/-- `exampleF12` is not surjective on `Example35Space` because $3$ has no preimage. -/
theorem not_surjective_exampleF12 : ¬ exampleF12.Surjective := by
  intro hsurj
  obtain ⟨u, hu⟩ := hsurj ⟨3, by simp⟩
  have hval := congrArg Subtype.val hu
  rcases u.2 with h | h | h | h
  · rw [show u = ⟨1, by simp⟩ from Subtype.ext h, exampleF12_one] at hval; norm_num at hval
  · rw [show u = ⟨2, by simp⟩ from Subtype.ext h, exampleF12_two] at hval; norm_num at hval
  · rw [show u = ⟨3, by simp⟩ from Subtype.ext h, exampleF12_three] at hval; norm_num at hval
  · rw [show u = ⟨4, by simp⟩ from Subtype.ext h, exampleF12_four] at hval; norm_num at hval

/-- `exampleF12` is an $F_c$-expanding map centered at $4$ with $F = \ln$ and $t = -\ln 2$. -/
theorem isFCircleExpandingAt_exampleF12 :
    IsFCircleExpandingAt Real.log (-Real.log 2) ⟨4, by simp⟩ exampleF12 := by
  refine isFCircleExpandingAt_iff.mpr
    ⟨isWardowskiFunction_real_log, neg_lt_zero.mpr (Real.log_pos one_lt_two), fun u hu ↦ ?_⟩
  rcases u.2 with h | h | h | h
  · have hu1 : u = ⟨1, by simp⟩ := Subtype.ext h
    subst hu1
    rw [exampleF12_one, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  · have hu2 : u = ⟨2, by simp⟩ := Subtype.ext h
    subst hu2
    rw [exampleF12_two, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)]
  · have hu3 : u = ⟨3, by simp⟩ := Subtype.ext h
    subst hu3
    rw [exampleF12_three, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  · have hu4 : u = ⟨4, by simp⟩ := Subtype.ext h
    subst hu4
    rw [exampleF12_four, dist_self] at hu
    exact absurd hu (lt_irrefl 0)

/-- The minimal non-fixed displacement radius of `exampleF12` is $1$. -/
theorem fixedCircleRadius_exampleF12 : fixedCircleRadius exampleF12 = 1 := by
  refine fixedCircleRadius_eq_of_const_dist ⟨⟨1, by simp⟩, fun hEq ↦ ?_⟩ fun u hu ↦ ?_
  · have hval := congrArg Subtype.val hEq
    rw [exampleF12_one] at hval
    norm_num at hval
  · rcases u.2 with h | h | h | h
    · rw [show u = ⟨1, by simp⟩ from Subtype.ext h, exampleF12_one, Subtype.dist_eq, Real.dist_eq]
      norm_num
    · rw [show u = ⟨2, by simp⟩ from Subtype.ext h, exampleF12_two, Subtype.dist_eq, Real.dist_eq]
      norm_num
    · rw [show u = ⟨3, by simp⟩ from Subtype.ext h, exampleF12_three, Subtype.dist_eq,
        Real.dist_eq]
      norm_num
    · rw [show u = ⟨4, by simp⟩ from Subtype.ext h, exampleF12_four] at hu
      exact absurd rfl hu

/-- Without surjectivity, an $F_c$-expanding map need not fix the sphere of radius
`fixedCircleRadius` around its center: `exampleF12` fails to fix $3$ on the unit sphere
around $4$. -/
theorem not_isFixedCircle_exampleF12 :
    ¬ Function.IsFixedCircle exampleF12 ⟨4, by simp⟩ 1 := by
  intro hfix
  have h3 : (⟨3, by simp⟩ : Example35Space) ∈ Metric.sphere (⟨4, by simp⟩ : Example35Space) 1 := by
    rw [Metric.mem_sphere, Subtype.dist_eq, Real.dist_eq]
    norm_num
  have hval := congrArg Subtype.val ((Function.isFixedCircle_iff.mp hfix) ⟨3, by simp⟩ h3)
  rw [exampleF12_three] at hval
  norm_num at hval

end Example34AndRemark

end

end Papers.arxiv_2101_10770
