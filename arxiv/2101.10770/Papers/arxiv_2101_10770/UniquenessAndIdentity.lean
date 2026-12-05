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
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Push

/-!
# Fixed-Circle Uniqueness, Examples, and Identity Characterizations (`arXiv:2101.10770`, Section 2)

Formalization of Section 2 Part 2 (lines 652–795) of Mlaiki, Özgür, and Taş
(`Fixed_disc_first.tex`, `arXiv:2101.10770v1`): the $\mathbb{R}^3$
counterexample (`thm23_counterexample`), non-vacuity witness (`thm23_hyps_nonempty`), disproof
(`not_thm23`), and sharp repairs (`fixedPt_mem_sphere_of_dist_lt_max`,
`sphere_subset_of_isFixedCircle_of_dist_lt_max`, `sphere_eq_of_isFixedCircle_of_subset`,
`sphere_eq_of_subsingleton_of_nonempty`) for Theorem 2.10; examples `exampleF6` (Example 2.11)
and `exampleF7` on `Example27Space` (Example 2.12); and identity characterizations (Theorem 2.13,
Corollary 2.14, Theorem 2.15, and Theorem 2.16).
-/

namespace Papers.arxiv_2101_10770

public section

section UniquenessAndCounterexample

private lemma euc3_dist_eq_sqrt (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) :
    dist (!₂[x₀, x₁, x₂] : EuclideanSpace ℝ (Fin 3)) !₂[y₀, y₁, y₂] =
      Real.sqrt ((x₀ - y₀) ^ 2 + (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- Five-point subspace of Euclidean $\mathbb{R}^3$ supporting a fixed-circle uniqueness
counterexample with nonempty spheres of strictly positive radius containing at least two points. -/
noncomputable abbrev Thm23CounterexampleSpace :=
  ({!₂[0, 0, 0], !₂[3, 1, 1], !₂[3, 1, -1], !₂[3, -1, 1], !₂[10, 0, 0]} :
    Set (EuclideanSpace ℝ (Fin 3)))

/-- Extensionality for points in `Thm23CounterexampleSpace`. -/
lemma thm23CounterexampleSpace_ext {x y : Thm23CounterexampleSpace} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Distance formula on `Thm23CounterexampleSpace` inherited from `EuclideanSpace ℝ (Fin 3)`. -/
lemma thm23CounterexampleSpace_dist (x y : Thm23CounterexampleSpace) :
    dist x y = dist x.1 y.1 := rfl

/-- Center point `(0, 0, 0)` of `Thm23CounterexampleSpace`. -/
noncomputable def thm23U0 : Thm23CounterexampleSpace := ⟨!₂[0, 0, 0], by simp⟩

/-- Sphere point `(3, 1, 1)` of `Thm23CounterexampleSpace`. -/
noncomputable def thm23A : Thm23CounterexampleSpace := ⟨!₂[3, 1, 1], by simp⟩

/-- Sphere point `(3, 1, -1)` of `Thm23CounterexampleSpace`. -/
noncomputable def thm23B1 : Thm23CounterexampleSpace := ⟨!₂[3, 1, -1], by simp⟩

/-- Sphere point `(3, -1, 1)` of `Thm23CounterexampleSpace`. -/
noncomputable def thm23B2 : Thm23CounterexampleSpace := ⟨!₂[3, -1, 1], by simp⟩

/-- Outer point `(10, 0, 0)` of `Thm23CounterexampleSpace`. -/
noncomputable def thm23W : Thm23CounterexampleSpace := ⟨!₂[10, 0, 0], by simp⟩

private lemma thm23_cases (x : Thm23CounterexampleSpace) :
    x = thm23U0 ∨ x = thm23A ∨ x = thm23B1 ∨ x = thm23B2 ∨ x = thm23W := by
  rcases x.2 with h | h | h | h | h
  exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)),
    Or.inr (Or.inr (Or.inl (Subtype.ext h))),
    Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h))))]

private lemma thm23_ne_of_coord {x y : Thm23CounterexampleSpace} (i : Fin 3)
    (h : x.1 i ≠ y.1 i) : x ≠ y :=
  fun heq ↦ h (congrArg (fun p : Thm23CounterexampleSpace ↦ p.1 i) heq)

private lemma thm23_ne_u0 {x : Thm23CounterexampleSpace} (h : x.1 0 ≠ 0) : x ≠ thm23U0 :=
  thm23_ne_of_coord 0 (by simpa [thm23U0] using h)

private lemma thm23_w_ne {x : Thm23CounterexampleSpace} (h : x.1 0 ≠ 10) : thm23W ≠ x :=
  thm23_ne_of_coord 0 (by simpa [thm23W] using h.symm)

private lemma thm23_b1_ne_a : thm23B1 ≠ thm23A :=
  thm23_ne_of_coord 2 (by simp [thm23B1, thm23A]; norm_num)

private lemma thm23_b2_ne_a : thm23B2 ≠ thm23A :=
  thm23_ne_of_coord 1 (by simp [thm23B2, thm23A]; norm_num)

private lemma thm23_dist_u0_sph :
    dist thm23A thm23U0 = Real.sqrt 11 ∧ dist thm23B1 thm23U0 = Real.sqrt 11 ∧
      dist thm23B2 thm23U0 = Real.sqrt 11 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [thm23CounterexampleSpace_dist]; simp only [thm23A, thm23B1, thm23B2, thm23U0]
      rw [euc3_dist_eq_sqrt]; norm_num

private lemma thm23_dist_w_sph :
    dist thm23W thm23A = Real.sqrt 51 ∧ dist thm23W thm23B1 = Real.sqrt 51 ∧
      dist thm23W thm23B2 = Real.sqrt 51 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [thm23CounterexampleSpace_dist]; simp only [thm23W, thm23A, thm23B1, thm23B2]
      rw [euc3_dist_eq_sqrt]; norm_num

private lemma thm23_dist_sq {x y : Thm23CounterexampleSpace} {r : ℝ} (hr : 0 ≤ r)
    (h : (x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 + (x.1 2 - y.1 2) ^ 2 = r ^ 2) :
    dist x y = r := by
  rw [thm23CounterexampleSpace_dist, ← Real.sqrt_sq dist_nonneg,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]; rw [h, Real.sqrt_sq hr]

private lemma thm23_dist_u0_w : dist thm23W thm23U0 = 10 :=
  thm23_dist_sq (by norm_num) (by simp [thm23W, thm23U0])

private lemma thm23_dist_b1_a : dist thm23B1 thm23A = 2 :=
  thm23_dist_sq (by norm_num) (by simp [thm23B1, thm23A]; norm_num)

private lemma thm23_dist_b2_a : dist thm23B2 thm23A = 2 :=
  thm23_dist_sq (by norm_num) (by simp [thm23B2, thm23A]; norm_num)

/-- Self-map on `Thm23CounterexampleSpace` fixing `thm23A`, `thm23B1`, `thm23B2` and swapping
`thm23U0` with `thm23W`. -/
@[expose] noncomputable def thm23CounterexampleMap (x : Thm23CounterexampleSpace) :
    Thm23CounterexampleSpace :=
  @ite _ (x = thm23U0) (Classical.propDecidable _) thm23W
    (@ite _ (x = thm23W) (Classical.propDecidable _) thm23U0 x)

/-- Defining equation for `thm23CounterexampleMap`. -/
lemma thm23CounterexampleMap_def (x : Thm23CounterexampleSpace) :
    thm23CounterexampleMap x =
      @ite _ (x = thm23U0) (Classical.propDecidable _) thm23W
        (@ite _ (x = thm23W) (Classical.propDecidable _) thm23U0 x) := rfl

@[simp]
lemma thm23CounterexampleMap_u0 : thm23CounterexampleMap thm23U0 = thm23W := by
  rw [thm23CounterexampleMap_def]; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

@[simp]
lemma thm23CounterexampleMap_w : thm23CounterexampleMap thm23W = thm23U0 := by
  have hw : thm23W ≠ thm23U0 := thm23_ne_u0 (by simp [thm23W])
  rw [thm23CounterexampleMap_def, ite_eq_right_of_eq_false _ _ (eq_false hw),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]

private lemma thm23CounterexampleMap_of_ne {x : Thm23CounterexampleSpace}
    (hu : x ≠ thm23U0) (hw : x ≠ thm23W) : thm23CounterexampleMap x = x := by
  rw [thm23CounterexampleMap_def, ite_eq_right_of_eq_false _ _ (eq_false hu),
    ite_eq_right_of_eq_false _ _ (eq_false hw)]

@[simp]
lemma thm23CounterexampleMap_a : thm23CounterexampleMap thm23A = thm23A :=
  thm23CounterexampleMap_of_ne (thm23_ne_u0 (by simp [thm23A]))
    (thm23_w_ne (by simp [thm23A])).symm

@[simp]
lemma thm23CounterexampleMap_b1 : thm23CounterexampleMap thm23B1 = thm23B1 :=
  thm23CounterexampleMap_of_ne (thm23_ne_u0 (by simp [thm23B1]))
    (thm23_w_ne (by simp [thm23B1])).symm

@[simp]
lemma thm23CounterexampleMap_b2 : thm23CounterexampleMap thm23B2 = thm23B2 :=
  thm23CounterexampleMap_of_ne (thm23_ne_u0 (by simp [thm23B2]))
    (thm23_w_ne (by simp [thm23B2])).symm

private lemma thm23_sq_ne {a b : ℝ} (ha : 0 ≤ a) (hab : a ≠ b ^ 2) : Real.sqrt a ≠ b := by
  intro h; have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h; rw [Real.sq_sqrt ha] at hsq; exact hab hsq

private lemma thm23_ne_u0_sph :
    thm23A ≠ thm23U0 ∧ thm23B1 ≠ thm23U0 ∧ thm23B2 ≠ thm23U0 :=
  ⟨thm23_ne_u0 (by simp [thm23A]), thm23_ne_u0 (by simp [thm23B1]),
    thm23_ne_u0 (by simp [thm23B2])⟩

private lemma thm23_w_ne_sph :
    thm23W ≠ thm23A ∧ thm23W ≠ thm23B1 ∧ thm23W ≠ thm23B2 :=
  ⟨thm23_w_ne (by simp [thm23A]), thm23_w_ne (by simp [thm23B1]), thm23_w_ne (by simp [thm23B2])⟩

/-- The sphere of radius $\sqrt{11}$ centered at `thm23U0` equals
`{thm23A, thm23B1, thm23B2}`. -/
theorem thm23_sphere_u0 :
    Metric.sphere thm23U0 (Real.sqrt 11) = {thm23A, thm23B1, thm23B2} := by
  ext x; simp only [Metric.mem_sphere, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases thm23_cases x with rfl | rfl | rfl | rfl | rfl
  · rw [dist_self]
    refine ⟨fun h ↦ absurd h.symm (thm23_sq_ne (by norm_num) (by norm_num)), ?_⟩
    rintro (h | h | h)
    exacts [absurd h.symm thm23_ne_u0_sph.1, absurd h.symm thm23_ne_u0_sph.2.1,
      absurd h.symm thm23_ne_u0_sph.2.2]
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ thm23_dist_u0_sph.1⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ thm23_dist_u0_sph.2.1⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ thm23_dist_u0_sph.2.2⟩
  · rw [thm23_dist_u0_w]
    refine ⟨fun h ↦ absurd h.symm (thm23_sq_ne (by norm_num) (by norm_num)), ?_⟩
    rintro (h | h | h)
    exacts [absurd h thm23_w_ne_sph.1, absurd h thm23_w_ne_sph.2.1, absurd h thm23_w_ne_sph.2.2]

/-- The sphere of radius `2` centered at `thm23A` equals `{thm23B1, thm23B2}`. -/
theorem thm23_sphere_a : Metric.sphere thm23A 2 = {thm23B1, thm23B2} := by
  ext x; simp only [Metric.mem_sphere, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases thm23_cases x with rfl | rfl | rfl | rfl | rfl
  · rw [dist_comm, thm23_dist_u0_sph.1]
    refine ⟨fun h ↦ absurd h (thm23_sq_ne (by norm_num) (by norm_num)), ?_⟩
    rintro (h | h); exacts [absurd h.symm thm23_ne_u0_sph.2.1, absurd h.symm thm23_ne_u0_sph.2.2]
  · rw [dist_self]
    refine ⟨fun h ↦ by norm_num at h, ?_⟩
    rintro (h | h); exacts [absurd h.symm thm23_b1_ne_a, absurd h.symm thm23_b2_ne_a]
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ thm23_dist_b1_a⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ thm23_dist_b2_a⟩
  · rw [thm23_dist_w_sph.1]
    refine ⟨fun h ↦ absurd h (thm23_sq_ne (by norm_num) (by norm_num)), ?_⟩
    rintro (h | h); exacts [absurd h thm23_w_ne_sph.2.1, absurd h thm23_w_ne_sph.2.2]

private lemma thm23_sqrt_lt_ten {n : ℝ} (hn : n < 100) : Real.sqrt n < 10 := by
  rw [Real.sqrt_lt' (by norm_num)]; linarith

/-- Counterexample showing that the strict uniqueness inequality on $u \in C_{u_0, \rho}$ and
$v \notin C_{u_0, \rho}$ does not prevent `thm23CounterexampleMap` from fixing a distinct
nonempty sphere `Metric.sphere thm23A 2` of strictly positive radius. -/
theorem thm23_counterexample :
    0 < Real.sqrt 11 ∧
    Metric.sphere thm23U0 (Real.sqrt 11) = {thm23A, thm23B1, thm23B2} ∧
    (Metric.sphere thm23U0 (Real.sqrt 11)).Nonempty ∧
    Function.IsFixedCircle thm23CounterexampleMap thm23U0 (Real.sqrt 11) ∧
    (∀ u ∈ Metric.sphere thm23U0 (Real.sqrt 11),
      ∀ v ∉ Metric.sphere thm23U0 (Real.sqrt 11),
        dist (thm23CounterexampleMap u) (thm23CounterexampleMap v) <
          max (dist v (thm23CounterexampleMap u)) (dist v (thm23CounterexampleMap v))) ∧
    (0 : ℝ) < 2 ∧
    Metric.sphere thm23A 2 = {thm23B1, thm23B2} ∧
    (Metric.sphere thm23A 2).Nonempty ∧
    Function.IsFixedCircle thm23CounterexampleMap thm23A 2 ∧
    Metric.sphere thm23A 2 ≠ Metric.sphere thm23U0 (Real.sqrt 11) ∧
    thm23A ≠ thm23U0 ∧ (2 : ℝ) ≠ Real.sqrt 11 := by
  have hfix0 : Function.IsFixedCircle thm23CounterexampleMap thm23U0 (Real.sqrt 11) := by
    rw [Function.isFixedCircle_iff, thm23_sphere_u0]; rintro u (rfl | rfl | rfl) <;> simp
  have hfix1 : Function.IsFixedCircle thm23CounterexampleMap thm23A 2 := by
    rw [Function.isFixedCircle_iff, thm23_sphere_a]; rintro u (rfl | rfl) <;> simp
  have h24 : ∀ u ∈ Metric.sphere thm23U0 (Real.sqrt 11),
      ∀ v ∉ Metric.sphere thm23U0 (Real.sqrt 11),
        dist (thm23CounterexampleMap u) (thm23CounterexampleMap v) <
          max (dist v (thm23CounterexampleMap u)) (dist v (thm23CounterexampleMap v)) := by
    rw [thm23_sphere_u0]; intro u hu v hv
    have hv_cases : v = thm23U0 ∨ v = thm23W := by
      rcases thm23_cases v with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, absurd (Set.mem_insert _ _) hv,
        absurd (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hv,
        absurd (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hv,
        Or.inr rfl]
    rcases hu with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl <;>
      refine lt_max_of_lt_right ?_ <;>
      simp only [thm23CounterexampleMap_a, thm23CounterexampleMap_b1, thm23CounterexampleMap_b2,
        thm23CounterexampleMap_u0, thm23CounterexampleMap_w, dist_comm _ thm23W,
        thm23_dist_u0_sph.1, thm23_dist_u0_sph.2.1, thm23_dist_u0_sph.2.2,
        thm23_dist_w_sph.1, thm23_dist_w_sph.2.1, thm23_dist_w_sph.2.2, thm23_dist_u0_w] <;>
      exact thm23_sqrt_lt_ten (by norm_num)
  have hne_sph : Metric.sphere thm23A 2 ≠ Metric.sphere thm23U0 (Real.sqrt 11) := by
    rw [thm23_sphere_a, thm23_sphere_u0]; intro h
    rcases (h ▸ Set.mem_insert _ _ : thm23A ∈ ({thm23B1, thm23B2} : Set Thm23CounterexampleSpace))
      with h1 | h2
    exacts [thm23_b1_ne_a h1.symm, thm23_b2_ne_a h2.symm]
  refine ⟨Real.sqrt_pos.mpr (by norm_num), thm23_sphere_u0, ?_, hfix0, h24, by norm_num,
    thm23_sphere_a, ?_, hfix1, hne_sph, thm23_ne_u0 (by simp [thm23A]),
    (thm23_sq_ne (by norm_num) (by norm_num)).symm⟩
  · rw [thm23_sphere_u0]; exact ⟨thm23A, Set.mem_insert _ _⟩
  · rw [thm23_sphere_a]; exact ⟨thm23B1, Set.mem_insert _ _⟩

/-- Non-vacuity witness showing that all hypotheses of Theorem 2.10 (together with nontriviality of
the metric space, strict positivity of the radius, and nonemptiness of the fixed circle) are
jointly satisfiable. -/
theorem thm23_hyps_nonempty :
    ∃ (X : Type) (_ : MetricSpace X) (f : X → X) (u₀ : X) (ρ : ℝ),
      Nontrivial X ∧ 0 < ρ ∧ (Metric.sphere u₀ ρ).Nonempty ∧
      Function.IsFixedCircle f u₀ ρ ∧
      (∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∉ Metric.sphere u₀ ρ,
        dist (f u) (f v) < max (dist v (f u)) (dist v (f v))) :=
  let ⟨hpos0, _, hne0, hfix0, h24, _⟩ := thm23_counterexample
  ⟨Thm23CounterexampleSpace, inferInstance, thm23CounterexampleMap, thm23U0, Real.sqrt 11,
    ⟨⟨thm23A, thm23U0, thm23_ne_u0 (by simp [thm23A])⟩⟩, hpos0, hne0, hfix0, h24⟩

/-- Machine-checked refutation of the unguarded uniqueness statement in Theorem 2.10:
fixing $C_{u_0, \rho}$ and satisfying
$d(fu, fv) < \max \{d(v, fu), d(v, fv)\}$ for $u \in C_{u_0, \rho}$ and
$v \notin C_{u_0, \rho}$ does not force every fixed circle $C_{u_1, \mu}$ to equal
$C_{u_0, \rho}$. -/
theorem not_thm23 :
    ¬ (∀ (X : Type) [MetricSpace X] (f : X → X) (u₀ : X) (ρ : ℝ),
      0 ≤ ρ → Function.IsFixedCircle f u₀ ρ →
      (∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∉ Metric.sphere u₀ ρ,
        dist (f u) (f v) < max (dist v (f u)) (dist v (f v))) →
      ∀ (u₁ : X) (μ : ℝ), 0 ≤ μ → Function.IsFixedCircle f u₁ μ →
        Metric.sphere u₁ μ = Metric.sphere u₀ ρ) :=
  fun h ↦
    let ⟨hpos0, _, _, hfix0, h24, hpos1, _, _, hfix1, hne, _⟩ := thm23_counterexample
    hne (h Thm23CounterexampleSpace thm23CounterexampleMap thm23U0 (Real.sqrt 11)
      hpos0.le hfix0 h24 thm23A 2 hpos1.le hfix1)

/-- Under nonemptiness of `Metric.sphere u₀ ρ`, fixed-circle invariance on `Metric.sphere u₀ ρ`,
and `dist (f u) (f v) < max (dist v (f u)) (dist v (f v))` for `u ∈ Metric.sphere u₀ ρ` and
`v ∉ Metric.sphere u₀ ρ`, every fixed point `v` of `f` lies in `Metric.sphere u₀ ρ`. -/
theorem fixedPt_mem_sphere_of_dist_lt_max {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {u₀ : X} {ρ : ℝ} (hne : (Metric.sphere u₀ ρ).Nonempty)
    (hfix : Function.IsFixedCircle f u₀ ρ)
    (h24 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∉ Metric.sphere u₀ ρ,
      dist (f u) (f v) < max (dist v (f u)) (dist v (f v)))
    {v : X} (hv : f v = v) :
    v ∈ Metric.sphere u₀ ρ := by
  by_contra hv_not; obtain ⟨u, hu⟩ := hne; have hlt := h24 u hu v hv_not
  rw [hfix.apply_eq hu, hv, dist_self, dist_comm v u, max_eq_left dist_nonneg] at hlt
  exact lt_irrefl _ hlt

/-- Any fixed circle of `f` is contained in `Metric.sphere u₀ ρ` under nonemptiness of
`Metric.sphere u₀ ρ` and the uniqueness separation inequality. -/
theorem sphere_subset_of_isFixedCircle_of_dist_lt_max {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {u₀ u₁ : X} {ρ μ : ℝ} (hne : (Metric.sphere u₀ ρ).Nonempty)
    (hfix₀ : Function.IsFixedCircle f u₀ ρ)
    (h24 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∉ Metric.sphere u₀ ρ,
      dist (f u) (f v) < max (dist v (f u)) (dist v (f v)))
    (hfix₁ : Function.IsFixedCircle f u₁ μ) :
    Metric.sphere u₁ μ ⊆ Metric.sphere u₀ ρ :=
  fun _ hv ↦ fixedPt_mem_sphere_of_dist_lt_max hne hfix₀ h24 (hfix₁.apply_eq hv)

/-- Under the hypotheses of `sphere_subset_of_isFixedCircle_of_dist_lt_max` together with
maximality `Metric.sphere u₀ ρ ⊆ Metric.sphere u₁ μ`, the two fixed circles coincide. -/
theorem sphere_eq_of_isFixedCircle_of_subset {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {u₀ u₁ : X} {ρ μ : ℝ} (hne : (Metric.sphere u₀ ρ).Nonempty)
    (hfix₀ : Function.IsFixedCircle f u₀ ρ)
    (h24 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∉ Metric.sphere u₀ ρ,
      dist (f u) (f v) < max (dist v (f u)) (dist v (f v)))
    (hfix₁ : Function.IsFixedCircle f u₁ μ)
    (hsub : Metric.sphere u₀ ρ ⊆ Metric.sphere u₁ μ) :
    Metric.sphere u₁ μ = Metric.sphere u₀ ρ :=
  Set.Subset.antisymm (sphere_subset_of_isFixedCircle_of_dist_lt_max hne hfix₀ h24 hfix₁) hsub

/-- When `Metric.sphere u₀ ρ` is a singleton (nonempty and subsingleton), every nonempty fixed
circle `Metric.sphere u₁ μ` equals `Metric.sphere u₀ ρ` under the uniqueness separation
inequality. -/
theorem sphere_eq_of_subsingleton_of_nonempty {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {u₀ u₁ : X} {ρ μ : ℝ} (hsub : (Metric.sphere u₀ ρ).Subsingleton)
    (hne₀ : (Metric.sphere u₀ ρ).Nonempty) (hne₁ : (Metric.sphere u₁ μ).Nonempty)
    (hfix₀ : Function.IsFixedCircle f u₀ ρ)
    (h24 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∉ Metric.sphere u₀ ρ,
      dist (f u) (f v) < max (dist v (f u)) (dist v (f v)))
    (hfix₁ : Function.IsFixedCircle f u₁ μ) :
    Metric.sphere u₁ μ = Metric.sphere u₀ ρ := by
  have hsubset := sphere_subset_of_isFixedCircle_of_dist_lt_max hne₀ hfix₀ h24 hfix₁
  refine Set.Subset.antisymm hsubset fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := hne₁; rwa [hsub hu (hsubset hv)]

end UniquenessAndCounterexample

section ComplexAndDiscreteExamples

/-- Self-map on $\mathbb{C}$ fixing $0$ and mapping $z \neq 0$ to $(16 \overline{z})^{-1}$. -/
@[expose] noncomputable def exampleF6 (z : ℂ) : ℂ :=
  if z = 0 then 0 else 1 / (16 * star z)

/-- Defining equation for `exampleF6`. -/
lemma exampleF6_def (z : ℂ) :
    exampleF6 z = if z = 0 then 0 else 1 / (16 * star z) := rfl

@[simp] lemma exampleF6_zero : exampleF6 0 = 0 := by simp [exampleF6_def]

/-- Evaluation of `exampleF6` at nonzero complex numbers. -/
lemma exampleF6_of_ne {z : ℂ} (hz : z ≠ 0) : exampleF6 z = 1 / (16 * star z) := by
  simp [exampleF6_def, hz]

/-- `exampleF6` fixes the circle `Metric.sphere (0 : ℂ) (1 / 4)`. -/
theorem isFixedCircle_exampleF6 : Function.IsFixedCircle exampleF6 0 (1 / 4) := by
  rw [Function.isFixedCircle_iff]; intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hzn : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
  rw [exampleF6_of_ne hzn]
  have hconj : z * star z = (((‖z‖ ^ 2 : ℝ)) : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj' z
  have hmul : 16 * (z * star z) = 1 := by rw [hconj, hz]; norm_num
  have hstar : 16 * star z ≠ 0 := mul_ne_zero (by norm_num) (star_ne_zero.mpr hzn)
  rw [div_eq_iff hstar, mul_left_comm, hmul]

private lemma exampleF6_normSq_of_fix {z : ℂ} (hz0 : z ≠ 0) (hfix : exampleF6 z = z) :
    Complex.normSq z = 1 / 16 := by
  rw [exampleF6_of_ne hz0] at hfix
  have hstar : 16 * star z ≠ 0 := mul_ne_zero (by norm_num) (star_ne_zero.mpr hz0)
  have hsq : (16 : ℂ) * (z * star z) = 1 := by
    linear_combination ((div_eq_iff hstar).mp hfix).symm
  have hconj : z * star z = (((Complex.normSq z : ℝ)) : ℂ) := by
    rw [Complex.normSq_eq_norm_sq]; simpa [Complex.star_def] using Complex.mul_conj' z
  rw [hconj] at hsq
  have hreal : (16 : ℝ) * Complex.normSq z = 1 := by exact_mod_cast hsq
  linarith

/-- The circle `Metric.sphere (0 : ℂ) (1 / 4)` is the unique positive-radius fixed circle of
`exampleF6` in $\mathbb{C}$. -/
theorem unique_pos_fixedCircle_exampleF6 :
    ∀ (u₁ : ℂ) (μ : ℝ), 0 < μ → Function.IsFixedCircle exampleF6 u₁ μ →
      u₁ = 0 ∧ μ = 1 / 4 := by
  intro u₁ μ hμ hfix
  have hnsq_of_sphere : ∀ w : ℂ, ‖w‖ = μ → u₁ + w ≠ 0 →
      Complex.normSq (u₁ + w) = 1 / 16 := fun w hw hne ↦
    exampleF6_normSq_of_fix hne (hfix.apply_eq (by simp [hw]))
  have hne_of_sphere : ∀ w₀ : ℂ, ‖w₀‖ = μ → u₁ + w₀ ≠ 0 := by
    intro w₀ hw₀ h0
    have hu₁ : u₁ = -w₀ := eq_neg_of_add_eq_zero_left h0
    have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp (hw₀.symm ▸ hμ.ne')
    have h1 := hnsq_of_sphere (-w₀) (by simp [hw₀]) (by rw [hu₁]; simp [hw₀_ne])
    have h2 := hnsq_of_sphere (w₀ * Complex.I) (by simp [hw₀]) (by
      rw [hu₁, show -w₀ + w₀ * Complex.I = w₀ * (Complex.I - 1) by ring]
      exact mul_ne_zero hw₀_ne (fun h ↦ by have := congrArg Complex.re h; simp at this))
    rw [hu₁] at h1 h2
    simp only [Complex.normSq_apply, Complex.add_re, Complex.neg_re, Complex.add_im,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h1 h2
    nlinarith [sq_nonneg w₀.re, sq_nonneg w₀.im]
  have hpt : ∀ w : ℂ, ‖w‖ = μ → Complex.normSq (u₁ + w) = 1 / 16 :=
    fun w hw ↦ hnsq_of_sphere w hw (hne_of_sphere w hw)
  have h1 := hpt (μ : ℂ) (Complex.norm_of_nonneg hμ.le)
  have h2 := hpt (-(μ : ℂ)) (by simp [hμ.le])
  have h3 := hpt ((μ : ℂ) * Complex.I) (by simp [hμ.le])
  have h4 := hpt (-((μ : ℂ) * Complex.I)) (by simp [hμ.le])
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero, Complex.neg_re, Complex.neg_im, neg_zero, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.I_im, sub_zero, Complex.mul_im, mul_one] at h1 h2 h3 h4
  have hre : u₁.re = 0 := by nlinarith
  have him : u₁.im = 0 := by nlinarith
  exact ⟨Complex.ext hre him, by rw [hre, him] at h1; nlinarith⟩

/-- Every positive-radius fixed circle of `exampleF6` in $\mathbb{C}$ coincides as a set with
`Metric.sphere (0 : ℂ) (1 / 4)`. -/
theorem unique_pos_fixedCircle_sphere_exampleF6 :
    ∀ (u₁ : ℂ) (μ : ℝ), 0 < μ → Function.IsFixedCircle exampleF6 u₁ μ →
      Metric.sphere u₁ μ = Metric.sphere (0 : ℂ) (1 / 4) := by
  intro u₁ μ hμ hfix; obtain ⟨rfl, rfl⟩ := unique_pos_fixedCircle_exampleF6 u₁ μ hμ hfix; rfl

/-- `exampleF6` fails the uniqueness separation condition at `v = 0` for every point of
`Metric.sphere (0 : ℂ) (1 / 4)`. -/
theorem exampleF6_not_cond24 :
    ∀ u ∈ Metric.sphere (0 : ℂ) (1 / 4),
      ¬ (dist (exampleF6 u) (exampleF6 0) <
        max (dist (0 : ℂ) (exampleF6 u)) (dist (0 : ℂ) (exampleF6 0))) := by
  intro u hu hlt
  rw [isFixedCircle_exampleF6.apply_eq hu, exampleF6_zero, dist_comm (0 : ℂ) u,
    dist_zero_right] at hlt
  rw [Metric.mem_sphere, dist_zero_right] at hu; rw [hu] at hlt; norm_num at hlt

/-- Metric space structure on `Example27Space` with `dist u v = |u| + |v|` for `u ≠ v`. -/
noncomputable instance instMetricSpaceExample27Space : MetricSpace Example27Space where
  dist u v := @ite _ (u = v) (Classical.propDecidable _) 0 (|Subtype.val u| + |Subtype.val v|)
  dist_self u := ite_eq_left_of_eq_true _ _ (eq_true rfl)
  dist_comm u v := by
    classical
    by_cases h : u = v <;> simp [h, eq_comm, add_comm]
  dist_triangle u v w := by
    classical
    by_cases huv : u = v; · subst huv; simp
    by_cases hvw : v = w; · subst hvw; simp
    by_cases huw : u = w
    · subst huw; simp only [↓reduceIte, huv, hvw]
      linarith [abs_nonneg (Subtype.val u), abs_nonneg (Subtype.val v)]
    · simp only [huw, huv, hvw, ↓reduceIte]; linarith [abs_nonneg (Subtype.val v)]
  eq_of_dist_eq_zero {u v} h := by
    classical
    by_contra hne; simp only [hne, ↓reduceIte] at h
    have h1 : Subtype.val u = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg (Subtype.val u), abs_nonneg (Subtype.val v)])
    have h2 : Subtype.val v = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg (Subtype.val u), abs_nonneg (Subtype.val v)])
    exact hne (Subtype.ext (h1.trans h2.symm))

/-- Distance formula on `Example27Space`. -/
lemma example27Space_dist (u v : Example27Space) :
    dist u v = @ite _ (u = v) (Classical.propDecidable _) 0 (|Subtype.val u| + |Subtype.val v|) :=
  rfl

/-- Extensionality for points in `Example27Space`. -/
@[ext]
lemma example27Space_ext {u v : Example27Space} (h : Subtype.val u = Subtype.val v) : u = v :=
  Subtype.ext h

/-- Point `-1` in `Example27Space`. -/
def ex27NegOne : Example27Space := Subtype.mk (-1) (Or.inl rfl)

/-- Point `0` in `Example27Space`. -/
def ex27Zero : Example27Space := Subtype.mk 0 (Or.inr (Or.inl rfl))

/-- Point `1` in `Example27Space`. -/
def ex27One : Example27Space := Subtype.mk 1 (Or.inr (Or.inr rfl))

private lemma ex27_cases (x : Example27Space) : x = ex27NegOne ∨ x = ex27Zero ∨ x = ex27One := by
  rcases Subtype.prop x with h | h | h
  exacts [Or.inl (Subtype.ext h), Or.inr (Or.inl (Subtype.ext h)), Or.inr (Or.inr (Subtype.ext h))]

private lemma ex27_ne {a b : Example27Space} (h : Subtype.val a ≠ Subtype.val b) : a ≠ b :=
  fun heq ↦ h (congrArg Subtype.val heq)

/-- Constant map on `Example27Space` sending every point to `0`. -/
@[expose] def exampleF7 : Example27Space → Example27Space := fun _ ↦ ex27Zero

/-- Defining equation for `exampleF7`. -/
lemma exampleF7_def (x : Example27Space) : exampleF7 x = ex27Zero := rfl

@[simp] lemma exampleF7_apply (x : Example27Space) : exampleF7 x = ex27Zero := rfl

/-- The sphere `Metric.sphere ex27One 1` in `Example27Space` is `{ex27Zero}`. -/
theorem example27_sphere_one : Metric.sphere ex27One 1 = {ex27Zero} := by
  ext x; simp only [Metric.mem_sphere, Set.mem_singleton_iff]
  rcases ex27_cases x with rfl | rfl | rfl
  · rw [example27Space_dist]; split_ifs with h
    · exact absurd h (ex27_ne (by norm_num [ex27NegOne, ex27One]))
    · norm_num [ex27NegOne, ex27One]; exact ex27_ne (by norm_num [ex27NegOne, ex27Zero])
  · rw [example27Space_dist]; split_ifs with h
    · exact absurd h (ex27_ne (by norm_num [ex27Zero, ex27One]))
    · exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num [ex27Zero, ex27One]⟩
  · rw [dist_self]
    exact ⟨fun h ↦ absurd h (by norm_num),
      fun h ↦ absurd h.symm (ex27_ne (by norm_num [ex27Zero, ex27One]))⟩

/-- `exampleF7` fixes `Metric.sphere ex27One 1`. -/
theorem isFixedCircle_exampleF7 : Function.IsFixedCircle exampleF7 ex27One 1 := by
  rw [Function.isFixedCircle_iff, example27_sphere_one]
  intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx, exampleF7_apply]

/-- `exampleF7` satisfies the uniqueness separation condition relative to
`Metric.sphere ex27One 1`. -/
theorem exampleF7_cond24 :
    ∀ u ∈ Metric.sphere ex27One 1, ∀ v ∉ Metric.sphere ex27One 1,
      dist (exampleF7 u) (exampleF7 v) < max (dist v (exampleF7 u)) (dist v (exampleF7 v)) := by
  rw [example27_sphere_one]; intro u _ v hv
  simp only [exampleF7_apply, dist_self, max_self]
  rw [Set.mem_singleton_iff] at hv
  rw [example27Space_dist, ite_eq_right_of_eq_false _ _ (eq_false hv)]
  rcases ex27_cases v with rfl | rfl | rfl
  exacts [by norm_num [ex27NegOne, ex27Zero], absurd rfl hv, by norm_num [ex27One, ex27Zero]]

/-- Every nonempty fixed circle of `exampleF7` equals `Metric.sphere ex27One 1`. -/
theorem unique_nonempty_fixedCircle_exampleF7 :
    ∀ (u₁ : Example27Space) (μ : ℝ), (Metric.sphere u₁ μ).Nonempty →
      Function.IsFixedCircle exampleF7 u₁ μ →
      Metric.sphere u₁ μ = Metric.sphere ex27One 1 := by
  intro u₁ μ hne₁ hfix₁
  exact sphere_eq_of_subsingleton_of_nonempty
    (example27_sphere_one ▸ Set.subsingleton_singleton)
    (example27_sphere_one ▸ ⟨ex27Zero, Set.mem_singleton ex27Zero⟩)
    hne₁ isFixedCircle_exampleF7 exampleF7_cond24 hfix₁

end ComplexAndDiscreteExamples

section IdentityCharacterizations

private lemma isFixedCircle_of_thetaRadius_eq {X : Type*} [MetricSpace X] {f : X → X}
    {u₀ : X} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : L ≤ 0)
    (hb : ∀ u ∈ Metric.sphere u₀ ρ, 0 ≤ L * dist u (f u) ∧ (L = 0 → dist (f u) u₀ = ρ))
    (h3 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ, u ≠ v → 2 * ρ ≤ dist (f u) (f v))
    (h4 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ,
      u ≠ v → dist (f u) (f v) < ρ + dist v (f u)) :
    Function.IsFixedCircle f u₀ ρ := by
  rw [Function.isFixedCircle_iff]; intro u hu
  rcases eq_or_lt_of_le hL with rfl | hL_lt
  · have hfu : f u ∈ Metric.sphere u₀ ρ := (Metric.mem_sphere).mpr ((hb u hu).2 rfl)
    by_contra hne
    have h3' := h3 u hu (f u) hfu (fun h ↦ hne h.symm)
    have h4' := h4 u hu (f u) hfu (fun h ↦ hne h.symm)
    rw [dist_self, add_zero] at h4'; linarith only [hρ, h3', h4']
  · exact (dist_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonneg_right (hb u hu).1 hL_lt) dist_nonneg)).symm

/-- Fixed-`α` identity characterization: for `α ∈ (0, 1)`, a self-map `f` on a metric space
satisfies `dist u (f u) ≤ α * (max (dist u (f u)) (dist u₀ (f u)) - dist u₀ (f u))` for all `u`
if and only if `f = id`. -/
theorem contractionMax_iff_eq_id {X : Type*} [MetricSpace X] {f : X → X} {u₀ : X} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ u : X,
      dist u (f u) ≤ α * (max (dist u (f u)) (dist u₀ (f u)) - dist u₀ (f u))) ↔ f = id := by
  constructor
  · intro hc; ext u; have hcu := hc u
    rcases le_or_gt (dist u (f u)) (dist u₀ (f u)) with hle | hlt
    · rw [max_eq_right hle, sub_self, mul_zero] at hcu
      exact (dist_eq_zero.mp (le_antisymm hcu dist_nonneg)).symm
    · rw [max_eq_left hlt.le] at hcu
      have hle' : dist u (f u) ≤ α * dist u (f u) :=
        hcu.trans (mul_le_mul_of_nonneg_left (sub_le_self _ dist_nonneg) hα.1.le)
      have hd0 : dist u (f u) ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith : (1 - α) * dist u (f u) ≤ 0) (sub_pos.mpr hα.2)
      exact (dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)).symm
  · rintro rfl u; simp

/-- Existential identity characterization via the maximum-displacement contractive inequality. -/
theorem exists_contractionMax_iff_eq_id {X : Type*} [MetricSpace X] {f : X → X} {u₀ : X} :
    (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : X,
      dist u (f u) ≤ α * (max (dist u (f u)) (dist u₀ (f u)) - dist u₀ (f u))) ↔ f = id :=
  ⟨fun ⟨_, hα, hc⟩ ↦ (contractionMax_iff_eq_id hα).mp hc,
   fun hid ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
     (contractionMax_iff_eq_id ⟨by norm_num, by norm_num⟩).mpr hid⟩⟩

/-- Theorem 2.13 (Eq. (2.5)): a self-map `f` on a metric space
fixes `Metric.sphere u₀ ρ` and satisfies the maximum-displacement contractive condition for some
`α ∈ (0, 1)` if and only if `f = id`. -/
theorem isFixedCircle_and_exists_contractionMax_iff_eq_id {X : Type*} [MetricSpace X]
    {f : X → X} {u₀ : X} {ρ : ℝ} :
    (Function.IsFixedCircle f u₀ ρ ∧
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : X,
        dist u (f u) ≤ α * (max (dist u (f u)) (dist u₀ (f u)) - dist u₀ (f u))) ↔
      f = id :=
  ⟨fun ⟨_, hc⟩ ↦ exists_contractionMax_iff_eq_id.mp hc,
   fun hid ↦ ⟨hid ▸ Function.isFixedCircle_id u₀ ρ, exists_contractionMax_iff_eq_id.mpr hid⟩⟩

/-- A self-map satisfying the first contractive fixed-circle theorem and failing the
maximum-displacement identity condition fixes `Metric.sphere u₀ ρ` and is not the identity. -/
theorem isFixedCircle_and_ne_id_of_thm21_not_cond24 {X : Type*} [MetricSpace X] {f : X → X}
    {u₀ : X} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : L ≤ 0)
    (h1 : ∀ u : X, dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + L * dist u (f u))
    (h2 : ∀ u ∈ Metric.sphere u₀ ρ, ρ ≤ dist (f u) u₀)
    (h3 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ, u ≠ v → 2 * ρ ≤ dist (f u) (f v))
    (h4 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ,
      u ≠ v → dist (f u) (f v) < ρ + dist v (f u))
    (hnot : ¬ ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : X,
      dist u (f u) ≤ α * (max (dist u (f u)) (dist u₀ (f u)) - dist u₀ (f u))) :
    Function.IsFixedCircle f u₀ ρ ∧ f ≠ id :=
  ⟨isFixedCircle_of_thetaRadius_eq hρ hL (fun u hu ↦ by
    have h1u := h1 u; rw [Metric.mem_sphere.mp hu, thetaRadius_self] at h1u
    exact ⟨by linarith only [h1u, h2 u hu],
      fun hL0 ↦ by rw [hL0, zero_mul, add_zero] at h1u; linarith only [h1u, h2 u hu]⟩) h3 h4,
   fun hid ↦ hnot (exists_contractionMax_iff_eq_id.mpr hid)⟩

/-- A self-map satisfying the second contractive fixed-circle theorem and failing the
maximum-displacement identity condition fixes `Metric.sphere u₀ ρ` and is not the identity. -/
theorem isFixedCircle_and_ne_id_of_thm22_not_cond24 {X : Type*} [MetricSpace X] {f : X → X}
    {u₀ : X} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : L ≤ 0)
    (h1 : ∀ u : X,
      2 * dist u u₀ - dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + L * dist u (f u))
    (h2 : ∀ u ∈ Metric.sphere u₀ ρ, dist (f u) u₀ ≤ ρ)
    (h3 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ, u ≠ v → 2 * ρ ≤ dist (f u) (f v))
    (h4 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ,
      u ≠ v → dist (f u) (f v) < ρ + dist v (f u))
    (hnot : ¬ ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : X,
      dist u (f u) ≤ α * (max (dist u (f u)) (dist u₀ (f u)) - dist u₀ (f u))) :
    Function.IsFixedCircle f u₀ ρ ∧ f ≠ id :=
  ⟨isFixedCircle_of_thetaRadius_eq hρ hL (fun u hu ↦ by
    have h1u := h1 u; rw [Metric.mem_sphere.mp hu, thetaRadius_self] at h1u
    exact ⟨by linarith only [h1u, h2 u hu],
      fun hL0 ↦ by rw [hL0, zero_mul, add_zero] at h1u; linarith only [h1u, h2 u hu]⟩) h3 h4,
   fun hid ↦ hnot (exists_contractionMax_iff_eq_id.mpr hid)⟩

/-- Fixed-`h` identity characterization: for `1 < h`, a self-map `f` on a metric space
satisfies `dist u (f u) ≤ (dist u u₀ - dist (f u) u₀) / h` for all `u` if and only if
`f = id`. -/
theorem contractionSub_iff_eq_id {X : Type*} [MetricSpace X] {f : X → X} {u₀ : X} {h : ℝ}
    (hh : 1 < h) :
    (∀ u : X, dist u (f u) ≤ (dist u u₀ - dist (f u) u₀) / h) ↔ f = id := by
  constructor
  · intro hc; ext u
    have hmul : dist u (f u) * h ≤ dist u u₀ - dist (f u) u₀ :=
      (le_div_iff₀ (by linarith : 0 < h)).mp (hc u)
    have htri : dist u u₀ ≤ dist u (f u) + dist (f u) u₀ := dist_triangle u (f u) u₀
    have hd0 : dist u (f u) ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith : (h - 1) * dist u (f u) ≤ 0) (sub_pos.mpr hh)
    exact (dist_eq_zero.mp (le_antisymm hd0 dist_nonneg)).symm
  · rintro rfl u; simp

/-- Existential identity characterization via the distance-difference contractive inequality. -/
theorem exists_contractionSub_iff_eq_id {X : Type*} [MetricSpace X] {f : X → X} {u₀ : X} :
    (∃ h : ℝ, 1 < h ∧ ∀ u : X, dist u (f u) ≤ (dist u u₀ - dist (f u) u₀) / h) ↔ f = id :=
  ⟨fun ⟨_, hh, hc⟩ ↦ (contractionSub_iff_eq_id hh).mp hc,
   fun hid ↦ ⟨2, by norm_num, (contractionSub_iff_eq_id (by norm_num : (1 : ℝ) < 2)).mpr hid⟩⟩

/-- Theorem 2.15 (Eq. (2.6)): a self-map `f` on a metric space fixes
`Metric.sphere u₀ ρ` and satisfies `dist u (f u) ≤ (dist u u₀ - dist (f u) u₀) / h` for some
`h > 1` if and only if `f = id`. -/
theorem isFixedCircle_and_exists_contractionSub_iff_eq_id {X : Type*} [MetricSpace X]
    {f : X → X} {u₀ : X} {ρ : ℝ} :
    (Function.IsFixedCircle f u₀ ρ ∧
      ∃ h : ℝ, 1 < h ∧ ∀ u : X, dist u (f u) ≤ (dist u u₀ - dist (f u) u₀) / h) ↔ f = id :=
  ⟨fun ⟨_, hc⟩ ↦ exists_contractionSub_iff_eq_id.mp hc,
   fun hid ↦ ⟨hid ▸ Function.isFixedCircle_id u₀ ρ, exists_contractionSub_iff_eq_id.mpr hid⟩⟩

/-- Equivalence between the two contractive conditions characterizing the identity map. -/
theorem contractionMax_iff_contractionSub {X : Type*} [MetricSpace X] {f : X → X} {u₀ : X} :
    (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : X,
      dist u (f u) ≤ α * (max (dist u (f u)) (dist u₀ (f u)) - dist u₀ (f u))) ↔
    (∃ h : ℝ, 1 < h ∧ ∀ u : X, dist u (f u) ≤ (dist u u₀ - dist (f u) u₀) / h) :=
  exists_contractionMax_iff_eq_id.trans exists_contractionSub_iff_eq_id.symm

/-- Theorem 2.16: for a self-map `f` fixing `Metric.sphere u₀ ρ`, the
maximum-displacement contractive condition (Eq. (2.5)) holds if and only if the
distance-difference contractive condition (Eq. (2.6)) holds. -/
theorem contractionMax_iff_contractionSub_of_isFixedCircle {X : Type*} [MetricSpace X]
    {f : X → X} {u₀ : X} {ρ : ℝ} (hfix : Function.IsFixedCircle f u₀ ρ) :
    (∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ u : X,
      dist u (f u) ≤ α * (max (dist u (f u)) (dist u₀ (f u)) - dist u₀ (f u))) ↔
    (∃ h : ℝ, 1 < h ∧ ∀ u : X, dist u (f u) ≤ (dist u u₀ - dist (f u) u₀) / h) :=
  ⟨fun hmax ↦ (isFixedCircle_and_exists_contractionSub_iff_eq_id (ρ := ρ).mpr
    (isFixedCircle_and_exists_contractionMax_iff_eq_id.mp ⟨hfix, hmax⟩)).2,
   fun hsub ↦ (isFixedCircle_and_exists_contractionMax_iff_eq_id (ρ := ρ).mpr
    (isFixedCircle_and_exists_contractionSub_iff_eq_id.mp ⟨hfix, hsub⟩)).2⟩

end IdentityCharacterizations

end

end Papers.arxiv_2101_10770
