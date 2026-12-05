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
# $F_c$-Contractive Mappings and Fixed-Circle Examples (`arXiv:2101.10770`, Section 3)

Formalization of Section 3 Part 1 (lines 796–992) of Mlaiki, Özgür, and Taş
(`Fixed_disc_first.tex`, `arXiv:2101.10770v1`), covering:
- re-exports of Wardowski's auxiliary family $\mathcal{F}$ (`IsWardowskiFunction`,
  Definition 3.1) and the four canonical Wardowski functions `wardowskiF1`–`wardowskiF4`;
- re-exports of single-valued $F_c$-contractions (`IsFCircleContractionAt`,
  `IsFCircleContraction`, Definition 3.2), center fixation
  (`apply_center_of_isFCircleContraction`, Proposition 3.3), the fixed-circle theorem
  (`isFixedCircle_of_isFCircleContraction`, Theorem 3.4), and the fixed-disc remark
  (`isFixedDisc_of_isFCircleContraction`, Remark 3.5(1));
- the finite six-point metric example on $\{0, 1, e^2, -e^2, e^2 - 1, e^2 + 1\}$ (`Example31Space`,
  `exampleF8`, Example 3.6), together with its sphere and closed-ball identifications;
- the general metric-space piecewise projection `exampleF9` (Example 3.7) showing that fixing
  all circles of radius $r \le \mu$ does not imply the $F_c$-contractive condition when an outer
  point $\mu < d(u, u_0)$ exists (while reducing to the identity map when $d(u, u_0) \le \mu$ on
  all of $X$);
- the complex-plane example `exampleF10` (Example 3.8 and Remark 3.5(2)) having
  infinitely many fixed circles centered at $0$.
-/

namespace Papers.arxiv_2101_10770

public section

section WardowskiAndFCircleRecalls

/-- Wardowski's family $\mathcal{F}$ of auxiliary functions $F : (0, \infty) \to \mathbb{R}$. -/
public abbrev IsWardowskiFunction := _root_.IsWardowskiFunction

/-- Wardowski's first canonical function $F_1(u) = \ln u$. -/
public noncomputable abbrev wardowskiF1 := _root_.wardowskiF1

/-- Wardowski's second canonical function $F_2(u) = \ln u + u$. -/
public noncomputable abbrev wardowskiF2 := _root_.wardowskiF2

/-- Wardowski's third canonical function $F_3(u) = -1 / \sqrt{u}$. -/
public noncomputable abbrev wardowskiF3 := _root_.wardowskiF3

/-- Wardowski's fourth canonical function $F_4(u) = \ln(u^2 + u)$. -/
public noncomputable abbrev wardowskiF4 := _root_.wardowskiF4

/-- Membership of `wardowskiF1` ($u \mapsto \ln u$) in Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_wardowskiF1 : IsWardowskiFunction wardowskiF1 :=
  _root_.isWardowskiFunction_wardowskiF1

/-- Membership of `wardowskiF2` ($u \mapsto \ln u + u$) in Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_wardowskiF2 : IsWardowskiFunction wardowskiF2 :=
  _root_.isWardowskiFunction_wardowskiF2

/-- Membership of `wardowskiF3` ($u \mapsto -1 / \sqrt{u}$) in Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_wardowskiF3 : IsWardowskiFunction wardowskiF3 :=
  _root_.isWardowskiFunction_wardowskiF3

/-- Membership of `wardowskiF4` ($u \mapsto \ln(u^2 + u)$) in Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_wardowskiF4 : IsWardowskiFunction wardowskiF4 :=
  _root_.isWardowskiFunction_wardowskiF4

/-- Predicate characterizing an $(F, t)$-circle contraction centered at $u_0$. -/
public abbrev IsFCircleContractionAt := @_root_.IsFCircleContractionAt

/-- Predicate characterizing an $F_c$-contraction centered at $u_0$. -/
public abbrev IsFCircleContraction := @_root_.IsFCircleContraction

/-- Every $F_c$-contraction centered at $u_0$ on a metric space fixes $u_0$. -/
theorem apply_center_of_isFCircleContraction {X : Type*} [MetricSpace X] {f : X → X} {u₀ : X}
    (hf : IsFCircleContraction u₀ f) : f u₀ = u₀ :=
  hf.apply_center

/-- Fixed-circle theorem for $F_c$-contractions: $f$ fixes the sphere of radius
$\sigma = \inf \{d(u, fu) : fu \neq u\}$ centered at $u_0$ as well as every sphere centered at
$u_0$ of radius $r < \sigma$. -/
theorem isFixedCircle_of_isFCircleContraction {X : Type*} [MetricSpace X] {f : X → X} {u₀ : X}
    (hf : IsFCircleContraction u₀ f) :
    Function.IsFixedCircle f u₀ (fixedCircleRadius f) ∧
      ∀ r < fixedCircleRadius f, Function.IsFixedCircle f u₀ r :=
  ⟨hf.isFixedCircle_fixedCircleRadius, fun _ hr ↦ hf.isFixedCircle_of_lt hr⟩

/-- Every $F_c$-contraction centered at $u_0$ on a metric space fixes the closed disc of radius
$\sigma = \inf \{d(u, fu) : fu \neq u\}$ centered at $u_0$. -/
theorem isFixedDisc_of_isFCircleContraction {X : Type*} [MetricSpace X] {f : X → X} {u₀ : X}
    (hf : IsFCircleContraction u₀ f) :
    Function.IsFixedDisc f u₀ (fixedCircleRadius f) :=
  hf.isFixedDisc_fixedCircleRadius

end WardowskiAndFCircleRecalls

section Example31

/-- Six-point subspace $\{0, 1, e^2, -e^2, e^2 - 1, e^2 + 1\} \subset \mathbb{R}$ equipped with
the induced Euclidean metric. -/
public noncomputable abbrev Example31Space :=
  ({0, 1, Real.exp 2, -Real.exp 2, Real.exp 2 - 1, Real.exp 2 + 1} : Set ℝ)

/-- Self-map on `Example31Space` sending $0 \mapsto 1$ and fixing every other point. -/
@[expose] noncomputable def exampleF8 (u : Example31Space) : Example31Space :=
  @ite _ (u.1 = 0) (Classical.propDecidable _) ⟨1, by simp⟩ u

/-- Unfolding identity for `exampleF8`. -/
lemma exampleF8_def (u : Example31Space) :
    exampleF8 u = @ite _ (u.1 = 0) (Classical.propDecidable _) ⟨1, by simp⟩ u := rfl

/-- Evaluation of `exampleF8` at $0$. -/
@[simp]
lemma exampleF8_zero : exampleF8 ⟨0, by simp⟩ = ⟨1, by simp⟩ := by
  simp [exampleF8_def]

/-- `exampleF8` fixes every point of `Example31Space` other than $0$. -/
lemma exampleF8_of_ne_zero {u : Example31Space} (hu : u.1 ≠ 0) : exampleF8 u = u := by
  simp [exampleF8_def, hu]

/-- Characterization of non-fixed points of `exampleF8`. -/
lemma exampleF8_ne_self_iff {u : Example31Space} : exampleF8 u ≠ u ↔ u.1 = 0 := by
  by_cases hu : u.1 = 0
  · refine ⟨fun _ ↦ hu, fun _ hEq ↦ ?_⟩
    have hval := congrArg Subtype.val hEq
    rw [show u = ⟨0, by simp⟩ from Subtype.ext hu, exampleF8_zero] at hval
    norm_num at hval
  · rw [exampleF8_of_ne_zero hu]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hu⟩

private lemma three_lt_exp_two : (3 : ℝ) < Real.exp 2 := by
  linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]

/-- `exampleF8` is an $F_c$-contraction at center $e^2$ with $F = \ln$ and $t = 1$. -/
theorem isFCircleContractionAt_exampleF8 :
    IsFCircleContractionAt Real.log 1 ⟨Real.exp 2, by simp⟩ exampleF8 := by
  refine isFCircleContractionAt_iff.mpr ⟨isWardowskiFunction_real_log, zero_lt_one, fun u hu ↦ ?_⟩
  have hu0 : u = ⟨0, by simp⟩ := Subtype.ext (exampleF8_ne_self_iff.mp (dist_pos.mp hu).symm)
  subst hu0
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have hdist0 : dist (⟨Real.exp 2, by simp⟩ : Example31Space) ⟨0, by simp⟩ = Real.exp 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hexp_pos]
  have hdist1 : dist (⟨0, by simp⟩ : Example31Space) (exampleF8 ⟨0, by simp⟩) = 1 := by
    rw [exampleF8_zero, Subtype.dist_eq, Real.dist_eq]
    norm_num
  refine ⟨by rw [hdist0]; exact hexp_pos, ?_⟩
  rw [hdist1, hdist0, Real.log_one, add_zero, Real.log_exp]
  norm_num

/-- `exampleF8` is an $F_c$-contraction centered at $e^2$. -/
theorem isFCircleContraction_exampleF8 :
    IsFCircleContraction ⟨Real.exp 2, by simp⟩ exampleF8 :=
  isFCircleContractionAt_exampleF8.isFCircleContraction

/-- The minimal non-fixed displacement radius of `exampleF8` is $1$. -/
theorem fixedCircleRadius_exampleF8 : fixedCircleRadius exampleF8 = 1 := by
  have hne : exampleF8 ⟨0, by simp⟩ ≠ ⟨0, by simp⟩ := exampleF8_ne_self_iff.mpr rfl
  have huniq : ∀ u : Example31Space, u ≠ ⟨0, by simp⟩ → exampleF8 u = u := fun u hu ↦
    exampleF8_of_ne_zero fun h0 ↦ hu (Subtype.ext h0)
  rw [fixedCircleRadius_eq_of_unique_ne hne huniq, exampleF8_zero, Subtype.dist_eq, Real.dist_eq]
  norm_num

/-- Identification of the sphere of radius $1$ around $e^2$ in `Example31Space` as
$\{e^2 - 1, e^2 + 1\}$. -/
theorem sphere_example31 :
    Metric.sphere (⟨Real.exp 2, by simp⟩ : Example31Space) 1 =
      {⟨Real.exp 2 - 1, by simp⟩, ⟨Real.exp 2 + 1, by simp⟩} := by
  have hexp : (3 : ℝ) < Real.exp 2 := three_lt_exp_two
  ext u
  rw [Metric.mem_sphere, Subtype.dist_eq, Real.dist_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hdist ↦ ?_, ?_⟩
  · rcases u.2 with h | h | h | h | h | h
    · rw [h, zero_sub, abs_neg, abs_of_pos (by linarith)] at hdist; linarith
    · rw [h, abs_of_neg (by linarith)] at hdist; linarith
    · rw [h, sub_self, abs_zero] at hdist; norm_num at hdist
    · rw [h, abs_of_neg (by linarith)] at hdist; linarith
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl) <;> norm_num

/-- Identification of the closed ball of radius $1$ around $e^2$ in `Example31Space` as
$\{e^2, e^2 - 1, e^2 + 1\}$. -/
theorem closedBall_example31 :
    Metric.closedBall (⟨Real.exp 2, by simp⟩ : Example31Space) 1 =
      {⟨Real.exp 2, by simp⟩, ⟨Real.exp 2 - 1, by simp⟩, ⟨Real.exp 2 + 1, by simp⟩} := by
  have hexp : (3 : ℝ) < Real.exp 2 := three_lt_exp_two
  ext u
  rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, Set.mem_insert_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hdist ↦ ?_, ?_⟩
  · rcases u.2 with h | h | h | h | h | h
    · rw [h, zero_sub, abs_neg, abs_of_pos (by linarith)] at hdist; linarith
    · rw [h, abs_of_neg (by linarith)] at hdist; linarith
    · exact Or.inl (Subtype.ext h)
    · rw [h, abs_of_neg (by linarith)] at hdist; linarith
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- `exampleF8` fixes the circle of radius $1$ centered at $e^2$. -/
theorem isFixedCircle_exampleF8 :
    Function.IsFixedCircle exampleF8 ⟨Real.exp 2, by simp⟩ 1 := by
  simpa only [fixedCircleRadius_exampleF8] using
    isFCircleContractionAt_exampleF8.isFixedCircle_fixedCircleRadius

/-- `exampleF8` fixes the closed disc of radius $1$ centered at $e^2$. -/
theorem isFixedDisc_exampleF8 :
    Function.IsFixedDisc exampleF8 ⟨Real.exp 2, by simp⟩ 1 := by
  simpa only [fixedCircleRadius_exampleF8] using
    isFCircleContractionAt_exampleF8.isFixedDisc_fixedCircleRadius

/-- Identification of the sphere of radius $e^2$ around $0$ in `Example31Space` as
$\{-e^2, e^2\}$. -/
theorem sphere_example31_zero :
    Metric.sphere (⟨0, by simp⟩ : Example31Space) (Real.exp 2) =
      {⟨-Real.exp 2, by simp⟩, ⟨Real.exp 2, by simp⟩} := by
  have hexp : (3 : ℝ) < Real.exp 2 := three_lt_exp_two
  ext u
  rw [Metric.mem_sphere, Subtype.dist_eq, Real.dist_eq, sub_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hdist ↦ ?_, ?_⟩
  · rcases u.2 with h | h | h | h | h | h
    · rw [h, abs_zero] at hdist; linarith
    · rw [h, abs_one] at hdist; linarith
    · exact Or.inr (Subtype.ext h)
    · exact Or.inl (Subtype.ext h)
    · rw [h, abs_of_pos (by linarith)] at hdist; linarith
    · rw [h, abs_of_pos (by linarith)] at hdist; linarith
  · rintro (rfl | rfl)
    · rw [abs_neg, abs_of_pos (by linarith)]
    · rw [abs_of_pos (by linarith)]

/-- `exampleF8` also fixes the circle of radius $e^2$ centered at $0$ (which consists of $-e^2$
and $e^2$), even though $0$ is not fixed by `exampleF8`. -/
theorem isFixedCircle_exampleF8_zero :
    Function.IsFixedCircle exampleF8 ⟨0, by simp⟩ (Real.exp 2) := by
  intro u hu
  rw [sphere_example31_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  have hexp : (3 : ℝ) < Real.exp 2 := three_lt_exp_two
  rcases hu with rfl | rfl <;> exact exampleF8_of_ne_zero (by linarith)

end Example31

section Example32

variable {X : Type*} [MetricSpace X]

/-- Piecewise map on a metric space $X$ fixing the closed ball $\overline{B}(u_0, \mu)$ and
sending every point outside $\overline{B}(u_0, \mu)$ to $u_0$. -/
@[expose] noncomputable def exampleF9 (u₀ : X) (μ : ℝ) (u : X) : X :=
  @ite _ (dist u u₀ ≤ μ) (Classical.propDecidable _) u u₀

/-- Unfolding identity for `exampleF9`. -/
lemma exampleF9_def (u₀ : X) (μ : ℝ) (u : X) :
    exampleF9 u₀ μ u = @ite _ (dist u u₀ ≤ μ) (Classical.propDecidable _) u u₀ := rfl

/-- Evaluation of `exampleF9` inside the closed ball $\overline{B}(u_0, \mu)$. -/
lemma exampleF9_of_le {u₀ : X} {μ : ℝ} {u : X} (h : dist u u₀ ≤ μ) :
    exampleF9 u₀ μ u = u := by
  simp [exampleF9_def, h]

/-- Evaluation of `exampleF9` outside the closed ball $\overline{B}(u_0, \mu)$. -/
lemma exampleF9_of_gt {u₀ : X} {μ : ℝ} {u : X} (h : μ < dist u u₀) :
    exampleF9 u₀ μ u = u₀ := by
  simp [exampleF9_def, not_le.mpr h]

/-- Whenever $\mu > 0$ and there exists an outer point $u \in X$ with $d(u, u_0) > \mu$,
`exampleF9 u₀ μ` is not an $F_c$-contraction centered at $u_0$. -/
theorem not_isFCircleContraction_exampleF9 {u₀ : X} {μ : ℝ} (hμ : 0 < μ)
    (hout : ∃ u : X, μ < dist u u₀) : ¬ IsFCircleContraction u₀ (exampleF9 u₀ μ) := by
  intro h
  obtain ⟨u, hu⟩ := hout
  have hpos : 0 < dist u (exampleF9 u₀ μ u) := by
    rw [exampleF9_of_gt hu]
    exact hμ.trans hu
  have hlt := h.dist_lt_dist_center hpos
  rw [exampleF9_of_gt hu, dist_comm u₀ u] at hlt
  exact lt_irrefl _ hlt

/-- `exampleF9 u₀ μ` fixes every circle centered at $u_0$ of radius $r \le \mu$. -/
theorem isFixedCircle_exampleF9_of_le (u₀ : X) {μ r : ℝ} (hr : r ≤ μ) :
    Function.IsFixedCircle (exampleF9 u₀ μ) u₀ r := by
  rw [Function.isFixedCircle_iff]
  intro u hu
  exact exampleF9_of_le ((Metric.mem_sphere.mp hu).le.trans hr)

/-- Sharpness of the outer-point hypothesis: if every point of $X$ lies within distance $\mu$ of
$u_0$, then `exampleF9 u₀ μ` reduces to the identity map and is vacuously an $F_c$-contraction. -/
theorem isFCircleContraction_exampleF9_of_forall_le {u₀ : X} {μ : ℝ}
    (hin : ∀ u : X, dist u u₀ ≤ μ) : IsFCircleContraction u₀ (exampleF9 u₀ μ) := by
  refine isFCircleContraction_iff.mpr ⟨Real.log, 1, isFCircleContractionAt_iff.mpr
    ⟨isWardowskiFunction_real_log, zero_lt_one, fun u hu ↦ ?_⟩⟩
  rw [exampleF9_of_le (hin u), dist_self] at hu
  exact absurd hu (lt_irrefl 0)

end Example32

section Example33

private lemma fixedCircleRadius_eq_of_const_dist {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {c : ℝ} (hne : ∃ x : X, f x ≠ x) (hconst : ∀ x : X, f x ≠ x → dist x (f x) = c) :
    fixedCircleRadius f = c := by
  refine le_antisymm ?_ ((le_fixedCircleRadius_iff_of_exists_ne hne).mpr fun x hx ↦
    (hconst x hx).ge)
  obtain ⟨x, hx⟩ := hne
  exact (fixedCircleRadius_le_dist_of_ne hx).trans_eq (hconst x hx)

/-- Self-map on $\mathbb{C}$ fixing $\{u \in \mathbb{C} : \|u\| < 2\}$ and translating
$\|u\| \ge 2$ by $u \mapsto u + 1$. -/
@[expose] noncomputable def exampleF10 (u : ℂ) : ℂ :=
  @ite _ (‖u‖ < 2) (Classical.propDecidable _) u (u + 1)

/-- Unfolding identity for `exampleF10`. -/
lemma exampleF10_def (u : ℂ) :
    exampleF10 u = @ite _ (‖u‖ < 2) (Classical.propDecidable _) u (u + 1) := rfl

/-- Evaluation of `exampleF10` on the open disc $\{u \in \mathbb{C} : \|u\| < 2\}$. -/
lemma exampleF10_of_lt {u : ℂ} (hu : ‖u‖ < 2) : exampleF10 u = u := by
  simp [exampleF10_def, hu]

/-- Evaluation of `exampleF10` outside the open disc $\{u \in \mathbb{C} : \|u\| < 2\}$. -/
lemma exampleF10_of_ge {u : ℂ} (hu : 2 ≤ ‖u‖) : exampleF10 u = u + 1 := by
  simp [exampleF10_def, not_lt.mpr hu]

/-- Characterization of non-fixed points of `exampleF10`. -/
lemma exampleF10_ne_self_iff {u : ℂ} : exampleF10 u ≠ u ↔ 2 ≤ ‖u‖ := by
  by_cases hu : ‖u‖ < 2
  · rw [exampleF10_of_lt hu]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd hu (not_lt.mpr h)⟩
  · have hge : 2 ≤ ‖u‖ := not_lt.mp hu
    rw [exampleF10_of_ge hge]
    exact ⟨fun _ ↦ hge, fun _ hEq ↦ one_ne_zero (add_eq_left.mp hEq)⟩

/-- `exampleF10` is an $F_c$-contraction centered at $0 \in \mathbb{C}$ with $F = \ln$ and
$t = \ln 2$. -/
theorem isFCircleContractionAt_exampleF10 :
    IsFCircleContractionAt Real.log (Real.log 2) 0 exampleF10 := by
  refine isFCircleContractionAt_iff.mpr
    ⟨isWardowskiFunction_real_log, Real.log_pos one_lt_two, fun u hu ↦ ?_⟩
  have hge : 2 ≤ ‖u‖ := exampleF10_ne_self_iff.mp (dist_pos.mp hu).symm
  have hdist0 : dist (0 : ℂ) u = ‖u‖ := dist_zero_left u
  have hdistf : dist u (exampleF10 u) = 1 := by
    rw [exampleF10_of_ge hge, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_one]
  refine ⟨hdist0 ▸ lt_of_lt_of_le zero_lt_two hge, ?_⟩
  rw [hdistf, hdist0, Real.log_one, add_zero]
  exact Real.log_le_log zero_lt_two hge

/-- `exampleF10` is an $F_c$-contraction centered at $0 \in \mathbb{C}$. -/
theorem isFCircleContraction_exampleF10 :
    IsFCircleContraction (0 : ℂ) exampleF10 :=
  isFCircleContractionAt_exampleF10.isFCircleContraction

/-- The minimal non-fixed displacement radius of `exampleF10` is $1$. -/
theorem fixedCircleRadius_exampleF10 : fixedCircleRadius exampleF10 = 1 := by
  refine fixedCircleRadius_eq_of_const_dist
    ⟨(2 : ℂ), exampleF10_ne_self_iff.mpr (by norm_num)⟩ fun u hu ↦ ?_
  rw [exampleF10_of_ge (exampleF10_ne_self_iff.mp hu), dist_eq_norm, sub_add_cancel_left,
    norm_neg, norm_one]

/-- `exampleF10` fixes every circle centered at $0 \in \mathbb{C}$ of radius $r < 2$. -/
theorem isFixedCircle_exampleF10_of_lt_two :
    ∀ r < (2 : ℝ), Function.IsFixedCircle exampleF10 (0 : ℂ) r := by
  intro r hr
  rw [Function.isFixedCircle_iff]
  intro u hu
  rw [Metric.mem_sphere, dist_zero_right] at hu
  exact exampleF10_of_lt (hu.symm ▸ hr)

/-- `exampleF10` admits infinitely many distinct fixed circles centered at $0 \in \mathbb{C}$. -/
theorem infinite_fixedCircles_exampleF10 :
    {S : Set ℂ |
      ∃ r ≥ 0, S = Metric.sphere (0 : ℂ) r ∧ Function.IsFixedCircle exampleF10 0 r}.Infinite := by
  let seq : ℕ → Set ℂ := fun n ↦ Metric.sphere (0 : ℂ) (1 / ((n : ℝ) + 1))
  refine Set.infinite_of_injective_forall_mem (f := seq) (fun m n hEq ↦ ?_) fun n ↦ ?_
  · let z : ℂ := ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)
    have hzm : z ∈ seq m := by
      rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
      positivity
    have hzn : z ∈ seq n := hEq ▸ hzm
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] at hzn
    · have hmn : ((m : ℝ) + 1) = ((n : ℝ) + 1) := by
        simpa only [one_div, inv_inj] using hzn
      exact Nat.cast_injective (by linarith : (m : ℝ) = n)
    · positivity
  · have hr_nonneg : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hr_lt : (1 : ℝ) / ((n : ℝ) + 1) < 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1) |>.mpr h1).trans_lt one_lt_two
    exact ⟨1 / ((n : ℝ) + 1), hr_nonneg, rfl, isFixedCircle_exampleF10_of_lt_two _ hr_lt⟩

end Example33

end

end Papers.arxiv_2101_10770
