module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal,
"Rough Cauchy sequences in a cone metric space", arXiv:2107.11343 (v1),
https://arxiv.org/abs/2107.11343. Original paper copyright (c) 2021 Rahul Mondal,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic

/-!
# Rough Cauchy Sequences in Cone Metric Spaces

This module formalizes rough convergence and rough Cauchy sequences in Huang–Zhang cone metric
spaces from Rahul Mondal, *"Rough Cauchy sequences in a cone metric space"* (`arXiv:2107.11343v1`),
under standard Lean axioms.

Given a cone $P \subseteq E$ in a real normed space and a cone metric $d : X \times X \to E$, an
admissible roughness degree $r \in E$ satisfies $0 \ll_P r$ or $r = 0$
(`Papers.arxiv_2107_11343.IsRoughRadius`). A sequence $(u_n)$ is $r$-convergent to $x$
(`Papers.arxiv_2107_11343.RoughConvergesTo`) if for every $\varepsilon \in E$ with
$0 \ll_P \varepsilon$ one eventually has $d(u_n, x) \ll_P r + \varepsilon$, and is $r$-Cauchy
(`Papers.arxiv_2107_11343.IsRoughCauchySeq`) if for every $\varepsilon \in E$ with
$0 \ll_P \varepsilon$ there exists $m \in \mathbb{N}$ such that $d(u_i, u_j) \ll_P r + \varepsilon$
for all $i, j \ge m$.

## Main declarations

- `Papers.arxiv_2107_11343.IsRoughRadius`, `Papers.arxiv_2107_11343.IsRoughRadius.zero`,
  `Papers.arxiv_2107_11343.IsRoughRadius.of_coneLl`,
  `Papers.arxiv_2107_11343.IsCone.isRoughRadius_smul_of_pos`.
- `Papers.arxiv_2107_11343.RoughConvergesTo`, `Papers.arxiv_2107_11343.roughConvergesTo_zero_iff`,
  `Papers.arxiv_2107_11343.roughConvergesTo_of_convergesTo`,
  `Papers.arxiv_2107_11343.roughConvergesTo_const`,
  `Papers.arxiv_2107_11343.RoughConvergesTo.mono_coneLe`,
  `Papers.arxiv_2107_11343.roughConvergesTo_norm_iff`,
  `Papers.arxiv_2107_11343.IsRoughConvergent`.
- `Papers.arxiv_2107_11343.IsRoughCauchySeq`, `Papers.arxiv_2107_11343.isRoughCauchySeq_zero_iff`,
  `Papers.arxiv_2107_11343.isRoughCauchySeq_of_isCauchySeq`,
  `Papers.arxiv_2107_11343.isRoughCauchySeq_const`,
  `Papers.arxiv_2107_11343.IsRoughCauchySeq.mono_coneLe`,
  `Papers.arxiv_2107_11343.isRoughCauchySeq_norm_iff`.
- `Papers.arxiv_2107_11343.isRoughCauchySeq_of_half_isRoughConvergent`: every $(r / 2)$-convergent
  sequence in a cone metric space is $r$-Cauchy.
- `Papers.arxiv_2107_11343.isRoughCauchySeq_of_forall_coneLl`,
  `Papers.arxiv_2107_11343.exists_isRoughCauchySeq_of_isBoundedSeq`: every cone-bounded sequence
  in a cone metric space is $r$-Cauchy for an admissible rough radius $r$.
- `Papers.arxiv_2107_11343.isRoughCauchySeq_dist_of_isRoughCauchySeq`: over a normal and
  symmetrically normal cone with constant $k$, if $(x_n)$ and $(y_n)$ are $(r / (2 k^2))$-Cauchy
  for $0 \ll_P r$, then $n \mapsto d(x_n, y_n)$ is $\|r\|$-Cauchy in $E$.
- `Papers.arxiv_2107_11343.isRoughCauchySeq_iff_of_eventually_coneLl`,
  `Papers.arxiv_2107_11343.isRoughCauchySeq_iff_of_tendsto_zero`: invariance of the $r$-Cauchy
  property for asymptotically close sequences.
- `Papers.arxiv_2107_11343.mem_cone_of_isRoughCauchySeq`,
  `Papers.arxiv_2107_11343.neg_mem_of_convergesTo_of_sub_mem`,
  `Papers.arxiv_2107_11343.tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo`,
  `Papers.arxiv_2107_11343.eq_zero_of_isRoughCauchySeq_of_convergesTo_of_sub_mem`: cone membership
  of rough Cauchy radii over solid cones, norm convergence of $d(u_n, x) - r$ to $0$ when $(u_n)$
  is $r$-Cauchy, converges to $x$, and satisfies $d(u_n, x) - r \in P$ for all $n$, and forced
  vanishing $r = 0$ under those joint hypotheses over a solid normal cone.

## Source correspondence

- `main.tex` (`arXiv:2107.11343v1`):
  - Definition 2.5 (lines 88–90): `Papers.arxiv_2107_11343.IsRoughRadius`,
    `Papers.arxiv_2107_11343.RoughConvergesTo`, `Papers.arxiv_2107_11343.IsRoughConvergent`,
    `Papers.arxiv_2107_11343.roughConvergesTo_norm_iff`.
  - Definition 3.2 (lines 103–105): `Papers.arxiv_2107_11343.IsRoughCauchySeq`,
    `Papers.arxiv_2107_11343.isRoughCauchySeq_norm_iff`.
  - Remark, p. 3 (line 107): `Papers.arxiv_2107_11343.isRoughCauchySeq_zero_iff`.
  - Theorem 3.1 (lines 109–115):
    `Papers.arxiv_2107_11343.isRoughCauchySeq_of_half_isRoughConvergent`.
  - Theorem 3.2 (lines 119–125): `Papers.arxiv_2107_11343.isRoughCauchySeq_of_forall_coneLl`,
    `Papers.arxiv_2107_11343.exists_isRoughCauchySeq_of_isBoundedSeq`.
  - Theorem 3.3 (lines 127–134):
    `Papers.arxiv_2107_11343.isRoughCauchySeq_dist_of_isRoughCauchySeq`.
  - Theorem 3.4 (lines 137–143):
    `Papers.arxiv_2107_11343.isRoughCauchySeq_iff_of_eventually_coneLl`,
    `Papers.arxiv_2107_11343.isRoughCauchySeq_iff_of_tendsto_zero`.
  - Theorem 3.5 (lines 147–153):
    `Papers.arxiv_2107_11343.mem_cone_of_isRoughCauchySeq`,
    `Papers.arxiv_2107_11343.neg_mem_of_convergesTo_of_sub_mem`,
    `Papers.arxiv_2107_11343.tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo`,
    `Papers.arxiv_2107_11343.eq_zero_of_isRoughCauchySeq_of_convergesTo_of_sub_mem`.

## Formalization Notes

In `arXiv:2107.11343v1`, Theorem 3.5 (lines 147–153) states that if $(u_n)$ is $r$-Cauchy and
converges to $x$ over a normal cone $P$ with constant $k$, and $d(u_n, x) - r \in P$ for all $n$,
then $d(u_n, x) - r \to 0$ in $E$. Its proof (line 152, following the preliminary claim on line 93)
selects $c \in E$ with $0 \ll_P c$ and $k \|c\| < \varepsilon$, which uses the standing solid-cone
assumption $\mathrm{int}(P) \ne \emptyset$ of Huang and Zhang (2007). In an infinite-dimensional
Banach space admitting a closed normal cone with empty interior, cone convergence and
$0$-Cauchyness hold vacuously without forcing $\|d(u_n, x)\| \to 0$; making
`(interior P).Nonempty` explicit yields
`Papers.arxiv_2107_11343.tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo`. Moreover, over a
solid normal cone, $r$-Cauchyness implies $r \in P$
(`Papers.arxiv_2107_11343.mem_cone_of_isRoughCauchySeq`), while $d(u_n, x) \to 0$ together with
$d(u_n, x) - r \in P$ implies $-r \in P$
(`Papers.arxiv_2107_11343.neg_mem_of_convergesTo_of_sub_mem`), so the hypotheses of Theorem 3.5
are jointly satisfiable over a solid normal cone only at $r = 0$
(`Papers.arxiv_2107_11343.eq_zero_of_isRoughCauchySeq_of_convergesTo_of_sub_mem`).
-/

@[expose] public section

open PaperLib
open PaperLib.ConeMetric

namespace Papers.arxiv_2107_11343

/-! ### Admissible Rough Radii and Rough Convergence in Cone Metric Spaces -/

section RoughRadius

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E]

/-- An element $r \in E$ is an *admissible rough radius* with respect to $P \subseteq E$ if
either $0 \ll_P r$ or $r = 0$. -/
def IsRoughRadius (P : Set E) (r : E) : Prop :=
  coneLl P 0 r ∨ r = 0

lemma isRoughRadius_def (P : Set E) (r : E) :
    IsRoughRadius P r = (coneLl P 0 r ∨ r = 0) := rfl

@[simp, grind =]
lemma isRoughRadius_iff {P : Set E} {r : E} :
    IsRoughRadius P r ↔ coneLl P 0 r ∨ r = 0 := Iff.rfl

/-- Zero is an admissible rough radius with respect to any subset $P \subseteq E$. -/
theorem IsRoughRadius.zero {P : Set E} : IsRoughRadius P (0 : E) :=
  Or.inr rfl

/-- Every cone-interior positive vector ($0 \ll_P r$) is an admissible rough radius. -/
theorem IsRoughRadius.of_coneLl {P : Set E} {r : E} (hr : coneLl P 0 r) :
    IsRoughRadius P r :=
  Or.inl hr

end RoughRadius

/-- Positive real scaling preserves admissible rough radii with respect to a cone $P$. -/
theorem IsCone.isRoughRadius_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {c : ℝ} (hc : 0 < c) {r : E} (hr : IsRoughRadius P r) :
    IsRoughRadius P (c • r) := by
  rcases isRoughRadius_iff.mp hr with hr | rfl
  · exact IsRoughRadius.of_coneLl (by simpa only [smul_zero] using hP.coneLl_smul_of_pos hc hr)
  · rw [smul_zero]
    exact IsRoughRadius.zero

section RoughConvergence

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E]

/-- A sequence $u : \mathbb{N} \to X$ is *$r$-convergent* to $x \in X$ with respect to $P$ and
$d : X \times X \to E$ if for every $\varepsilon \in E$ with $0 \ll_P \varepsilon$ there exists
$k \in \mathbb{N}$ such that $d(u_n, x) \ll_P r + \varepsilon$ for all $n \ge k$. -/
def RoughConvergesTo (P : Set E) (d : X → X → E) (r : E) (u : ℕ → X) (x : X) : Prop :=
  ∀ ε : E, coneLl P 0 ε → ∃ k : ℕ, ∀ n ≥ k, coneLl P (d (u n) x) (r + ε)

lemma roughConvergesTo_def (P : Set E) (d : X → X → E) (r : E) (u : ℕ → X) (x : X) :
    RoughConvergesTo P d r u x =
      (∀ ε : E, coneLl P 0 ε → ∃ k : ℕ, ∀ n ≥ k, coneLl P (d (u n) x) (r + ε)) := rfl

@[simp, grind =]
lemma roughConvergesTo_iff {P : Set E} {d : X → X → E} {r : E} {u : ℕ → X} {x : X} :
    RoughConvergesTo P d r u x ↔
      ∀ ε : E, coneLl P 0 ε → ∃ k : ℕ, ∀ n ≥ k, coneLl P (d (u n) x) (r + ε) := Iff.rfl

/-- At roughness radius $r = 0$, `RoughConvergesTo P d 0 u x` coincides with cone convergence
`ConvergesTo P d u x`. -/
@[simp high]
theorem roughConvergesTo_zero_iff {P : Set E} {d : X → X → E} {u : ℕ → X} {x : X} :
    RoughConvergesTo P d 0 u x ↔ ConvergesTo P d u x := by
  rw [roughConvergesTo_iff, convergesTo_iff_ge]
  simp only [zero_add]

/-- A sequence $u : \mathbb{N} \to X$ is *$r$-convergent* in $(X, d)$ with respect to $P$ if it is
$r$-convergent to some point $x \in X$. -/
def IsRoughConvergent (P : Set E) (d : X → X → E) (r : E) (u : ℕ → X) : Prop :=
  ∃ x : X, RoughConvergesTo P d r u x

lemma isRoughConvergent_def (P : Set E) (d : X → X → E) (r : E) (u : ℕ → X) :
    IsRoughConvergent P d r u = (∃ x : X, RoughConvergesTo P d r u x) := rfl

@[simp, grind =]
lemma isRoughConvergent_iff {P : Set E} {d : X → X → E} {r : E} {u : ℕ → X} :
    IsRoughConvergent P d r u ↔ ∃ x : X, RoughConvergesTo P d r u x := Iff.rfl

end RoughConvergence

section RoughConvergenceProps

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of `RoughConvergesTo` with respect to the cone partial order `coneLe P` on the
roughness radius. -/
theorem RoughConvergesTo.mono_coneLe {P : Set E} (hP : IsCone P) {d : X → X → E}
    {r₁ r₂ : E} {u : ℕ → X} {x : X} (h : RoughConvergesTo P d r₁ u x) (hr : coneLe P r₁ r₂) :
    RoughConvergesTo P d r₂ u x := by
  rw [roughConvergesTo_iff] at h ⊢
  intro ε hε
  have hle : coneLe P (r₁ + ε) (r₂ + ε) := hP.coneLe_add_add hr (hP.coneLe_refl ε)
  exact (h ε hε).imp fun _ hk n hn ↦ hP.coneLl_of_coneLl_of_coneLe (hk n hn) hle

/-- Every cone-convergent sequence is $r$-convergent to the same limit for any $r \in P$. -/
theorem roughConvergesTo_of_convergesTo {P : Set E} (hP : IsCone P) {d : X → X → E}
    {r : E} (hr : r ∈ P) {u : ℕ → X} {x : X} (hu : ConvergesTo P d u x) :
    RoughConvergesTo P d r u x :=
  (roughConvergesTo_zero_iff.mpr hu).mono_coneLe hP (coneLe_zero_left.mpr hr)

/-- Every constant sequence in a cone metric space is $r$-convergent to its constant value for any
$r \in P$. -/
theorem roughConvergesTo_const {P : Set E} (hP : IsCone P) {d : X → X → E}
    (hd : IsConeMetric P d) {r : E} (hr : r ∈ P) (x : X) :
    RoughConvergesTo P d r (fun _ ↦ x) x :=
  roughConvergesTo_of_convergesTo hP hr (convergesTo_const hd x)

end RoughConvergenceProps

/-- Over $(\mathbb{R}, [0, \infty))$ with `dist`, cone rough convergence in a seminormed additive
commutative group coincides with `NormedRough.RoughConvergesTo`. -/
theorem roughConvergesTo_norm_iff {X : Type*} [SeminormedAddCommGroup X] {r : ℝ} {u : ℕ → X}
    {x : X} :
    RoughConvergesTo (Set.Ici (0 : ℝ)) dist r u x ↔ NormedRough.RoughConvergesTo r u x := by
  rw [roughConvergesTo_iff, NormedRough.roughConvergesTo_iff]
  simp only [coneLl_Ici_iff, dist_eq_norm]

/-! ### Rough Cauchy Sequences in Cone Metric Spaces -/

section RoughCauchy

variable {X E : Type*} [TopologicalSpace E] [AddCommGroup E]

/-- A sequence $u : \mathbb{N} \to X$ is *$r$-Cauchy* with respect to $P$ and $d : X \times X \to E$
if for every $\varepsilon \in E$ with $0 \ll_P \varepsilon$ there exists $m \in \mathbb{N}$ such
that $d(u_i, u_j) \ll_P r + \varepsilon$ for all $i \ge m$ and $j \ge m$. -/
def IsRoughCauchySeq (P : Set E) (d : X → X → E) (r : E) (u : ℕ → X) : Prop :=
  ∀ ε : E, coneLl P 0 ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, coneLl P (d (u i) (u j)) (r + ε)

lemma isRoughCauchySeq_def (P : Set E) (d : X → X → E) (r : E) (u : ℕ → X) :
    IsRoughCauchySeq P d r u =
      (∀ ε : E, coneLl P 0 ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, coneLl P (d (u i) (u j)) (r + ε)) := rfl

@[simp, grind =]
lemma isRoughCauchySeq_iff {P : Set E} {d : X → X → E} {r : E} {u : ℕ → X} :
    IsRoughCauchySeq P d r u ↔
      ∀ ε : E, coneLl P 0 ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, coneLl P (d (u i) (u j)) (r + ε) :=
  Iff.rfl

/-- At roughness radius $r = 0$, rough Cauchyness `IsRoughCauchySeq P d 0 u` coincides with
ordinary cone Cauchyness `IsCauchySeq P d u`. -/
@[simp high]
theorem isRoughCauchySeq_zero_iff {P : Set E} {d : X → X → E} {u : ℕ → X} :
    IsRoughCauchySeq P d 0 u ↔ IsCauchySeq P d u := by
  rw [isRoughCauchySeq_iff, isCauchySeq_iff]
  simp only [zero_add]

end RoughCauchy

section RoughCauchyProps

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of `IsRoughCauchySeq` with respect to the cone partial order `coneLe P` on the
roughness radius. -/
theorem IsRoughCauchySeq.mono_coneLe {P : Set E} (hP : IsCone P) {d : X → X → E}
    {r₁ r₂ : E} {u : ℕ → X} (h : IsRoughCauchySeq P d r₁ u) (hr : coneLe P r₁ r₂) :
    IsRoughCauchySeq P d r₂ u := by
  rw [isRoughCauchySeq_iff] at h ⊢
  intro ε hε
  have hle : coneLe P (r₁ + ε) (r₂ + ε) := hP.coneLe_add_add hr (hP.coneLe_refl ε)
  exact (h ε hε).imp fun _ hm i hi j hj ↦ hP.coneLl_of_coneLl_of_coneLe (hm i hi j hj) hle

/-- Every cone-Cauchy sequence is $r$-Cauchy for any $r \in P$. -/
theorem isRoughCauchySeq_of_isCauchySeq {P : Set E} (hP : IsCone P) {d : X → X → E}
    {r : E} (hr : r ∈ P) {u : ℕ → X} (hu : IsCauchySeq P d u) :
    IsRoughCauchySeq P d r u :=
  (isRoughCauchySeq_zero_iff.mpr hu).mono_coneLe hP (coneLe_zero_left.mpr hr)

/-- Every constant sequence in a cone metric space is $r$-Cauchy for any $r \in P$. -/
theorem isRoughCauchySeq_const {P : Set E} (hP : IsCone P) {d : X → X → E}
    (hd : IsConeMetric P d) {r : E} (hr : r ∈ P) (x : X) :
    IsRoughCauchySeq P d r (fun _ ↦ x) :=
  isRoughCauchySeq_of_isCauchySeq hP hr (isCauchySeq_const hd x)

end RoughCauchyProps

/-- Over $(\mathbb{R}, [0, \infty))$ with `dist`, cone rough Cauchyness in a seminormed additive
commutative group coincides with `NormedRough.IsRoughCauchySeq`. -/
theorem isRoughCauchySeq_norm_iff {X : Type*} [SeminormedAddCommGroup X] {r : ℝ} {u : ℕ → X} :
    IsRoughCauchySeq (Set.Ici (0 : ℝ)) dist r u ↔ NormedRough.IsRoughCauchySeq r u := by
  rw [isRoughCauchySeq_iff, NormedRough.isRoughCauchySeq_iff]
  simp only [coneLl_Ici_iff, dist_eq_norm]

/-! ### Properties of Rough Cauchy Sequences in Cone Metric Spaces -/

/-- Every $(r / 2)$-convergent sequence in a cone metric space over a cone in a real normed space
is $r$-Cauchy. -/
theorem isRoughCauchySeq_of_half_isRoughConvergent
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {d : X → X → E} (hd : IsConeMetric P d)
    {r : E} {u : ℕ → X}
    (hconv : IsRoughConvergent P d ((2⁻¹ : ℝ) • r) u) :
    IsRoughCauchySeq P d r u := by
  obtain ⟨x, hx⟩ := isRoughConvergent_iff.mp hconv
  rw [roughConvergesTo_iff] at hx
  rw [isRoughCauchySeq_iff]
  intro ε hε
  have hhalf : coneLl P 0 ((2⁻¹ : ℝ) • ε) :=
    coneLl_zero_left.mpr (smul_mem_interior_of_pos hP (coneLl_zero_left.mp hε) (by positivity))
  obtain ⟨m, hm⟩ := hx ((2⁻¹ : ℝ) • ε) hhalf
  refine ⟨m, fun i hi j hj ↦ ?_⟩
  have htri := hd.triangle (u i) (u j) x
  rw [hd.symm x (u j)] at htri
  have hadd := hP.coneLl_add_add (hm i hi) (hm j hj)
  have hsum : ((2⁻¹ : ℝ) • r + (2⁻¹ : ℝ) • ε) + ((2⁻¹ : ℝ) • r + (2⁻¹ : ℝ) • ε) = r + ε := by
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    norm_num
  rw [hsum] at hadd
  exact hP.coneLl_of_coneLe_of_coneLl htri hadd

/-- Any sequence whose pairwise cone distances satisfy $d(u_m, u_n) \ll_P s$ for all
$m, n \in \mathbb{N}$ is $s$-Cauchy. -/
theorem isRoughCauchySeq_of_forall_coneLl
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {d : X → X → E} {s : E} {u : ℕ → X}
    (hbdd : ∀ m n : ℕ, coneLl P (d (u m) (u n)) s) :
    IsRoughCauchySeq P d s u := by
  rw [isRoughCauchySeq_iff]
  intro ε hε
  refine ⟨0, fun i _ j _ ↦ ?_⟩
  simpa only [add_zero] using hP.coneLl_add_add (hbdd i j) hε

/-- Every cone-bounded sequence in a cone metric space is $r$-Cauchy for some admissible rough
radius $r$. -/
theorem exists_isRoughCauchySeq_of_isBoundedSeq
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {d : X → X → E} {u : ℕ → X}
    (hbdd : IsBoundedSeq P d u) :
    ∃ r : E, IsRoughRadius P r ∧ IsRoughCauchySeq P d r u := by
  obtain ⟨s, hs, hmn⟩ := isBoundedSeq_iff.mp hbdd
  exact ⟨s, IsRoughRadius.of_coneLl (coneLl_zero_left.mpr hs),
    isRoughCauchySeq_of_forall_coneLl hP hmn⟩

/-- Over a cone that is both normal and symmetrically normal with constant $k$, if $(x_n)$ and
$(y_n)$ are $(r / (2 k^2))$-Cauchy for $0 \ll_P r$, then $n \mapsto d(x_n, y_n)$ is $\|r\|$-Cauchy
in $E$. -/
theorem isRoughCauchySeq_dist_of_isRoughCauchySeq
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {d : X → X → E} (hd : IsConeMetric P d)
    {k : ℝ} (hnorm : IsNormalConeWith P k) (hsym : IsSymmetricNormalWith P k)
    {r : E} (hr : coneLl P 0 r) {x y : ℕ → X}
    (hx : IsRoughCauchySeq P d ((1 / (2 * k ^ 2) : ℝ) • r) x)
    (hy : IsRoughCauchySeq P d ((1 / (2 * k ^ 2) : ℝ) • r) y) :
    NormedRough.IsRoughCauchySeq ‖r‖ (fun n ↦ d (x n) (y n)) := by
  rw [isRoughCauchySeq_iff] at hx hy
  rw [NormedRough.isRoughCauchySeq_iff]
  intro ε hε
  have hk_pos : 0 < k := hnorm.pos
  have hsolid : (interior P).Nonempty := ⟨r, coneLl_zero_left.mp hr⟩
  obtain ⟨c, hc, hkc⟩ := exists_mem_interior_mul_norm_lt hP hsolid (k := k ^ 2) hε
  have hhalf : coneLl P 0 ((2⁻¹ : ℝ) • c) :=
    coneLl_zero_left.mpr (smul_mem_interior_of_pos hP hc (by positivity))
  obtain ⟨m₁, hm₁⟩ := hx ((2⁻¹ : ℝ) • c) hhalf
  obtain ⟨m₂, hm₂⟩ := hy ((2⁻¹ : ℝ) • c) hhalf
  refine ⟨max m₁ m₂, fun i hi j hj ↦ ?_⟩
  let w : E := (1 / (2 * k ^ 2) : ℝ) • r + (2⁻¹ : ℝ) • c
  have hdx : ‖d (x i) (x j)‖ ≤ k * ‖w‖ :=
    hnorm.norm_le (hd.coneLe_zero (x i) (x j))
      (coneLl_imp_coneLe (hm₁ i (le_of_max_le_left hi) j (le_of_max_le_left hj)))
  have hdy : ‖d (y i) (y j)‖ ≤ k * ‖w‖ :=
    hnorm.norm_le (hd.coneLe_zero (y i) (y j))
      (coneLl_imp_coneLe (hm₂ i (le_of_max_le_right hi) j (le_of_max_le_right hj)))
  have hpos_sub : coneLe P (d (x i) (y i) - d (x j) (y j)) (d (x i) (x j) + d (y i) (y j)) :=
    hd.sub_coneLe_add hP (x i) (y i) (x j) (y j)
  have hneg_sub : coneLe P (-(d (x i) (y i) - d (x j) (y j))) (d (x i) (x j) + d (y i) (y j)) := by
    have hsub := hd.sub_coneLe_add hP (x j) (y j) (x i) (y i)
    rwa [neg_sub, hd.symm (x i) (x j), hd.symm (y i) (y j)]
  have hmem_sum : d (x i) (x j) + d (y i) (y j) ∈ P :=
    hP.add_mem (hd.mem_cone (x i) (x j)) (hd.mem_cone (y i) (y j))
  have hdiff_le : ‖d (x i) (y i) - d (x j) (y j)‖ ≤ 2 * k ^ 2 * ‖w‖ := by
    calc ‖d (x i) (y i) - d (x j) (y j)‖
        ≤ k * ‖d (x i) (x j) + d (y i) (y j)‖ := hsym.norm_le hpos_sub hneg_sub hmem_sum
      _ ≤ k * (‖d (x i) (x j)‖ + ‖d (y i) (y j)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hk_pos.le
      _ ≤ k * (k * ‖w‖ + k * ‖w‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hdx hdy) hk_pos.le
      _ = 2 * k ^ 2 * ‖w‖ := by ring
  have hw_le : 2 * k ^ 2 * ‖w‖ ≤ ‖r‖ + k ^ 2 * ‖c‖ := by
    have ha : 0 ≤ (1 / (2 * k ^ 2) : ℝ) := by positivity
    have hnorm_w : ‖w‖ ≤ (1 / (2 * k ^ 2)) * ‖r‖ + 2⁻¹ * ‖c‖ := by
      dsimp only [w]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg ha]
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 2 * k ^ 2 * ‖w‖
        ≤ 2 * k ^ 2 * ((1 / (2 * k ^ 2)) * ‖r‖ + 2⁻¹ * ‖c‖) :=
          mul_le_mul_of_nonneg_left hnorm_w (by positivity)
      _ = ‖r‖ + k ^ 2 * ‖c‖ := by
          have hk2_ne : 2 * k ^ 2 ≠ 0 := by positivity
          field_simp [hk2_ne]
  linarith

private lemma isRoughCauchySeq_of_eventually_coneLl
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {d : X → X → E} (hd : IsConeMetric P d)
    {x y : ℕ → X}
    (hxy : ∀ c : E, coneLl P 0 c → ∃ N : ℕ, ∀ n ≥ N, coneLl P (d (x n) (y n)) c)
    {r : E} (hx : IsRoughCauchySeq P d r x) :
    IsRoughCauchySeq P d r y := by
  rw [isRoughCauchySeq_iff] at hx ⊢
  intro ε hε
  have hthird : coneLl P 0 ((3⁻¹ : ℝ) • ε) :=
    coneLl_zero_left.mpr (smul_mem_interior_of_pos hP (coneLl_zero_left.mp hε) (by positivity))
  obtain ⟨k₁, hk₁⟩ := hx ((3⁻¹ : ℝ) • ε) hthird
  obtain ⟨k₂, hk₂⟩ := hxy ((3⁻¹ : ℝ) • ε) hthird
  refine ⟨max k₁ k₂, fun i hi j hj ↦ ?_⟩
  have htri₁ : coneLe P (d (y i) (y j)) (d (x i) (y i) + d (x i) (y j)) := by
    have h := hd.triangle (y i) (y j) (x i)
    rwa [hd.symm (y i) (x i)] at h
  have htri : coneLe P (d (y i) (y j)) (d (x i) (y i) + (d (x i) (x j) + d (x j) (y j))) :=
    hP.coneLe_trans htri₁
      (hP.coneLe_add_add (hP.coneLe_refl _) (hd.triangle (x i) (y j) (x j)))
  have hadd := hP.coneLl_add_add (hk₂ i (le_of_max_le_right hi))
    (hP.coneLl_add_add (hk₁ i (le_of_max_le_left hi) j (le_of_max_le_left hj))
      (hk₂ j (le_of_max_le_right hj)))
  have hsum : (3⁻¹ : ℝ) • ε + ((r + (3⁻¹ : ℝ) • ε) + (3⁻¹ : ℝ) • ε) = r + ε := by
    calc (3⁻¹ : ℝ) • ε + ((r + (3⁻¹ : ℝ) • ε) + (3⁻¹ : ℝ) • ε)
        = r + ((3⁻¹ : ℝ) • ε + (3⁻¹ : ℝ) • ε + (3⁻¹ : ℝ) • ε) := by abel
      _ = r + ε := by rw [← add_smul, ← add_smul]; norm_num
  rw [hsum] at hadd
  exact hP.coneLl_of_coneLe_of_coneLl htri hadd

/-- If two sequences $(x_n)$ and $(y_n)$ in a cone metric space satisfy $d(x_n, y_n) \ll_P c$
eventually for every $c \in E$ with $0 \ll_P c$, then $(x_n)$ is $r$-Cauchy if and only if $(y_n)$
is $r$-Cauchy. -/
theorem isRoughCauchySeq_iff_of_eventually_coneLl
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {d : X → X → E} (hd : IsConeMetric P d)
    {x y : ℕ → X}
    (hxy : ∀ c : E, coneLl P 0 c → ∃ N : ℕ, ∀ n ≥ N, coneLl P (d (x n) (y n)) c)
    (r : E) :
    IsRoughCauchySeq P d r x ↔ IsRoughCauchySeq P d r y :=
  ⟨isRoughCauchySeq_of_eventually_coneLl hP hd hxy,
    isRoughCauchySeq_of_eventually_coneLl hP hd fun c hc ↦
      (hxy c hc).imp fun _ hN n hn ↦ by rw [hd.symm]; exact hN n hn⟩

/-- If two sequences $(x_n)$ and $(y_n)$ in a cone metric space satisfy $d(x_n, y_n) \to 0$ in the
norm topology of $E$, then $(x_n)$ is $r$-Cauchy if and only if $(y_n)$ is $r$-Cauchy. -/
theorem isRoughCauchySeq_iff_of_tendsto_zero
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) {d : X → X → E} (hd : IsConeMetric P d)
    {x y : ℕ → X}
    (hxy : Filter.Tendsto (fun n ↦ d (x n) (y n)) Filter.atTop (nhds 0))
    (r : E) :
    IsRoughCauchySeq P d r x ↔ IsRoughCauchySeq P d r y :=
  isRoughCauchySeq_iff_of_eventually_coneLl hP hd
    (fun _ hc ↦ eventually_coneLl_of_tendsto_zero hxy hc) r

/-- Over a solid normal cone $P$, if $(u_n)$ is $r$-Cauchy, converges to $x$ in $(X, d)$, and
satisfies $d(u_n, x) - r \in P$ for every $n \in \mathbb{N}$, then $d(u_n, x) - r \to 0$ in the
norm topology of $E$. -/
theorem tendsto_sub_zero_of_isRoughCauchySeq_of_convergesTo
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) (hsolid : (interior P).Nonempty)
    {d : X → X → E} (hd : IsConeMetric P d) {k : ℝ} (hnorm : IsNormalConeWith P k)
    {r : E} {u : ℕ → X} {x : X}
    (hcauchy : IsRoughCauchySeq P d r u) (hconv : ConvergesTo P d u x)
    (hmem : ∀ n : ℕ, d (u n) x - r ∈ P) :
    Filter.Tendsto (fun n ↦ d (u n) x - r) Filter.atTop (nhds 0) := by
  rw [isRoughCauchySeq_iff] at hcauchy
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c, hc, hkc⟩ := exists_mem_interior_mul_norm_lt hP hsolid (k := k) hε
  have hhalf : coneLl P 0 ((2⁻¹ : ℝ) • c) :=
    coneLl_zero_left.mpr (smul_mem_interior_of_pos hP hc (by positivity))
  obtain ⟨k₁, hk₁⟩ := hcauchy ((2⁻¹ : ℝ) • c) hhalf
  obtain ⟨k₂, hk₂⟩ := convergesTo_iff_ge.mp hconv ((2⁻¹ : ℝ) • c) hhalf
  let N : ℕ := max k₁ k₂
  refine ⟨N, fun n hn ↦ ?_⟩
  have hadd := hP.coneLl_add_add
    (hk₁ n (le_of_max_le_left hn) N (le_max_left k₁ k₂))
    (hk₂ N (le_max_right k₁ k₂))
  have hsum : (r + (2⁻¹ : ℝ) • c) + (2⁻¹ : ℝ) • c = r + c := by
    rw [add_assoc, ← add_smul]
    norm_num
  rw [hsum] at hadd
  have hll : coneLl P (d (u n) x) (r + c) :=
    hP.coneLl_of_coneLe_of_coneLl (hd.triangle (u n) x (u N)) hadd
  have hle : coneLe P (d (u n) x - r) c := by
    have hmem_rc : (r + c) - d (u n) x ∈ P := coneLe_iff.mp (coneLl_imp_coneLe hll)
    rw [coneLe_iff, show c - (d (u n) x - r) = (r + c) - d (u n) x by abel]
    exact hmem_rc
  rw [dist_zero_right]
  exact (hnorm.norm_le (coneLe_zero_left.mpr (hmem n)) hle).trans_lt hkc

/-- Over a solid cone $P$, the roughness radius $r$ of any $r$-Cauchy sequence in a cone metric
space belongs to $P$. -/
theorem mem_cone_of_isRoughCauchySeq
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) (hsolid : (interior P).Nonempty)
    {d : X → X → E} (hd : IsConeMetric P d)
    {r : E} {u : ℕ → X} (hcauchy : IsRoughCauchySeq P d r u) :
    r ∈ P := by
  obtain ⟨c₀, hc₀⟩ := hsolid
  rw [isRoughCauchySeq_iff] at hcauchy
  have hmem : ∀ n : ℕ, r + ((n : ℝ) + 1)⁻¹ • c₀ ∈ P := fun n ↦ by
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hll₀ : coneLl P 0 (((n : ℝ) + 1)⁻¹ • c₀) :=
      coneLl_zero_left.mpr (smul_mem_interior_of_pos hP hc₀ hpos)
    obtain ⟨m, hm⟩ := hcauchy (((n : ℝ) + 1)⁻¹ • c₀) hll₀
    have hmm := hm m le_rfl m le_rfl
    rw [hd.self (u m)] at hmm
    exact coneLe_zero_left.mp (coneLl_imp_coneLe hmm)
  have htend : Filter.Tendsto (fun n : ℕ ↦ r + ((n : ℝ) + 1)⁻¹ • c₀) Filter.atTop (nhds r) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (‖c₀‖ / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hlt_n : ‖c₀‖ / ε < (n : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (inv_mul_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp hlt_n)
  exact hP.isClosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Over a solid normal cone $P$, if $(u_n)$ converges to $x$ in $(X, d)$ and satisfies
$d(u_n, x) - r \in P$ for every $n \in \mathbb{N}$, then $-r \in P$. -/
theorem neg_mem_of_convergesTo_of_sub_mem
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) (hsolid : (interior P).Nonempty)
    {d : X → X → E} (hd : IsConeMetric P d) {k : ℝ} (hnorm : IsNormalConeWith P k)
    {r : E} {u : ℕ → X} {x : X}
    (hconv : ConvergesTo P d u x) (hmem : ∀ n : ℕ, d (u n) x - r ∈ P) :
    -r ∈ P := by
  have hd0 := tendsto_dist_zero_of_convergesTo hP hsolid hd hnorm hconv
  have hsub : Filter.Tendsto (fun n ↦ d (u n) x - r) Filter.atTop (nhds (-r)) := by
    simpa only [zero_sub] using hd0.sub tendsto_const_nhds
  exact hP.isClosed.mem_of_tendsto hsub (Filter.Eventually.of_forall hmem)

/-- Over a solid normal cone $P$, if $(u_n)$ is $r$-Cauchy, converges to $x$ in $(X, d)$, and
satisfies $d(u_n, x) - r \in P$ for every $n \in \mathbb{N}$, then $r = 0$. -/
theorem eq_zero_of_isRoughCauchySeq_of_convergesTo_of_sub_mem
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : IsCone P) (hsolid : (interior P).Nonempty)
    {d : X → X → E} (hd : IsConeMetric P d) {k : ℝ} (hnorm : IsNormalConeWith P k)
    {r : E} {u : ℕ → X} {x : X}
    (hcauchy : IsRoughCauchySeq P d r u) (hconv : ConvergesTo P d u x)
    (hmem : ∀ n : ℕ, d (u n) x - r ∈ P) :
    r = 0 :=
  hP.eq_zero_of_neg_mem (mem_cone_of_isRoughCauchySeq hP hsolid hd hcauchy)
    (neg_mem_of_convergesTo_of_sub_mem hP hsolid hd hnorm hconv hmem)

end Papers.arxiv_2107_11343
