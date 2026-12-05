module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Mátyás Kocsis,
   "Hutchinson's Theorem in Semimetric Spaces", arXiv:2111.15553v1,
   https://arxiv.org/abs/2111.15553. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15553.HausdorffPompeiu
public import Papers.arxiv_2111_15553.FixedPoint

import Mathlib.Tactic

/-!
# Hutchinson's Theorem, Fractal Error Estimates, and Fractal Stability in Semimetric Spaces

Formalization of the main fractal results in Section 1 and Section 4 of Zsolt Páles and Mátyás
Kocsis, *"Hutchinson's Theorem in Semimetric Spaces"* (`arXiv:2111.15553v1`, `main.tex`), together
with an explicit non-metric regular semimetric instantiation on $(\mathbb{R}, c_{\mathrm{sq}})$.

## Main declarations

- `Papers.arxiv_2111_15553.IsFractal`, `Papers.arxiv_2111_15553.hutchinsonOp`,
  `Papers.arxiv_2111_15553.hutchinsonCompactOp`: the invariance equation (Eq. (1),
  $F = \bigcup_{i \in \iota} T_i(F)$) and the Hutchinson union operator on sets and on
  `Papers.arxiv_2111_15553.SemimetricCompacts d`.
- `Papers.arxiv_2111_15553.isSemimetricPhiContraction_hutchinsonCompactOp`,
  `Papers.arxiv_2111_15553.existsUnique_isFractal_semimetricCompacts`,
  `Papers.arxiv_2111_15553.hutchinsonAttractor`: Hutchinson's theorem in complete semimetric
  spaces admitting an upper semicontinuous triangle function
  $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$ (Theorem 14).
- `Papers.arxiv_2111_15553.hutchinson_iterate_hausdorffPompeiuDist_le`,
  `Papers.arxiv_2111_15553.hutchinson_iterate_succ_hausdorffPompeiuDist_le`,
  `Papers.arxiv_2111_15553.hutchinson_picardSeq_hausdorffPompeiuDist_le`,
  `Papers.arxiv_2111_15553.hutchinson_picardSeq_hausdorffPompeiuDist_le_step`: repaired fractal
  error estimates and convergence-speed estimate (Theorem 15).
- `Papers.arxiv_2111_15553.tendsto_hutchinsonAttractor_of_tendsto_pointwise`,
  `Papers.arxiv_2111_15553.hutchinsonAttractor_tendsto_of_tendsto_pointwise`: stability of
  fractals under pointwise convergence of iterated function systems (Theorem 16).
- `Papers.arxiv_2111_15553.sqSemimetric_hutchinson_witness`: concrete non-metric regular
  semimetric instantiation on $(\mathbb{R}, (x - y)^2)$ with $\Phi(u, v) = 2(u + v)$,
  $\varphi(t) = t / 4$, $T_1(x) = x / 2$, $T_2(x) = (x + 1) / 2$, and unique compact fractal
  $[0, 1]$.

## Source correspondence

- `main.tex` (Sections 1 & 4):
  - Eq. (1): `Papers.arxiv_2111_15553.IsFractal`,
    `Papers.arxiv_2111_15553.isFractal_iff_isFixedPt_hutchinsonOp`.
  - Eq. (14): `Papers.arxiv_2111_15553.hutchinsonOp`,
    `Papers.arxiv_2111_15553.hutchinsonCompactOp`.
  - Theorem 14:
    `Papers.arxiv_2111_15553.isSemimetricPhiContraction_hutchinsonCompactOp`,
    `Papers.arxiv_2111_15553.existsUnique_isFractal_semimetricCompacts`,
    `Papers.arxiv_2111_15553.hutchinsonAttractor`,
    `Papers.arxiv_2111_15553.tendsto_iterate_hutchinsonCompactOp`.
  - Theorem 15 (first inequality repaired from $D(H_k, H_{k+1})$ to $D(H_\ell, H_{\ell+1})$, and
    $2 \le k$ for the second inequality; see `README.md#formalization-notes`):
    `Papers.arxiv_2111_15553.hutchinson_iterate_hausdorffPompeiuDist_le`,
    `Papers.arxiv_2111_15553.hutchinson_iterate_succ_hausdorffPompeiuDist_le`,
    `Papers.arxiv_2111_15553.hutchinson_picardSeq_hausdorffPompeiuDist_le`,
    `Papers.arxiv_2111_15553.hutchinson_picardSeq_hausdorffPompeiuDist_le_step`.
  - Theorem 16:
    `Papers.arxiv_2111_15553.tendsto_hutchinsonAttractor_of_tendsto_pointwise`,
    `Papers.arxiv_2111_15553.hutchinsonAttractor_tendsto_of_tendsto_pointwise`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2111_15553

section HutchinsonOperator

variable {ι X : Type*}

/-- A nonempty subset $F \subseteq X$ is a *fractal* with respect to the system
$(T_i)_{i \in \iota}$ if it satisfies the invariance equation $F = \bigcup_{i \in \iota} T_i(F)$
(Eq. (1)). -/
def IsFractal (T : ι → X → X) (F : Set X) : Prop :=
  F.Nonempty ∧ F = ⋃ i : ι, T i '' F

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsFractal`. -/
theorem isFractal_def (T : ι → X → X) (F : Set X) :
    IsFractal T F = (F.Nonempty ∧ F = ⋃ i : ι, T i '' F) := rfl

/-- Logical characterization of `Papers.arxiv_2111_15553.IsFractal`. -/
@[simp, grind =]
theorem isFractal_iff {T : ι → X → X} {F : Set X} :
    IsFractal T F ↔ F.Nonempty ∧ F = ⋃ i : ι, T i '' F := Iff.rfl

/-- The set-valued Hutchinson union operator $T(H) = \bigcup_{i \in \iota} T_i(H)$ from
Eq. (14). -/
def hutchinsonOp (T : ι → X → X) (H : Set X) : Set X :=
  ⋃ i : ι, T i '' H

/-- Equational unfolding of `Papers.arxiv_2111_15553.hutchinsonOp`. -/
theorem hutchinsonOp_def (T : ι → X → X) (H : Set X) :
    hutchinsonOp T H = ⋃ i : ι, T i '' H := rfl

@[simp, grind =]
lemma mem_hutchinsonOp_iff {T : ι → X → X} {H : Set X} {y : X} :
    y ∈ hutchinsonOp T H ↔ ∃ i : ι, ∃ x ∈ H, T i x = y := by
  simp [hutchinsonOp_def]

theorem isFractal_iff_isFixedPt_hutchinsonOp {T : ι → X → X} {F : Set X} :
    IsFractal T F ↔ F.Nonempty ∧ Function.IsFixedPt (hutchinsonOp T) F := by
  simp only [isFractal_iff, Function.IsFixedPt, hutchinsonOp_def]
  exact and_congr_right fun _ ↦ eq_comm

/-- The Hutchinson union operator on `Papers.arxiv_2111_15553.SemimetricCompacts d` for a nonempty
finite family of continuous self-maps $T_i : X \to X$. -/
def hutchinsonCompactOp {d : X → X → ℝ} [Finite ι] [Nonempty ι] (T : ι → X → X)
    (hT : ∀ i : ι, @Continuous X X (semimetricTopology d) (semimetricTopology d) (T i))
    (H : SemimetricCompacts d) : SemimetricCompacts d where
  carrier := hutchinsonOp T (H : Set X)
  nonempty' := by
    let ⟨i₀⟩ := ‹Nonempty ι›
    exact (H.nonempty.image (T i₀)).mono (Set.subset_iUnion (fun i ↦ T i '' (H : Set X)) i₀)
  isCompact' := by
    let _ : TopologicalSpace X := semimetricTopology d
    exact isCompact_iUnion fun i ↦ H.isCompact.image (hT i)

@[simp]
lemma coe_hutchinsonCompactOp {d : X → X → ℝ} [Finite ι] [Nonempty ι] (T : ι → X → X)
    (hT : ∀ i : ι, @Continuous X X (semimetricTopology d) (semimetricTopology d) (T i))
    (H : SemimetricCompacts d) :
    ((hutchinsonCompactOp T hT H : SemimetricCompacts d) : Set X) = hutchinsonOp T (H : Set X) :=
  rfl

lemma isFractal_coe_iff_isFixedPt_hutchinsonCompactOp {d : X → X → ℝ} [Finite ι] [Nonempty ι]
    (T : ι → X → X)
    (hT : ∀ i : ι, @Continuous X X (semimetricTopology d) (semimetricTopology d) (T i))
    (H : SemimetricCompacts d) :
    IsFractal T (H : Set X) ↔ Function.IsFixedPt (hutchinsonCompactOp T hT) H := by
  rw [isFractal_iff_isFixedPt_hutchinsonOp, and_iff_right H.nonempty]
  simp only [Function.IsFixedPt, SemimetricCompacts.ext_iff]
  rfl

end HutchinsonOperator

/-! ### Hutchinson's theorem, error estimates, and stability -/

section HutchinsonTheorems

variable {ι X : Type*}

/-- Upper semicontinuity of $\varphi$ on $[0, \infty)$ yields strict upper bounds at any $r \ge 0$.
-/
private lemma exists_gt_apply_lt_of_upperSemicontinuousOn {φ : ℝ → ℝ}
    (husc : UpperSemicontinuousOn φ (Ici (0 : ℝ))) {r ε : ℝ} (hr : 0 ≤ r) (hε : φ r < ε) :
    ∃ δ : ℝ, r < δ ∧ φ δ < ε := by
  have hlt := husc r hr ε hε
  obtain ⟨η, hη, hη_lt⟩ := Metric.mem_nhdsWithin_iff.mp hlt
  let δ : ℝ := r + η / 2
  have hδ_gt : r < δ := lt_add_of_pos_right r (half_pos hη)
  have hδ_mem : δ ∈ Ici (0 : ℝ) := hr.trans hδ_gt.le
  have hδ_ball : δ ∈ Metric.ball r η := by
    rw [Metric.mem_ball, Real.dist_eq, show δ - r = η / 2 by ring, abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  exact ⟨δ, hδ_gt, hη_lt ⟨hδ_ball, hδ_mem⟩⟩

/-- Contraction lemma for Hutchinson's theorem (Theorem 14): if $(X, d)$ is a
semimetric space with an upper semicontinuous triangle function
$\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, $\varphi$ is an upper semicontinuous comparison
function, and $(T_i)_{i \in \iota}$ is a nonempty finite system of $\varphi$-contractions, then
the Hutchinson union operator on $(\mathscr{K}(X), D)$ is a $\varphi$-contraction. -/
theorem isSemimetricPhiContraction_hutchinsonCompactOp {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) :
    IsSemimetricPhiContraction
      (fun A B : SemimetricCompacts d ↦ hausdorffPompeiuDist d A B) φ
      (hutchinsonCompactOp T fun i ↦ (hT i).continuous hd) := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hφ := (hT i₀).isComparisonFunction
  refine ⟨hφ, fun A B ↦ ?_⟩
  let op := hutchinsonCompactOp T fun i ↦ (hT i).continuous hd
  have hfinAB : hausdorffPompeiuEDist d (A : Set X) (B : Set X) < ⊤ :=
    hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ
      (A.toSemimetricClosedBoundedSets hd hΦ huscΦ)
      (B.toSemimetricClosedBoundedSets hd hΦ huscΦ)
  have hfinOp : hausdorffPompeiuEDist d (op A : Set X) (op B : Set X) < ⊤ :=
    hausdorffPompeiuEDist_lt_top_of_mem_closedBounded hd hΦ
      ((op A).toSemimetricClosedBoundedSets hd hΦ huscΦ)
      ((op B).toSemimetricClosedBoundedSets hd hΦ huscΦ)
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
  have hD_nn : 0 ≤ hausdorffPompeiuDist d A B := hausdorffPompeiuDist_nonneg d A B
  obtain ⟨δ, hδ_gt, hδ_lt⟩ := exists_gt_apply_lt_of_upperSemicontinuousOn huscφ hD_nn hε
  have hδ_pos : 0 < δ := hD_nn.trans_lt hδ_gt
  have hε_pos : 0 < ε := (hφ.apply_nonneg hδ_pos.le).trans_lt hδ_lt
  have hsub1 : (op A : Set X) ⊆ ⋃ y ∈ (op B : Set X), semimetricBall d y (ENNReal.ofReal ε) := by
    intro y hy
    rw [coe_hutchinsonCompactOp, mem_hutchinsonOp_iff] at hy
    obtain ⟨i, a, haA, rfl⟩ := hy
    obtain ⟨b, hbB, hab⟩ := exists_dist_lt_of_hausdorffPompeiuDist_lt hfinAB hδ_gt haA
    have hT_ab : d (T i a) (T i b) < ε := calc
      d (T i a) (T i b) ≤ φ (d a b) := (hT i).dist_le a b
      _ ≤ φ δ := hφ.monotoneOn (hd.nonneg a b) hδ_pos.le hab.le
      _ < ε := hδ_lt
    refine Set.mem_iUnion₂.mpr ⟨T i b, ?_, (mem_semimetricBall_ofReal hε_pos).mpr hT_ab⟩
    rw [coe_hutchinsonCompactOp, mem_hutchinsonOp_iff]
    exact ⟨i, b, hbB, rfl⟩
  have hsub2 : (op B : Set X) ⊆ ⋃ x ∈ (op A : Set X), semimetricBall d x (ENNReal.ofReal ε) := by
    intro y hy
    rw [coe_hutchinsonCompactOp, mem_hutchinsonOp_iff] at hy
    obtain ⟨i, b, hbB, rfl⟩ := hy
    have hfinBA : hausdorffPompeiuEDist d (B : Set X) (A : Set X) < ⊤ := by
      rwa [hausdorffPompeiuEDist_comm]
    have hδ_gt' : hausdorffPompeiuDist d B A < δ := by
      rwa [hausdorffPompeiuDist_comm]
    obtain ⟨a, haA, hba⟩ := exists_dist_lt_of_hausdorffPompeiuDist_lt hfinBA hδ_gt' hbB
    have hT_ba : d (T i b) (T i a) < ε := calc
      d (T i b) (T i a) ≤ φ (d b a) := (hT i).dist_le b a
      _ ≤ φ δ := hφ.monotoneOn (hd.nonneg b a) hδ_pos.le hba.le
      _ < ε := hδ_lt
    refine Set.mem_iUnion₂.mpr ⟨T i a, ?_, (mem_semimetricBall_ofReal hε_pos).mpr hT_ba⟩
    rw [coe_hutchinsonCompactOp, mem_hutchinsonOp_iff]
    exact ⟨i, a, haA, rfl⟩
  have hed_le : hausdorffPompeiuEDist d (op A : Set X) (op B : Set X) ≤ ENNReal.ofReal ε :=
    hausdorffPompeiuEDist_le_of_subset (ENNReal.ofReal_pos.mpr hε_pos) hsub1 hsub2
  change hausdorffPompeiuDist d (op A) (op B) ≤ ε
  rw [hausdorffPompeiuDist_def]
  exact ENNReal.toReal_le_of_le_ofReal hε_pos.le hed_le

/-- **Hutchinson's Theorem (Theorem 14)**: let $(X, d)$ be a complete semimetric space
with an upper semicontinuous triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, let
$\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ be an upper semicontinuous comparison function, and let
$(T_i)_{i \in \iota}$ be a nonempty finite system of $\varphi$-contractions. Then there exists a
unique fractal $H_0 \in \mathscr{K}(X)$ with respect to $(T_i)_{i \in \iota}$. -/
theorem existsUnique_isFractal_semimetricCompacts {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) :
    ∃! H₀ : SemimetricCompacts d, IsFractal T (H₀ : Set X) := by
  have hD_reg := isRegularSemimetric_hausdorffPompeiuDist_compacts hd hΦ huscΦ
  have hD_comp := isSemimetricComplete_hausdorffPompeiuDist_compacts hd hcomp hΦ huscΦ
  have hOp := isSemimetricPhiContraction_hutchinsonCompactOp hd hΦ huscΦ huscφ hT
  obtain ⟨H₀, hH₀, huniq⟩ := hOp.existsUnique_fixedPt hD_reg hD_comp
  refine ⟨H₀, (isFractal_coe_iff_isFixedPt_hutchinsonCompactOp T _ H₀).mpr hH₀, fun H hH ↦ ?_⟩
  exact huniq H ((isFractal_coe_iff_isFixedPt_hutchinsonCompactOp T _ H).mp hH)

/-- Canonical unique compact fractal $H_0 \in \mathscr{K}(X)$ guaranteed by Hutchinson's Theorem
(Theorem 14). -/
noncomputable def hutchinsonAttractor {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) : SemimetricCompacts d :=
  (existsUnique_isFractal_semimetricCompacts hd hcomp hΦ huscΦ huscφ hT).choose

/-- Equational unfolding of `Papers.arxiv_2111_15553.hutchinsonAttractor`. -/
theorem hutchinsonAttractor_def {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) :
    hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT =
      (existsUnique_isFractal_semimetricCompacts hd hcomp hΦ huscΦ huscφ hT).choose := rfl

lemma isFractal_hutchinsonAttractor {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) :
    IsFractal T (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT : Set X) :=
  (existsUnique_isFractal_semimetricCompacts hd hcomp hΦ huscΦ huscφ hT).choose_spec.1

lemma eq_hutchinsonAttractor_of_isFractal {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) {H : SemimetricCompacts d}
    (hH : IsFractal T (H : Set X)) :
    H = hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT :=
  (existsUnique_isFractal_semimetricCompacts hd hcomp hΦ huscΦ huscφ hT).choose_spec.2 H hH

private lemma hutchinsonCompactOp_isFixedPt {ι X : Type*} {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) :
    Function.IsFixedPt (hutchinsonCompactOp T fun i ↦ (hT i).continuous hd)
      (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT) :=
  (isFractal_coe_iff_isFixedPt_hutchinsonCompactOp T _ _).mp
    (isFractal_hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT)

/-- Convergence of the Hutchinson iteration $D(\mathbb{T}^{[k]}(H), H_0) \to 0$ for every initial
$H \in \mathscr{K}(X)$. -/
theorem tendsto_iterate_hutchinsonCompactOp {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) (H : SemimetricCompacts d) :
    Tendsto (fun k ↦ hausdorffPompeiuDist d
        (((hutchinsonCompactOp T fun i ↦ (hT i).continuous hd)^[k]) H)
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT))
      atTop (𝓝 0) :=
  (isSemimetricPhiContraction_hutchinsonCompactOp hd hΦ huscΦ huscφ hT)
    |>.tendsto_dist_iterate_of_isFixedPt
      (isSemimetric_hausdorffPompeiuDist_compacts hd hΦ huscΦ)
      (hutchinsonCompactOp_isFixedPt hd hcomp hΦ huscΦ huscφ hT) H

/-- Repaired general fractal error estimate in $0$-indexed form (Theorem 15): for
every $0 \le \ell \le k$ and $H \in \mathscr{K}(X)$,
$D(\mathbb{T}^{[k]} H, H_0) \le \psi(\varphi^{[k-\ell]}(D(\mathbb{T}^{[\ell]} H,
\mathbb{T}^{[\ell+1]} H)))$. -/
theorem hutchinson_iterate_hausdorffPompeiuDist_le {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) (H : SemimetricCompacts d)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    ENNReal.ofReal (hausdorffPompeiuDist d
        (((hutchinsonCompactOp T fun i ↦ (hT i).continuous hd)^[k]) H)
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT)) ≤
      semimetricErrorFun (fun u v ↦ ENNReal.ofReal (Φ u v)) φ
        ((φ^[k - ℓ]) (hausdorffPompeiuDist d
          (((hutchinsonCompactOp T fun i ↦ (hT i).continuous hd)^[ℓ]) H)
          (((hutchinsonCompactOp T fun i ↦ (hT i).continuous hd)^[ℓ + 1]) H))) :=
  (isSemimetricPhiContraction_hutchinsonCompactOp hd hΦ huscΦ huscφ hT).iterate_dist_fixedPoint_le
    (isSemimetric_hausdorffPompeiuDist_compacts hd hΦ huscΦ)
    (isRealTriangleFunction_hausdorffPompeiuDist_compacts hd hΦ huscΦ).toIsTriangleFunction
    (hutchinsonCompactOp_isFixedPt hd hcomp hΦ huscΦ huscφ hT) H hℓk

/-- Fractal convergence-speed estimate in $0$-indexed form (Theorem 15):
$D(\mathbb{T}^{[k+1]} H, H_0) \le \varphi(D(\mathbb{T}^{[k]} H, H_0))$. -/
theorem hutchinson_iterate_succ_hausdorffPompeiuDist_le {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) (H : SemimetricCompacts d)
    (k : ℕ) :
    hausdorffPompeiuDist d
        (((hutchinsonCompactOp T fun i ↦ (hT i).continuous hd)^[k + 1]) H)
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT) ≤
      φ (hausdorffPompeiuDist d
        (((hutchinsonCompactOp T fun i ↦ (hT i).continuous hd)^[k]) H)
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT)) :=
  (isSemimetricPhiContraction_hutchinsonCompactOp hd hΦ huscΦ huscφ hT)
    |>.iterate_succ_dist_fixedPoint_le
      (hutchinsonCompactOp_isFixedPt hd hcomp hΦ huscΦ huscφ hT) H k

/-- Repaired general fractal error estimate in $1$-indexed sequence form (Theorem 15):
for $H_1 = H$, $H_{k+1} = \mathbb{T}(H_k)$ ($k \ge 1$), and $1 \le \ell \le k$,
$D(H_k, H_0) \le \psi \circ \varphi^{k-\ell}(D(H_\ell, H_{\ell+1}))$. -/
theorem hutchinson_picardSeq_hausdorffPompeiuDist_le {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i)) (H : SemimetricCompacts d)
    (seq : ℕ → SemimetricCompacts d) (h1 : seq 1 = H)
    (hsucc : ∀ k ≥ 1,
      (seq (k + 1) : Set X) = hutchinsonOp T (seq k : Set X))
    {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    ENNReal.ofReal (hausdorffPompeiuDist d (seq k)
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT)) ≤
      semimetricErrorFun (fun u v ↦ ENNReal.ofReal (Φ u v)) φ
        ((φ^[k - ℓ]) (hausdorffPompeiuDist d (seq ℓ) (seq (ℓ + 1)))) := by
  let op := hutchinsonCompactOp T fun i ↦ (hT i).continuous hd
  have hseq_eq : ∀ m ≥ 1, seq m = (op^[m - 1]) H := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using h1
    | succ r hr ih =>
      have hsub : seq (r + 1) = op (seq r) :=
        SetLike.coe_injective ((hsucc r hr).trans (coe_hutchinsonCompactOp T _ (seq r)).symm)
      rw [hsub, ih, show r + 1 - 1 = (r - 1) + 1 by omega, Function.iterate_succ_apply']
  rw [hseq_eq k (hℓ.trans hℓk), hseq_eq ℓ hℓ, hseq_eq (ℓ + 1) (by omega),
    show ℓ + 1 - 1 = (ℓ - 1) + 1 by omega, show k - ℓ = (k - 1) - (ℓ - 1) by omega]
  exact hutchinson_iterate_hausdorffPompeiuDist_le hd hcomp hΦ huscΦ huscφ hT H (by omega)

/-- Fractal convergence-speed estimate in $1$-indexed sequence form (Theorem 15): for
every sequence $(H_k)$ satisfying $H_{k+1} = \mathbb{T}(H_k)$ ($k \ge 1$) and every $k \ge 2$,
$D(H_k, H_0) \le \varphi(D(H_{k-1}, H_0))$. -/
theorem hutchinson_picardSeq_hausdorffPompeiuDist_le_step {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ι → X → X}
    (hT : ∀ i : ι, IsSemimetricPhiContraction d φ (T i))
    (seq : ℕ → SemimetricCompacts d)
    (hsucc : ∀ k ≥ 1, (seq (k + 1) : Set X) = hutchinsonOp T (seq k : Set X))
    {k : ℕ} (hk : 2 ≤ k) :
    hausdorffPompeiuDist d (seq k)
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT) ≤
      φ (hausdorffPompeiuDist d (seq (k - 1))
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT)) := by
  let op := hutchinsonCompactOp T fun i ↦ (hT i).continuous hd
  have hkm : seq k = op (seq (k - 1)) := by
    have h := hsucc (k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact SetLike.coe_injective (h.trans (coe_hutchinsonCompactOp T _ (seq (k - 1))).symm)
  rw [hkm]
  conv_lhs => rw [← (hutchinsonCompactOp_isFixedPt hd hcomp hΦ huscΦ huscφ hT).eq]
  exact (isSemimetricPhiContraction_hutchinsonCompactOp hd hΦ huscΦ huscφ hT).dist_le (seq (k - 1))
    (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ hT)

/-- Uniform convergence on compact sets of a sequence of $\varphi$-contractions converging
pointwise in a regular semimetric space. -/
private lemma tendsto_hausdorffPompeiuDist_image_of_tendsto_pointwise {d : X → X → ℝ}
    (hd : IsRegularSemimetric d)
    {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ) {T : ℕ → X → X}
    (hT : ∀ k : ℕ, IsSemimetricPhiContraction d φ (T k))
    (hpw : ∀ x : X, Tendsto (fun k ↦ d (T k x) (T 0 x)) atTop (𝓝 0))
    (H : SemimetricCompacts d) :
    Tendsto (fun k ↦ hausdorffPompeiuDist d (T k '' (H : Set X)) (T 0 '' (H : Set X)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, htri₀⟩ := hd.exists_lt (half_pos hε)
  obtain ⟨δ₁, hδ₁, htri₁⟩ := hd.exists_lt hδ₀
  let r : ℝ := min δ₁ (δ₀ / 2)
  have hr : 0 < r := lt_min hδ₁ (half_pos hδ₀)
  have hH_tb : IsSemimetricTotallyBounded d (H : Set X) :=
    IsRegularSemimetric.isSemimetricTotallyBounded_of_isCompact hd H.isCompact
  obtain ⟨P, hP⟩ := hH_tb r hr
  have hev_P : ∀ p ∈ P, ∀ᶠ k in atTop, d (T k p) (T 0 p) < δ₁ := fun p _ ↦ by
    filter_upwards [(Metric.tendsto_nhds.mp (hpw p)) δ₁ hδ₁] with k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSemimetric.nonneg _ _)] at hk
  rw [← Finset.eventually_all] at hev_P
  filter_upwards [hev_P] with k hkP
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hausdorffPompeiuDist_nonneg _ _ _)]
  have hunif : ∀ x ∈ (H : Set X), d (T k x) (T 0 x) < ε / 2 := by
    intro x hx
    obtain ⟨p, hpP, hxp⟩ := Set.mem_iUnion₂.mp (hP hx)
    rw [mem_semimetricBall_ofReal hr] at hxp
    have hxk_p : d (T k x) (T k p) < δ₁ := by
      have h1 := (hT k).dist_le x p
      have h2 := hφ.apply_le_self (hd.isSemimetric.nonneg x p)
      exact (h1.trans h2).trans_lt (hxp.trans_le (min_le_left _ _))
    have h0_px : d (T 0 p) (T 0 x) < δ₀ := by
      have h1 := (hT 0).dist_le p x
      have h2 := hφ.apply_le_self (hd.isSemimetric.nonneg p x)
      rw [hd.isSemimetric.comm p x] at h1 h2
      exact (h1.trans h2).trans_lt
        (lt_trans (lt_of_lt_of_le hxp (min_le_right _ _)) (half_lt_self hδ₀))
    have hk_x_0p : d (T k x) (T 0 p) < δ₀ := htri₁ _ _ _ hxk_p (hkP p hpP)
    exact htri₀ _ _ _ hk_x_0p h0_px
  have hsub1 : (T k '' (H : Set X)) ⊆
      ⋃ y ∈ (T 0 '' (H : Set X)), semimetricBall d y (ENNReal.ofReal (ε / 2)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨T 0 x, ⟨x, hx, rfl⟩,
      (mem_semimetricBall_ofReal (half_pos hε)).mpr (hunif x hx)⟩
  have hsub2 : (T 0 '' (H : Set X)) ⊆
      ⋃ y ∈ (T k '' (H : Set X)), semimetricBall d y (ENNReal.ofReal (ε / 2)) := by
    rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨T k x, ⟨x, hx, rfl⟩,
      (mem_semimetricBall_ofReal (half_pos hε)).mpr ?_⟩
    rw [hd.isSemimetric.comm]
    exact hunif x hx
  have hed : hausdorffPompeiuEDist d (T k '' (H : Set X)) (T 0 '' (H : Set X)) ≤
      ENNReal.ofReal (ε / 2) :=
    hausdorffPompeiuEDist_le_of_subset (ENNReal.ofReal_pos.mpr (half_pos hε)) hsub1 hsub2
  rw [hausdorffPompeiuDist_def]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hed).trans_lt (half_lt_self hε)

/-- **Stability of Fractals (Theorem 16, given fractals)**: let $(X, d)$ be a
semimetric space with an upper semicontinuous triangle function
$\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, let $\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ be an
upper semicontinuous comparison function, and let $(T_{k, i})_{k \in \mathbb{N}}$ be a nonempty
finite family of sequences of $\varphi$-contractions converging pointwise to $\varphi$-contractions
$T_{0, i}$. If $H_k \in \mathscr{K}(X)$ is a compact fractal of $(T_{k, i})_{i \in \iota}$ for
each $k$, then $D(H_k, H_0) \to 0$ (and $H_k \to H_0$ in the semimetric topology on
$\mathscr{K}(X)$). -/
theorem tendsto_hutchinsonAttractor_of_tendsto_pointwise {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ℕ → ι → X → X}
    (hT : ∀ k : ℕ, ∀ i : ι, IsSemimetricPhiContraction d φ (T k i))
    (hpw : ∀ i : ι, ∀ x : X, Tendsto (fun k ↦ d (T k i x) (T 0 i x)) atTop (𝓝 0))
    {H : ℕ → SemimetricCompacts d} (hH : ∀ k : ℕ, IsFractal (T k) (H k : Set X)) :
    Tendsto (fun k ↦ hausdorffPompeiuDist d (H k) (H 0)) atTop (𝓝 0) ∧
      Tendsto H atTop (@nhds (SemimetricCompacts d)
        (semimetricTopology fun A B : SemimetricCompacts d ↦ hausdorffPompeiuDist d A B)
        (H 0)) := by
  classical
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hφ : IsComparisonFunction φ := (hT 0 i₀).isComparisonFunction
  have hreg : IsRegularSemimetric d := hΦ.isRegularSemimetric_of_upperSemicontinuousOn hd huscΦ
  have hD_reg := isRegularSemimetric_hausdorffPompeiuDist_compacts hd hΦ huscΦ
  let op : ℕ → SemimetricCompacts d → SemimetricCompacts d :=
    fun k ↦ hutchinsonCompactOp (T k) fun i ↦ (hT k i).continuous hd
  have hop_con : ∀ k : ℕ, IsSemimetricPhiContraction
      (fun A B : SemimetricCompacts d ↦ hausdorffPompeiuDist d A B) φ (op k) := fun k ↦
    isSemimetricPhiContraction_hutchinsonCompactOp hd hΦ huscΦ huscφ (hT k)
  have hfp : ∀ k : ℕ, Function.IsFixedPt (op k) (H k) := fun k ↦
    (isFractal_coe_iff_isFixedPt_hutchinsonCompactOp (T k) _ (H k)).mp (hH k)
  have hop_pw : ∀ K : SemimetricCompacts d,
      Tendsto (fun k ↦ hausdorffPompeiuDist d (op k K) (op 0 K)) atTop (𝓝 0) := by
    intro K
    let _ : Fintype ι := Fintype.ofFinite ι
    let s : Finset ι := Finset.univ
    let im : ℕ → ι → SemimetricCompacts d := fun k i ↦
      ⟨T k i '' (K : Set X), K.nonempty.image (T k i),
        @IsCompact.image X X (semimetricTopology d) (semimetricTopology d) (K : Set X) (T k i)
          K.isCompact ((hT k i).continuous hd)⟩
    have him_eq : ∀ k, (op k K : Set X) = ⋃ i ∈ s, (im k i : Set X) := fun k ↦ by
      simp [op, coe_hutchinsonCompactOp, hutchinsonOp_def, s, im]
    have htend_each : ∀ i ∈ s,
        Tendsto (fun k ↦ hausdorffPompeiuDist d (im k i) (im 0 i)) atTop (𝓝 0) := fun i _ ↦
      tendsto_hausdorffPompeiuDist_image_of_tendsto_pointwise hreg hφ
        (fun k ↦ hT k i) (hpw i) K
    have htend_union :=
      tendsto_hausdorffPompeiuDist_iUnion_compacts hd hΦ huscΦ s im (im 0) htend_each
    simpa only [← him_eq] using htend_union
  exact tendsto_fixedPoint_of_tendsto_pointwise hD_reg hφ hop_con hop_pw hfp

/-- **Stability of Fractals (Theorem 16, unique attractors)**: in a nonempty complete
semimetric space $(X, d)$ with an upper semicontinuous triangle function
$\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$, the canonical unique compact fractals of a pointwise
convergent sequence of finite systems of $\varphi$-contractions converge to the unique compact
fractal of the limit system. -/
theorem hutchinsonAttractor_tendsto_of_tendsto_pointwise {d : X → X → ℝ} (hd : IsSemimetric d)
    (hcomp : IsSemimetricComplete d) [Nonempty X] {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ)
    (huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    {φ : ℝ → ℝ} (huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)))
    [Finite ι] [Nonempty ι] {T : ℕ → ι → X → X}
    (hT : ∀ k : ℕ, ∀ i : ι, IsSemimetricPhiContraction d φ (T k i))
    (hpw : ∀ i : ι, ∀ x : X, Tendsto (fun k ↦ d (T k i x) (T 0 i x)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ hausdorffPompeiuDist d
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ (hT k))
        (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ (hT 0))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ hutchinsonAttractor hd hcomp hΦ huscΦ huscφ (hT k)) atTop
        (@nhds (SemimetricCompacts d)
          (semimetricTopology fun A B : SemimetricCompacts d ↦ hausdorffPompeiuDist d A B)
          (hutchinsonAttractor hd hcomp hΦ huscΦ huscφ (hT 0))) :=
  tendsto_hutchinsonAttractor_of_tendsto_pointwise hd hΦ huscΦ huscφ hT hpw
    (fun k ↦ isFractal_hutchinsonAttractor hd hcomp hΦ huscΦ huscφ (hT k))

end HutchinsonTheorems

/-! ### Non-metric intended-domain instantiation on `(ℝ, sqSemimetric)` -/

section NonMetricWitness

/-- Concrete non-metric regular semimetric witness: on $(\mathbb{R}, c_{\mathrm{sq}})$ where
$c_{\mathrm{sq}}(x, y) = (x - y)^2$ (which fails the triangle inequality), with the continuous
real-valued triangle function $\Phi(u, v) = 2(u + v)$, comparison function $\varphi(t) = t / 4$,
and affine contractions $T_0(x) = x / 2$, $T_1(x) = (x + 1) / 2$, every hypothesis of Hutchinson's
theorem holds jointly and the unique compact fractal is $[0, 1] \subseteq \mathbb{R}$. -/
theorem sqSemimetric_hutchinson_witness :
    let Φ : ℝ → ℝ → ℝ := fun u v ↦ 2 * (u + v)
    let φ : ℝ → ℝ := fun t ↦ t / 4
    let T : Fin 2 → ℝ → ℝ := ![fun x ↦ x / 2, fun x ↦ (x + 1) / 2]
    IsSemimetric sqSemimetric ∧
    IsSemimetricComplete sqSemimetric ∧
    IsRealTriangleFunction sqSemimetric Φ ∧
    UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
    UpperSemicontinuousOn φ (Ici (0 : ℝ)) ∧
    (∀ i : Fin 2, IsSemimetricPhiContraction sqSemimetric φ (T i)) ∧
    (∃! H₀ : SemimetricCompacts sqSemimetric, IsFractal T (H₀ : Set ℝ)) ∧
    ((hutchinsonAttractor (T := T) isSemimetric_sqSemimetric isSemimetricComplete_sqSemimetric
      (⟨fun _ hu _ hv ↦ by linarith, fun _ _ _ _ ↦ by ring,
        fun _ _ _ _ _ _ hu hv ↦ by linarith, by norm_num,
        fun x y z ↦ by
          rw [sqSemimetric_apply, sqSemimetric_apply, sqSemimetric_apply]
          nlinarith [sq_nonneg ((x - z) - (z - y))]⟩ : IsRealTriangleFunction sqSemimetric Φ)
      ((continuous_const.mul (continuous_fst.add continuous_snd)).continuousOn
        |>.upperSemicontinuousOn)
      ((continuous_id.div_const 4).continuousOn.upperSemicontinuousOn)
      (fun i ↦ by
        have hφ : IsComparisonFunction φ :=
          (isComparisonFunction_const_mul (c := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).congr
            (fun t _ ↦ by simp only [φ]; ring)
        refine ⟨hφ, fun x y ↦ ?_⟩
        fin_cases i
        · simp only [T, sqSemimetric_apply]
          change ((x / 2 - y / 2) ^ 2) ≤ ((x - y) ^ 2) / 4
          ring_nf; rfl
        · simp only [T, sqSemimetric_apply]
          change (((x + 1) / 2 - (y + 1) / 2) ^ 2) ≤ ((x - y) ^ 2) / 4
          ring_nf; rfl)
      : SemimetricCompacts sqSemimetric) : Set ℝ) = Icc (0 : ℝ) 1 := by
  intro Φ φ T
  have hΦ : IsRealTriangleFunction sqSemimetric Φ :=
    ⟨fun _ hu _ hv ↦ by dsimp only [Φ]; linarith,
      fun _ _ _ _ ↦ by dsimp only [Φ]; ring,
      fun _ _ _ _ _ _ hu hv ↦ by dsimp only [Φ]; linarith,
      by dsimp only [Φ]; norm_num,
      fun x y z ↦ by
        dsimp only [Φ]
        rw [sqSemimetric_apply, sqSemimetric_apply, sqSemimetric_apply]
        nlinarith [sq_nonneg ((x - z) - (z - y))]⟩
  have huscΦ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (continuous_const.mul (continuous_fst.add continuous_snd)).continuousOn.upperSemicontinuousOn
  have huscφ : UpperSemicontinuousOn φ (Ici (0 : ℝ)) :=
    (continuous_id.div_const 4).continuousOn.upperSemicontinuousOn
  have hφ : IsComparisonFunction φ :=
    (isComparisonFunction_const_mul (c := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).congr
      (fun t _ ↦ by simp only [φ]; ring)
  have hT : ∀ i : Fin 2, IsSemimetricPhiContraction sqSemimetric φ (T i) := fun i ↦ by
    refine ⟨hφ, fun x y ↦ ?_⟩
    fin_cases i
    · simp only [T, φ, sqSemimetric_apply]
      change ((x / 2 - y / 2) ^ 2) ≤ ((x - y) ^ 2) / 4
      ring_nf; rfl
    · simp only [T, φ, sqSemimetric_apply]
      change (((x + 1) / 2 - (y + 1) / 2) ^ 2) ≤ ((x - y) ^ 2) / 4
      ring_nf; rfl
  have hIcc_comp : @IsCompact ℝ (semimetricTopology sqSemimetric) (Icc (0 : ℝ) 1) := by
    rw [semimetricTopology_sqSemimetric_eq]
    exact isCompact_Icc
  let H_Icc : SemimetricCompacts sqSemimetric :=
    ⟨Icc (0 : ℝ) 1, ⟨0, left_mem_Icc.mpr zero_le_one⟩, hIcc_comp⟩
  have hH_frac : IsFractal T (H_Icc : Set ℝ) := by
    refine ⟨H_Icc.nonempty, ?_⟩
    ext x
    simp only [H_Icc, Set.mem_iUnion, Set.mem_image, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, T]
    constructor
    · intro ⟨hx0, hx1⟩
      by_cases hx_half : x ≤ 1 / 2
      · exact Or.inl ⟨2 * x, ⟨by linarith, by linarith⟩, by ring⟩
      · exact Or.inr ⟨2 * x - 1, ⟨by linarith, by linarith⟩, by ring⟩
    · rintro (⟨y, ⟨hy0, hy1⟩, rfl⟩ | ⟨y, ⟨hy0, hy1⟩, rfl⟩) <;> constructor <;> linarith
  have huniq := existsUnique_isFractal_semimetricCompacts isSemimetric_sqSemimetric
    isSemimetricComplete_sqSemimetric hΦ huscΦ huscφ hT
  have heq_attr : H_Icc = hutchinsonAttractor isSemimetric_sqSemimetric
      isSemimetricComplete_sqSemimetric hΦ huscΦ huscφ hT :=
    eq_hutchinsonAttractor_of_isFractal isSemimetric_sqSemimetric
      isSemimetricComplete_sqSemimetric hΦ huscΦ huscφ hT hH_frac
  refine ⟨isSemimetric_sqSemimetric, isSemimetricComplete_sqSemimetric, hΦ, huscΦ, huscφ,
    hT, huniq, ?_⟩
  rw [← heq_attr]
  rfl

end NonMetricWitness

end Papers.arxiv_2111_15553
