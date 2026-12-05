module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved Markov chains", arXiv:2102.05597, https://arxiv.org/abs/2102.05597. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.VarentropyCutoff
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Probability.MarkovChain.RelaxationTime
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Foundations for Continuous-Time Finite-State Markov Chains

Canonical foundations for Justin Salez, *Cutoff for non-negatively curved Markov chains*
(`arXiv:2102.05597v2`), covering the support graph and metric, diameter, sparsity, Lipschitz
seminorm, continuous-time heat kernel and kernel bridge, Perron–Frobenius stationarity, adjoint
chain, generator, carré du champ, spectral gap, relaxation time, non-reversible $L^2(\pi)$
contraction, relative entropy and varentropy, and ratio cutoff.

## Main declarations

* `Papers.arxiv_2102_05597`: `HasSymmSupport`, `supportGraph`, `supportDist`,
  `isLeast_supportDist`, `supportDiam`, `one_le_supportDiam`, `sparsity`, `one_le_sparsity`,
  `two_le_sparsity`, `lipNorm`, `lipNorm_supportDist_le_one`, `heatKernel`,
  `hasSum_heatKernel_poisson`, `heatKernel_pos_of_isIrreducible`, `toMarkovKernel`,
  `existsUnique_isProbDist_isStationaryMeasure_of_isIrreducible`, `adjointMatrix`,
  `vecMul_heatKernel_eq_mul_adjoint_mulVec`, `generator`, `carreDuChamp`, `expectedVar`,
  `dirichletForm`, `addReversibilization`, `spectralGap`, `relaxTime`,
  `expectedVar_le_relaxTime_mul_dirichletForm`, `spectralGap_pos_of_isIrreducible`,
  `half_le_relaxTime`, `tvDistVec_vecMul_heatKernel_le_of_relaxTime`,
  `tendsto_ctmcMaxTvDist_zero_of_isIrreducible`, `ctmcMixingTime_le_iff_of_isIrreducible`,
  `maxRelEntropy`, `maxRelVarentropy`, `HasRatioCutoff`, `hasContCutoff_of_hasRatioCutoff`,
  `probDistMeasure`, `relEntropyVec`, `relEntropyVec_nonneg`, `relVarentropyVec`,
  `relVarentropyVec_eq_relVarentropy`, `relVarentropyVec_eq_sub_sq`.

## Source correspondence

Compiled source: `draft.tex` (`arXiv:2102.05597v2`),
Sections 1.1–1.3, Section 2.1, and eq. `\label{gap:contraction}` in Section 2.2:
* `\label{def:cutoff}`: `HasRatioCutoff`, `hasContCutoff_of_hasRatioCutoff`.
* `\label{assume:support}`: `HasSymmSupport`, `supportGraph`, `supportDist`,
  `isLeast_supportDist`, `lipNorm`.
* `\label{def:poincare}`: `adjointMatrix`, `addReversibilization`,
  `expectedVar`, `dirichletForm`, `spectralGap`, `relaxTime`,
  `expectedVar_le_relaxTime_mul_dirichletForm`.
* `\label{assume:trivial}`: `half_le_relaxTime`, `two_le_sparsity`.
* `\label{gap:contraction}`: `tvDistVec_vecMul_heatKernel_le_of_relaxTime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05597

open Matrix
open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory


/-! ### 1. Support graph, graph metric, diameter, sparsity, and Lipschitz seminorm -/


section SupportGraphBase
variable {X : Type*}

/-- Symmetry of the positive support of a real matrix: $P(x, y) > 0 \iff P(y, x) > 0$. -/
def HasSymmSupport (P : Matrix X X ℝ) : Prop := ∀ x y : X, 0 < P x y ↔ 0 < P y x
lemma hasSymmSupport_def (P : Matrix X X ℝ) :
    (HasSymmSupport P) = ∀ x y : X, 0 < P x y ↔ 0 < P y x := rfl
@[simp, grind =] lemma hasSymmSupport_iff (P : Matrix X X ℝ) :
    (HasSymmSupport P) ↔ ∀ x y : X, 0 < P x y ↔ 0 < P y x := Iff.rfl
lemma HasSymmSupport.symm {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) {x y : X}
    (h : 0 < P x y) : 0 < P y x := (hSymm x y).mp h

/-- Undirected simple support graph: $x \sim y$ iff $x \ne y$ and $P(x, y) > 0$. -/
def supportGraph (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) : SimpleGraph X where
  Adj x y := x ≠ y ∧ 0 < P x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hSymm.symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp, grind =] lemma supportGraph_adj (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) {x y : X} :
    ((supportGraph P) hSymm).Adj x y ↔ x ≠ y ∧ 0 < P x y := Iff.rfl

/-- Graph distance in `supportGraph`. -/
noncomputable def supportDist (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (x y : X) : ℕ :=
  ((supportGraph P) hSymm).dist x y
lemma supportDist_def (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (x y : X) :
    (supportDist P) hSymm x y = ((supportGraph P) hSymm).dist x y := rfl
@[simp, grind =] lemma supportDist_self (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (x : X) :
    (supportDist P) hSymm x x = 0 := SimpleGraph.dist_self
lemma supportDist_comm (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (x y : X) :
    (supportDist P) hSymm x y = (supportDist P) hSymm y x := SimpleGraph.dist_comm
@[simp] lemma supportDist_eq_one_iff_adj (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) {x y : X} :
    (supportDist P) hSymm x y = 1 ↔ ((supportGraph P) hSymm).Adj x y
        := SimpleGraph.dist_eq_one_iff_adj

private lemma exists_walk_le_of_quiverPath {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) :
    let _ : Quiver X := P.toQuiver
    ∀ {x y : X} (p : Quiver.Path x y),
      ∃ w : ((supportGraph P) hSymm).Walk x y, w.length ≤ p.length := by
  intro _ x y p; induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | @cons b c q e ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases hbc : b = c
    · subst hbc; exact ⟨w, hw.trans (Nat.le_succ _)⟩
    · have hadj : ((supportGraph P) hSymm).Adj b c := ⟨hbc, e.down⟩
      exact ⟨w.concat hadj, by rw [w.length_concat hadj, Quiver.Path.length_cons]; omega⟩

private lemma exists_quiverPath_of_walk {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) :
    let _ : Quiver X := P.toQuiver
    ∀ {x y : X} (w : ((supportGraph P) hSymm).Walk x y),
      Nonempty {p : Quiver.Path x y // p.length = w.length} := by
  intro _ x y w; induction w with
  | nil => exact ⟨⟨Quiver.Path.nil, rfl⟩⟩
  | @cons u v z huv r ih =>
    obtain ⟨⟨p, hp⟩⟩ := ih
    let e : u ⟶ v := PLift.up huv.2
    exact ⟨⟨e.toPath.comp p, by
      simp [Quiver.Path.length_comp, Quiver.Path.length_toPath, hp, Nat.add_comm]⟩⟩

private lemma exists_cross_edge_of_quiverPath {P : Matrix X X ℝ} {A : Set X} :
    let _ : Quiver X := P.toQuiver
    ∀ {x y : X} (_p : Quiver.Path x y), x ∈ A → y ∉ A →
      ∃ u v : X, u ∈ A ∧ v ∉ A ∧ 0 < P u v := by
  intro _ x y p; induction p with
  | nil => intro hx hy; exact absurd hx hy
  | @cons b c q e ih =>
    intro hx hc; by_cases hb : b ∈ A
    · exact ⟨b, c, hb, hc, e.down⟩
    · exact ih hx hb

/-- Connectedness of `supportGraph` for an irreducible matrix with symmetric support. -/
theorem supportGraph_connected_of_isIrreducible [Nonempty X] {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P)) (hIrr : P.IsIrreducible) : ((supportGraph P) hSymm).Connected := by
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  obtain ⟨p, _⟩ := hIrr.connected x y
  obtain ⟨w, _⟩ := exists_walk_le_of_quiverPath hSymm p
  exact ⟨w⟩

/-- Triangle inequality for `supportDist` when $P$ is irreducible. -/
theorem supportDist_triangle_of_isIrreducible {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hIrr : P.IsIrreducible) (x y z : X) :
    (supportDist P) hSymm x z ≤ (supportDist P) hSymm x y + (supportDist P) hSymm y z :=
  have : Nonempty X := ⟨x⟩
  (supportGraph_connected_of_isIrreducible hSymm hIrr).dist_triangle

/-- Sparsity parameter $\Delta = \max\{P(x, y)^{-1} : x \sim y\}$ ($0$ when no edges exist). -/
noncomputable def sparsity (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, ((supportGraph P) hSymm).Adj x y ∧ r = (P x y)⁻¹}
lemma sparsity_def (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) :
    (sparsity P) hSymm =
      sSup {r : ℝ | ∃ x y : X, ((supportGraph P) hSymm).Adj x y ∧ r = (P x y)⁻¹} := rfl
lemma sparsity_nonneg (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) : 0 ≤ (sparsity P) hSymm :=
  Real.sSup_nonneg fun _ ⟨_, _, hadj, hr⟩ ↦ hr ▸ inv_nonneg.mpr hadj.2.le

/-- Lipschitz seminorm $\|f\|_{\mathrm{lip}} = \max_{x \sim y} |f(x) - f(y)|$ ($0$ when no edges
exist). -/
noncomputable def lipNorm (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (f : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, ((supportGraph P) hSymm).Adj x y ∧ r = |f x - f y|}
lemma lipNorm_def (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (f : X → ℝ) :
    (lipNorm P) hSymm f =
      sSup {r : ℝ | ∃ x y : X, ((supportGraph P) hSymm).Adj x y ∧ r = |f x - f y|} := rfl
lemma lipNorm_nonneg (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (f : X → ℝ) :
    0 ≤ (lipNorm P) hSymm f := Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
@[simp] lemma lipNorm_const (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (c : ℝ) :
    (lipNorm P) hSymm (fun _ ↦ c) = 0 :=
  le_antisymm (Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ by simp [hr]) le_rfl) (lipNorm_nonneg P hSymm _)
lemma lipNorm_add_const (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (f : X → ℝ) (c : ℝ) :
    (lipNorm P) hSymm (fun x ↦ f x + c) = (lipNorm P) hSymm f := by
  simp only [lipNorm_def, add_sub_add_right_eq_sub]
end SupportGraphBase

section SupportFiniteParams
variable {X : Type*} [Finite X]

private lemma sparsity_set_finite (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) :
    {r : ℝ | ∃ x y : X, ((supportGraph P) hSymm).Adj x y ∧ r = (P x y)⁻¹}.Finite :=
  (Set.toFinite (Set.univ : Set (X × X))).image (fun p : X × X ↦ (P p.1 p.2)⁻¹) |>.subset
    fun _ ⟨x, y, _, hr⟩ ↦ ⟨(x, y), Set.mem_univ _, hr.symm⟩
private lemma lipNorm_set_finite (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (f : X → ℝ) :
    {r : ℝ | ∃ x y : X, ((supportGraph P) hSymm).Adj x y ∧ r = |f x - f y|}.Finite :=
  (Set.toFinite (Set.univ : Set (X × X))).image (fun p : X × X ↦ |f p.1 - f p.2|) |>.subset
    fun _ ⟨x, y, _, hr⟩ ↦ ⟨(x, y), Set.mem_univ _, hr.symm⟩

lemma inv_le_sparsity_of_adj {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)} {x y : X}
    (hadj : ((supportGraph P) hSymm).Adj x y) : (P x y)⁻¹ ≤ (sparsity P) hSymm :=
  le_csSup (sparsity_set_finite P hSymm).bddAbove ⟨x, y, hadj, rfl⟩
lemma sparsity_le_iff (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) {c : ℝ} (hc : 0 ≤ c) :
    (sparsity P) hSymm ≤ c ↔ ∀ x y : X, ((supportGraph P) hSymm).Adj x y → (P x y)⁻¹ ≤ c :=
  ⟨fun h _ _ hadj ↦ (inv_le_sparsity_of_adj hadj).trans h,
    fun h ↦ Real.sSup_le (fun _ ⟨x, y, hadj, hr⟩ ↦ hr ▸ h x y hadj) hc⟩
lemma inv_sparsity_le_of_adj {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)} {x y : X}
    (hadj : ((supportGraph P) hSymm).Adj x y) : ((sparsity P) hSymm)⁻¹ ≤ P x y := by
  simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hadj.2) (inv_le_sparsity_of_adj hadj)
lemma abs_sub_le_lipNorm_of_adj {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)} (f : X → ℝ)
    {x y : X} (hadj : ((supportGraph P) hSymm).Adj x y) : |f x - f y| ≤ (lipNorm P) hSymm f :=
  le_csSup (lipNorm_set_finite P hSymm f).bddAbove ⟨x, y, hadj, rfl⟩
lemma lipNorm_le_iff (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (f : X → ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    (lipNorm P) hSymm f ≤ c ↔ ∀ x y : X, ((supportGraph P) hSymm).Adj x y → |f x - f y| ≤ c :=
  ⟨fun h _ _ hadj ↦ (abs_sub_le_lipNorm_of_adj f hadj).trans h,
    fun h ↦ Real.sSup_le (fun _ ⟨x, y, hadj, hr⟩ ↦ hr ▸ h x y hadj) hc⟩
lemma lipNorm_smul (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (c : ℝ) (f : X → ℝ) :
    (lipNorm P) hSymm (c • f) = |c| * (lipNorm P) hSymm f := by
  refine le_antisymm ((lipNorm_le_iff P hSymm _ (mul_nonneg (abs_nonneg c)
      (lipNorm_nonneg P hSymm f))).mpr fun x y hadj ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul] using
      mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_of_adj f hadj) (abs_nonneg c)) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [lipNorm_nonneg]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    rw [← le_div_iff₀' hc_pos,
      lipNorm_le_iff P hSymm f (div_nonneg (lipNorm_nonneg P hSymm _) hc_pos.le)]
    intro x y hadj; rw [le_div_iff₀' hc_pos, ← abs_mul, mul_sub]
    exact abs_sub_le_lipNorm_of_adj (c • f) hadj
@[simp] lemma lipNorm_neg (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (f : X → ℝ) :
    (lipNorm P) hSymm (-f) = (lipNorm P) hSymm f := by simpa using lipNorm_smul P hSymm (-1) f

/-- The support-graph distance from a basepoint $o \in X$ is $1$-Lipschitz. -/
theorem lipNorm_supportDist_le_one (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (o : X) :
    (lipNorm P) hSymm (fun x ↦ ((supportDist P) hSymm o x : ℝ)) ≤ 1 := by
  rw [lipNorm_le_iff P hSymm _ zero_le_one]; intro x y hadj
  rcases SimpleGraph.Adj.diff_dist_adj (u := o) hadj with h0 | h1 | h2
  · simp [supportDist_def, h0]
  · simp [supportDist_def, h1]
  · rcases Nat.eq_zero_or_pos (((supportGraph P) hSymm).dist o x) with hz | hpos
    · simp [supportDist_def, h2, hz]
    · rw [supportDist_def, supportDist_def, h2, Nat.cast_sub hpos, Nat.cast_one]; norm_num

private lemma abs_sub_le_lipNorm_mul_walk_length {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)}
    (f : X → ℝ) : ∀ {x y : X} (w : ((supportGraph P) hSymm).Walk x y),
      |f x - f y| ≤ (lipNorm P) hSymm f * (w.length : ℝ)
  | _, _, .nil => by simp
  | u, z, .cons huv r => by
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    calc |f u - f z| ≤ |f u - f _| + |f _ - f z| := abs_sub_le _ _ _
      _ ≤ (lipNorm P) hSymm f + (lipNorm P) hSymm f * (r.length : ℝ) :=
          add_le_add (abs_sub_le_lipNorm_of_adj f huv) (abs_sub_le_lipNorm_mul_walk_length f r)
      _ = (lipNorm P) hSymm f * (r.length : ℝ) + (lipNorm P) hSymm f := add_comm _ _

/-- Multi-step Lipschitz bound: $|f(x) - f(y)| \le \|f\|_{\mathrm{lip}} \cdot \mathrm{dist}(x, y)$.
-/
theorem abs_sub_le_lipNorm_mul_supportDist {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)}
    (f : X → ℝ) {x y : X} (hreach : ((supportGraph P) hSymm).Reachable x y) :
    |f x - f y| ≤ (lipNorm P) hSymm f * ((supportDist P) hSymm x y : ℝ) := by
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  rw [supportDist_def, ← hw]; exact abs_sub_le_lipNorm_mul_walk_length f w
end SupportFiniteParams

section SupportFintypeParams
variable {X : Type*} [Fintype X]

/-- If $(P^k)_{x, y} > 0$ for a stochastic matrix with symmetric support, then
$\mathrm{dist}(x, y) \le k$. -/
theorem supportDist_le_of_pow_pos [DecidableEq X] {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) {k : ℕ} {x y : X} (h : 0 < (P ^ k) x y) :
    (supportDist P) hSymm x y ≤ k := by
  obtain ⟨⟨p, hp⟩⟩ := (pow_apply_pos_iff_nonempty_path hP.nonneg k x y).mp h
  obtain ⟨w, hw⟩ := exists_walk_le_of_quiverPath hSymm p
  exact (SimpleGraph.dist_le w).trans (hw.trans hp.le)

/-- For an irreducible stochastic matrix with symmetric support,
$(P^{\mathrm{dist}(x, y)})_{x, y} > 0$. -/
theorem pow_supportDist_pos [DecidableEq X] {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x y : X) :
    0 < (P ^ (supportDist P) hSymm x y) x y := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨w, hw⟩ := (supportGraph_connected_of_isIrreducible hSymm hIrr).exists_walk_length_eq_dist
    x y
  obtain ⟨⟨p, hp⟩⟩ := exists_quiverPath_of_walk hSymm w
  exact (pow_apply_pos_iff_nonempty_path hP.nonneg ((supportDist P) hSymm x y) x y).mpr
    ⟨⟨p, hp.trans hw⟩⟩

/-- Least-step formula: $\mathrm{dist}(x, y) = \min\{k \in \mathbb{N} : (P^k)_{x, y} > 0\}$. -/
theorem isLeast_supportDist [DecidableEq X] {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x y : X) :
    IsLeast {k : ℕ | 0 < (P ^ k) x y} ((supportDist P) hSymm x y) :=
  ⟨pow_supportDist_pos hSymm hP hIrr x y, fun _ hk ↦ supportDist_le_of_pow_pos hSymm hP hk⟩

/-- Diameter of the support graph: $\mathrm{diam}(X) = \max_{x, y \in X} \mathrm{dist}(x, y)$. -/
noncomputable def supportDiam (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) : ℕ :=
  Finset.univ.sup fun p : X × X ↦ (supportDist P) hSymm p.1 p.2
lemma supportDiam_def (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) :
    (supportDiam P) hSymm = Finset.univ.sup fun p : X × X ↦ (supportDist P) hSymm p.1 p.2 := rfl
lemma supportDist_le_supportDiam (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (x y : X) :
    (supportDist P) hSymm x y ≤ (supportDiam P) hSymm :=
  Finset.le_sup (f := fun p : X × X ↦ (supportDist P) hSymm p.1 p.2) (Finset.mem_univ (x, y))

/-- On a nonempty finite state space, `supportDiam` is attained by some pair $(x, y)$. -/
theorem exists_supportDist_eq_supportDiam [Nonempty X] (P : Matrix X X ℝ)
    (hSymm : (HasSymmSupport P)) : ∃ x y : X, (supportDist P) hSymm x y = (supportDiam P) hSymm
        := by
  obtain ⟨⟨x, y⟩, -, hxy⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : X × X ↦ (supportDist P) hSymm p.1 p.2)
  exact ⟨x, y, hxy.symm⟩

/-- For an irreducible matrix on at least $2$ states, `1 ≤ P.supportDiam hSymm`. -/
theorem one_le_supportDiam {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P)) (hIrr : P.IsIrreducible)
    (hcard : 2 ≤ Fintype.card X) : 1 ≤ (supportDiam P) hSymm := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ((supportGraph_connected_of_isIrreducible hSymm hIrr).pos_dist_of_ne hxy).trans_le
    (supportDist_le_supportDiam P hSymm x y)

/-- For an irreducible stochastic matrix with symmetric support on at least $2$ states,
$1 \le \Delta$. -/
theorem one_le_sparsity {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hcard : 2 ≤ Fintype.card X) :
    1 ≤ (sparsity P) hSymm := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨w, _⟩ := (supportGraph_connected_of_isIrreducible hSymm hIrr).exists_walk_length_eq_dist
    x y
  cases w with
  | nil => exact absurd rfl hxy
  | @cons _ z _ hadj _ =>
    have hle1 : P x z ≤ 1 :=
      (Finset.single_le_sum (fun u _ ↦ hP.nonneg x u) (Finset.mem_univ z)).trans_eq (hP.row_sum x)
    exact ((one_le_inv₀ hadj.2).mpr hle1).trans (inv_le_sparsity_of_adj hadj)

private lemma exists_vertex_two_adj_of_connected {G : SimpleGraph X} (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card X) : ∃ x y z : X, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  classical
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v₀, huv₀⟩ := exists_pair_ne X
  obtain ⟨q, _⟩ := hconn.exists_path_of_dist u v₀
  cases q with
  | nil => exact absurd rfl huv₀
  | @cons _ v _ huv _ =>
    have hlt : ({u, v} : Finset X).card < (Finset.univ : Finset X).card := by
      rw [Finset.card_pair huv.ne, Finset.card_univ]; omega
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨p, hp, _⟩ := hconn.exists_path_of_dist u w
    cases p with
    | nil => exact absurd rfl hw.1
    | @cons _ a _ hua r =>
      by_cases hav : a = v
      · subst hav
        cases r with
        | nil => exact absurd rfl hw.2
        | @cons _ b _ hab r' =>
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
            not_or] at hnodup
          exact ⟨a, u, b, fun hub ↦ hnodup.1.2 (hub ▸ r'.start_mem_support), hua.symm, hab⟩
      · exact ⟨u, v, a, Ne.symm hav, huv, hua⟩

/-- For an irreducible stochastic matrix with symmetric support on at least $3$ states,
$2 \le \Delta$. -/
theorem two_le_sparsity {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hcard : 3 ≤ Fintype.card X) :
    2 ≤ (sparsity P) hSymm := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, y, z, hyz, hxy, hxz⟩ :=
    exists_vertex_two_adj_of_connected (supportGraph_connected_of_isIrreducible hSymm hIrr) hcard
  have hsum : P x y + P x z ≤ 1 := by
    have hsub : ∑ u ∈ ({y, z} : Finset X), P x u ≤ ∑ u : X, P x u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ hP.nonneg x u
    rwa [Finset.sum_pair hyz, hP.row_sum x] at hsub
  rcases le_total (P x y) (P x z) with hle | hle
  · exact ((le_inv_comm₀ (by norm_num) hxy.2).mpr (by linarith)).trans (inv_le_sparsity_of_adj hxy)
  · exact ((le_inv_comm₀ (by norm_num) hxz.2).mpr (by linarith)).trans (inv_le_sparsity_of_adj hxz)
end SupportFintypeParams

/-! ### 2. Continuous-time heat kernel, kernel bridge, and Perron–Frobenius stationarity -/

section HeatKernel
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Continuous-time rate-$1$ heat kernel $P_t = \exp(t(P - I))$. -/
noncomputable def heatKernel (P : Matrix X X ℝ) (t : ℝ) : Matrix X X ℝ :=
  NormedSpace.exp (t • (P - 1))
lemma heatKernel_def (P : Matrix X X ℝ) (t : ℝ) :
    (heatKernel P) t = NormedSpace.exp (t • (P - 1)) := rfl
/-- For any row-stochastic matrix $P$, $P - I$ is a `Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_sub_one {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) :
    (P - 1).IsMarkovGenerator :=
  ⟨isMetzler_iff.mpr fun i j hij ↦ by simp [hij, hP.nonneg i j],
    fun i ↦ by simp [Matrix.one_apply, Finset.sum_sub_distrib, hP.row_sum i]⟩
/-- For row-stochastic $P$ and $t \ge 0$, `P.heatKernel t` is row-stochastic. -/
theorem isStochasticMatrix_heatKernel {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {t : ℝ}
    (ht : 0 ≤ t) : IsStochasticMatrix ((heatKernel P) t) :=
  isStochasticMatrix_exp_smul (isMarkovGenerator_sub_one hP) ht
@[simp, grind =] lemma heatKernel_zero (P : Matrix X X ℝ) : (heatKernel P) 0 = 1 := by
  simp [heatKernel_def]
/-- Semigroup property of `heatKernel`: $P_{s + t} = P_s P_t$. -/
theorem heatKernel_add (P : Matrix X X ℝ) (s t : ℝ) :
    (heatKernel P) (s + t) = (heatKernel P) s * (heatKernel P) t := exp_add_smul (P - 1) s t

/-- Entrywise Poisson series $P_t(x, y) = \sum_{k=0}^\infty e^{-t} \frac{t^k}{k!} P^k(x, y)$. -/
theorem hasSum_heatKernel_poisson (P : Matrix X X ℝ) (t : ℝ) (x y : X) :
    HasSum (fun k : ℕ ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (P ^ k) x y)
      ((heatKernel P) t x y) := by
  have hunif : uniformizedChain (P - 1) 1 = P := by
    rw [uniformizedChain_def, inv_one, one_smul, add_sub_cancel]
  have h := hasSum_exp_smul_uniformizedChain_apply (P - 1) one_ne_zero t x y
  simp only [one_mul, hunif] at h; exact h

/-- For an irreducible stochastic matrix $P$ and $t > 0$, every entry $P_t(x, y)$ is positive. -/
theorem heatKernel_pos_of_isIrreducible {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {t : ℝ} (ht : 0 < t) (x y : X) : 0 < (heatKernel P) t x y := by
  obtain ⟨k, _, hk⟩ := (isIrreducible_iff_exists_pow_pos hP.nonneg).mp hIrr x y
  have hnn : ∀ m : ℕ, 0 ≤ Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) * (P ^ m) x y := fun m ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le m)
      (Nat.cast_nonneg _))) ((hP.pow m).nonneg x y)
  have hpos : 0 < Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (P ^ k) x y :=
    mul_pos (mul_pos (Real.exp_pos _)
      (div_pos (pow_pos ht k) (Nat.cast_pos.mpr (Nat.factorial_pos k)))) hk
  exact hpos.trans_le (by
    simpa using sum_le_hasSum ({k} : Finset ℕ) (fun m _ ↦ hnn m)
      (hasSum_heatKernel_poisson P t x y))

lemma vecMul_sub_one_eq_zero {P : Matrix X X ℝ} {π : X → ℝ} (hstat : IsStationaryMeasure P π) :
    π ᵥ* (P - 1) = 0 := by rw [vecMul_sub, vecMul_one, hstat, sub_self]
/-- Stationary row vectors are invariant under `P.heatKernel t` for all $t \in \mathbb{R}$. -/
theorem vecMul_heatKernel_eq_self {P : Matrix X X ℝ} {π : X → ℝ}
    (hstat : IsStationaryMeasure P π) (t : ℝ) : π ᵥ* (heatKernel P) t = π :=
  vecMul_exp_smul_eq_self_of_vecMul_eq_zero (vecMul_sub_one_eq_zero hstat) t
/-- The heat kernel fixes constant column vectors for all $t \in \mathbb{R}$. -/
theorem heatKernel_mulVec_const {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (t c : ℝ) :
    (heatKernel P) t *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext x; simp only [mulVec, dotProduct, ← Finset.sum_mul, heatKernel_def,
    sum_exp_smul_row_eq_one (isMarkovGenerator_sub_one hP).row_sum t x, one_mul]
lemma heatKernel_mulVec_nonneg {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {t : ℝ}
    (ht : 0 ≤ t) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ ((heatKernel P) t *ᵥ f) x :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg ((isStochasticMatrix_heatKernel hP ht).nonneg x y) (hf y)
lemma heatKernel_mulVec_mono {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {t : ℝ}
    (ht : 0 ≤ t) {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) (x : X) :
    ((heatKernel P) t *ᵥ f) x ≤ ((heatKernel P) t *ᵥ g) x :=
  Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (hfg y) ((isStochasticMatrix_heatKernel hP ht).nonneg x y)
lemma isProbDist_heatKernel_row {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {t : ℝ}
    (ht : 0 ≤ t) (o : X) : IsProbDist ((heatKernel P) t o) :=
  ⟨fun y ↦ (isStochasticMatrix_heatKernel hP ht).nonneg o y,
    (isStochasticMatrix_heatKernel hP ht).row_sum o⟩
lemma isProbDist_vecMul_heatKernel {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {t : ℝ}
    (ht : 0 ≤ t) {μ : X → ℝ} (hμ : IsProbDist μ) : IsProbDist (μ ᵥ* (heatKernel P) t) :=
  (isStochasticMatrix_heatKernel hP ht).vecMul_isProbDist hμ
end HeatKernel



section ProbDistMeasure
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Probability measure on a finite measurable space induced by `IsProbDist π`. -/
noncomputable def probDistMeasure {π : X → ℝ} (hπ : IsProbDist π) : Measure X :=
  hπ.toPMF.toMeasure
lemma probDistMeasure_def {π : X → ℝ} (hπ : IsProbDist π) :
    probDistMeasure hπ = hπ.toPMF.toMeasure := rfl
/-- `probDistMeasure` is a probability measure. -/
instance isProbabilityMeasure_probDistMeasure {π : X → ℝ} (hπ : IsProbDist π) :
    IsProbabilityMeasure (probDistMeasure hπ) := PMF.toMeasure.isProbabilityMeasure hπ.toPMF
@[simp, grind =] lemma probDistMeasure_real_singleton [MeasurableSingletonClass X] {π : X → ℝ}
    (hπ : IsProbDist π) (x : X) : (probDistMeasure hπ).real {x} = π x := by
  rw [probDistMeasure_def, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply,
    ENNReal.toReal_ofReal (hπ.nonneg x)]
end ProbDistMeasure



section KernelBridge
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]

/-- Markov transition kernel `Kernel X X` associated with a real row-stochastic matrix. -/
noncomputable def toMarkovKernel [MeasurableSingletonClass X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) : Kernel X X :=
  Matrix.rowStochastic.toKernel ⟨fun x y ↦ Real.toNNReal (P x y), (mem_rowStochastic_iff_sum).mpr
    ⟨fun _ _ ↦ zero_le, fun x ↦ by
      apply NNReal.coe_injective; push_cast
      simp_rw [Real.coe_toNNReal _ (hP.nonneg x _)]; exact hP.row_sum x⟩⟩
/-- `toMarkovKernel` is a Markov kernel. -/
instance isMarkovKernel_toMarkovKernel [MeasurableSingletonClass X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) : IsMarkovKernel (toMarkovKernel hP) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))
@[simp, grind =] lemma toMarkovKernel_real_singleton [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (x y : X) :
    (toMarkovKernel hP x).real {y} = P x y := by
  rw [toMarkovKernel, Measure.real, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.coe_toReal]
  exact Real.coe_toNNReal (P x y) (hP.nonneg x y)

/-- The rate-$1$ generator of `toMarkovKernel hP` equals $P - I$. -/
theorem rateOneGenerator_toMarkovKernel [MeasurableSingletonClass X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) : rateOneGenerator (toMarkovKernel hP) = P - 1 := by
  ext x y; rw [rateOneGenerator_apply, toMarkovKernel_real_singleton, Matrix.sub_apply]
/-- The Poisson-continuized semigroup of `toMarkovKernel hP` agrees with `P.heatKernel t`. -/
theorem poissonSemigroup_toMarkovKernel [DiscreteMeasurableSpace X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (t : ℝ) (f : X → ℝ) :
    poissonSemigroup (toMarkovKernel hP) t f = (heatKernel P) t *ᵥ f := by
  rw [poissonSemigroup_eq_mulVec_exp, rateOneGenerator_toMarkovKernel, heatKernel_def]

/-- Stationarity of $\pi$ for $P$ yields invariance of `probDistMeasure hπ` for
`toMarkovKernel hP`. -/
theorem invariant_toMarkovKernel_probDistMeasure [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) : (toMarkovKernel hP).Invariant (probDistMeasure hπ) := by
  rw [toMarkovKernel, probDistMeasure_def,
    Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  have hpi (x : X) : ((hπ.toPMF x).toNNReal : ℝ) = π x := by
    change (hπ.toPMF x).toReal = π x
    rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg x)]
  ext y
  simpa only [vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, hpi,
    Real.coe_toNNReal _ (hP.nonneg _ _)] using congrFun hstat y

/-- Reversibility of `toMarkovKernel hP` with respect to `probDistMeasure hπ`. -/
theorem isReversible_toMarkovKernel_probDistMeasure [MeasurableSingletonClass X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure P π) : (toMarkovKernel hP).IsReversible (probDistMeasure hπ) := by
  rw [toMarkovKernel, isReversible_toKernel_iff_isReversibleMeasure, isReversibleMeasure_iff]
  intro x y; apply NNReal.coe_injective
  have hpi (z : X) : ((probDistMeasure hπ {z}).toNNReal : ℝ) = π z :=
    probDistMeasure_real_singleton hπ z
  simpa only [NNReal.coe_mul, hpi, Real.coe_toNNReal _ (hP.nonneg _ _)] using hrev x y
end KernelBridge

section PerronFrobeniusStationary
variable {X : Type*} [Fintype X]

/-- **Perron–Frobenius stationarity**: every irreducible row-stochastic matrix $P$ on a nonempty
finite state space admits a unique stationary probability distribution $\pi$. -/
theorem existsUnique_isProbDist_isStationaryMeasure_of_isIrreducible [Nonempty X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃! π : X → ℝ, IsProbDist π ∧ IsStationaryMeasure P π := by
  obtain ⟨r, _, u, hu, hPu⟩ := hIrr.transpose.exists_mulVec_eq_smul
  rw [mulVec_transpose] at hPu
  have hsum_pos : 0 < ∑ x : X, u x := Finset.sum_pos (fun x _ ↦ hu x) Finset.univ_nonempty
  have hr : r = 1 := by
    have hsum : ∑ y : X, (u ᵥ* P) y = ∑ x : X, u x := by
      simp only [vecMul, dotProduct]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hP.row_sum x, mul_one]
    have hr_sum : ∑ y : X, (r • u) y = r * ∑ x : X, u x := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hPu, hr_sum] at hsum; exact mul_right_cancel₀ hsum_pos.ne' (by linarith)
  let π : X → ℝ := (∑ x : X, u x)⁻¹ • u
  have hπ_pos : ∀ x : X, 0 < π x := fun x ↦ mul_pos (inv_pos.mpr hsum_pos) (hu x)
  have hπ_prob : IsProbDist π := ⟨fun x ↦ (hπ_pos x).le, by
    change ∑ x : X, (∑ z : X, u z)⁻¹ * u x = 1
    rw [← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']⟩
  have hπ_stat : IsStationaryMeasure P π := by
    rw [isStationaryMeasure_iff]; change ((∑ x : X, u x)⁻¹ • u) ᵥ* P = (∑ x : X, u x)⁻¹ • u
    rw [smul_vecMul, hPu, hr, one_smul]
  refine ⟨π, ⟨hπ_prob, hπ_stat⟩, fun π' ⟨hπ'_prob, hπ'_stat⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hIrr.transpose.exists_eq_smul_of_mulVec_eq_smul hπ_pos
    (by rw [mulVec_transpose, one_smul]; exact hπ_stat)
    (by rw [mulVec_transpose, one_smul]; exact hπ'_stat)
  have hc1 : c = 1 := by
    have h1 := hπ'_prob.sum_eq_one; rw [hc] at h1
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ_prob.sum_eq_one, mul_one] using h1
  rw [hc, hc1, one_smul]

/-- Existence of a strictly positive stationary probability distribution for an irreducible
row-stochastic matrix. -/
theorem exists_pos_isProbDist_isStationaryMeasure_of_isIrreducible [Nonempty X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃ π : X → ℝ, IsProbDist π ∧ IsStationaryMeasure P π ∧ ∀ x : X, 0 < π x := by
  obtain ⟨π, ⟨hπ, hstat⟩, _⟩ := existsUnique_isProbDist_isStationaryMeasure_of_isIrreducible hP hIrr
  exact ⟨π, hπ, hstat, hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat⟩
end PerronFrobeniusStationary

/-! ### 3. Adjoint, generator, carré du champ, spectral gap, and non-reversible $L^2$ contraction -/

section AdjointAndGenerators
variable {X : Type*}

/-- Time-reversal (adjoint) matrix $P^\star(x, y) = \pi(y)\,P(y, x) / \pi(x)$. -/
noncomputable def adjointMatrix (P : Matrix X X ℝ) (π : X → ℝ) : Matrix X X ℝ :=
  fun x y ↦ π y * P y x / π x
lemma adjointMatrix_def (P : Matrix X X ℝ) (π : X → ℝ) :
    (adjointMatrix P) π = fun x y ↦ π y * P y x / π x := rfl
@[simp, grind =] lemma adjointMatrix_apply (P : Matrix X X ℝ) (π : X → ℝ) (x y : X) :
    (adjointMatrix P) π x y = π y * P y x / π x := rfl
/-- Support symmetry is preserved by `adjointMatrix` when $\pi > 0$. -/
theorem hasSymmSupport_adjointMatrix {P : Matrix X X ℝ} {π : X → ℝ} (hSymm : (HasSymmSupport P))
    (hπ_pos : ∀ x, 0 < π x) : (HasSymmSupport ((adjointMatrix P) π)) := fun x y ↦ by
  simp only [adjointMatrix_apply, div_pos_iff_of_pos_right (hπ_pos _),
    mul_pos_iff_of_pos_left (hπ_pos _)]; exact hSymm y x
/-- Product invariance $P^\star(x, y)\,P^\star(y, x) = P(x, y)\,P(y, x)$ when $\pi > 0$. -/
theorem adjointMatrix_mul_symm (P : Matrix X X ℝ) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) (x y : X) :
    (adjointMatrix P) π x y * (adjointMatrix P) π y x = P x y * P y x := by
  simp only [adjointMatrix_apply]; field_simp [(hπ_pos x).ne', (hπ_pos y).ne']

/-- Additive reversibilization $\frac{1}{2}(P + P^\star)$. -/
noncomputable def addReversibilization (P : Matrix X X ℝ) (π : X → ℝ) : Matrix X X ℝ :=
  (1 / 2 : ℝ) • (P + (adjointMatrix P) π)
lemma addReversibilization_def (P : Matrix X X ℝ) (π : X → ℝ) :
    (addReversibilization P) π = (1 / 2 : ℝ) • (P + (adjointMatrix P) π) := rfl
@[simp, grind =] lemma addReversibilization_apply (P : Matrix X X ℝ) (π : X → ℝ) (x y : X) :
    (addReversibilization P) π x y = (1 / 2 : ℝ) * (P x y + (adjointMatrix P) π x y) := rfl
/-- The additive reversibilization $\frac{1}{2}(P + P^\star)$ is $\pi$-reversible ($\pi > 0$). -/
theorem isReversibleMeasure_addReversibilization (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) : IsReversibleMeasure ((addReversibilization P) π) π := fun x y ↦ by
  simp only [addReversibilization_apply, adjointMatrix_apply]
  field_simp [(hπ_pos x).ne', (hπ_pos y).ne']; ring

variable [Fintype X]

/-- The adjoint matrix $P^\star$ is row-stochastic when $P$ is stochastic and $\pi > 0$ is
stationary. -/
theorem isStochasticMatrix_adjointMatrix {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_pos : ∀ x, 0 < π x) :
    IsStochasticMatrix ((adjointMatrix P) π) :=
  ⟨fun x y ↦ div_nonneg (mul_nonneg (hπ_pos y).le (hP.nonneg y x)) (hπ_pos x).le, fun x ↦ by
    simp only [adjointMatrix_apply, ← Finset.sum_div]
    rw [show ∑ y : X, π y * P y x = π x from congrFun hstat x, div_self (hπ_pos x).ne']⟩

/-- If $P$ is row-stochastic and $\pi > 0$, then $\pi$ is stationary for $P^\star$. -/
theorem isStationaryMeasure_adjointMatrix {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hπ_pos : ∀ x, 0 < π x) :
    IsStationaryMeasure ((adjointMatrix P) π) π := by
  ext y; simp only [vecMul, dotProduct, adjointMatrix_apply]
  calc ∑ x : X, π x * (π y * P y x / π x)
      = ∑ x : X, π y * P y x := Finset.sum_congr rfl fun x _ ↦ mul_div_cancel₀ _ (hπ_pos x).ne'
    _ = π y * ∑ x : X, P y x := (Finset.mul_sum ..).symm
    _ = π y := by rw [hP.row_sum y, mul_one]

/-- The additive reversibilization $\frac{1}{2}(P + P^\star)$ is row-stochastic. -/
theorem isStochasticMatrix_addReversibilization {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_pos : ∀ x, 0 < π x) :
    IsStochasticMatrix ((addReversibilization P) π) := by
  have hPs := isStochasticMatrix_adjointMatrix hP hstat hπ_pos
  refine ⟨fun x y ↦ mul_nonneg (by norm_num) (add_nonneg (hP.nonneg x y) (hPs.nonneg x y)),
    fun x ↦ ?_⟩
  simp only [addReversibilization_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hP.row_sum x,
    hPs.row_sum x]; norm_num

private lemma pi_mul_heatKernel_eq [DecidableEq X] (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) (t : ℝ) (x y : X) :
    π x * (heatKernel P) t x y = π y * (heatKernel ((adjointMatrix P) π)) t y x := by
  let Q : Matrix X X ℝ := P - 1
  let Qstar : Matrix X X ℝ := (adjointMatrix P) π - 1
  have hstep : ∀ a b : X, π a * Q a b = π b * Qstar b a := fun a b ↦ by
    simp only [Q, Qstar, Matrix.sub_apply, adjointMatrix_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; field_simp [(hπ_pos a).ne']
    · simp only [hab, Ne.symm hab, ↓reduceIte, sub_zero]; field_simp [(hπ_pos b).ne']
  have hpow : ∀ n : ℕ, ∀ a b : X, π a * (Q ^ n) a b = π b * (Qstar ^ n) b a := fun n ↦ by
    induction n with
    | zero =>
      intro a b; by_cases hab : a = b
      · subst hab; simp
      · simp [pow_zero, hab, Ne.symm hab]
    | succ k ih =>
      intro a b; rw [pow_succ Q k, pow_succ' Qstar k, Matrix.mul_apply, Matrix.mul_apply,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      calc π a * ((Q ^ k) a z * Q z b) = (π a * (Q ^ k) a z) * Q z b := (mul_assoc ..).symm
        _ = (Qstar ^ k) z a * (π z * Q z b) := by rw [ih a z]; ring
        _ = π b * (Qstar b z * (Qstar ^ k) z a) := by rw [hstep z b]; ring
  open scoped Matrix.Norms.Operator in
  have hseries (M : Matrix X X ℝ) (a b : X) :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n) * (M ^ n) a b)
        (NormedSpace.exp (t • M) a b) :=
    (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • M)).congr_fun fun n ↦ by
        rw [smul_pow, smul_smul]).map
      (⟨⟨fun A : Matrix X X ℝ ↦ A a b, rfl⟩, fun _ _ ↦ rfl⟩ : Matrix X X ℝ →+ ℝ)
      (continuous_apply_apply a b)).congr_fun fun _ ↦ rfl
  rw [heatKernel_def, heatKernel_def]
  exact ((hseries Q x y).mul_left (π x)).unique (((hseries Qstar y x).mul_left (π y)).congr_fun
    fun n ↦ by linear_combination ((n.factorial : ℝ)⁻¹ * t ^ n) * hpow n x y)

/-- **Non-reversible heat-kernel duality**: $(\mu P_t)(y) = \pi(y)\,(P_t^\star (\mu / \pi))(y)$
for any positive vector $\pi$, vector $\mu$, and $t \in \mathbb{R}$. -/
theorem vecMul_heatKernel_eq_mul_adjoint_mulVec [DecidableEq X] (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) (μ : X → ℝ) (t : ℝ) (y : X) :
    (μ ᵥ* (heatKernel P) t) y =
      π y * ((heatKernel ((adjointMatrix P) π)) t *ᵥ fun x ↦ μ x / π x) y := by
  rw [vecMul, mulVec, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc μ x * (heatKernel P) t x y = (μ x / π x) * (π x * (heatKernel P) t x y) := by
        field_simp [(hπ_pos x).ne']
    _ = (μ x / π x) * (π y * (heatKernel ((adjointMatrix P) π)) t y x) := by
        rw [pi_mul_heatKernel_eq P hπ_pos t x y]
    _ = π y * ((heatKernel ((adjointMatrix P) π)) t y x * (μ x / π x)) := by ring

/-- Discrete-time difference generator $(\mathcal{L} f)(x) = \sum_{y \in X} P(x, y)(f(y) - f(x))$.
-/
def generator (P : Matrix X X ℝ) (f : X → ℝ) (x : X) : ℝ := ∑ y : X, P x y * (f y - f x)
lemma generator_def (P : Matrix X X ℝ) (f : X → ℝ) :
    (generator P) f = fun x ↦ ∑ y : X, P x y * (f y - f x) := rfl
@[simp, grind =] lemma generator_apply (P : Matrix X X ℝ) (f : X → ℝ) (x : X) :
    (generator P) f x = ∑ y : X, P x y * (f y - f x) := rfl

/-- Matrix-vector formula $\mathcal{L} f = (P - I) f$ for a row-stochastic matrix $P$. -/
theorem generator_eq_sub_one_mulVec [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (f : X → ℝ) : (generator P) f = (P - 1) *ᵥ f := by
  ext x; simp only [generator_apply, mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    mul_sub, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hP.row_sum x]

/-- Bridge between `generator` and `ProbabilityTheory.markovDiffGenerator`. -/
theorem generator_eq_markovDiffGenerator [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (f : X → ℝ) :
    (generator P) f = markovDiffGenerator (toMarkovKernel hP) f := by
  ext x; rw [generator_apply, markovDiffGenerator_apply, Kernel.markovStepOp_eq_sum]
  simp only [toMarkovKernel_real_singleton, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hP.row_sum x, one_mul]

/-- Bilinear carré du champ $\Gamma(f, g)(x) =
\frac{1}{2}\sum_{y \in X} P(x, y)(f(y) - f(x))(g(y) - g(x))$. -/
noncomputable def carreDuChamp (P : Matrix X X ℝ) (f g : X → ℝ) (x : X) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : X, P x y * (f y - f x) * (g y - g x)
lemma carreDuChamp_def (P : Matrix X X ℝ) (f g : X → ℝ) :
    (carreDuChamp P) f g = fun x ↦ (1 / 2 : ℝ) * ∑ y : X, P x y * (f y - f x) * (g y - g x) := rfl
@[simp, grind =] lemma carreDuChamp_apply (P : Matrix X X ℝ) (f g : X → ℝ) (x : X) :
    (carreDuChamp P) f g x = (1 / 2 : ℝ) * ∑ y : X, P x y * (f y - f x) * (g y - g x) := rfl

/-- Bridge between `carreDuChamp` and `ProbabilityTheory.markovCarreDuChamp`. -/
theorem carreDuChamp_eq_markovCarreDuChamp [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (f g : X → ℝ) :
    (carreDuChamp P) f g = markovCarreDuChamp (toMarkovKernel hP) f g := by
  ext x
  have h2 := two_mul_markovCarreDuChamp_eq_integral (toMarkovKernel hP) (x := x)
    (f := f) (g := g) Integrable.of_finite Integrable.of_finite Integrable.of_finite
  rw [integral_fintype Integrable.of_finite] at h2
  have hsum : (∑ y : X, (toMarkovKernel hP x).real {y} • ((f y - f x) * (g y - g x))) =
      ∑ y : X, P x y * (f y - f x) * (g y - g x) :=
    Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul, toMarkovKernel_real_singleton, mul_assoc]
  rw [carreDuChamp_apply, ← hsum, ← h2]; ring

lemma carreDuChamp_self_nonneg {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (f : X → ℝ) (x : X) :
    0 ≤ (carreDuChamp P) f f x := mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ ↦ by
  rw [mul_assoc]; exact mul_nonneg (hP.nonneg x y) (mul_self_nonneg _))

/-- Sharp Lipschitz bound $\Gamma(f, f)(x) \le \frac{1}{2}\|f\|_{\mathrm{lip}}^2$. -/
theorem carreDuChamp_self_le_half_lipNorm_sq {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (f : X → ℝ) (x : X) :
    (carreDuChamp P) f f x ≤ (1 / 2 : ℝ) * ((lipNorm P) hSymm f) ^ 2 := by
  rw [carreDuChamp_apply]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ y : X, P x y * (f y - f x) * (f y - f x)
      ≤ ∑ y : X, P x y * ((lipNorm P) hSymm f) ^ 2 := Finset.sum_le_sum fun y _ ↦ by
        rw [mul_assoc, ← sq]
        rcases (hP.nonneg x y).eq_or_lt with h0 | hpos
        · simp [← h0]
        · refine mul_le_mul_of_nonneg_left ?_ hpos.le
          by_cases hxy : x = y
          · subst hxy; simp [sq_nonneg]
          · have hlip : |f y - f x| ≤ (lipNorm P) hSymm f := by
              rw [abs_sub_comm]; exact abs_sub_le_lipNorm_of_adj f ⟨hxy, hpos⟩
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
    _ = ((lipNorm P) hSymm f) ^ 2 := by rw [← Finset.sum_mul, hP.row_sum x, one_mul]

/-- Coarse Lipschitz bound $\Gamma(f, f)(x) \le \|f\|_{\mathrm{lip}}^2$. -/
theorem carreDuChamp_self_le_lipNorm_sq {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (f : X → ℝ) (x : X) :
    (carreDuChamp P) f f x ≤ ((lipNorm P) hSymm f) ^ 2 :=
  (carreDuChamp_self_le_half_lipNorm_sq hSymm hP f x).trans
    (by nlinarith [sq_nonneg ((lipNorm P) hSymm f)])
end AdjointAndGenerators

section DirichletAndSpectralGap
variable {X : Type*} [Fintype X]

/-- Variance $\mathrm{Var}_\pi(f) = \sum_{x \in X} \pi(x)\,(f(x) - \mathbb{E}_\pi[f])^2$. -/
def expectedVar (π : X → ℝ) (f : X → ℝ) : ℝ := ∑ x : X, π x * (f x - ∑ y : X, π y * f y) ^ 2
lemma expectedVar_def (π : X → ℝ) (f : X → ℝ) :
    expectedVar π f = ∑ x : X, π x * (f x - ∑ y : X, π y * f y) ^ 2 := rfl
lemma expectedVar_nonneg {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : X → ℝ) : 0 ≤ expectedVar π f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (sq_nonneg _)
lemma expectedVar_eq_sub_sq {π : X → ℝ} (hπ : IsProbDist π) (f : X → ℝ) :
    expectedVar π f = (∑ x : X, π x * f x ^ 2) - (∑ x : X, π x * f x) ^ 2 := by
  set m : ℝ := ∑ y : X, π y * f y
  calc expectedVar π f = ∑ x : X, (π x * f x ^ 2 - 2 * m * (π x * f x) + m ^ 2 * π x) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ x : X, π x * f x ^ 2) - 2 * m * m + m ^ 2 * 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hπ.sum_eq_one]
    _ = (∑ x : X, π x * f x ^ 2) - m ^ 2 := by ring
/-- Bridge between `expectedVar` and `ProbabilityTheory.Kernel.stationaryVar`. -/
theorem expectedVar_eq_kernel_stationaryVar [MeasurableSpace X] [MeasurableSingletonClass X]
    {π : X → ℝ} (hπ : IsProbDist π) (f : X → ℝ) :
    expectedVar π f = Kernel.stationaryVar (probDistMeasure hπ) f := by
  simp only [expectedVar_def, Kernel.stationaryVar_def, Kernel.stationaryMean_def,
    probDistMeasure_real_singleton]

/-- Dirichlet form $\mathcal{E}(f, f) = \mathbb{E}_\pi[\Gamma(f, f)]$. -/
noncomputable def dirichletForm (P : Matrix X X ℝ) (π : X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ x : X, π x * (carreDuChamp P) f f x
lemma dirichletForm_def (P : Matrix X X ℝ) (π : X → ℝ) (f : X → ℝ) :
    (dirichletForm P) π f = ∑ x : X, π x * (carreDuChamp P) f f x := rfl
lemma dirichletForm_nonneg {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (f : X → ℝ) : 0 ≤ (dirichletForm P) π f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (carreDuChamp_self_nonneg hP f x)
/-- Bridge between `dirichletForm` and `ProbabilityTheory.Kernel.dirichletEnergy`. -/
theorem dirichletForm_eq_kernel_dirichletEnergy [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) (f : X → ℝ) :
    (dirichletForm P) π f = (toMarkovKernel hP).dirichletEnergy (probDistMeasure hπ) f := by
  rw [(invariant_toMarkovKernel_probDistMeasure hP hπ hstat).dirichletEnergy_eq_half_sum_sq_sub,
    dirichletForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [carreDuChamp_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [probDistMeasure_real_singleton, toMarkovKernel_real_singleton]; ring

/-- The adjoint chain $P^\star$ has the same Dirichlet form as $P$ whenever $\pi > 0$. -/
theorem dirichletForm_adjointMatrix_eq (P : Matrix X X ℝ) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (f : X → ℝ) : (dirichletForm ((adjointMatrix P) π)) π f = (dirichletForm P) π f := by
  simp only [dirichletForm_def, carreDuChamp_apply, adjointMatrix_apply]
  have h1 : ∀ x : X,
      π x * ((1 / 2 : ℝ) * ∑ y : X, (π y * P y x / π x) * (f y - f x) * (f y - f x)) =
        (1 / 2 : ℝ) * ∑ y : X, π y * P y x * (f x - f y) * (f x - f y) := fun x ↦ by
    rw [← mul_assoc, mul_comm (π x) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ by field_simp [(hπ_pos x).ne']; ring
  simp_rw [h1, ← Finset.mul_sum]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- The additive reversibilization $\frac{1}{2}(P + P^\star)$ has the same Dirichlet form as $P$.
-/
theorem dirichletForm_addReversibilization_eq (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) (f : X → ℝ) :
    (dirichletForm ((addReversibilization P) π)) π f = (dirichletForm P) π f := by
  have hlin : (dirichletForm ((addReversibilization P) π)) π f =
      (1 / 2 : ℝ) * ((dirichletForm P) π f + (dirichletForm ((adjointMatrix P) π)) π f) := by
    simp only [dirichletForm_def, carreDuChamp_apply, addReversibilization_apply]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hlin, dirichletForm_adjointMatrix_eq P hπ_pos f]; ring

/-- Variational spectral gap $\gamma(P, \pi) = \inf\{\mathcal{E}(f, f) / \mathrm{Var}_\pi(f) :
\mathrm{Var}_\pi(f) > 0\}$ ($1$ when $\mathrm{Var}_\pi \equiv 0$). -/
noncomputable def spectralGap (P : Matrix X X ℝ) (π : X → ℝ) : ℝ := by
  classical
  exact if ∃ f : X → ℝ, 0 < expectedVar π f then
    sInf ((fun f ↦ (dirichletForm P) π f / expectedVar π f) ''
      {f : X → ℝ | 0 < expectedVar π f}) else 1
lemma spectralGap_def (P : Matrix X X ℝ) (π : X → ℝ)
    [Decidable (∃ f : X → ℝ, 0 < expectedVar π f)] :
    (spectralGap P) π = if ∃ f : X → ℝ, 0 < expectedVar π f then
      sInf ((fun f ↦ (dirichletForm P) π f / expectedVar π f) ''
        {f : X → ℝ | 0 < expectedVar π f}) else 1 := by
  change @ite _ (∃ f : X → ℝ, 0 < expectedVar π f) (Classical.propDecidable _)
    (sInf ((fun f ↦ (dirichletForm P) π f / expectedVar π f) ''
      {f : X → ℝ | 0 < expectedVar π f})) 1 = _
  congr

/-- Relaxation time $t_{\mathrm{rel}} = \gamma(P, \pi)^{-1}$. -/
noncomputable def relaxTime (P : Matrix X X ℝ) (π : X → ℝ) : ℝ := ((spectralGap P) π)⁻¹
lemma relaxTime_def (P : Matrix X X ℝ) (π : X → ℝ) : (relaxTime P) π = ((spectralGap P) π)⁻¹ := rfl

/-- Bridge between `spectralGap` and `ProbabilityTheory.Kernel.spectralGap`. -/
theorem spectralGap_eq_kernel_spectralGap [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) :
    spectralGap P π =
      ProbabilityTheory.Kernel.spectralGap (toMarkovKernel hP) (probDistMeasure hπ) := by
  classical
  rw [spectralGap_def P π,
    ProbabilityTheory.Kernel.spectralGap_def (toMarkovKernel hP) (probDistMeasure hπ)]
  have hvar : expectedVar π = Kernel.stationaryVar (probDistMeasure hπ) :=
    funext (expectedVar_eq_kernel_stationaryVar hπ)
  have hdir : (dirichletForm P) π = (toMarkovKernel hP).dirichletEnergy (probDistMeasure hπ) :=
    funext (dirichletForm_eq_kernel_dirichletEnergy hP hπ hstat)
  simp only [hvar, hdir]

/-- The adjoint chain $P^\star$ has the same spectral gap as $P$ whenever $\pi > 0$. -/
theorem spectralGap_eq_adjointMatrix (P : Matrix X X ℝ) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x) :
    (spectralGap ((adjointMatrix P) π)) π = (spectralGap P) π := by
  classical
  rw [spectralGap_def, spectralGap_def]; simp_rw [dirichletForm_adjointMatrix_eq P hπ_pos]
/-- The additive reversibilization $\frac{1}{2}(P + P^\star)$ has the same spectral gap as $P$. -/
theorem spectralGap_eq_addReversibilization (P : Matrix X X ℝ) {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) : (spectralGap ((addReversibilization P) π)) π = (spectralGap P) π := by
  classical
  rw [spectralGap_def, spectralGap_def]; simp_rw [dirichletForm_addReversibilization_eq P hπ_pos]
/-- Nonnegativity of `spectralGap` under stationarity. -/
theorem spectralGap_nonneg {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) : 0 ≤ (spectralGap P) π := by
  classical
  let _ : MeasurableSpace X := ⊤
  rw [spectralGap_eq_kernel_spectralGap hP hπ hstat]
  exact (invariant_toMarkovKernel_probDistMeasure hP hπ hstat).spectralGap_nonneg
/-- Upper bound $\gamma(P, \pi) \le 2$ under stationarity. -/
theorem spectralGap_le_two {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) : (spectralGap P) π ≤ 2 := by
  classical
  let _ : MeasurableSpace X := ⊤
  rw [spectralGap_eq_kernel_spectralGap hP hπ hstat]
  exact (invariant_toMarkovKernel_probDistMeasure hP hπ hstat).spectralGap_le_two
/-- Spectral-gap Poincaré inequality $\gamma(P, \pi)\,\mathrm{Var}_\pi(f) \le \mathcal{E}(f, f)$.
-/
theorem spectralGap_mul_expectedVar_le_dirichletForm {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    (f : X → ℝ) : (spectralGap P) π * expectedVar π f ≤ (dirichletForm P) π f := by
  classical
  let _ : MeasurableSpace X := ⊤
  rw [spectralGap_eq_kernel_spectralGap hP hπ hstat, expectedVar_eq_kernel_stationaryVar hπ,
    dirichletForm_eq_kernel_dirichletEnergy hP hπ hstat]
  exact (invariant_toMarkovKernel_probDistMeasure hP hπ hstat).isPoincareConstant_spectralGap f
/-- **Poincaré inequality** (`def:poincare`):
$\mathrm{Var}_\pi(f) \le t_{\mathrm{rel}}\,\mathbb{E}_\pi[\Gamma(f, f)]$. -/
theorem expectedVar_le_relaxTime_mul_dirichletForm {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    (hγ : 0 < (spectralGap P) π) (f : X → ℝ) :
    expectedVar π f ≤ (relaxTime P) π * (dirichletForm P) π f := by
  rw [relaxTime_def, ← div_eq_inv_mul, le_div_iff₀' hγ]
  exact spectralGap_mul_expectedVar_le_dirichletForm hP hπ hstat f

/-- Every irreducible row-stochastic matrix has strictly positive spectral gap
$0 < \gamma(P, \pi)$ (without requiring reversibility). -/
theorem spectralGap_pos_of_isIrreducible {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) :
    0 < (spectralGap P) π := by
  classical
  let _ : MeasurableSpace X := ⊤
  have hπ_pos : ∀ x : X, 0 < π x := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  let R : Matrix X X ℝ := (addReversibilization P) π
  have hR : IsStochasticMatrix R := isStochasticMatrix_addReversibilization hP hstat hπ_pos
  have hR_rev : IsReversibleMeasure R π := isReversibleMeasure_addReversibilization P hπ_pos
  rw [← spectralGap_eq_addReversibilization P hπ_pos,
    spectralGap_eq_kernel_spectralGap hR hπ (hR_rev.isStationaryMeasure hR)]
  have hcheeger := (isReversible_toMarkovKernel_probDistMeasure hR hπ
    hR_rev).half_sq_bottleneckRatio_le_spectralGap
  have hbot_pos : 0 < (toMarkovKernel hR).bottleneckRatio (probDistMeasure hπ) := by
    by_cases hne :
        {A : Set X | 0 < (probDistMeasure hπ).real A ∧ (probDistMeasure hπ).real A ≤ 1 / 2}.Nonempty
    · obtain ⟨A, ⟨hA0, hA1⟩, hEq⟩ := Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio
        (toMarkovKernel hR) (probDistMeasure hπ) hne
      rw [← hEq, Kernel.conductanceRatio_def]; refine div_pos ?_ hA0
      obtain ⟨x, hx⟩ : A.Nonempty := by
        by_contra hE; rw [Set.not_nonempty_iff_eq_empty.mp hE, measureReal_empty] at hA0
        exact lt_irrefl 0 hA0
      obtain ⟨y, hy⟩ : Aᶜ.Nonempty := by
        by_contra hE
        have hAu : A = Set.univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hE)
        rw [hAu, probReal_univ] at hA1; linarith
      obtain ⟨p, _⟩ := hIrr.connected x y
      obtain ⟨u, v, hu, hv, huv⟩ := exists_cross_edge_of_quiverPath p hx hy
      have hRuv : 0 < R u v := by
        have hstar := (isStochasticMatrix_adjointMatrix hP hstat hπ_pos).nonneg u v
        simp only [R, addReversibilization_apply]; linarith
      let f : X → X → ℝ := fun a b ↦ A.indicator (fun z ↦ Aᶜ.indicator (fun w ↦
        (probDistMeasure hπ).real {z} * (toMarkovKernel hR z).real {w}) b) a
      have hf_nn : ∀ a b : X, 0 ≤ f a b := fun a b ↦ by
        dsimp only [f]; by_cases ha : a ∈ A <;> by_cases hb : b ∈ Aᶜ <;>
          simp [ha, hb, mul_nonneg (hπ.nonneg a) (hR.nonneg a b)]
      have hterm_pos : 0 < f u v := by
        have hv' : v ∈ Aᶜ := hv
        simp only [f, Set.indicator_of_mem hu, Set.indicator_of_mem hv',
          probDistMeasure_real_singleton, toMarkovKernel_real_singleton]
        exact mul_pos (hπ_pos u) hRuv
      rw [Kernel.edgeFlow_def]
      exact hterm_pos.trans_le ((Finset.single_le_sum (fun b _ ↦ hf_nn u b)
        (Finset.mem_univ v)).trans (Finset.single_le_sum
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf_nn a b) (Finset.mem_univ u)))
    · rw [Kernel.bottleneckRatio_def, ite_eq_right hne]; exact zero_lt_one
  exact (div_pos (sq_pos_of_pos hbot_pos) zero_lt_two).trans_le hcheeger

/-- Every irreducible row-stochastic matrix has strictly positive relaxation time. -/
theorem relaxTime_pos_of_isIrreducible {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) :
    0 < (relaxTime P) π := inv_pos.mpr (spectralGap_pos_of_isIrreducible hP hIrr hπ hstat)
/-- Lower bound $\frac{1}{2} \le t_{\mathrm{rel}}$ whenever $\gamma(P, \pi) > 0$. -/
theorem half_le_relaxTime {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) (hγ : 0 < (spectralGap P) π) :
    1 / 2 ≤ (relaxTime P) π := by
  rw [relaxTime_def, one_div]; exact inv_anti₀ hγ (spectralGap_le_two hP hπ hstat)
/-- Lower bound $\frac{1}{2} \le t_{\mathrm{rel}}$ for every irreducible row-stochastic matrix. -/
theorem half_le_relaxTime_of_isIrreducible {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) :
    1 / 2 ≤ (relaxTime P) π :=
  half_le_relaxTime hP hπ hstat (spectralGap_pos_of_isIrreducible hP hIrr hπ hstat)
end DirichletAndSpectralGap

section NonReversibleContraction
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Non-reversible $L^2(\pi)$ contraction bound** (`gap:contraction`):
$\|\mu P_s - \pi\|_{\mathrm{TV}} \le \frac{e^{-s / t_{\mathrm{rel}}}}{2}
\sqrt{\max_x (\mu(x) / \pi(x))}$ without requiring reversibility. -/
theorem tvDistVec_vecMul_heatKernel_le_of_relaxTime [Nonempty X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) {μ : X → ℝ} (hμ : IsProbDist μ) {s : ℝ} (hs : 0 ≤ s) :
    tvDistVec (μ ᵥ* (heatKernel P) s) π ≤
      (Real.exp (-s / (relaxTime P) π) / 2) *
        Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun x ↦ μ x / π x) := by
  let _ : MeasurableSpace X := ⊤
  have hπ_pos : ∀ x : X, 0 < π x := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  let Pstar : Matrix X X ℝ := (adjointMatrix P) π
  have hPstar : IsStochasticMatrix Pstar := isStochasticMatrix_adjointMatrix hP hstat hπ_pos
  have hstat_star : IsStationaryMeasure Pstar π := isStationaryMeasure_adjointMatrix hP hπ_pos
  let κstar : Kernel X X := toMarkovKernel hPstar
  let πm : Measure X := probDistMeasure hπ
  have hinv_star : κstar.Invariant πm :=
    invariant_toMarkovKernel_probDistMeasure hPstar hπ hstat_star
  let h : X → ℝ := fun x ↦ μ x / π x
  let hs_fn : X → ℝ := poissonSemigroup κstar s h
  have hdual : ∀ y : X, (μ ᵥ* (heatKernel P) s) y = π y * hs_fn y := fun y ↦ by
    dsimp only [hs_fn, κstar, h]; rw [poissonSemigroup_toMarkovKernel hPstar s h]
    exact vecMul_heatKernel_eq_mul_adjoint_mulVec P hπ_pos μ s y
  have hmean_s : Kernel.stationaryMean πm hs_fn = 1 := by
    rw [Kernel.stationaryMean_def]
    have hpt : ∀ y : X, πm.real {y} * hs_fn y = (μ ᵥ* (heatKernel P) s) y := fun y ↦ by
      dsimp only [πm]; rw [probDistMeasure_real_singleton, hdual y]
    simp_rw [hpt]; exact (isProbDist_vecMul_heatKernel hP hs hμ).sum_eq_one
  have hcs : (∑ y : X, π y * |hs_fn y - 1|) ^ 2 ≤ Kernel.stationaryVar πm hs_fn := by
    rw [Kernel.stationaryVar_def, hmean_s]; dsimp only [πm]
    simp_rw [probDistMeasure_real_singleton]
    simpa [hπ.sum_eq_one] using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun y : X ↦ π y * |hs_fn y - 1|) (f := fun y : X ↦ π y)
      (g := fun y : X ↦ π y * (hs_fn y - 1) ^ 2) (fun y _ ↦ hπ.nonneg y)
      (fun y _ ↦ mul_nonneg (hπ.nonneg y) (sq_nonneg _))
      (fun y _ ↦ le_of_eq (by rw [mul_pow, sq_abs]; ring))
  have htv_eq : tvDistVec (μ ᵥ* (heatKernel P) s) π = (1 / 2 : ℝ) * ∑ y : X, π y * |hs_fn y - 1|
      := by
    rw [tvDistVec_apply]; congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hdual y, ← mul_sub_one, abs_mul, abs_of_pos (hπ_pos y)]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun x ↦ μ x / π x
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (div_nonneg (hμ.nonneg x₀) (hπ_pos x₀).le).trans
      (Finset.le_sup' (fun x ↦ μ x / π x) (Finset.mem_univ x₀))
  have hvar_le_M : Kernel.stationaryVar πm h ≤ M := by
    rw [← expectedVar_eq_kernel_stationaryVar hπ h, expectedVar_eq_sub_sq hπ h]
    have hmean_h : ∑ x : X, π x * h x = 1 := by
      simpa only [h, mul_div_cancel₀ _ (hπ_pos _).ne'] using hμ.sum_eq_one
    have hsq_le : ∑ x : X, π x * h x ^ 2 ≤ M := calc
      ∑ x : X, π x * h x ^ 2 = ∑ x : X, μ x * h x := Finset.sum_congr rfl fun x _ ↦ by
            dsimp only [h]; field_simp [(hπ_pos x).ne']
      _ ≤ ∑ x : X, μ x * M := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun z ↦ μ z / π z) (Finset.mem_univ x))
              (hμ.nonneg x)
      _ = M := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    rw [hmean_h]; linarith
  have hgap_eq : ProbabilityTheory.Kernel.spectralGap κstar πm = spectralGap P π := by
    rw [← spectralGap_eq_kernel_spectralGap hPstar hπ hstat_star,
      spectralGap_eq_adjointMatrix P hπ_pos]
  have hsq : (∑ y : X, π y * |hs_fn y - 1|) ^ 2 ≤
      (Real.exp (-s / (relaxTime P) π) * Real.sqrt M) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt hM_nn, relaxTime_def, div_inv_eq_mul,
      show (2 : ℕ) * (-s * (spectralGap P) π) = -2 * (spectralGap P) π * s by ring]
    exact hcs.trans ((stationaryVar_poissonSemigroup_le hinv_star h hs).trans
      (by rw [hgap_eq]; exact mul_le_mul_of_nonneg_left hvar_le_M (Real.exp_nonneg _)))
  rw [htv_eq]
  linarith [le_of_sq_le_sq hsq (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))]

/-- Worst-case total-variation distance converges to $0$ as $t \to \infty$ for every irreducible
row-stochastic matrix $P$. -/
theorem tendsto_ctmcMaxTvDist_zero_of_isIrreducible {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) : Tendsto ((P - 1).ctmcMaxTvDist π) atTop (𝓝 0) := by
  have : Nonempty X := hπ.nonempty
  have hπ_pos : ∀ x : X, 0 < π x := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  have hγ_pos : 0 < (spectralGap P) π := spectralGap_pos_of_isIrreducible hP hIrr hπ hstat
  let C : ℝ := (1 / 2 : ℝ) *
    Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun x : X ↦ (π x)⁻¹)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t / (relaxTime P) π)) atTop (𝓝 0) := by
    have hrew (t : ℝ) : -t / (relaxTime P) π = -((spectralGap P) π) * t := by
      rw [relaxTime_def, div_inv_eq_mul]; ring
    simp_rw [hrew]
    exact Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ_pos) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp)
    (Eventually.of_forall fun t ↦ ctmcMaxTvDist_nonneg _ _ _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine ctmcMaxTvDist_le_of_forall
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)) fun μ hμ ↦ ?_
  have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun x ↦ μ x / π x) ≤
      Finset.univ.sup' Finset.univ_nonempty fun x ↦ (π x)⁻¹ :=
    Finset.sup'_le _ _ fun x _ ↦
      ((div_le_div_of_nonneg_right (hμ.le_one x) (hπ_pos x).le).trans_eq (one_div (π x))).trans
        (Finset.le_sup' (fun z ↦ (π z)⁻¹) (Finset.mem_univ x))
  calc tvDistVec (μ ᵥ* NormedSpace.exp (t • (P - 1))) π
      ≤ (Real.exp (-t / (relaxTime P) π) / 2) *
          Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun x ↦ μ x / π x) :=
        tvDistVec_vecMul_heatKernel_le_of_relaxTime hP hIrr hπ hstat hμ ht
    _ ≤ (Real.exp (-t / (relaxTime P) π) / 2) *
          Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun x ↦ (π x)⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsup_le) (by positivity)
    _ = C * Real.exp (-t / (relaxTime P) π) := by dsimp only [C]; ring

/-- For $\varepsilon > 0$, an irreducible CTMC attains TV distance $\le \varepsilon$ in finite time.
-/
theorem exists_ctmcMaxTvDist_le_of_isIrreducible {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    {ε : ℝ} (hε : 0 < ε) : ∃ t : ℝ, 0 ≤ t ∧ (P - 1).ctmcMaxTvDist π t ≤ ε := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp
    (tendsto_ctmcMaxTvDist_zero_of_isIrreducible hP hIrr hπ hstat)) ε hε
  exact ⟨max T 0, le_max_right T 0, by
    simpa [Real.dist_eq, abs_of_nonneg (ctmcMaxTvDist_nonneg (P - 1) π (max T 0))] using
      (hT (max T 0) (le_max_left T 0)).le⟩
/-- Threshold equivalence $t_{\mathrm{mix}}(\varepsilon) \le t \iff d(t) \le \varepsilon$
($\varepsilon > 0$, $t \ge 0$). -/
theorem ctmcMixingTime_le_iff_of_isIrreducible {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    (P - 1).ctmcMixingTime π ε ≤ t ↔ (P - 1).ctmcMaxTvDist π t ≤ ε :=
  ctmcMixingTime_le_iff (isMarkovGenerator_sub_one hP) (vecMul_sub_one_eq_zero hstat)
    (exists_ctmcMaxTvDist_le_of_isIrreducible hP hIrr hπ hstat hε) ht
/-- Attainment $d(t_{\mathrm{mix}}(\varepsilon)) \le \varepsilon$ for irreducible chains
($\varepsilon > 0$). -/
theorem ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) {ε : ℝ} (hε : 0 < ε) :
    (P - 1).ctmcMaxTvDist π ((P - 1).ctmcMixingTime π ε) ≤ ε :=
  ctmcMaxTvDist_ctmcMixingTime_le (exists_ctmcMaxTvDist_le_of_isIrreducible hP hIrr hπ hstat hε)
/-- Antitonicity of `ctmcMixingTime` on $(0, \infty)$ for irreducible continuous-time chains. -/
theorem ctmcMixingTime_antitone_of_isIrreducible {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) :
    (P - 1).ctmcMixingTime π ε₂ ≤ (P - 1).ctmcMixingTime π ε₁ :=
  (ctmcMixingTime_le_iff_of_isIrreducible hP hIrr hπ hstat (hε₁.trans_le h12)
    (ctmcMixingTime_nonneg _ _ _)).mpr
      ((ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible hP hIrr hπ hstat hε₁).trans h12)
end NonReversibleContraction


/-! ### 4. Relative entropy, relative varentropy, and cutoff -/


section RelEntropyAndVarentropy
variable {X : Type*} [Fintype X]

/-- Relative entropy $\mathrm{d}_{\mathrm{KL}}(\mu \| \pi) =
\sum_{x \in X} \mu(x) \log(\mu(x) / \pi(x))$. -/
noncomputable def relEntropyVec (μ π : X → ℝ) : ℝ := ∑ x : X, μ x * Real.log (μ x / π x)
lemma relEntropyVec_def (μ π : X → ℝ) :
    relEntropyVec μ π = ∑ x : X, μ x * Real.log (μ x / π x) := rfl

/-- Gibbs' inequality: $\mathrm{d}_{\mathrm{KL}}(\mu \| \pi) \ge 0$ when $\pi > 0$. -/
theorem relEntropyVec_nonneg {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x : X, 0 < π x) : 0 ≤ relEntropyVec μ π := by
  have hpt : ∀ x : X, μ x - π x ≤ μ x * Real.log (μ x / π x) := fun x ↦ by
    rcases (hμ.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [(hπ_pos x).le]
    · have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hπ_pos x) hpos)) hpos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at hmul
      have hinv : Real.log (π x / μ x) = -Real.log (μ x / π x) := by
        rw [Real.log_div (hπ_pos x).ne' hpos.ne', Real.log_div hpos.ne' (hπ_pos x).ne']; ring
      rw [hinv] at hmul; linarith
  have hsum : ∑ x : X, (μ x - π x) ≤ relEntropyVec μ π := Finset.sum_le_sum fun x _ ↦ hpt x
  rwa [Finset.sum_sub_distrib, hμ.sum_eq_one, hπ.sum_eq_one, sub_self] at hsum

/-- Relative varentropy $\mathscr{V}_{\mathrm{KL}}(\mu \| \pi) =
\sum_{x \in X} \mu(x)(\log(\mu(x) / \pi(x)) - \mathrm{d}_{\mathrm{KL}}(\mu \| \pi))^2$. -/
noncomputable def relVarentropyVec (μ π : X → ℝ) : ℝ :=
  ∑ x : X, μ x * (Real.log (μ x / π x) - relEntropyVec μ π) ^ 2
lemma relVarentropyVec_def (μ π : X → ℝ) :
    relVarentropyVec μ π = ∑ x : X, μ x * (Real.log (μ x / π x) - relEntropyVec μ π) ^ 2 := rfl
lemma relVarentropyVec_nonneg {μ : X → ℝ} (hμ : IsProbDist μ) (π : X → ℝ) :
    0 ≤ relVarentropyVec μ π := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ.nonneg x) (sq_nonneg _)

/-- Bridge between `relVarentropyVec` and `InformationTheory.relVarentropy`. -/
theorem relVarentropyVec_eq_relVarentropy [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {μ π : X → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π) :
    relVarentropyVec μ π =
      InformationTheory.relVarentropy (probDistMeasure hμ) (probDistMeasure hπ) := by
  rw [InformationTheory.relVarentropy_def]
  have hfun : (fun x : X ↦ Real.log ((probDistMeasure hμ).real {x} /
      (probDistMeasure hπ).real {x})) = fun x ↦ Real.log (μ x / π x) := by
    ext x; rw [probDistMeasure_real_singleton, probDistMeasure_real_singleton]
  rw [hfun, variance_eq_integral (Measurable.of_discrete (α := X)).aemeasurable]
  have hmean : (probDistMeasure hμ)[fun x ↦ Real.log (μ x / π x)] = relEntropyVec μ π := by
    rw [integral_fintype Integrable.of_finite, relEntropyVec_def]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, probDistMeasure_real_singleton]
  rw [hmean, integral_fintype Integrable.of_finite, relVarentropyVec_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, probDistMeasure_real_singleton]

/-- Second-moment expansion: $\mathscr{V}_{\mathrm{KL}}(\mu \| \pi) =
\sum_x \mu(x) \log^2(\mu(x)/\pi(x)) - \mathrm{d}_{\mathrm{KL}}(\mu \| \pi)^2$. -/
theorem relVarentropyVec_eq_sub_sq {μ : X → ℝ} (hμ : IsProbDist μ) (π : X → ℝ) :
    relVarentropyVec μ π =
      (∑ x : X, μ x * (Real.log (μ x / π x)) ^ 2) - (relEntropyVec μ π) ^ 2 := by
  set H : ℝ := relEntropyVec μ π
  calc relVarentropyVec μ π
      = ∑ x : X, (μ x * (Real.log (μ x / π x)) ^ 2 -
          2 * H * (μ x * Real.log (μ x / π x)) + H ^ 2 * μ x) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ x : X, μ x * (Real.log (μ x / π x)) ^ 2) - 2 * H * H + H ^ 2 * 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hμ.sum_eq_one]; rfl
    _ = (∑ x : X, μ x * (Real.log (μ x / π x)) ^ 2) - H ^ 2 := by ring
end RelEntropyAndVarentropy



private lemma sSup_range_eq_sup' {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    sSup (Set.range f) = Finset.univ.sup' Finset.univ_nonempty f := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_antisymm
    (csSup_le ⟨_, ⟨x₀, rfl⟩⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ Finset.le_sup' f (Finset.mem_univ x))
    (Finset.sup'_le _ _ fun x _ ↦ le_csSup (Set.finite_range _).bddAbove ⟨x, rfl⟩)

section WorstCaseEntropyAndVarentropy
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Worst-case heat-kernel relative entropy $\mathrm{d}_{\mathrm{KL}}^\star(t) =
\max_{o \in X} \mathrm{d}_{\mathrm{KL}}(P_t(o, \cdot) \| \pi)$ ($0$ if $X$ is empty). -/
noncomputable def maxRelEntropy (P : Matrix X X ℝ) (π : X → ℝ) (t : ℝ) : ℝ :=
  sSup (Set.range fun o : X ↦ relEntropyVec ((heatKernel P) t o) π)
lemma maxRelEntropy_def (P : Matrix X X ℝ) (π : X → ℝ) (t : ℝ) :
    (maxRelEntropy P) π t = sSup (Set.range fun o : X ↦ relEntropyVec ((heatKernel P) t o) π) := rfl
theorem maxRelEntropy_eq_sup' [Nonempty X] (P : Matrix X X ℝ) (π : X → ℝ) (t : ℝ) :
    (maxRelEntropy P) π t =
      Finset.univ.sup' Finset.univ_nonempty fun o : X ↦ relEntropyVec ((heatKernel P) t o) π :=
  sSup_range_eq_sup' _
lemma relEntropyVec_le_maxRelEntropy (P : Matrix X X ℝ) (π : X → ℝ) (t : ℝ) (o : X) :
    relEntropyVec ((heatKernel P) t o) π ≤ (maxRelEntropy P) π t :=
  le_csSup (Set.finite_range _).bddAbove ⟨o, rfl⟩
lemma maxRelEntropy_le_iff [Nonempty X] (P : Matrix X X ℝ) (π : X → ℝ) (t c : ℝ) :
    (maxRelEntropy P) π t ≤ c ↔ ∀ o : X, relEntropyVec ((heatKernel P) t o) π ≤ c := by
  rw [maxRelEntropy_eq_sup']; simp
lemma maxRelEntropy_nonneg {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (maxRelEntropy P) π t :=
  Real.sSup_nonneg fun _ ⟨o, ho⟩ ↦
    ho ▸ relEntropyVec_nonneg (isProbDist_heatKernel_row hP ht o) hπ hπ_pos

/-- Worst-case heat-kernel relative varentropy $\mathscr{V}_{\mathrm{KL}}^\star(t) =
\max_{o \in X} \mathscr{V}_{\mathrm{KL}}(P_t(o, \cdot) \| \pi)$ ($0$ if $X$ is empty). -/
noncomputable def maxRelVarentropy (P : Matrix X X ℝ) (π : X → ℝ) (t : ℝ) : ℝ :=
  sSup (Set.range fun o : X ↦ relVarentropyVec ((heatKernel P) t o) π)
lemma maxRelVarentropy_def (P : Matrix X X ℝ) (π : X → ℝ) (t : ℝ) :
    (maxRelVarentropy P) π t =
      sSup (Set.range fun o : X ↦ relVarentropyVec ((heatKernel P) t o) π) := rfl
theorem maxRelVarentropy_eq_sup' [Nonempty X] (P : Matrix X X ℝ) (π : X → ℝ) (t : ℝ) :
    (maxRelVarentropy P) π t =
      Finset.univ.sup' Finset.univ_nonempty fun o : X ↦ relVarentropyVec ((heatKernel P) t o) π :=
  sSup_range_eq_sup' _
lemma relVarentropyVec_le_maxRelVarentropy (P : Matrix X X ℝ) (π : X → ℝ) (t : ℝ) (o : X) :
    relVarentropyVec ((heatKernel P) t o) π ≤ (maxRelVarentropy P) π t :=
  le_csSup (Set.finite_range _).bddAbove ⟨o, rfl⟩
lemma maxRelVarentropy_le_iff [Nonempty X] (P : Matrix X X ℝ) (π : X → ℝ) (t c : ℝ) :
    (maxRelVarentropy P) π t ≤ c ↔ ∀ o : X, relVarentropyVec ((heatKernel P) t o) π ≤ c := by
  rw [maxRelVarentropy_eq_sup']; simp
lemma maxRelVarentropy_nonneg {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (π : X → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (maxRelVarentropy P) π t :=
  Real.sSup_nonneg fun _ ⟨o, ho⟩ ↦
    ho ▸ relVarentropyVec_nonneg (isProbDist_heatKernel_row hP ht o) π
/-- Local-variance form of heat-kernel relative varentropy. -/
theorem relVarentropyVec_heatKernel_eq_sub_sq {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (π : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (o : X) :
    let f : X → ℝ := fun x ↦ Real.log ((heatKernel P) t o x / π x)
    relVarentropyVec ((heatKernel P) t o) π =
      ((heatKernel P) t *ᵥ fun x ↦ (f x) ^ 2) o - (((heatKernel P) t *ᵥ f) o) ^ 2 := by
  intro f; rw [relVarentropyVec_eq_sub_sq (isProbDist_heatKernel_row hP ht o) π]; rfl
end WorstCaseEntropyAndVarentropy

section Cutoff

/-- **Ratio cutoff** (`def:cutoff`): $t_{\mathrm{mix}}^{(n)}(1 - \varepsilon) /
t_{\mathrm{mix}}^{(n)}(\varepsilon) \to 1$ as $n \to \infty$ for every $\varepsilon \in (0, 1)$. -/
def HasRatioCutoff {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (P : ∀ n, Matrix (X n) (X n) ℝ) (π : ∀ n, X n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 - ε) /
      (P n - 1).ctmcMixingTime (π n) ε) atTop (𝓝 1)
lemma hasRatioCutoff_def {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (P : ∀ n, Matrix (X n) (X n) ℝ) (π : ∀ n, X n → ℝ) :
    HasRatioCutoff P π =
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 - ε) /
          (P n - 1).ctmcMixingTime (π n) ε) atTop (𝓝 1)) := rfl
@[simp, grind =] lemma hasRatioCutoff_iff {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ} :
    HasRatioCutoff P π ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 - ε) /
          (P n - 1).ctmcMixingTime (π n) ε) atTop (𝓝 1) := Iff.rfl

/-- For irreducible chains, `HasRatioCutoff` follows from the limit on $\varepsilon \in (0, 1/2)$.
-/
theorem hasRatioCutoff_of_forall_lt_half {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Tendsto (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 - ε) /
        (P n - 1).ctmcMixingTime (π n) ε) atTop (𝓝 1)) : HasRatioCutoff P π := by
  intro ε hε0 hε1
  rcases lt_trichotomy ε (1 / 2) with hlt | rfl | hgt
  · exact h ε hε0 hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(h (1 / 4) (by norm_num) (by norm_num)).eventually
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have hpos34 : 0 < (P n - 1).ctmcMixingTime (π n) (1 - 1 / 4) := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (ctmcMixingTime_nonneg _ _ _), zero_div] at hn
      exact lt_irrefl 0 hn
    have hpos12 : 0 < (P n - 1).ctmcMixingTime (π n) (1 / 2) :=
      hpos34.trans_le (ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
        (by norm_num) (by norm_num))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self hpos12.ne']
  · have hinv := (h (1 - ε) (by linarith) (by linarith)).inv₀ one_ne_zero
    rw [inv_one] at hinv; exact hinv.congr fun n ↦ by rw [inv_div, sub_sub_cancel]

private lemma ctmcMaxTvDist_ctmcMixingTime_eq_of_pos {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < (P - 1).ctmcMixingTime π ε) :
    (P - 1).ctmcMaxTvDist π ((P - 1).ctmcMixingTime π ε) = ε := by
  refine le_antisymm (ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible hP hIrr hπ hstat hε) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((continuous_ctmcMaxTvDist (P - 1) π).continuousAt (x := (P - 1).ctmcMixingTime π ε))
    (ε - (P - 1).ctmcMaxTvDist π ((P - 1).ctmcMixingTime π ε)) (sub_pos.mpr hlt)
  let t : ℝ := max 0 ((P - 1).ctmcMixingTime π ε - δ / 2)
  have ht_lt : t < (P - 1).ctmcMixingTime π ε := max_lt hpos (by linarith)
  have h1 := hball (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
    linarith [le_max_right (0 : ℝ) ((P - 1).ctmcMixingTime π ε - δ / 2)])
  rw [Real.dist_eq, abs_lt] at h1
  linarith [ctmcMixingTime_le_of_ctmcMaxTvDist_le (le_max_left (0 : ℝ)
    ((P - 1).ctmcMixingTime π ε - δ / 2)) (by linarith : (P - 1).ctmcMaxTvDist π t ≤ ε)]

private lemma log_two_le_mixingTime_quarter_sub {X : Type*} [Fintype X] [DecidableEq X]
    {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ}
    (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    (hpos : 0 < (P - 1).ctmcMixingTime π (3 / 4)) :
    Real.log 2 ≤ (P - 1).ctmcMixingTime π (1 / 4) - (P - 1).ctmcMixingTime π (3 / 4) := by
  have : Nonempty X := hπ.nonempty
  set s : ℝ := (P - 1).ctmcMixingTime π (3 / 4)
  set t : ℝ := (P - 1).ctmcMixingTime π (1 / 4)
  have hδ_nn : 0 ≤ t - s := sub_nonneg.mpr (ctmcMixingTime_antitone_of_isIrreducible hP hIrr hπ
    hstat (by norm_num) (by norm_num))
  have hds := ctmcMaxTvDist_ctmcMixingTime_eq_of_pos hP hIrr hπ hstat (by norm_num) hpos
  rw [ctmcMaxTvDist_eq_sup'] at hds
  obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun x : X ↦ tvDistVec (NormedSpace.exp (s • (P - 1)) x) π)
  have ho_eq : tvDistVec ((heatKernel P) s o) π = 3 / 4 := by rw [heatKernel_def, ← ho, hds]
  have hdep : ∀ i : X, departureRate (P - 1) i ≤ 1 := fun i ↦ by
    rw [(isMarkovGenerator_sub_one hP).departureRate_eq_neg_diag i, Matrix.sub_apply,
      Matrix.one_apply_eq]; linarith [hP.nonneg i i]
  have hrow (r : ℝ) : (heatKernel P) r o = Pi.single o (1 : ℝ) ᵥ* (heatKernel P) r := by
    ext y; simp [vecMul, dotProduct, Pi.single_apply]
  have hstep : (heatKernel P) s o ᵥ* (heatKernel P) (t - s) = (heatKernel P) t o := by
    rw [hrow s, vecMul_vecMul, ← heatKernel_add, add_sub_cancel, ← hrow t]
  have hnojump : tvDistVec ((heatKernel P) t o) ((heatKernel P) s o) ≤ 1 - Real.exp (-(t - s)) := by
    rw [← hstep]
    have h := tvDistVec_vecMul_exp_smul_self_le (isMarkovGenerator_sub_one hP) zero_le_one hdep
      hδ_nn (isProbDist_heatKernel_row hP hpos.le o)
    rwa [one_mul] at h
  have hdt : tvDistVec ((heatKernel P) t o) π ≤ 1 / 4 := by
    rw [hrow t]
    exact (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (P - 1) π t (isProbDist_pi_single o)).trans
      (ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible hP hIrr hπ hstat (by norm_num))
  have htri := tvDistVec_triangle ((heatKernel P) s o) ((heatKernel P) t o) π
  rw [ho_eq, tvDistVec_comm ((heatKernel P) s o) ((heatKernel P) t o)] at htri
  have hlog := Real.log_le_log (Real.exp_pos (-(t - s))) (show Real.exp (-(t - s)) ≤ 1 / 2 by
    linarith)
  rw [Real.log_exp, one_div, Real.log_inv] at hlog; linarith

/-- Bridge from Salez's ratio cutoff (`HasRatioCutoff`) to continuous-time total-variation
cutoff (`ProbabilityTheory.HasContCutoff`) at scale $t_{\mathrm{mix}}(1/4)$. -/
theorem hasContCutoff_of_hasRatioCutoff {X : ℕ → Type*} [∀ n, Fintype (X n)]
    [∀ n, DecidableEq (X n)] {P : ∀ n, Matrix (X n) (X n) ℝ} {π : ∀ n, X n → ℝ}
    (hP : ∀ n, IsStochasticMatrix (P n)) (hIrr : ∀ n, (P n).IsIrreducible)
    (hπ : ∀ n, IsProbDist (π n)) (hstat : ∀ n, IsStationaryMeasure (P n) (π n))
    (hcut : HasRatioCutoff P π) :
    HasContCutoff (fun n t ↦ (P n - 1).ctmcMaxTvDist (π n) t)
      (fun n ↦ (P n - 1).ctmcMixingTime (π n) (1 / 4)) := by
  let tmix : ℕ → ℝ → ℝ := fun n ε ↦ (P n - 1).ctmcMixingTime (π n) ε
  have hq : Tendsto (fun n ↦ tmix n (3 / 4) / tmix n (1 / 4)) atTop (𝓝 1) := by
    simpa only [tmix, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
      hcut (1 / 4) (by norm_num) (by norm_num)
  have ht_top : Tendsto (fun n ↦ tmix n (1 / 4)) atTop atTop := by
    rw [tendsto_atTop]; intro M
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1sub : Tendsto (fun n ↦ 1 - tmix n (3 / 4) / tmix n (1 / 4)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hq
    filter_upwards [(hq.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (h1sub.eventually (Iio_mem_nhds (div_pos hlog2 hM'_pos)))] with n ⟨hn_pos, hn_lt⟩
    have h34_pos : 0 < tmix n (3 / 4) := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (ctmcMixingTime_nonneg _ _ _), zero_div] at hn_pos
      exact lt_irrefl 0 hn_pos
    have h14_pos : 0 < tmix n (1 / 4) :=
      h34_pos.trans_le (ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
        (by norm_num) (by norm_num))
    have hdiv : Real.log 2 / tmix n (1 / 4) < Real.log 2 / M' := calc
      Real.log 2 / tmix n (1 / 4)
          ≤ (tmix n (1 / 4) - tmix n (3 / 4)) / tmix n (1 / 4) :=
            div_le_div_of_nonneg_right
              (log_two_le_mixingTime_quarter_sub (hP n) (hIrr n) (hπ n) (hstat n) h34_pos)
              h14_pos.le
      _ = 1 - tmix n (3 / 4) / tmix n (1 / 4) := by rw [sub_div, div_self h14_pos.ne']
      _ < Real.log 2 / M' := hn_lt
    rw [div_lt_div_iff₀ h14_pos hM'_pos] at hdiv
    exact (le_max_left M 1).trans (lt_of_mul_lt_mul_left hdiv hlog2.le).le
  refine hasContCutoff_of_window_ratio_tendsto_zero (t_mix := tmix)
    (fun n t ht ↦ ⟨ctmcMaxTvDist_nonneg _ _ _,
      ctmcMaxTvDist_le_one (isMarkovGenerator_sub_one (hP n)) (hπ n) ht⟩)
    (fun n ε ↦ ctmcMixingTime_nonneg _ _ _)
    (fun n ε t hε0 _ ht ↦
      (ctmcMixingTime_le_iff_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n) hε0 ht).symm)
    ht_top fun ε hε0 hε_le ↦ ?_
  have hrat : Tendsto (fun n ↦ tmix n (1 - ε) / tmix n ε) atTop (𝓝 1) :=
    hcut ε hε0 (hε_le.trans_lt (by norm_num))
  have h14_div_eps : Tendsto (fun n ↦ tmix n (1 / 4) / tmix n ε) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrat tendsto_const_nhds ?_ ?_
    · filter_upwards [ht_top.eventually (eventually_gt_atTop 0)] with n htn
      have hle := ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
        hε0 hε_le
      have h1e := ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
        (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ 1 - ε)
      exact div_le_div_of_nonneg_right h1e (htn.le.trans hle)
    · filter_upwards [ht_top.eventually (eventually_gt_atTop 0)] with n htn
      have hle := ctmcMixingTime_antitone_of_isIrreducible (hP n) (hIrr n) (hπ n) (hstat n)
        hε0 hε_le
      exact (div_le_one (htn.trans_le hle)).mpr hle
  have heps_div_14 : Tendsto (fun n ↦ tmix n ε / tmix n (1 / 4)) atTop (𝓝 1) := by
    have hinv := h14_div_eps.inv₀ one_ne_zero; rw [inv_one] at hinv
    exact hinv.congr fun n ↦ inv_div _ _
  have h1e_div_14 : Tendsto (fun n ↦ tmix n (1 - ε) / tmix n (1 / 4)) atTop (𝓝 1) := by
    have hmul := hrat.mul heps_div_14; rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [ht_top.eventually (eventually_gt_atTop 0)] with n htn
    exact div_mul_div_cancel₀ (htn.trans_le (ctmcMixingTime_antitone_of_isIrreducible
      (hP n) (hIrr n) (hπ n) (hstat n) hε0 hε_le)).ne'
  have hsub := heps_div_14.sub h1e_div_14; rw [sub_self] at hsub
  exact hsub.congr fun n ↦ (sub_div _ _ _).symm

end Cutoff


end Papers.arxiv_2102_05597
