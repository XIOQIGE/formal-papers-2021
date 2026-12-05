module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.BallCovering.BasisConstants
public import TauCeti.Analysis.Normed.Module.Bases.Dual.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Schauder-Basis Constants, Canonical Dual Evaluation, and Tail Norms

Formalization of Section 2.1 (`\subsection{Basics on Schauder bases}`) of Chen, Kania, and Ruan,
*Quantifying shrinking and boundedly complete bases* (`arXiv:2104.06497v1`):

* Schauder-basis constants `basisConstant b` (`K = sup_n ‖P_n‖`), canonical evaluation
  `evalDualSpan b : X →L[ℝ] StrongDual ℝ (coordSpan b)` with `‖x‖ / K ≤ ‖j x‖ ≤ ‖x‖`,
  `K(b^*) ≤ K(b)`, and the canonical isomorphism
  `evalDualCoordSpanEquiv b : X ≃L[ℝ] coordSpan b.dualBasis`.
* Tail dual norms `tailDualNorm b f n`, Singer's distance formula `‖f‖_n = d(f, [x_i^* : i < n])`,
  convergence `‖f‖_n → d(f, V)`, and the shrinking criterion `b.IsShrinking ↔ ∀ f, ‖f‖_n → 0`.
* Sign-multiplier characterization `K_u = sup_{|θ_n| = 1} ‖M_θ‖` for
  `UnconditionalSchauderBasis.unconditionalConstant` and the bounds `1 ≤ K ≤ K_u` and `‖P_A‖ ≤ K_u`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06497

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

/-! ### Schauder-Basis Constants, Canonical Map `j : X → V*`, and Tail Norms -/

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The basis constant `K = sup_n ‖P_n‖` of a real Schauder basis `b`, defined as the real
coercion of `b.nnnormProjBound`. -/
def basisConstant (b : SchauderBasis ℝ X) : ℝ := (b.nnNormProjBound : ℝ)

/-- Definitional unfolding of `basisConstant`. -/
theorem basisConstant_def (b : SchauderBasis ℝ X) :
    basisConstant b = (b.nnNormProjBound : ℝ) := by rfl

/-- `basisConstant b` equals the supremum `⨆ n : ℕ, ‖b.proj n‖` of initial projection norms. -/
theorem basisConstant_eq_iSup (b : SchauderBasis ℝ X) :
    basisConstant b = ⨆ n : ℕ, ‖b.proj n‖ := by
  rw [basisConstant_def]
  exact NNReal.coe_iSup fun n ↦ ‖b.proj n‖₊

/-- The norm-closed linear span `V = [x_n^* : n ∈ ℕ]` of the coordinate functionals of `b`. -/
abbrev coordSpan (b : SchauderBasis ℝ X) : Submodule ℝ (StrongDual ℝ X) :=
  (Submodule.span ℝ (Set.range b.coord)).topologicalClosure

/-- Definitional unfolding of `coordSpan`. -/
theorem coordSpan_def (b : SchauderBasis ℝ X) :
    coordSpan b = (Submodule.span ℝ (Set.range b.coord)).topologicalClosure := rfl

/-- Expansion of `f ∘ P_n` as a finite linear combination of coordinate functionals. -/
theorem dual_proj_eq_sum (b : SchauderBasis ℝ X) (f : StrongDual ℝ X) (n : ℕ) :
    f.comp (b.proj n) = ∑ i ∈ Finset.range n, f (b i) • b.coord i :=
  b.comp_proj_eq_sum f n

/-- The canonical continuous linear map `j : X →L[ℝ] StrongDual ℝ (coordSpan b)` sending `x : X`
to pointwise evaluation `f ↦ (f : StrongDual ℝ X) x` on `coordSpan b`. -/
def evalDualSpan (b : SchauderBasis ℝ X) : X →L[ℝ] StrongDual ℝ (coordSpan b) :=
  (ContinuousLinearMap.precomp ℝ (coordSpan b).subtypeL).comp
    (NormedSpace.inclusionInDoubleDual ℝ X)

/-- Pointwise evaluation formula for `evalDualSpan`. -/
@[simp]
theorem evalDualSpan_apply (b : SchauderBasis ℝ X) (x : X) (f : coordSpan b) :
    evalDualSpan b x f = (f : StrongDual ℝ X) x := by rfl

/-- Upper norm bound `‖j x‖ ≤ ‖x‖` for the canonical evaluation map `evalDualSpan b`. -/
theorem norm_evalDualSpan_le (b : SchauderBasis ℝ X) (x : X) : ‖evalDualSpan b x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun f ↦ ?_
  calc ‖evalDualSpan b x f‖ = ‖(f : StrongDual ℝ X) x‖ := rfl
    _ ≤ ‖(f : StrongDual ℝ X)‖ * ‖x‖ := (f : StrongDual ℝ X).le_opNorm x
    _ = ‖x‖ * ‖f‖ := by rw [Submodule.norm_coe, mul_comm]

/-- The closed tail subspace `[x_i : i ≥ n]` spanned by basis vectors of index at least `n`. -/
def tailSpan (b : SchauderBasis ℝ X) (n : ℕ) : Submodule ℝ X :=
  (Submodule.span ℝ (b '' {i : ℕ | n ≤ i})).topologicalClosure

/-- Definitional unfolding of `tailSpan`. -/
theorem tailSpan_def (b : SchauderBasis ℝ X) (n : ℕ) :
    tailSpan b n = (Submodule.span ℝ (b '' {i : ℕ | n ≤ i})).topologicalClosure := by rfl

/-- The finite-dimensional prefix span `[x_i^* : i < n]` of the first `n` coordinate functionals. -/
def coordPrefixSpan (b : SchauderBasis ℝ X) (n : ℕ) : Submodule ℝ (StrongDual ℝ X) :=
  Submodule.span ℝ (b.coord '' (Finset.range n : Set ℕ))

/-- Definitional unfolding of `coordPrefixSpan`. -/
theorem coordPrefixSpan_def (b : SchauderBasis ℝ X) (n : ℕ) :
    coordPrefixSpan b n = Submodule.span ℝ (b.coord '' (Finset.range n : Set ℕ)) := by rfl

/-- The tail norm `‖f‖_n = ‖f|_{[x_i : i ≥ n]}‖` of `f` restricted to `tailSpan b n`. -/
def tailDualNorm (b : SchauderBasis ℝ X) (f : StrongDual ℝ X) (n : ℕ) : ℝ :=
  ‖f.comp (tailSpan b n).subtypeL‖

/-- Definitional unfolding of `tailDualNorm`. -/
theorem tailDualNorm_def (b : SchauderBasis ℝ X) (f : StrongDual ℝ X) (n : ℕ) :
    tailDualNorm b f n = ‖f.comp (tailSpan b n).subtypeL‖ := by rfl

/-- Nonnegativity of `tailDualNorm`. -/
theorem tailDualNorm_nonneg (b : SchauderBasis ℝ X) (f : StrongDual ℝ X) (n : ℕ) :
    0 ≤ tailDualNorm b f n := norm_nonneg _

/-- Every tail dual norm `tailDualNorm b f n` is bounded above by `‖f‖`. -/
theorem tailDualNorm_le_norm (b : SchauderBasis ℝ X) (f : StrongDual ℝ X) (n : ℕ) :
    tailDualNorm b f n ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun y ↦ ?_
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.norm_coe]
    using f.le_opNorm (y : X)

private lemma tailSpan_anti (b : SchauderBasis ℝ X) : Antitone (tailSpan b) := fun _ _ hmn ↦
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono fun _ hi ↦ hmn.trans hi))

/-- For any `f : StrongDual ℝ X`, the sequence `n ↦ tailDualNorm b f n` is antitone. -/
theorem tailDualNorm_antitone (b : SchauderBasis ℝ X) (f : StrongDual ℝ X) :
    Antitone (tailDualNorm b f) := by
  intro m n hmn
  refine ContinuousLinearMap.opNorm_le_bound _ (tailDualNorm_nonneg b f m) fun y ↦ ?_
  have hy : (y : X) ∈ tailSpan b m := tailSpan_anti b hmn y.2
  calc ‖(f.comp (tailSpan b n).subtypeL) y‖
      = ‖(f.comp (tailSpan b m).subtypeL) ⟨(y : X), hy⟩‖ := rfl
    _ ≤ tailDualNorm b f m * ‖(⟨(y : X), hy⟩ : tailSpan b m)‖ :=
        (f.comp (tailSpan b m).subtypeL).le_opNorm _
    _ = tailDualNorm b f m * ‖y‖ := rfl

/-- For every `x : X` and `n : ℕ`, the projection remainder `x - b.proj n x` belongs to
`tailSpan b n`. -/
theorem sub_proj_mem_tailSpan (b : SchauderBasis ℝ X) (x : X) (n : ℕ) :
    x - b.proj n x ∈ tailSpan b n := by
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    ((b.tendsto_proj x).sub_const (b.proj n x)) ?_
  filter_upwards [eventually_ge_atTop n] with m _
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
  have hunion : Finset.range m = Finset.range n ∪ Finset.Ico n m := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdiff : b.proj m x - b.proj n x = ∑ i ∈ Finset.Ico n m, b.coord i x • b i := by
    simp only [SchauderBasis.proj_apply, hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [SetLike.mem_coe, hdiff]
  exact Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_Ico.mp hi).1, rfl⟩))

private lemma apply_eq_zero_of_mem_coordPrefixSpan_of_mem_tailSpan (b : SchauderBasis ℝ X)
    {n : ℕ} {g : StrongDual ℝ X} (hg : g ∈ coordPrefixSpan b n) {y : X}
    (hy : y ∈ tailSpan b n) : g y = 0 := by
  have hle : tailSpan b n ≤ LinearMap.ker g.toLinearMap := by
    refine closure_minimal (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)) g.isClosed_ker
    rintro _ ⟨j, hj, rfl⟩
    have hnj : n ≤ j := hj
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    induction hg using Submodule.span_induction with
    | mem _ hh =>
      rcases hh with ⟨i, hi, rfl⟩
      have hij : i ≠ j := by rw [Finset.mem_coe, Finset.mem_range] at hi; omega
      simp [b.ortho, hij]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul _ _ _ ih₁ => simp [ih₁]
  exact hle hy

/-- **Singer's Tail-Norm Distance Formula**: for every `f : StrongDual ℝ X` and `n : ℕ`, the
restriction norm `tailDualNorm b f n` equals the distance from `f` to `coordPrefixSpan b n`. -/
theorem tailDualNorm_eq_infDist (b : SchauderBasis ℝ X) (f : StrongDual ℝ X) (n : ℕ) :
    tailDualNorm b f n = Metric.infDist f (coordPrefixSpan b n : Set (StrongDual ℝ X)) := by
  have hne : (coordPrefixSpan b n : Set (StrongDual ℝ X)).Nonempty :=
    ⟨0, (coordPrefixSpan b n).zero_mem⟩
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist hne]
    intro g hg
    have hcomp : f.comp (tailSpan b n).subtypeL = (f - g).comp (tailSpan b n).subtypeL := by
      ext y
      have hgy : g (y : X) = 0 := apply_eq_zero_of_mem_coordPrefixSpan_of_mem_tailSpan b hg y.2
      simp [hgy]
    calc tailDualNorm b f n = tailDualNorm b (f - g) n := by
          rw [tailDualNorm_def, hcomp, tailDualNorm_def]
      _ ≤ ‖f - g‖ := tailDualNorm_le_norm b (f - g) n
      _ = dist f g := (dist_eq_norm f g).symm
  · obtain ⟨h, hh_ext, hh_norm⟩ :=
      exists_extension_norm_eq (tailSpan b n) (f.comp (tailSpan b n).subtypeL)
    let g : StrongDual ℝ X := f - h
    have hg_eq : g = g.comp (b.proj n) := by
      ext x
      have hx_mem : x - b.proj n x ∈ tailSpan b n := sub_proj_mem_tailSpan b x n
      have hhx : h (x - b.proj n x) = f (x - b.proj n x) := hh_ext ⟨x - b.proj n x, hx_mem⟩
      have hgx : g (x - b.proj n x) = 0 := by
        change f (x - b.proj n x) - h (x - b.proj n x) = 0
        rw [hhx, sub_self]
      exact sub_eq_zero.mp (by simpa only [map_sub, ContinuousLinearMap.comp_apply] using hgx)
    have hg_mem : g ∈ coordPrefixSpan b n := by
      rw [hg_eq, b.comp_proj_eq_sum]
      exact Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    calc Metric.infDist f (coordPrefixSpan b n : Set (StrongDual ℝ X))
        ≤ dist f g := Metric.infDist_le_dist_of_mem hg_mem
      _ = ‖h‖ := by rw [dist_eq_norm]; simp [g]
      _ = tailDualNorm b f n := hh_norm

private lemma coordPrefixSpan_mono (b : SchauderBasis ℝ X) : Monotone (coordPrefixSpan b) :=
  fun _ _ hmn ↦ Submodule.span_mono (Set.image_mono fun _ hi ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hi ⊢; omega)

private lemma exists_mem_coordPrefixSpan_of_mem_span_coord (b : SchauderBasis ℝ X)
    {h : StrongDual ℝ X} (hh : h ∈ Submodule.span ℝ (Set.range b.coord)) :
    ∃ N : ℕ, h ∈ coordPrefixSpan b N := by
  induction hh using Submodule.span_induction with
  | mem _ hg =>
    rcases hg with ⟨i, rfl⟩
    exact ⟨i + 1, Submodule.subset_span
      ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩⟩
  | zero => exact ⟨0, (coordPrefixSpan b 0).zero_mem⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, hN₁⟩; rcases ih₂ with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, Submodule.add_mem _
      (coordPrefixSpan_mono b (le_max_left N₁ N₂) hN₁)
      (coordPrefixSpan_mono b (le_max_right N₁ N₂) hN₂)⟩
  | smul c _ _ ih₁ =>
    rcases ih₁ with ⟨N₁, hN₁⟩
    exact ⟨N₁, Submodule.smul_mem _ c hN₁⟩

/-- As `n → ∞`, the tail dual norm `tailDualNorm b f n` converges to the distance from `f` to the
closed coordinate span `coordSpan b`. -/
theorem tendsto_tailDualNorm_infDist_coordSpan (b : SchauderBasis ℝ X) (f : StrongDual ℝ X) :
    Tendsto (tailDualNorm b f) atTop
      (𝓝 (Metric.infDist f (coordSpan b : Set (StrongDual ℝ X)))) := by
  set d : ℝ := Metric.infDist f (coordSpan b : Set (StrongDual ℝ X))
  have hV_ne : (coordSpan b : Set (StrongDual ℝ X)).Nonempty := ⟨0, (coordSpan b).zero_mem⟩
  have hsub (n : ℕ) : (coordPrefixSpan b n : Set (StrongDual ℝ X)) ⊆ coordSpan b := by
    change coordPrefixSpan b n ≤ coordSpan b
    refine (Submodule.span_mono ?_).trans (Submodule.le_topologicalClosure _)
    rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  have hd_le (n : ℕ) : d ≤ tailDualNorm b f n := by
    rw [tailDualNorm_eq_infDist]
    exact Metric.infDist_le_infDist_of_subset (hsub n) ⟨0, (coordPrefixSpan b n).zero_mem⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hgV, hfg⟩ := (Metric.infDist_lt_iff hV_ne).mp (lt_add_of_pos_right d (half_pos hε))
  obtain ⟨h, hh_span, hgh⟩ := Metric.mem_closure_iff.mp hgV (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_mem_coordPrefixSpan_of_mem_span_coord b hh_span
  refine ⟨N, fun n hn ↦ ?_⟩
  have hup : tailDualNorm b f n < d + ε := by
    calc tailDualNorm b f n
        = Metric.infDist f (coordPrefixSpan b n : Set (StrongDual ℝ X)) :=
          tailDualNorm_eq_infDist b f n
      _ ≤ dist f h := Metric.infDist_le_dist_of_mem (coordPrefixSpan_mono b hn hN)
      _ ≤ dist f g + dist g h := dist_triangle f g h
      _ < (d + ε / 2) + ε / 2 := add_lt_add hfg hgh
      _ = d + ε := by ring
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hd_le n))]
  linarith

/-- A Schauder basis `b` is shrinking if and only if `tailDualNorm b f n → 0` as `n → ∞` for every
`f : StrongDual ℝ X`. -/
theorem isShrinking_iff_tendsto_tailDualNorm (b : SchauderBasis ℝ X) :
    b.IsShrinking ↔ ∀ f : StrongDual ℝ X, Tendsto (tailDualNorm b f) atTop (𝓝 0) := by
  have hV_ne : (coordSpan b : Set (StrongDual ℝ X)).Nonempty := ⟨0, (coordSpan b).zero_mem⟩
  have hV_closed : IsClosed (coordSpan b : Set (StrongDual ℝ X)) :=
    Submodule.isClosed_topologicalClosure _
  rw [b.isShrinking_iff, Submodule.eq_top_iff']
  refine forall_congr' fun f ↦ ⟨fun hf ↦ ?_, fun ht ↦ ?_⟩
  · have hd0 : Metric.infDist f (coordSpan b : Set (StrongDual ℝ X)) = 0 :=
      le_antisymm ((Metric.infDist_le_dist_of_mem hf).trans_eq (dist_self f)) Metric.infDist_nonneg
    simpa only [hd0] using tendsto_tailDualNorm_infDist_coordSpan b f
  · have hd0 : Metric.infDist f (coordSpan b : Set (StrongDual ℝ X)) = 0 :=
      tendsto_nhds_unique (tendsto_tailDualNorm_infDist_coordSpan b f) ht
    have hcl : f ∈ closure (coordSpan b : Set (StrongDual ℝ X)) :=
      Metric.mem_closure_iff.mpr fun ε hε ↦ by
        obtain ⟨g, hg, hfg⟩ := (Metric.infDist_lt_iff hV_ne).mp (hd0 ▸ hε)
        exact ⟨g, hg, hfg⟩
    rwa [hV_closed.closure_eq] at hcl

end Normed

section Complete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every initial projection `b.proj n` has operator norm at most `basisConstant b`. -/
theorem norm_proj_le_basisConstant (b : SchauderBasis ℝ X) (n : ℕ) :
    ‖b.proj n‖ ≤ basisConstant b :=
  b.norm_proj_le_nnNormProjBound n

/-- The basis constant of a Schauder basis of a Banach space is at least `1`. -/
theorem one_le_basisConstant (b : SchauderBasis ℝ X) : 1 ≤ basisConstant b := by
  have hb0 : 0 < ‖b 0‖ := norm_pos_iff.mpr (b.ne_zero 0)
  have hp1 : b.proj 1 (b 0) = b 0 := by simp [b.proj_apply_basis_mem]
  have hle : ‖b 0‖ ≤ ‖b.proj 1‖ * ‖b 0‖ := by simpa only [hp1] using (b.proj 1).le_opNorm (b 0)
  exact ((le_mul_iff_one_le_left hb0).mp hle).trans (norm_proj_le_basisConstant b 1)

/-- The basis constant of a Schauder basis of a Banach space is strictly positive. -/
theorem basisConstant_pos (b : SchauderBasis ℝ X) : 0 < basisConstant b :=
  zero_lt_one.trans_le (one_le_basisConstant b)

/-- The dual basic sequence `b.dualBasis` has basis constant at most `basisConstant b`. -/
theorem dualBasis_basisConstant_le (b : SchauderBasis ℝ X) :
    basisConstant b.dualBasis ≤ basisConstant b := by
  rw [basisConstant_def, basisConstant_def, NNReal.coe_le_coe]
  refine ciSup_le fun n ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (b.norm_dualBasis_proj_le n).trans (b.norm_proj_le_nnNormProjBound n)

/-- Lower norm bound `‖x‖ / K ≤ ‖j x‖` for the canonical evaluation map `evalDualSpan b`. -/
theorem div_basisConstant_mul_norm_le_evalDualSpan (b : SchauderBasis ℝ X) (x : X) :
    ‖x‖ / basisConstant b ≤ ‖evalDualSpan b x‖ := by
  have hK : 0 < basisConstant b := basisConstant_pos b
  rw [div_le_iff₀ hK]
  have hproj (n : ℕ) : ‖b.proj n x‖ ≤ ‖evalDualSpan b x‖ * basisConstant b := by
    refine NormedSpace.norm_le_dual_bound ℝ (b.proj n x) (by positivity) fun f ↦ ?_
    have hf_mem : f.comp (b.proj n) ∈ coordSpan b := by
      rw [b.comp_proj_eq_sum]
      exact Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
    let g : coordSpan b := ⟨f.comp (b.proj n), hf_mem⟩
    have hg_norm : ‖g‖ ≤ ‖f‖ * basisConstant b :=
      (f.opNorm_comp_le (b.proj n)).trans
        (mul_le_mul_of_nonneg_left (norm_proj_le_basisConstant b n) (norm_nonneg f))
    calc ‖f (b.proj n x)‖ = ‖evalDualSpan b x g‖ := rfl
      _ ≤ ‖evalDualSpan b x‖ * ‖g‖ := (evalDualSpan b x).le_opNorm g
      _ ≤ ‖evalDualSpan b x‖ * (‖f‖ * basisConstant b) :=
          mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)
      _ = ‖evalDualSpan b x‖ * basisConstant b * ‖f‖ := by ring
  exact le_of_tendsto' (b.tendsto_proj x).norm hproj

/-- Under `evalDualSpan b`, the `n`-th basis vector `b n` maps to the `n`-th coordinate
functional of `b.dualBasis`. -/
theorem evalDualSpan_basis_eq_dualBasis_coord (b : SchauderBasis ℝ X) (n : ℕ) :
    evalDualSpan b (b n) = b.dualBasis.coord n := by
  ext f
  simp

/-- Every image `evalDualSpan b x` belongs to the closed span `W = coordSpan b.dualBasis` of the
biorthogonal functionals of `b.dualBasis`. -/
theorem evalDualSpan_mem_dualCoordSpan (b : SchauderBasis ℝ X) (x : X) :
    evalDualSpan b x ∈ coordSpan b.dualBasis := by
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (((evalDualSpan b).continuous.tendsto x).comp (b.tendsto_proj x)) ?_
  refine Eventually.of_forall fun n ↦ ?_
  change evalDualSpan b (b.proj n x) ∈ coordSpan b.dualBasis
  rw [SchauderBasis.proj_apply, map_sum]
  refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i _ ↦ ?_)
  rw [map_smul, evalDualSpan_basis_eq_dualBasis_coord b i]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

/-- The canonical continuous linear isomorphism `X ≃L[ℝ] coordSpan b.dualBasis` (`X ≃ W`, where
`W = [j x_n : n ∈ ℕ]`) induced by `evalDualSpan b`. -/
def evalDualCoordSpanEquiv (b : SchauderBasis ℝ X) : X ≃L[ℝ] coordSpan b.dualBasis := by
  let J : X →L[ℝ] coordSpan b.dualBasis :=
    (evalDualSpan b).codRestrict (coordSpan b.dualBasis) (evalDualSpan_mem_dualCoordSpan b)
  have hK : 0 < basisConstant b := basisConstant_pos b
  have hbound (x : X) : ‖x‖ ≤ basisConstant b * ‖evalDualSpan b x‖ := by
    have h1 := (div_le_iff₀ hK).mp (div_basisConstant_mul_norm_le_evalDualSpan b x)
    linarith
  have hanti : AntilipschitzWith (Real.toNNReal (basisConstant b)) (evalDualSpan b) := by
    refine ContinuousLinearMap.antilipschitz_of_bound (evalDualSpan b) fun x ↦ ?_
    rw [Real.coe_toNNReal _ hK.le]
    exact hbound x
  have hclosed_range : IsClosed (Set.range (evalDualSpan b)) :=
    (hanti.isUniformInducing (evalDualSpan b).uniformContinuous).isComplete_range.isClosed
  have hsub_range : coordSpan b.dualBasis ≤ LinearMap.range (evalDualSpan b).toLinearMap := by
    refine closure_minimal (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)) hclosed_range
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, evalDualSpan_basis_eq_dualBasis_coord b i⟩
  have hJ_inj : Function.Injective J := fun _ _ hxy ↦ hanti.injective (congrArg Subtype.val hxy)
  have hJ_surj : Function.Surjective J := fun w ↦ by
    obtain ⟨x, hx⟩ := hsub_range w.2; exact ⟨x, Subtype.ext hx⟩
  let e_lin : X ≃ₗ[ℝ] coordSpan b.dualBasis :=
    LinearEquiv.ofBijective J.toLinearMap ⟨hJ_inj, hJ_surj⟩
  let J_inv : coordSpan b.dualBasis →L[ℝ] X :=
    e_lin.symm.toLinearMap.mkContinuous (basisConstant b) fun w ↦ by
      have hw : evalDualSpan b (e_lin.symm w) = (w : StrongDual ℝ (coordSpan b)) :=
        congrArg Subtype.val (e_lin.apply_symm_apply w)
      rw [LinearEquiv.coe_coe]
      simpa only [hw, Submodule.norm_coe] using hbound (e_lin.symm w)
  exact ContinuousLinearEquiv.equivOfInverse J J_inv e_lin.left_inv e_lin.right_inv

/-- Coercion of `evalDualCoordSpanEquiv b x` agrees with `evalDualSpan b x`. -/
@[simp]
theorem coe_evalDualCoordSpanEquiv_apply (b : SchauderBasis ℝ X) (x : X) :
    (evalDualCoordSpanEquiv b x : StrongDual ℝ (coordSpan b)) = evalDualSpan b x := by
  rfl

/-- The canonical isomorphism `evalDualCoordSpanEquiv b` is contractive (`‖j‖ ≤ 1`). -/
theorem norm_evalDualCoordSpanEquiv_le (b : SchauderBasis ℝ X) :
    ‖(evalDualCoordSpanEquiv b : X →L[ℝ] coordSpan b.dualBasis)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; exact norm_evalDualSpan_le b x

/-- The inverse of `evalDualCoordSpanEquiv b` has operator norm at most `basisConstant b`. -/
theorem norm_evalDualCoordSpanEquiv_symm_le (b : SchauderBasis ℝ X) :
    ‖((evalDualCoordSpanEquiv b).symm : coordSpan b.dualBasis →L[ℝ] X)‖ ≤ basisConstant b := by
  have hK : 0 < basisConstant b := basisConstant_pos b
  refine ContinuousLinearMap.opNorm_le_bound _ hK.le fun w ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe]
  set x : X := (evalDualCoordSpanEquiv b).symm w
  have hx : evalDualCoordSpanEquiv b x = w := (evalDualCoordSpanEquiv b).apply_symm_apply w
  have h1 := (div_le_iff₀ hK).mp (div_basisConstant_mul_norm_le_evalDualSpan b x)
  have hnorm : ‖evalDualSpan b x‖ = ‖w‖ := by
    rw [← coe_evalDualCoordSpanEquiv_apply b x, hx, Submodule.norm_coe]
  rw [hnorm, mul_comm] at h1; exact h1

end Complete

/-! ### Unconditional Constant Bridge -/

section UnconditionalConstant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma hypercube_weights_sum_eq_one {N : ℕ} (t : Fin N → ℝ) :
    (∑ ε : Fin N → Bool,
      ∏ j : Fin N, (if ε j then (1 + t j) / 2 else (1 - t j) / 2)) = 1 := by
  let g : Fin N → Bool → ℝ := fun j s ↦ if s then (1 + t j) / 2 else (1 - t j) / 2
  change (∑ ε : Fin N → Bool, ∏ j : Fin N, g j (ε j)) = 1
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [g, ↓reduceIte, Bool.false_eq_true]; ring

private lemma hypercube_weights_signed_sum {N : ℕ} (t : Fin N → ℝ) (i : Fin N) :
    (∑ ε : Fin N → Bool,
      (∏ j : Fin N, (if ε j then (1 + t j) / 2 else (1 - t j) / 2)) *
        (if ε i then (1 : ℝ) else -1)) = t i := by
  classical
  let g : Fin N → Bool → ℝ := fun j s ↦
    (if s then (1 + t j) / 2 else (1 - t j) / 2) *
      if j = i then (if s then 1 else -1) else 1
  have hterm (ε : Fin N → Bool) :
      (∏ j : Fin N, g j (ε j)) =
        (∏ j : Fin N, (if ε j then (1 + t j) / 2 else (1 - t j) / 2)) *
          (if ε i then (1 : ℝ) else -1) := by
    rw [Finset.prod_mul_distrib]; congr 1; simp
  simp_rw [← hterm, ← Fintype.prod_sum]
  have hsum (j : Fin N) : (∑ s : Bool, g j s) = if j = i then t i else 1 := by
    rw [Fintype.sum_bool]
    by_cases hji : j = i
    · subst hji; simp [g]; ring
    · simp [g, hji]; ring
  simp_rw [hsum]
  simp

/-- The unconditional constant `b.unconditionalConstant` equals the supremum of `‖b.multiplier θ‖`
over all sign sequences `θ ∈ ℓ^∞(ℕ, ℝ)` with `|θ n| = 1` for every `n`. -/
theorem unconditionalConstant_eq_sSup_sign (b : UnconditionalSchauderBasis ℕ ℝ X) :
    b.unconditionalConstant =
      sSup { r : ℝ | ∃ θ : lp (fun _ : ℕ ↦ ℝ) ∞,
        (∀ n, |(θ : ℕ → ℝ) n| = 1) ∧ r = ‖b.multiplier θ‖ } := by
  classical
  rw [← b.norm_multiplier_eq_unconditionalConstant]
  set S : Set ℝ :=
    { r : ℝ | ∃ θ : lp (fun _ : ℕ ↦ ℝ) ∞, (∀ n, |(θ : ℕ → ℝ) n| = 1) ∧ r = ‖b.multiplier θ‖ }
  set K : ℝ := sSup S
  have h1_mem : ‖b.multiplier 1‖ ∈ S := ⟨1, fun n ↦ by simp [lp.infty_coeFn_one], rfl⟩
  have hS_upper : ∀ r ∈ S, r ≤ ‖b.multiplier‖ := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ_norm : ‖θ‖ ≤ 1 :=
      lp.norm_le_of_forall_le zero_le_one fun n ↦ by rw [Real.norm_eq_abs, hθ n]
    calc ‖b.multiplier θ‖ ≤ ‖b.multiplier‖ * ‖θ‖ := b.multiplier.le_opNorm θ
      _ ≤ ‖b.multiplier‖ * 1 := mul_le_mul_of_nonneg_left hθ_norm (norm_nonneg _)
      _ = ‖b.multiplier‖ := mul_one _
  have hSbdd : BddAbove S := ⟨‖b.multiplier‖, hS_upper⟩
  have hK_nonneg : 0 ≤ K := (norm_nonneg (b.multiplier 1)).trans (le_csSup hSbdd h1_mem)
  refine (le_antisymm (csSup_le ⟨‖b.multiplier 1‖, h1_mem⟩ hS_upper) ?_).symm
  have hunit (θ : lp (fun _ : ℕ ↦ ℝ) ∞) (hθ1 : ‖θ‖ ≤ 1) : ‖b.multiplier θ‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK_nonneg fun x ↦ ?_
    have hθ_coord (n : ℕ) : -1 ≤ θ n ∧ θ n ≤ 1 :=
      abs_le.mp (by
        simpa only [Real.norm_eq_abs] using
          (lp.norm_apply_le_norm ENNReal.top_ne_zero θ n).trans hθ1)
    have hpart (N : ℕ) :
        ‖∑ i ∈ Finset.range N, θ i • b.coord i x • b i‖ ≤
          K * ‖b.toSchauderBasis.proj N x‖ := by
      let t : Fin N → ℝ := fun j ↦ θ j.1
      let w : (Fin N → Bool) → ℝ := fun ε ↦
        ∏ j : Fin N, if ε j then (1 + t j) / 2 else (1 - t j) / 2
      have hw_nonneg (ε : Fin N → Bool) : 0 ≤ w ε := by
        refine Finset.prod_nonneg fun j _ ↦ ?_
        have hj := hθ_coord j.1
        cases hε : ε j <;> simp only [↓reduceIte, Bool.false_eq_true, t] <;> linarith
      let σ : (Fin N → Bool) → lp (fun _ : ℕ ↦ ℝ) ∞ := fun ε ↦
        ⟨fun n ↦ if h : n < N then (if ε ⟨n, h⟩ then 1 else -1) else 1,
          memℓp_infty ⟨1, by
            rintro _ ⟨n, rfl⟩
            by_cases hn : n < N
            · cases hε : ε ⟨n, hn⟩ <;> simp [hn, hε]
            · simp [hn]⟩⟩
      have hσ_abs (ε : Fin N → Bool) (n : ℕ) : |(σ ε : ℕ → ℝ) n| = 1 := by
        change |if h : n < N then (if ε ⟨n, h⟩ then (1 : ℝ) else -1) else 1| = 1
        by_cases hn : n < N
        · cases hε : ε ⟨n, hn⟩ <;> simp [hn, hε]
        · simp [hn]
      have hσ_norm (ε : Fin N → Bool) : ‖b.multiplier (σ ε)‖ ≤ K :=
        le_csSup hSbdd ⟨σ ε, hσ_abs ε, rfl⟩
      have hid : (∑ i ∈ Finset.range N, θ i • b.coord i x • b i) =
          ∑ ε : Fin N → Bool, w ε • b.multiplier (σ ε) (b.toSchauderBasis.proj N x) := by
        have hmult (ε : Fin N → Bool) :
            b.multiplier (σ ε) (b.toSchauderBasis.proj N x) =
              ∑ i ∈ Finset.range N, σ ε i • (b.coord i x • b i) := by
          rw [UnconditionalSchauderBasis.toSchauderBasis_proj, GeneralSchauderBasis.proj_apply,
            map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, b.multiplier_apply_basis, smul_comm]
        simp_rw [hmult, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.mp hi
        have hcoef : (∑ ε : Fin N → Bool, w ε * σ ε i) = θ i := by
          have hσi (ε : Fin N → Bool) : σ ε i = if ε ⟨i, hiN⟩ then 1 else -1 := by
            change (if h : i < N then (if ε ⟨i, h⟩ then (1 : ℝ) else -1) else 1) = _
            simp only [hiN, ↓reduceDIte]
          simp_rw [hσi]
          exact hypercube_weights_signed_sum t ⟨i, hiN⟩
        let v : X := b.coord i x • b i
        change θ i • v = ∑ ε : Fin N → Bool, w ε • (σ ε i • v)
        simp_rw [smul_smul]
        rw [← Finset.sum_smul, hcoef]
      rw [hid]
      calc ‖∑ ε : Fin N → Bool, w ε • b.multiplier (σ ε) (b.toSchauderBasis.proj N x)‖
          ≤ ∑ ε : Fin N → Bool, ‖w ε • b.multiplier (σ ε) (b.toSchauderBasis.proj N x)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ε : Fin N → Bool, w ε * (K * ‖b.toSchauderBasis.proj N x‖) := by
            refine Finset.sum_le_sum fun ε _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg ε)]
            exact mul_le_mul_of_nonneg_left
              (((b.multiplier (σ ε)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hσ_norm ε) (norm_nonneg _)))
              (hw_nonneg ε)
        _ = (∑ ε : Fin N → Bool, w ε) * (K * ‖b.toSchauderBasis.proj N x‖) :=
            (Finset.sum_mul ..).symm
        _ = K * ‖b.toSchauderBasis.proj N x‖ := by
            rw [hypercube_weights_sum_eq_one t, one_mul]
    exact le_of_tendsto_of_tendsto (b.hasSum_multiplier θ x).tendsto_sum_nat.norm
      ((b.toSchauderBasis.tendsto_proj x).norm.const_mul K)
      (Eventually.of_forall hpart)
  refine ContinuousLinearMap.opNorm_le_bound _ hK_nonneg fun θ ↦ ?_
  rcases eq_or_ne θ 0 with rfl | hθ0
  · simp
  · have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
    let θ' : lp (fun _ : ℕ ↦ ℝ) ∞ := (‖θ‖)⁻¹ • θ
    have hθ'1 : ‖θ'‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ_pos),
        inv_mul_cancel₀ hθ_pos.ne']
    have hscale : θ = ‖θ‖ • θ' := by simp [θ', smul_smul, mul_inv_cancel₀ hθ_pos.ne']
    calc ‖b.multiplier θ‖ = ‖θ‖ * ‖b.multiplier θ'‖ := by
          nth_rw 1 [hscale]
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
      _ ≤ ‖θ‖ * K := mul_le_mul_of_nonneg_left (hunit θ' hθ'1) hθ_pos.le
      _ = K * ‖θ‖ := mul_comm _ _

/-- Pointwise multiplier norm bound `‖b.multiplier θ x‖ ≤ K_u ‖θ‖ ‖x‖`. -/
theorem norm_multiplier_apply_le_unconditionalConstant
    (b : UnconditionalSchauderBasis ℕ ℝ X) (θ : lp (fun _ : ℕ ↦ ℝ) ∞) (x : X) :
    ‖b.multiplier θ x‖ ≤ b.unconditionalConstant * ‖θ‖ * ‖x‖ :=
  ((b.multiplier θ).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (b.norm_multiplier_le_unconditionalConstant θ) (norm_nonneg x))

/-- Every finite coordinate projection `b.proj A` has operator norm at most
`b.unconditionalConstant`. -/
theorem norm_proj_le_unconditionalConstant
    (b : UnconditionalSchauderBasis ℕ ℝ X) (A : Finset ℕ) :
    ‖b.proj A‖ ≤ b.unconditionalConstant :=
  b.norm_proj_le_unconditionalConstant A

/-- The classical basis constant `basisConstant b.toSchauderBasis` is at most
`b.unconditionalConstant`. -/
theorem basisConstant_le_unconditionalConstant (b : UnconditionalSchauderBasis ℕ ℝ X) :
    basisConstant b.toSchauderBasis ≤ b.unconditionalConstant := by
  rw [basisConstant_eq_iSup]
  refine ciSup_le fun n ↦ ?_
  rw [UnconditionalSchauderBasis.toSchauderBasis_proj]
  exact norm_proj_le_unconditionalConstant b (Finset.range n)

/-- The unconditional constant `b.unconditionalConstant` is at least `1`. -/
theorem one_le_unconditionalConstant (b : UnconditionalSchauderBasis ℕ ℝ X) :
    1 ≤ b.unconditionalConstant :=
  b.one_le_unconditionalConstant

/-- The unconditional constant `b.unconditionalConstant` is strictly positive. -/
theorem unconditionalConstant_pos (b : UnconditionalSchauderBasis ℕ ℝ X) :
    0 < b.unconditionalConstant :=
  zero_lt_one.trans_le (one_le_unconditionalConstant b)

end UnconditionalConstant

end Papers.arxiv_2104_06497
