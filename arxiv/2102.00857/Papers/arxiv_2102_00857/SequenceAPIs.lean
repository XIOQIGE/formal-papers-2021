module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00857.Defs

import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Basic APIs for Weak Sequences, `supEvalOn`, `ca`, `cesaroMean`, and `cca`

Provides closure, boundedness, translation, and scaling lemmas for weak and weak* sequences,
`WeaklyCompactUnitBallFamily`, `supEvalOn`, `ca`, `cesaroMean`, and `cca`.

## Source correspondence

- `main.tex:155`: `WeaklyCompactUnitBallFamily`.
- `main.tex:190-195`: `ca`, `cesaroMean`, `cca`.
- `main.tex:213-217`: `supEvalOn`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

section WeakConvergenceAPIs

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝕜}

private lemma sum_smul_norm_lt_of_weights {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Finset ℕ} {w : ℕ → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) {v : ℕ → E} {ε : ℝ} (hv : ∀ i ∈ s, ‖v i‖ < ε) :
    ‖∑ i ∈ s, (w i : 𝕜) • v i‖ < ε := by
  have hle : ‖∑ i ∈ s, (w i : 𝕜) • v i‖ ≤ ∑ i ∈ s, w i * ‖v i‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hw0 i hi)]
  have hmax : ∃ j ∈ s, 0 < w j := by
    by_contra h
    push Not at h
    have hz : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦
      le_antisymm (h i hi) (hw0 i hi)
    linarith
  obtain ⟨j, hj, hwj⟩ := hmax
  have hlt : ∑ i ∈ s, w i * ‖v i‖ < ∑ i ∈ s, w i * ε := by
    refine Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hv i hi).le (hw0 i hi))
      ⟨j, hj, mul_lt_mul_of_pos_left (hv j hj) hwj⟩
  calc
    ‖∑ i ∈ s, (w i : 𝕜) • v i‖ ≤ ∑ i ∈ s, w i * ‖v i‖ := hle
    _ < ∑ i ∈ s, w i * ε := hlt
    _ = ε := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The constant zero sequence is weakly null. -/
theorem isWeakNull_zero : IsWeakNull 𝕜 (fun _ : ℕ ↦ (0 : X)) := by
  rw [isWeakNull_iff_forall_eval]
  intro f
  simp

/-- Weak nullity passes to subsequences. -/
theorem IsWeakNull.subseq {x y : ℕ → X} (hx : IsWeakNull 𝕜 x) (hxy : Subseq x y) :
    IsWeakNull 𝕜 y := by
  rw [subseq_iff] at hxy
  rw [isWeakNull_def] at hx ⊢
  rcases hxy with ⟨φ, hφ, rfl⟩
  exact hx.comp hφ.tendsto_atTop

/-- Bounded linear maps preserve weak nullity. -/
theorem IsWeakNull.map_clm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) {x : ℕ → X} (hx : IsWeakNull 𝕜 x) : IsWeakNull 𝕜 (T ∘ x) := by
  rw [isWeakNull_iff_forall_eval] at hx ⊢
  intro g
  simpa [Function.comp_apply] using hx (g.comp T)

/-- Convex block subsequences of weakly null sequences remain weakly null. -/
theorem IsWeakNull.convexBlockSubseq {x y : ℕ → X} (hx : IsWeakNull 𝕜 x)
    (hxy : ConvexBlockSubseq 𝕜 x y) : IsWeakNull 𝕜 y := by
  rw [isWeakNull_iff_forall_eval] at hx ⊢
  rw [convexBlockSubseq_iff] at hxy
  intro f
  rcases hxy with ⟨k, w, _, hk_strict, hw0, hw1, hy⟩
  have hfx := hx f
  rw [Metric.tendsto_atTop] at hfx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hfx ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hk_ge : N ≤ k n := le_trans hn (hk_strict.id_le n)
  rw [hy n, dist_zero_right, map_sum]
  simp_rw [map_smul]
  exact sum_smul_norm_lt_of_weights (hw0 n) (hw1 n) fun i hi ↦
    by simpa [dist_zero_right] using hN i (le_trans hk_ge (Finset.mem_Ico.mp hi).1)

/-- Convex block subsequences of weak* convergent sequences converge weak* to the same limit. -/
theorem IsWeakStarTendsto.convexBlockSubseq {f g : ℕ → StrongDual 𝕜 X} {f₀ : StrongDual 𝕜 X}
    (hf : IsWeakStarTendsto 𝕜 f f₀) (hfg : ConvexBlockSubseq 𝕜 f g) :
    IsWeakStarTendsto 𝕜 g f₀ := by
  rw [isWeakStarTendsto_iff_forall_eval] at hf ⊢
  rw [convexBlockSubseq_iff] at hfg
  intro x
  rcases hfg with ⟨k, w, _, hk_strict, hw0, hw1, hg⟩
  have hfx := hf x
  rw [Metric.tendsto_atTop] at hfx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hfx ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hk_ge : N ≤ k n := le_trans hn (hk_strict.id_le n)
  have hdiff : g n x - f₀ x =
      ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • (f i x - f₀ x) := by
    rw [hg n, sum_apply]
    simp_rw [smul_apply, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum, hw1 n, map_one, one_smul]
  rw [dist_eq_norm, hdiff]
  exact sum_smul_norm_lt_of_weights (hw0 n) (hw1 n) fun i hi ↦
    by simpa [dist_eq_norm] using hN i (le_trans hk_ge (Finset.mem_Ico.mp hi).1)

/-- The constant zero sequence is weak* null. -/
theorem isWeakStarNull_zero : IsWeakStarNull 𝕜 (fun _ : ℕ ↦ (0 : StrongDual 𝕜 X)) := by
  rw [isWeakStarNull_iff_forall_eval]
  intro _
  simp

/-- Weak* convergence passes to subsequences. -/
theorem IsWeakStarTendsto.subseq {f g : ℕ → StrongDual 𝕜 X} {f₀ : StrongDual 𝕜 X}
    (hf : IsWeakStarTendsto 𝕜 f f₀) (hfg : Subseq f g) : IsWeakStarTendsto 𝕜 g f₀ :=
  hf.convexBlockSubseq hfg.convexBlockSubseq

/-- Weak* nullity passes to subsequences. -/
theorem IsWeakStarNull.subseq {f g : ℕ → StrongDual 𝕜 X} (hf : IsWeakStarNull 𝕜 f)
    (hfg : Subseq f g) : IsWeakStarNull 𝕜 g := by
  rw [isWeakStarNull_def] at hf ⊢
  exact IsWeakStarTendsto.subseq hf hfg

/-- Weak* nullity passes to convex block subsequences. -/
theorem IsWeakStarNull.convexBlockSubseq {f g : ℕ → StrongDual 𝕜 X} (hf : IsWeakStarNull 𝕜 f)
    (hfg : ConvexBlockSubseq 𝕜 f g) : IsWeakStarNull 𝕜 g := by
  rw [isWeakStarNull_def] at hf ⊢
  exact IsWeakStarTendsto.convexBlockSubseq hf hfg

/-- Subtracting a weak* limit yields a weak* null sequence. -/
theorem IsWeakStarTendsto.sub_const {f : ℕ → StrongDual 𝕜 X} {f₀ : StrongDual 𝕜 X}
    (hf : IsWeakStarTendsto 𝕜 f f₀) : IsWeakStarNull 𝕜 (fun n ↦ f n - f₀) := by
  rw [isWeakStarTendsto_iff_forall_eval] at hf
  rw [isWeakStarNull_iff_forall_eval]
  intro x
  simpa using (hf x).sub_const (f₀ x)

/-- Scalar multiples of weak* null sequences are weak* null. -/
theorem IsWeakStarNull.smul {f : ℕ → StrongDual 𝕜 X} (hf : IsWeakStarNull 𝕜 f) (c : 𝕜) :
    IsWeakStarNull 𝕜 (fun n ↦ c • f n) := by
  rw [isWeakStarNull_iff_forall_eval] at hf ⊢
  intro x
  simpa using (hf x).const_smul c

/-- Every weak* convergent sequence is weak* Cauchy. -/
theorem IsWeakStarTendsto.isWeakStarCauchy {f : ℕ → StrongDual 𝕜 X} {f₀ : StrongDual 𝕜 X}
    (hf : IsWeakStarTendsto 𝕜 f f₀) : IsWeakStarCauchy 𝕜 f := by
  rw [isWeakStarTendsto_iff_forall_eval] at hf
  rw [isWeakStarCauchy_iff]
  exact fun x ↦ (hf x).cauchySeq

/-- The constant zero sequence is weak* Cauchy. -/
theorem isWeakStarCauchy_zero : IsWeakStarCauchy 𝕜 (fun _ : ℕ ↦ (0 : StrongDual 𝕜 X)) := by
  have h := isWeakStarNull_zero (𝕜 := 𝕜) (X := X)
  rw [isWeakStarNull_def] at h
  exact h.isWeakStarCauchy

/-- Subsequences of weak* Cauchy sequences remain weak* Cauchy. -/
theorem IsWeakStarCauchy.subseq {f g : ℕ → StrongDual 𝕜 X} (hf : IsWeakStarCauchy 𝕜 f)
    (hfg : Subseq f g) : IsWeakStarCauchy 𝕜 g := by
  rw [subseq_iff] at hfg
  rw [isWeakStarCauchy_iff] at hf ⊢
  rcases hfg with ⟨φ, hφ, rfl⟩
  exact fun x ↦ (hf x).comp_tendsto hφ.tendsto_atTop

/-- Convex block subsequences of weak* Cauchy sequences remain weak* Cauchy. -/
theorem IsWeakStarCauchy.convexBlockSubseq {f g : ℕ → StrongDual 𝕜 X}
    (hf : IsWeakStarCauchy 𝕜 f) (hfg : ConvexBlockSubseq 𝕜 f g) : IsWeakStarCauchy 𝕜 g := by
  rw [isWeakStarCauchy_iff] at hf ⊢
  rw [convexBlockSubseq_iff] at hfg
  intro x
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hf x) ε hε
  rcases hfg with ⟨k, w, _, hk_strict, hw0, hw1, hg⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hkm : N ≤ k m := le_trans hm (hk_strict.id_le m)
  have hkn : N ≤ k n := le_trans hn (hk_strict.id_le n)
  have hbound : ∀ j ∈ Finset.Ico (k n) (k (n + 1)), ‖g m x - f j x‖ < ε := by
    intro j hj
    have hj_ge : N ≤ j := le_trans hkn (Finset.mem_Ico.mp hj).1
    have hdiff : g m x - f j x =
        ∑ i ∈ Finset.Ico (k m) (k (m + 1)), (w m i : 𝕜) • (f i x - f j x) := by
      rw [hg m, sum_apply]
      simp_rw [smul_apply, smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum, hw1 m, map_one, one_smul]
    rw [hdiff]
    exact sum_smul_norm_lt_of_weights (hw0 m) (hw1 m) fun i hi ↦
      by simpa [dist_eq_norm] using hN i (le_trans hkm (Finset.mem_Ico.mp hi).1) j hj_ge
  have hdiff2 : g m x - g n x =
      ∑ j ∈ Finset.Ico (k n) (k (n + 1)), (w n j : 𝕜) • (g m x - f j x) := by
    rw [hg n, sum_apply]
    simp_rw [smul_apply, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum, hw1 n, map_one, one_smul]
  rw [dist_eq_norm, hdiff2]
  exact sum_smul_norm_lt_of_weights (hw0 n) (hw1 n) hbound

end WeakConvergenceAPIs

section SupEvalOn

open scoped Pointwise

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The singleton `{0}` belongs to `WeaklyCompactUnitBallFamily`. -/
theorem singleton_zero_mem_weaklyCompactUnitBallFamily (X : Type*)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    ({0} : Set X) ∈ WeaklyCompactUnitBallFamily 𝕜 X := by
  rw [mem_weaklyCompactUnitBallFamily_iff]
  refine ⟨by simp, ?_⟩
  simp

variable {𝕜} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `supEvalOn` is always nonnegative. -/
theorem supEvalOn_nonneg (f : StrongDual 𝕜 X) (K : Set X) : 0 ≤ supEvalOn 𝕜 f K := by
  rw [supEvalOn_def]
  exact Real.sSup_nonneg fun r ⟨x, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- `supEvalOn 𝕜 f {0} = 0`. -/
@[simp]
theorem supEvalOn_singleton_zero (f : StrongDual 𝕜 X) :
    supEvalOn 𝕜 f ({0} : Set X) = 0 := by
  simp [supEvalOn_def]

/-- `supEvalOn 𝕜 f K ≤ ‖f‖` whenever `K ⊆ closedBall 0 1`. -/
theorem supEvalOn_le_norm (f : StrongDual 𝕜 X) {K : Set X}
    (hK : K ⊆ Metric.closedBall (0 : X) 1) : supEvalOn 𝕜 f K ≤ ‖f‖ := by
  rw [supEvalOn_def]
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [norm_nonneg]
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (f.le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg f) (mem_closedBall_zero_iff.mp (hK hx)))

/-- Evaluation bound `‖f x‖ ≤ supEvalOn 𝕜 f K` for `x ∈ K ⊆ closedBall 0 1`. -/
theorem norm_apply_le_supEvalOn (f : StrongDual 𝕜 X) {K : Set X}
    (hK : K ⊆ Metric.closedBall (0 : X) 1) {x : X} (hx : x ∈ K) :
    ‖f x‖ ≤ supEvalOn 𝕜 f K := by
  rw [supEvalOn_def]
  refine le_csSup ⟨‖f‖, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (f.le_opNorm y).trans
    (mul_le_of_le_one_right (norm_nonneg f) (mem_closedBall_zero_iff.mp (hK hy)))

/-- Characterization of `supEvalOn 𝕜 f K ≤ M` for `K ⊆ closedBall 0 1` and `0 ≤ M`. -/
theorem supEvalOn_le_iff (f : StrongDual 𝕜 X) {K : Set X}
    (hK : K ⊆ Metric.closedBall (0 : X) 1) {M : ℝ} (hM : 0 ≤ M) :
    supEvalOn 𝕜 f K ≤ M ↔ ∀ x ∈ K, ‖f x‖ ≤ M := by
  refine ⟨fun h x hx ↦ (norm_apply_le_supEvalOn f hK hx).trans h, fun h ↦ ?_⟩
  rw [supEvalOn_def]
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using hM
  · exact csSup_le (hne.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx

/-- Subadditivity of `supEvalOn`. -/
theorem supEvalOn_add_le (f g : StrongDual 𝕜 X) {K : Set X}
    (hK : K ⊆ Metric.closedBall (0 : X) 1) :
    supEvalOn 𝕜 (f + g) K ≤ supEvalOn 𝕜 f K + supEvalOn 𝕜 g K := by
  rw [supEvalOn_le_iff _ hK (add_nonneg (supEvalOn_nonneg f K) (supEvalOn_nonneg g K))]
  intro x hx
  calc
    ‖(f + g) x‖ = ‖f x + g x‖ := rfl
    _ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ supEvalOn 𝕜 f K + supEvalOn 𝕜 g K :=
      add_le_add (norm_apply_le_supEvalOn f hK hx) (norm_apply_le_supEvalOn g hK hx)

/-- Scalar homogeneity of `supEvalOn`. -/
theorem supEvalOn_smul (c : 𝕜) (f : StrongDual 𝕜 X) (K : Set X) :
    supEvalOn 𝕜 (c • f) K = ‖c‖ * supEvalOn 𝕜 f K := by
  simp only [supEvalOn_def]
  have himg : (fun x ↦ ‖(c • f) x‖) '' K = ‖c‖ • ((fun x ↦ ‖f x‖) '' K) := by
    ext r
    simp only [mem_image, smul_apply, smul_eq_mul, norm_mul, Set.mem_smul_set]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨‖f x‖, ⟨x, hx, rfl⟩, h⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

end SupEvalOn

section CaProps

variable {X : Type*} [SeminormedAddCommGroup X]

private lemma ca_inner_nonneg (x : ℕ → X) (n : ℕ) :
    0 ≤ ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, ‖x p.1.1 - x p.2.1‖ :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

private lemma ca_range_bddBelow (x : ℕ → X) :
    BddBelow (Set.range fun n : ℕ ↦
      ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, ‖x p.1.1 - x p.2.1‖) :=
  ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ ca_inner_nonneg x n⟩

private lemma ca_inner_bddAbove {x : ℕ → X} {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) (n : ℕ) :
    BddAbove (Set.range fun p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l } ↦
      ‖x p.1.1 - x p.2.1‖) :=
  ⟨2 * M, fun _ ⟨p, hp⟩ ↦ hp ▸ (norm_sub_le _ _).trans (by linarith [hx p.1.1, hx p.2.1])⟩

/-- `ca x` is always nonnegative. -/
theorem ca_nonneg (x : ℕ → X) : 0 ≤ ca x := by
  rw [ca_def]
  exact Real.iInf_nonneg (ca_inner_nonneg x)

/-- Upper bound `ca x ≤ 2 * M` when `∀ n, ‖x n‖ ≤ M`. -/
theorem ca_le_two_mul {x : ℕ → X} {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) :
    ca x ≤ 2 * M := by
  rw [ca_def]
  refine (ciInf_le (ca_range_bddBelow x) 0).trans ?_
  have : Nonempty ({ k : ℕ // 0 ≤ k } × { l : ℕ // 0 ≤ l }) := ⟨⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩⟩⟩
  exact ciSup_le fun p ↦ (norm_sub_le _ _).trans (by linarith [hx p.1.1, hx p.2.1])

/-- Upper bound `ca x ≤ c` from a uniform tail bound. -/
theorem ca_le_of_forall_ge {x : ℕ → X} {c : ℝ}
    (h : ∃ n : ℕ, ∀ k l : ℕ, n ≤ k → n ≤ l → ‖x k - x l‖ ≤ c) : ca x ≤ c := by
  rw [ca_def]
  obtain ⟨n, hn⟩ := h
  refine (ciInf_le (ca_range_bddBelow x) n).trans ?_
  have : Nonempty ({ k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }) := ⟨⟨⟨n, le_rfl⟩, ⟨n, le_rfl⟩⟩⟩
  exact ciSup_le fun p ↦ hn p.1.1 p.2.1 p.1.2 p.2.2

/-- Extracting an upper-bound index from `ca x < c`. -/
theorem exists_norm_sub_lt_of_ca_lt {x : ℕ → X} {M c : ℝ} (hx : ∀ n, ‖x n‖ ≤ M)
    (hc : ca x < c) : ∃ n : ℕ, ∀ k l : ℕ, n ≤ k → n ≤ l → ‖x k - x l‖ < c := by
  rw [ca_def, ciInf_lt_iff (ca_range_bddBelow x)] at hc
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, fun k l hk hl ↦ ?_⟩
  exact (le_ciSup (ca_inner_bddAbove hx n) (⟨k, hk⟩, ⟨l, hl⟩)).trans_lt hn

/-- Extracting arbitrarily far pairs witnessing `c < ca x`. -/
theorem forall_exists_norm_sub_gt_of_lt_ca {x : ℕ → X} {c : ℝ} (hc : c < ca x) (n : ℕ) :
    ∃ k l : ℕ, n ≤ k ∧ n ≤ l ∧ c < ‖x k - x l‖ := by
  have h1 : c < ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, ‖x p.1.1 - x p.2.1‖ := by
    rw [ca_def] at hc
    exact hc.trans_le (ciInf_le (ca_range_bddBelow x) n)
  by_contra hnot
  push Not at hnot
  have hle :
      (⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, ‖x p.1.1 - x p.2.1‖) ≤ max c 0 := by
    have : Nonempty ({ k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }) := ⟨⟨⟨n, le_rfl⟩, ⟨n, le_rfl⟩⟩⟩
    exact ciSup_le fun p ↦ (hnot p.1.1 p.2.1 p.1.2 p.2.2).trans (le_max_left c 0)
  have h0c : 0 ≤ c := by simpa using hnot n n le_rfl le_rfl
  rw [max_eq_left h0c] at hle
  linarith

/-- `ca x = 0 ↔ CauchySeq x` for bounded sequences. -/
theorem ca_eq_zero_iff_cauchySeq {x : ℕ → X} (hx : ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M) :
    ca x = 0 ↔ CauchySeq x := by
  obtain ⟨M, hM⟩ := hx
  constructor
  · intro hca
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_norm_sub_lt_of_ca_lt hM (hca.symm ▸ hε)
    exact ⟨n, fun k hk l hl ↦ by simpa [dist_eq_norm] using hn k l hk hl⟩
  · intro hcauchy
    refine le_antisymm ?_ (ca_nonneg x)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hcauchy ε hε
    exact ca_le_of_forall_ge ⟨n, fun k l hk hl ↦
      (by simpa [dist_eq_norm] using (hn k hk l hl).le)⟩

/-- Subtracting a constant preserves `ca`. -/
theorem ca_sub_const (x : ℕ → X) (c : X) :
    ca (fun n ↦ x n - c) = ca x := by
  simp only [ca_def, sub_sub_sub_cancel_right]

/-- Scaling commutes with `ca` on normed spaces. -/
theorem ca_smul {𝕜 Y : Type*} [NormedField 𝕜] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (c : 𝕜) (x : ℕ → Y) : ca (fun n ↦ c • x n) = ‖c‖ * ca x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [ca_def]
  · simp only [ca_def, ← smul_sub, norm_smul]
    have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
    have hin (n : ℕ) : (⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
          ‖c‖ * ‖x p.1.1 - x p.2.1‖) =
        ‖c‖ * ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, ‖x p.1.1 - x p.2.1‖ := by
      have : Nonempty ({ k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }) := ⟨⟨⟨n, le_rfl⟩, ⟨n, le_rfl⟩⟩⟩
      by_cases hbdd : BddAbove (Set.range fun p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l } ↦
          ‖x p.1.1 - x p.2.1‖)
      · exact (Real.mul_iSup_of_nonneg hpos.le _).symm
      · have hbdd' : ¬ BddAbove (Set.range fun p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l } ↦
            ‖c‖ * ‖x p.1.1 - x p.2.1‖) := by
          intro ⟨B, hB⟩
          refine hbdd ⟨B / ‖c‖, fun r ⟨p, hp⟩ ↦ ?_⟩
          have hp' : ‖c‖ * ‖x p.1.1 - x p.2.1‖ ≤ B := hB ⟨p, rfl⟩
          rw [← hp]
          exact (le_div_iff₀ hpos).mpr (by linarith)
        rw [Real.iSup_of_not_bddAbove hbdd, Real.iSup_of_not_bddAbove hbdd', mul_zero]
    simp_rw [hin]
    exact (Real.mul_iInf_of_nonneg hpos.le _).symm

/-- `ca` is nonincreasing on subsequences of bounded sequences. -/
theorem ca_subseq_le {x y : ℕ → X} (hxy : Subseq x y) (hx : ∃ M : ℝ, ∀ n, ‖x n‖ ≤ M) :
    ca y ≤ ca x := by
  obtain ⟨M, hM⟩ := hx
  rw [subseq_iff] at hxy
  rcases hxy with ⟨φ, hφ, rfl⟩
  rw [ca_def, ca_def]
  refine le_ciInf fun n ↦ ?_
  have h1 : (⨅ m : ℕ, ⨆ p : { k : ℕ // m ≤ k } × { l : ℕ // m ≤ l },
      ‖x (φ p.1.1) - x (φ p.2.1)‖) ≤
      ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, ‖x (φ p.1.1) - x (φ p.2.1)‖ :=
    ciInf_le (ca_range_bddBelow (x ∘ φ)) n
  refine h1.trans ?_
  have : Nonempty ({ k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }) := ⟨⟨⟨n, le_rfl⟩, ⟨n, le_rfl⟩⟩⟩
  refine ciSup_le fun ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ ↦ ?_
  exact le_ciSup (ca_inner_bddAbove hM n)
    (⟨φ k, le_trans hk (hφ.id_le k)⟩, ⟨φ l, le_trans hl (hφ.id_le l)⟩)

end CaProps

section CesaroMeanProps

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*}

/-- Uniform norm bounds pass to Cesàro means. -/
theorem norm_cesaroMean_le [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (x : ℕ → X) {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) (n : ℕ) :
    ‖cesaroMean 𝕜 x n‖ ≤ M := by
  rw [cesaroMean_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  calc
    ((n : ℝ) + 1)⁻¹ * ‖∑ i ∈ Finset.range (n + 1), x i‖
      ≤ ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), ‖x i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ _i ∈ Finset.range (n + 1), M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hx i) (by positivity)
    _ = M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

/-- Subtracting a constant shifts Cesàro means by that constant. -/
theorem cesaroMean_sub_const [AddCommGroup X] [Module 𝕜 X] (x : ℕ → X) (c : X) (n : ℕ) :
    cesaroMean 𝕜 (fun i ↦ x i - c) n = cesaroMean 𝕜 x n - c := by
  rw [cesaroMean_apply, cesaroMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  have h1 : ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) * ((n + 1 : ℕ) : 𝕜) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast (Nat.succ_pos n).ne')
  rw [h1, one_smul]

/-- Scalar multiplication commutes with Cesàro means. -/
theorem cesaroMean_smul [AddCommGroup X] [Module 𝕜 X] (c : 𝕜) (x : ℕ → X) (n : ℕ) :
    cesaroMean 𝕜 (fun i ↦ c • x i) n = c • cesaroMean 𝕜 x n := by
  simp only [cesaroMean_apply, ← Finset.smul_sum, smul_comm c]

/-- Cesàro means of a weak* null sequence are weak* null. -/
theorem IsWeakStarNull.cesaroMean [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {f : ℕ → StrongDual 𝕜 X} (hf : IsWeakStarNull 𝕜 f) :
    IsWeakStarNull 𝕜 (cesaroMean 𝕜 f) := by
  rw [isWeakStarNull_iff_forall_eval] at hf ⊢
  intro x
  have hfx := hf x
  rw [Metric.tendsto_atTop] at hfx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hfx (ε / 2) (by linarith)
  let S : ℝ := ∑ i ∈ Finset.range N, ‖f i x‖
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans hn
  have hnM : M ≤ n := (le_max_right N M).trans hn
  have hsplit : ∑ i ∈ Finset.range (n + 1), f i x =
      (∑ i ∈ Finset.range N, f i x) + ∑ i ∈ Finset.Ico N (n + 1), f i x := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_consecutive _ (Nat.zero_le N) (Nat.le_succ_of_le hnN)]
  rw [dist_zero_right, cesaroMean_apply, smul_apply,
    sum_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    hsplit]
  have hnorm1 : ‖∑ i ∈ Finset.range N, f i x‖ ≤ S := norm_sum_le _ _
  have hnorm2 : ‖∑ i ∈ Finset.Ico N (n + 1), f i x‖ ≤ ((n + 1 - N : ℕ) : ℝ) * (ε / 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ Finset.Ico N (n + 1), ‖f i x‖
        ≤ ∑ _i ∈ Finset.Ico N (n + 1), (ε / 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact (by simpa [dist_zero_right] using (hN i (Finset.mem_Ico.mp hi).1).le)
      _ = ((n + 1 - N : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hterm1 : ((n : ℝ) + 1)⁻¹ * S < ε / 2 := by
    have hMn : 2 * S / ε < (n : ℝ) + 1 := hM.trans_le (by exact_mod_cast Nat.le_succ_of_le hnM)
    rw [inv_mul_lt_iff₀ hn1]
    have := (div_lt_iff₀ hε).mp hMn
    linarith
  have hterm2 : ((n : ℝ) + 1)⁻¹ * (((n + 1 - N : ℕ) : ℝ) * (ε / 2)) ≤ ε / 2 := by
    have hle : ((n + 1 - N : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.sub_le (n + 1) N
    calc
      ((n : ℝ) + 1)⁻¹ * (((n + 1 - N : ℕ) : ℝ) * (ε / 2))
        ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * (ε / 2)) := by gcongr
      _ = ε / 2 := by field_simp [hn1.ne']
  calc
    ((n : ℝ) + 1)⁻¹ * ‖(∑ i ∈ Finset.range N, f i x) + ∑ i ∈ Finset.Ico N (n + 1), f i x‖
      ≤ ((n : ℝ) + 1)⁻¹ * (S + ((n + 1 - N : ℕ) : ℝ) * (ε / 2)) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
    _ = ((n : ℝ) + 1)⁻¹ * S + ((n : ℝ) + 1)⁻¹ * (((n + 1 - N : ℕ) : ℝ) * (ε / 2)) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
    _ = ε := by ring

/-- Dyadic blocks of a sequence form a convex block subsequence expressed as differences of
dyadic Cesàro means. -/
theorem cesaroMean_convexBlockSubseq_dyadic [AddCommGroup X] [Module 𝕜 X] (x : ℕ → X) :
    let h : ℕ → X := fun n ↦
      if n = 0 then cesaroMean 𝕜 x 1
      else (2 : 𝕜) • cesaroMean 𝕜 x (2 ^ (n + 1) - 1) - cesaroMean 𝕜 x (2 ^ n - 1)
    ConvexBlockSubseq 𝕜 x h := by
  intro h
  rw [convexBlockSubseq_iff]
  let k : ℕ → ℕ := fun n ↦ if n = 0 then 0 else 2 ^ n
  have hk0 : k 0 = 0 := rfl
  have hk_strict : StrictMono k := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    cases n with
    | zero => simp [k]
    | succ m =>
      change 2 ^ (m + 1) < 2 ^ (m + 2)
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  let w : ℕ → ℕ → ℝ := fun n _ ↦ if n = 0 then (2 : ℝ)⁻¹ else ((2 : ℝ) ^ n)⁻¹
  refine ⟨k, w, hk0, hk_strict, fun n i _ ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · dsimp [w]; split_ifs <;> positivity
  · cases n with
    | zero =>
      simp [k, w, Nat.Ico_zero_eq_range]
    | succ m =>
      simp only [k, w, Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul]
      have hcard : 2 ^ (m + 2) - 2 ^ (m + 1) = 2 ^ (m + 1) := by
        rw [pow_succ, mul_two, Nat.add_sub_cancel]
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  · cases n with
    | zero =>
      simp only [h, k, w, ↓reduceIte, cesaroMean_apply, Nat.Ico_zero_eq_range]
      rw [← Finset.smul_sum]
      norm_num
    | succ m =>
      have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow2 : 1 ≤ 2 ^ (m + 2) := Nat.one_le_pow _ _ (by norm_num)
      have hsum_split : ∑ i ∈ Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2)), x i =
          (∑ i ∈ Finset.range (2 ^ (m + 2)), x i) - ∑ i ∈ Finset.range (2 ^ (m + 1)), x i := by
        have := Finset.sum_Ico_consecutive x (Nat.zero_le (2 ^ (m + 1)))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ (m + 1)))
        rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at this
        exact eq_sub_of_add_eq' this
      have hsum_lhs : ∑ i ∈ Finset.Ico (k (m + 1)) (k (m + 2)), (w (m + 1) i : 𝕜) • x i =
          ((((2 : ℝ) ^ (m + 1))⁻¹ : ℝ) : 𝕜) •
            ((∑ i ∈ Finset.range (2 ^ (m + 2)), x i) -
              ∑ i ∈ Finset.range (2 ^ (m + 1)), x i) := by
        simp only [k, w, Nat.succ_ne_zero, ↓reduceIte, ← Finset.smul_sum, hsum_split]
      rw [hsum_lhs]
      simp only [h, Nat.succ_ne_zero, ↓reduceIte, cesaroMean_apply,
        Nat.sub_add_cancel hpow, Nat.sub_add_cancel hpow2]
      rw [smul_sub, smul_smul]
      have hc1 : (2 : 𝕜) * ((((2 ^ (m + 2) - 1 : ℕ) : ℝ) + 1)⁻¹ : ℝ) =
          ((((2 : ℝ) ^ (m + 1))⁻¹ : ℝ) : 𝕜) := by
        rw [← RCLike.ofReal_ofNat, ← map_mul]
        congr 1
        rw [Nat.cast_sub hpow2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_add_cancel,
          pow_succ, mul_inv, mul_comm ((2 : ℝ) ^ (m + 1))⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (by norm_num), one_mul]
      have hc2 : ((((2 ^ (m + 1) - 1 : ℕ) : ℝ) + 1)⁻¹ : ℝ) =
          ((2 : ℝ) ^ (m + 1))⁻¹ := by
        rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_add_cancel]
      rw [hc1, hc2, ← smul_sub]

end CesaroMeanProps

section CcaProps

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `cca 𝕜 x` is always nonnegative. -/
theorem cca_nonneg (x : ℕ → X) : 0 ≤ cca 𝕜 x := by
  rw [cca_def]
  exact ca_nonneg _

/-- Upper bound `cca 𝕜 x ≤ 2 * M` when `∀ n, ‖x n‖ ≤ M`. -/
theorem cca_le_two_mul {x : ℕ → X} {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) :
    cca 𝕜 x ≤ 2 * M := by
  rw [cca_def]
  exact ca_le_two_mul (norm_cesaroMean_le x hx)

/-- Subtracting a constant preserves `cca`. -/
theorem cca_sub_const (x : ℕ → X) (c : X) :
    cca 𝕜 (fun n ↦ x n - c) = cca 𝕜 x := by
  rw [cca_def, cca_def]
  have h : cesaroMean 𝕜 (fun n ↦ x n - c) = fun n ↦ cesaroMean 𝕜 x n - c :=
    funext (cesaroMean_sub_const x c)
  rw [h]
  exact ca_sub_const _ c

/-- Scalar multiplication scales `cca`. -/
theorem cca_smul (c : 𝕜) (x : ℕ → X) :
    cca 𝕜 (fun n ↦ c • x n) = ‖c‖ * cca 𝕜 x := by
  rw [cca_def, cca_def]
  have h : cesaroMean 𝕜 (fun n ↦ c • x n) = fun n ↦ c • cesaroMean 𝕜 x n :=
    funext (cesaroMean_smul c x)
  rw [h]
  exact ca_smul c _

end CcaProps

end Papers.arxiv_2102_00857
