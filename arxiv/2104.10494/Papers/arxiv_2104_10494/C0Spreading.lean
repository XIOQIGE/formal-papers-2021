module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.BundleGraphEmbedding
public import Papers.arxiv_2104_10494.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2104_10494.AsymptoticTrees
import Papers.arxiv_2104_10494.GoodLpTrees

/-!
# $c_0$-Spreading Models and Good $\ell_\infty$-Trees (`arXiv:2104.10494v1`)

Formalizes Section 4.3 (Proposition 4.11 and Theorem 4.12) of Yoël Perreau, *On the embeddability
of countably branching bundle graphs into dual spaces* (`arXiv:2104.10494v1`):

1. **James distortion for $c_0$-spreading models** (Section 4.3, Proposition 4.11):
   `hasC0SpreadingBox_of_hasC0SpreadingModel` (proved strictly under standard Lean axioms).
2. **Asymptotic $\ell_\infty^n$, good $\ell_\infty$-trees, and bundle-graph embeddability from
   $c_0$-spreading models** (Section 4.3, Theorem 4.12):
   `inWeakAsymptoticStructureExact_ellInfty_of_hasC0SpreadingModel`,
   `hasAlmostIsometricGoodLpTrees_top_of_hasC0SpreadingModel`, and `theorem_4_12_c0SpreadingModel`.

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Section 4.3 (`L861–868`): Proposition 4.11 (`hasC0SpreadingBox_of_hasC0SpreadingModel`).
  - Section 4.3 (`L872–889`): Theorem 4.12
    (`inWeakAsymptoticStructureExact_ellInfty_of_hasC0SpreadingModel`,
    `hasAlmostIsometricGoodLpTrees_top_of_hasC0SpreadingModel`, `theorem_4_12_c0SpreadingModel`).

## Formalization notes

* Section 4.3 (`L885`): for $0$-indexed `ℕ`, the index map $\phi(s) = n + |s| + \sum s_i$ shifts
  by $n$ so that $n \le \phi(s|_1) < \cdots < \phi(s)$ holds for every maximal branch.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

universe u

open NormedSpace

/-! ### Section 4.3, Proposition 4.11 & Theorem 4.12: $c_0$-Spreading Models -/

section C0SpreadingModels

private theorem sum_half_pow_add_two_eq (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem areEquivTuples_mono_const {m : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup F] [Module ℝ F]
    {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) {x : Fin m → E} {e : Fin m → F}
    (h : AreEquivTuples C₁ x e) : AreEquivTuples C₂ x e := by
  obtain ⟨A, B, hA, hB, hAB, hbd⟩ := areEquivTuples_iff.mp h
  exact areEquivTuples_iff.mpr ⟨A, B, hA, hB, le_trans hAB hC, hbd⟩

private def finToFinsupp {k : ℕ} (a : Fin k → ℝ) : ℕ →₀ ℝ :=
  ∑ i : Fin k, Finsupp.single i.1 (a i)

private theorem norm_toLp_top_le {k : ℕ} {a : Fin k → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i : Fin k, |a i| ≤ r) : ‖WithLp.toLp ⊤ a‖ ≤ r := by
  rw [PiLp.norm_eq_ciSup]
  exact Real.iSup_le (fun i ↦ by simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs] using ha i) hr

private theorem norm_toLp_top_le_one_of_abs_le_one {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i : Fin k, |a i| ≤ 1) : ‖WithLp.toLp ⊤ a‖ ≤ 1 :=
  norm_toLp_top_le zero_le_one ha

private theorem abs_le_norm_toLp_top {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    |a i| ≤ ‖WithLp.toLp ⊤ a‖ := by
  have h := PiLp.norm_apply_le (WithLp.toLp ⊤ a) i
  simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs] using h

private theorem exists_abs_eq_norm_toLp_top {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) :
    ∃ i₀ : Fin k, |a i₀| = ‖WithLp.toLp ⊤ a‖ := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin k ↦ |a i|) hne
  refine ⟨i₀, le_antisymm (abs_le_norm_toLp_top a i₀) ?_⟩
  exact norm_toLp_top_le (abs_nonneg (a i₀)) fun i ↦ hi₀ i (Finset.mem_univ i)

private theorem spreading_mu_triangle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {y : ℕ → X} {μ : (ℕ →₀ ℝ) → ℝ}
    (hlim : ∀ (k : ℕ) (a : Fin k → ℝ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ idx : Fin k → ℕ, StrictMono idx → (∀ i : Fin k, N ≤ idx i) →
        |‖∑ i : Fin k, a i • y (idx i)‖ - μ (finToFinsupp a)| < ε)
    {k : ℕ} (a b : Fin k → ℝ) :
    μ (finToFinsupp (a + b)) ≤ μ (finToFinsupp a) + μ (finToFinsupp b) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := hlim k a (δ / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hlim k b (δ / 3) (by linarith)
  obtain ⟨N₃, hN₃⟩ := hlim k (a + b) (δ / 3) (by linarith)
  let N : ℕ := max N₁ (max N₂ N₃)
  let idx : Fin k → ℕ := fun i ↦ N + i.1
  have hidx_sm : StrictMono idx := fun i j hij ↦ by dsimp only [idx]; omega
  have h1 := hN₁ idx hidx_sm fun i ↦ le_trans (le_max_left _ _) (Nat.le_add_right N i.1)
  have h2 := hN₂ idx hidx_sm fun i ↦
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_right N i.1)
  have h3 := hN₃ idx hidx_sm fun i ↦
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_right N i.1)
  have hsum : (∑ i : Fin k, (a + b) i • y (idx i)) =
      (∑ i : Fin k, a i • y (idx i)) + ∑ i : Fin k, b i • y (idx i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ add_smul (a i) (b i) (y (idx i))
  have htri : ‖∑ i : Fin k, (a + b) i • y (idx i)‖ ≤
      ‖∑ i : Fin k, a i • y (idx i)‖ + ‖∑ i : Fin k, b i • y (idx i)‖ := by
    rw [hsum]; exact norm_add_le _ _
  have h1' := (abs_lt.mp h1).2
  have h2' := (abs_lt.mp h2).2
  have h3' := (abs_lt.mp h3).1
  linarith

private theorem spreading_mu_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {y : ℕ → X} {μ : (ℕ →₀ ℝ) → ℝ}
    (hlim : ∀ (k : ℕ) (a : Fin k → ℝ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ idx : Fin k → ℕ, StrictMono idx → (∀ i : Fin k, N ≤ idx i) →
        |‖∑ i : Fin k, a i • y (idx i)‖ - μ (finToFinsupp a)| < ε)
    {k : ℕ} (r : ℝ) (a : Fin k → ℝ) :
    μ (finToFinsupp (r • a)) = |r| * μ (finToFinsupp a) := by
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  rw [Real.dist_eq]
  have hδ1 : 0 < δ / 2 := half_pos hδ
  have hδ2 : 0 < δ / (2 * (|r| + 1)) := div_pos hδ (by positivity)
  obtain ⟨N₁, hN₁⟩ := hlim k (r • a) (δ / 2) hδ1
  obtain ⟨N₂, hN₂⟩ := hlim k a (δ / (2 * (|r| + 1))) hδ2
  let N : ℕ := max N₁ N₂
  let idx : Fin k → ℕ := fun i ↦ N + i.1
  have hidx_sm : StrictMono idx := fun i j hij ↦ by dsimp only [idx]; omega
  have h1 := hN₁ idx hidx_sm fun i ↦ le_trans (le_max_left _ _) (Nat.le_add_right N i.1)
  have h2 := hN₂ idx hidx_sm fun i ↦ le_trans (le_max_right _ _) (Nat.le_add_right N i.1)
  have hsum : ‖∑ i : Fin k, (r • a) i • y (idx i)‖ = |r| * ‖∑ i : Fin k, a i • y (idx i)‖ := by
    have hrew : (∑ i : Fin k, (r • a) i • y (idx i)) = r • ∑ i : Fin k, a i • y (idx i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_smul r (a i) (y (idx i))
    rw [hrew, norm_smul, Real.norm_eq_abs]
  rw [hsum] at h1
  have h2mul : |r| * |‖∑ i : Fin k, a i • y (idx i)‖ - μ (finToFinsupp a)| ≤ δ / 2 := by
    calc |r| * |‖∑ i : Fin k, a i • y (idx i)‖ - μ (finToFinsupp a)|
        ≤ |r| * (δ / (2 * (|r| + 1))) := mul_le_mul_of_nonneg_left h2.le (abs_nonneg r)
      _ ≤ (|r| + 1) * (δ / (2 * (|r| + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hδ2.le
      _ = δ / 2 := by
          have hpos : |r| + 1 ≠ 0 := by positivity
          field_simp [hpos]
  have htri : |μ (finToFinsupp (r • a)) - |r| * μ (finToFinsupp a)| ≤
      |μ (finToFinsupp (r • a)) - |r| * ‖∑ i : Fin k, a i • y (idx i)‖| +
        |(|r| * ‖∑ i : Fin k, a i • y (idx i)‖) - |r| * μ (finToFinsupp a)| :=
    abs_sub_le _ _ _
  have hcomm : |μ (finToFinsupp (r • a)) - |r| * ‖∑ i : Fin k, a i • y (idx i)‖| =
      |(|r| * ‖∑ i : Fin k, a i • y (idx i)‖) - μ (finToFinsupp (r • a))| := abs_sub_comm _ _
  rw [hcomm, ← mul_sub, abs_mul, abs_abs] at htri
  linarith

private theorem spreading_mu_pad {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {y : ℕ → X} {μ : (ℕ →₀ ℝ) → ℝ}
    (hlim : ∀ (k : ℕ) (a : Fin k → ℝ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ idx : Fin k → ℕ, StrictMono idx → (∀ i : Fin k, N ≤ idx i) →
        |‖∑ i : Fin k, a i • y (idx i)‖ - μ (finToFinsupp a)| < ε)
    {k m : ℕ} (φ : Fin k → Fin m) (hφ : StrictMono φ) (a : Fin k → ℝ) (b : Fin m → ℝ)
    (hb_img : ∀ i : Fin k, b (φ i) = a i)
    (hb_zero : ∀ j : Fin m, j ∉ Set.range φ → b j = 0) :
    μ (finToFinsupp b) = μ (finToFinsupp a) := by
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  rw [Real.dist_eq]
  obtain ⟨N₁, hN₁⟩ := hlim k a (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hlim m b (δ / 2) (half_pos hδ)
  let N : ℕ := max N₁ N₂
  let idx₂ : Fin m → ℕ := fun j ↦ N + j.1
  let idx₁ : Fin k → ℕ := fun i ↦ N + (φ i).1
  have hidx₂_sm : StrictMono idx₂ := fun i j hij ↦ by dsimp only [idx₂]; omega
  have hidx₁_sm : StrictMono idx₁ := fun i j hij ↦ by
    have hlt : (φ i).1 < (φ j).1 := hφ hij
    dsimp only [idx₁]; omega
  have h1 := hN₁ idx₁ hidx₁_sm fun i ↦ le_trans (le_max_left _ _) (Nat.le_add_right N _)
  have h2 := hN₂ idx₂ hidx₂_sm fun j ↦ le_trans (le_max_right _ _) (Nat.le_add_right N _)
  have hsum : (∑ j : Fin m, b j • y (idx₂ j)) = ∑ i : Fin k, a i • y (idx₁ i) := by
    classical
    have hsupp : (∑ j : Fin m, b j • y (idx₂ j)) =
        ∑ j ∈ Finset.univ.image φ, b j • y (idx₂ j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hnot : j ∉ Set.range φ := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_image_of_mem φ (Finset.mem_univ i))
      rw [hb_zero j hnot, zero_smul]
    rw [hsupp, Finset.sum_image (fun i₁ _ i₂ _ h ↦ hφ.injective h)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hb_img i]
  rw [hsum] at h2
  have htri : |μ (finToFinsupp b) - μ (finToFinsupp a)| ≤
      |μ (finToFinsupp b) - ‖∑ i : Fin k, a i • y (idx₁ i)‖| +
        |‖∑ i : Fin k, a i • y (idx₁ i)‖ - μ (finToFinsupp a)| := abs_sub_le _ _ _
  have hcomm : |μ (finToFinsupp b) - ‖∑ i : Fin k, a i • y (idx₁ i)‖| =
      |‖∑ i : Fin k, a i • y (idx₁ i)‖ - μ (finToFinsupp b)| := abs_sub_comm _ _
  rw [hcomm] at htri
  linarith

private theorem c0Spreading_weakNull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {y : ℕ → X} {μ : (ℕ →₀ ℝ) → ℝ} {B : ℝ} (hB : 0 < B)
    (hlim : ∀ (k : ℕ) (a : Fin k → ℝ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ idx : Fin k → ℕ, StrictMono idx → (∀ i : Fin k, N ≤ idx i) →
        |‖∑ i : Fin k, a i • y (idx i)‖ - μ (finToFinsupp a)| < ε)
    (hequiv_upper : ∀ (k : ℕ) (a : Fin k → ℝ), μ (finToFinsupp a) ≤ B * ‖WithLp.toLp ⊤ a‖) :
    ∀ f : StrongDual ℝ X, Tendsto (fun n : ℕ ↦ f (y n)) atTop (𝓝 0) := by
  have hnot_pos : ∀ (g : StrongDual ℝ X) (c : ℝ), 0 < c →
      ¬ (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c ≤ g (y n)) := by
    intro g c hc hfreq
    obtain ⟨k, hk⟩ := exists_nat_gt (‖g‖ * (B + 1) / c)
    let a : Fin k → ℝ := fun _ ↦ 1
    obtain ⟨N, hN⟩ := hlim k a 1 one_pos
    have hex_idx : ∀ m : ℕ, ∃ idx : Fin m → ℕ,
        StrictMono idx ∧ (∀ i : Fin m, N ≤ idx i) ∧ ∀ i : Fin m, c ≤ g (y (idx i)) := by
      intro m
      induction m with
      | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      | succ m ih =>
        obtain ⟨idx, hsm, hge, hgc⟩ := ih
        let M : ℕ := if hm : 0 < m then idx ⟨m - 1, by omega⟩ + 1 else N
        obtain ⟨r, hrM, hrg⟩ := hfreq (max N M)
        refine ⟨Fin.snoc idx r, ?_, ?_, ?_⟩
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i' _ ↦ ?_) i
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i'.2
            have hi_le : idx i' ≤ idx ⟨m - 1, by omega⟩ :=
              hsm.monotone (show i' ≤ ⟨m - 1, by omega⟩ by
                change i'.1 ≤ m - 1; omega)
            have hr_ge : M ≤ r := le_trans (le_max_right _ _) hrM
            simp only [M, hm_pos, ↓reduceDIte] at hr_ge
            omega
          · refine Fin.lastCases (fun h ↦ by exfalso; exact not_lt_of_ge (Fin.le_last _) h)
              (fun i' hlt ↦ ?_) i
            simp only [Fin.snoc_castSucc]
            exact hsm (Fin.castSucc_lt_castSucc_iff.mp hlt)
        · intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simpa only [Fin.snoc_last] using le_trans (le_max_left _ _) hrM
          · simpa only [Fin.snoc_castSucc] using hge i'
        · intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simpa only [Fin.snoc_last] using hrg
          · simpa only [Fin.snoc_castSucc] using hgc i'
    obtain ⟨idx, hsm, hge, hgc⟩ := hex_idx k
    have hnorm_lt : ‖∑ i : Fin k, a i • y (idx i)‖ < B + 1 := by
      have h1 := (abs_lt.mp (hN idx hsm hge)).2
      have h2 : μ (finToFinsupp a) ≤ B := by
        calc μ (finToFinsupp a) ≤ B * ‖WithLp.toLp ⊤ a‖ := hequiv_upper k a
          _ ≤ B * 1 := mul_le_mul_of_nonneg_left
              (norm_toLp_top_le_one_of_abs_le_one fun _ ↦ by simp [a]) hB.le
          _ = B := mul_one B
      linarith
    have hkc_le : (k : ℝ) * c ≤ g (∑ i : Fin k, a i • y (idx i)) := by
      rw [map_sum]
      calc (k : ℝ) * c = ∑ _i : Fin k, c := by simp
        _ ≤ ∑ i : Fin k, g (a i • y (idx i)) := Finset.sum_le_sum fun i _ ↦ by
            simpa [a] using hgc i
    have hg_le : g (∑ i : Fin k, a i • y (idx i)) ≤ ‖g‖ * (B + 1) := by
      calc g (∑ i : Fin k, a i • y (idx i))
          ≤ |g (∑ i : Fin k, a i • y (idx i))| := le_abs_self _
        _ = ‖g (∑ i : Fin k, a i • y (idx i))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g‖ * ‖∑ i : Fin k, a i • y (idx i)‖ := g.le_opNorm _
        _ ≤ ‖g‖ * (B + 1) := mul_le_mul_of_nonneg_left hnorm_lt.le (norm_nonneg g)
    have hkc_gt : ‖g‖ * (B + 1) < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
    linarith
  intro f
  rw [Metric.tendsto_atTop]
  intro c hc
  by_contra hnot
  push Not at hnot
  have h1 := hnot_pos f c hc
  have h2 := hnot_pos (-f) c hc
  push Not at h1 h2
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  obtain ⟨n, hn, hdist⟩ := hnot (max N₁ N₂)
  rw [Real.dist_eq, sub_zero] at hdist
  have hf1 : f (y n) < c := hN₁ n (le_trans (le_max_left _ _) hn)
  have hf2 : -f (y n) < c := by simpa using hN₂ n (le_trans (le_max_right _ _) hn)
  have habs : |f (y n)| < c := abs_lt.mpr ⟨by linarith, hf1⟩
  linarith

/-- **James distortion for $c_0$-spreading models**: if `X` admits a $c_0$-spreading model, then
for every `ε > 0` there exists a weakly null normalized sequence in `X` satisfying condition `(□)`
with constant `1 + ε`. -/
theorem hasC0SpreadingBox_of_hasC0SpreadingModel
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasC0SpreadingModel X) : HasC0SpreadingBox X := by
  obtain ⟨y, μ, A, B, _hbd, hA, hB, hlim, hequiv⟩ := hasC0SpreadingModel_iff.mp h
  have hlim' : ∀ (k : ℕ) (a : Fin k → ℝ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ idx : Fin k → ℕ, StrictMono idx → (∀ i : Fin k, N ≤ idx i) →
        |‖∑ i : Fin k, a i • y (idx i)‖ - μ (finToFinsupp a)| < ε := hlim
  have hy_wn : ∀ f : StrongDual ℝ X, Tendsto (fun n : ℕ ↦ f (y n)) atTop (𝓝 0) :=
    c0Spreading_weakNull hB hlim' (fun k a ↦ (hequiv k a).2)
  let S : Set ℝ :=
    {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℝ), (∀ j : Fin m, |c j| ≤ 1) ∧ r = μ (finToFinsupp c)}
  have hS_ne : S.Nonempty := ⟨μ (finToFinsupp (fun _ : Fin 1 ↦ (1 : ℝ))),
    1, fun _ ↦ 1, fun _ ↦ by norm_num, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro r ⟨m, c, hc, rfl⟩
    calc μ (finToFinsupp c) ≤ B * ‖WithLp.toLp ⊤ c‖ := (hequiv m c).2
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (norm_toLp_top_le_one_of_abs_le_one hc) hB.le
      _ = B := mul_one B
  let M : ℝ := sSup S
  have hM_pos : 0 < M := by
    have h1 : A⁻¹ ≤ μ (finToFinsupp (fun _ : Fin 1 ↦ (1 : ℝ))) := by
      have hlo := (hequiv 1 (fun _ : Fin 1 ↦ (1 : ℝ))).1
      have hnorm1 : ‖WithLp.toLp ⊤ (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
        apply le_antisymm (norm_toLp_top_le_one_of_abs_le_one fun _ ↦ by norm_num)
        have hge := abs_le_norm_toLp_top (fun _ : Fin 1 ↦ (1 : ℝ)) ⟨0, Nat.zero_lt_one⟩
        rwa [abs_one] at hge
      rwa [hnorm1, mul_one] at hlo
    have h2 : μ (finToFinsupp (fun _ : Fin 1 ↦ (1 : ℝ))) ≤ M :=
      le_csSup hS_bdd ⟨1, fun _ ↦ 1, fun _ ↦ by norm_num, rfl⟩
    exact lt_of_lt_of_le (inv_pos.mpr hA) (le_trans h1 h2)
  rw [hasC0SpreadingBox_iff]
  intro ε hε
  let δ : ℝ := min (ε / (4 * (1 + ε))) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hM_lt : M / (1 + δ) < M := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨L, hLS, hL_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hM_lt
  obtain ⟨m, c, hc_abs, rfl⟩ := hLS
  set L : ℝ := μ (finToFinsupp c)
  have hL_pos : 0 < L := lt_trans (div_pos hM_pos (by linarith)) hL_gt
  have hL_le_M : L ≤ M := le_csSup hS_bdd ⟨m, c, hc_abs, rfl⟩
  have hM_lt_L : M < (1 + δ) * L := by
    have h1 : M < L * (1 + δ) := (div_lt_iff₀ (by linarith)).mp hL_gt
    linarith
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have h0 : L ≤ 0 := by
      have hup := (hequiv 0 c).2
      have hnorm0 : ‖WithLp.toLp ⊤ c‖ = 0 := by
        rw [norm_eq_zero]; ext i; exact Fin.elim0 i
      change μ (finToFinsupp c) ≤ B * ‖WithLp.toLp ⊤ c‖ at hup
      rw [hnorm0, mul_zero] at hup
      exact hup
    linarith
  let divIdx : ∀ {k : ℕ}, Fin (k * m) → Fin k := fun {k} p ↦
    ⟨p.1 / m, Nat.div_lt_of_lt_mul (mul_comm k m ▸ p.2)⟩
  let blk : ∀ {k : ℕ}, (Fin k → ℝ) → (Fin (k * m) → ℝ) := fun {k} a p ↦
    a (divIdx p) * c ⟨p.1 % m, Nat.mod_lt p.1 (by omega)⟩
  have hblk_upper : ∀ {k : ℕ} (a : Fin k → ℝ),
      μ (finToFinsupp (blk a)) ≤ M * ‖WithLp.toLp ⊤ a‖ := by
    intro k a
    set α : ℝ := ‖WithLp.toLp ⊤ a‖
    by_cases hα : α = 0
    · have ha0 : a = 0 := by
        have h0 : WithLp.toLp ⊤ a = 0 := norm_eq_zero.mp hα
        ext i; exact congrFun (congrArg WithLp.ofLp h0) i
      have hblk0 : blk a = 0 := by ext p; simp [blk, ha0]
      have hmu0 : μ (finToFinsupp (blk a)) ≤ 0 := by
        have hup := (hequiv (k * m) (blk a)).2
        have hn0 : ‖WithLp.toLp ⊤ (blk a)‖ = 0 := by rw [hblk0]; simp
        change μ (finToFinsupp (blk a)) ≤ B * ‖WithLp.toLp ⊤ (blk a)‖ at hup
        rw [hn0, mul_zero] at hup
        exact hup
      rw [hα, mul_zero]; exact hmu0
    · have hα_pos : 0 < α := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα)
      let d : Fin (k * m) → ℝ := α⁻¹ • blk a
      have hd_abs : ∀ p : Fin (k * m), |d p| ≤ 1 := fun p ↦ by
        dsimp only [d, Pi.smul_apply, smul_eq_mul, blk]
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hα_pos)]
        let j : Fin m := ⟨p.1 % m, Nat.mod_lt p.1 (by omega)⟩
        have ha_le : |a (divIdx p)| ≤ α := abs_le_norm_toLp_top a _
        have hc_le : |c j| ≤ 1 := hc_abs j
        have hprod : |a (divIdx p)| * |c j| ≤ α * 1 :=
          mul_le_mul ha_le hc_le (abs_nonneg _) hα_pos.le
        calc α⁻¹ * (|a (divIdx p)| * |c j|)
            ≤ α⁻¹ * (α * 1) := mul_le_mul_of_nonneg_left hprod (inv_pos.mpr hα_pos).le
          _ = 1 := by rw [mul_one, inv_mul_cancel₀ hα_pos.ne']
      have hd_le_M : μ (finToFinsupp d) ≤ M := le_csSup hS_bdd ⟨k * m, d, hd_abs, rfl⟩
      have hsmul : blk a = α • d := by
        dsimp only [d]; rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
      rw [hsmul, spreading_mu_smul hlim' α d, abs_of_pos hα_pos, mul_comm M α]
      exact mul_le_mul_of_nonneg_left hd_le_M hα_pos.le
  have hblk_lower : ∀ {k : ℕ} (a : Fin k → ℝ),
      (1 - δ) * L * ‖WithLp.toLp ⊤ a‖ ≤ μ (finToFinsupp (blk a)) := by
    intro k a
    by_cases hk : k = 0
    · subst hk
      have hn0 : ‖WithLp.toLp ⊤ a‖ = 0 := by rw [norm_eq_zero]; ext i; exact Fin.elim0 i
      rw [hn0, mul_zero]
      have hnn := (hequiv (0 * m) (blk a)).1
      exact le_trans (mul_nonneg (inv_nonneg.mpr hA.le) (norm_nonneg _)) hnn
    · obtain ⟨r₀, hr₀⟩ := exists_abs_eq_norm_toLp_top (Nat.pos_of_ne_zero hk) a
      set α : ℝ := ‖WithLp.toLp ⊤ a‖
      let u : Fin (k * m) → ℝ := fun p ↦ if p.1 / m = r₀.1 then blk a p else 0
      let w : Fin (k * m) → ℝ := fun p ↦ if p.1 / m = r₀.1 then 0 else blk a p
      have huw_add : u + w = blk a := by
        ext p; dsimp only [u, w, Pi.add_apply]; split_ifs <;> ring
      let a' : Fin k → ℝ := fun r ↦ if r = r₀ then a r else -a r
      have huw_sub : u - w = blk a' := by
        ext p; dsimp only [u, w, a', blk, Pi.sub_apply]
        by_cases hp : p.1 / m = r₀.1
        · have hfin : divIdx p = r₀ := Fin.ext hp
          simp [hp, hfin]
        · have hfin : divIdx p ≠ r₀ := fun h ↦ hp (congrArg Fin.val h)
          simp [hp, hfin]
      have ha'_norm : ‖WithLp.toLp ⊤ a'‖ = α := by
        apply le_antisymm
        · refine norm_toLp_top_le (norm_nonneg _) fun r ↦ ?_
          dsimp only [a']
          split_ifs
          · exact abs_le_norm_toLp_top a r
          · rw [abs_neg]; exact abs_le_norm_toLp_top a r
        · refine norm_toLp_top_le (norm_nonneg _) fun r ↦ ?_
          have h1 := abs_le_norm_toLp_top a' r
          dsimp only [a'] at h1
          split_ifs at h1
          · exact h1
          · rwa [abs_neg] at h1
      have hsub_le : μ (finToFinsupp (u - w)) ≤ M * α := by
        rw [huw_sub, ← ha'_norm]
        exact hblk_upper a'
      let φ : Fin m → Fin (k * m) := fun j ↦
        ⟨r₀.1 * m + j.1, by
          have hr : r₀.1 + 1 ≤ k := r₀.2
          have hj : j.1 < m := j.2
          nlinarith⟩
      have hφ_sm : StrictMono φ := fun j₁ j₂ hj ↦ by
        change r₀.1 * m + j₁.1 < r₀.1 * m + j₂.1
        exact Nat.add_lt_add_left hj _
      let shiftC : Fin (k * m) → ℝ := fun p ↦
        if p.1 / m = r₀.1 then c ⟨p.1 % m, Nat.mod_lt p.1 (by omega)⟩ else 0
      have hshift_mu : μ (finToFinsupp shiftC) = L := by
        refine spreading_mu_pad hlim' φ hφ_sm c shiftC ?_ ?_
        · intro j
          dsimp only [shiftC, φ]
          have hdiv : (r₀.1 * m + j.1) / m = r₀.1 := by
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero]
          have hmod : (r₀.1 * m + j.1) % m = j.1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
          simp only [hdiv, ↓reduceIte]
          exact congrArg c (Fin.ext hmod)
        · intro p hp
          dsimp only [shiftC]
          split_ifs with hdiv
          · exfalso
            refine hp ⟨⟨p.1 % m, Nat.mod_lt p.1 (by omega)⟩, Fin.ext ?_⟩
            dsimp only [φ]
            rw [← hdiv, mul_comm, Nat.div_add_mod]
          · rfl
      have hu_eq : u = a r₀ • shiftC := by
        ext p; dsimp only [u, shiftC, blk, Pi.smul_apply, smul_eq_mul]
        split_ifs with hp
        · have hfin : divIdx p = r₀ := Fin.ext hp
          rw [hfin]
        · ring
      have hu_mu : μ (finToFinsupp u) = α * L := by
        rw [hu_eq, spreading_mu_smul hlim' (a r₀) shiftC, hr₀, hshift_mu]
      have h2u : (2 : ℝ) • u = (u + w) + (u - w) := by ext p; simp; ring
      have htri := spreading_mu_triangle hlim' (u + w) (u - w)
      rw [← h2u, spreading_mu_smul hlim' 2 u, hu_mu, huw_add] at htri
      have habs2 : |(2 : ℝ)| = 2 := by norm_num
      rw [habs2] at htri
      have hα_nn : 0 ≤ α := norm_nonneg _
      nlinarith
  let wRaw : ℕ → X := fun r ↦ ∑ j : Fin m, c j • y (r * m + j.1)
  have hwRaw_wn : ∀ f : StrongDual ℝ X, Tendsto (fun r : ℕ ↦ f (wRaw r)) atTop (𝓝 0) := by
    intro f
    have hrew : (fun r : ℕ ↦ f (wRaw r)) =
        fun r : ℕ ↦ ∑ j : Fin m, c j * f (y (r * m + j.1)) := by
      ext r; simp [wRaw, map_sum, map_smul, smul_eq_mul]
    rw [hrew]
    have hterm : ∀ j : Fin m, Tendsto (fun r : ℕ ↦ c j * f (y (r * m + j.1))) atTop (𝓝 0) := by
      intro j
      have hshift : Tendsto (fun r : ℕ ↦ r * m + j.1) atTop atTop := by
        refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_id
        have h1 : r ≤ r * m := Nat.le_mul_of_pos_right r (by omega)
        dsimp only [id_eq]
        omega
      simpa only [Function.comp_def, mul_zero] using ((hy_wn f).comp hshift).const_mul (c j)
    classical
    suffices ∀ s : Finset (Fin m),
        Tendsto (fun r : ℕ ↦ ∑ j ∈ s, c j * f (y (r * m + j.1))) atTop (𝓝 0) from
      this Finset.univ
    intro s
    refine Finset.induction_on s (by simp) fun j s hj ih ↦ ?_
    simpa [Finset.sum_insert hj] using (hterm j).add ih
  have hwRaw_norm_lim : Tendsto (fun r : ℕ ↦ ‖wRaw r‖) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro γ hγ
    obtain ⟨N, hN⟩ := hlim' m c γ hγ
    refine ⟨N, fun r hr ↦ ?_⟩
    rw [Real.dist_eq]
    have hsm : StrictMono (fun j : Fin m ↦ r * m + j.1) := fun j₁ j₂ hj ↦
      Nat.add_lt_add_left hj _
    have hge : ∀ j : Fin m, N ≤ r * m + j.1 := fun j ↦ by
      have h1 : r ≤ r * m := Nat.le_mul_of_pos_right r (by omega)
      omega
    exact hN (fun j ↦ r * m + j.1) hsm hge
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hwRaw_norm_lim) (L / 2) (half_pos hL_pos)
  have hR₀_bounds : ∀ r : ℕ, R₀ ≤ r → L / 2 < ‖wRaw r‖ ∧ ‖wRaw r‖ < 2 * L := fun r hr ↦ by
    have hdist := hR₀ r hr
    rw [Real.dist_eq] at hdist
    have h1 := abs_lt.mp hdist
    exact ⟨by linarith, by linarith⟩
  have hblk_lim : ∀ (k : ℕ) (a : Fin k → ℝ) (γ : ℝ), 0 < γ →
      ∃ N : ℕ, ∀ idx : Fin k → ℕ, StrictMono idx → (∀ i : Fin k, N ≤ idx i) →
        |‖∑ i : Fin k, a i • wRaw (idx i)‖ - μ (finToFinsupp (blk a))| < γ := by
    intro k a γ hγ
    obtain ⟨N, hN⟩ := hlim' (k * m) (blk a) γ hγ
    refine ⟨N, fun idx hsm hge ↦ ?_⟩
    let idx' : Fin (k * m) → ℕ := fun p ↦ idx (divIdx p) * m + p.1 % m
    have hidx'_sm : StrictMono idx' := fun p₁ p₂ hp ↦ by
      dsimp only [idx']
      have hdiv_le : p₁.1 / m ≤ p₂.1 / m := Nat.div_le_div_right hp.le
      rcases lt_or_eq_of_le hdiv_le with hlt | heq
      · have hidx_lt : idx (divIdx p₁) + 1 ≤ idx (divIdx p₂) := hsm hlt
        have hmul : (idx (divIdx p₁) + 1) * m ≤ idx (divIdx p₂) * m :=
          Nat.mul_le_mul_right m hidx_lt
        have hmod1 : p₁.1 % m < m := Nat.mod_lt p₁.1 (by omega)
        rw [Nat.add_mul, one_mul] at hmul
        omega
      · have hmod_lt : p₁.1 % m < p₂.1 % m := by
          have h1 := Nat.div_add_mod p₁.1 m
          have h2 := Nat.div_add_mod p₂.1 m
          have hpv : p₁.1 < p₂.1 := hp
          nlinarith
        have hfin : divIdx p₁ = divIdx p₂ := Fin.ext heq
        rw [hfin]
        exact Nat.add_lt_add_left hmod_lt _
    have hidx'_ge : ∀ p : Fin (k * m), N ≤ idx' p := fun p ↦ by
      dsimp only [idx']
      have h1 : N ≤ idx (divIdx p) := hge _
      have h2 : idx (divIdx p) ≤ idx (divIdx p) * m := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hsum_eq : (∑ i : Fin k, a i • wRaw (idx i)) =
        ∑ p : Fin (k * m), blk a p • y (idx' p) := by
      let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
      calc (∑ i : Fin k, a i • wRaw (idx i))
          = ∑ i : Fin k, ∑ j : Fin m, (a i * c j) • y (idx i * m + j.1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [wRaw]
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm
        _ = ∑ q : Fin k × Fin m, (a q.1 * c q.2) • y (idx q.1 * m + q.2.1) :=
            (Fintype.sum_prod_type
              (fun q : Fin k × Fin m ↦ (a q.1 * c q.2) • y (idx q.1 * m + q.2.1))).symm
        _ = ∑ p : Fin (k * m), blk a p • y (idx' p) := by
            refine Fintype.sum_equiv e _ _ fun ⟨i, j⟩ ↦ ?_
            have hv : (e (i, j)).1 = i.1 * m + j.1 := by
              simp [e]; ring
            have hdiv : (e (i, j)).1 / m = i.1 := by
              rw [hv, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero]
            have hmod : (e (i, j)).1 % m = j.1 := by
              rw [hv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
            dsimp only [blk, idx']
            have hi : divIdx (e (i, j)) = i := Fin.ext hdiv
            have hj : (⟨(e (i, j)).1 % m, Nat.mod_lt (e (i, j)).1 (by omega)⟩ : Fin m) = j :=
              Fin.ext hmod
            rw [hi, hj, hmod]
    rw [hsum_eq]
    exact hN idx' hidx'_sm hidx'_ge
  have hT_ex : ∀ k : ℕ, ∃ T : ℕ, R₀ ≤ T ∧
      ∀ idx : Fin k → ℕ, StrictMono idx → (∀ i : Fin k, T ≤ idx i) →
        ∀ a : Fin k → ℝ,
          (1 - 2 * δ) * L * ‖WithLp.toLp ⊤ a‖ ≤ ‖∑ i : Fin k, a i • wRaw (idx i)‖ ∧
          ‖∑ i : Fin k, a i • wRaw (idx i)‖ ≤ (1 + 2 * δ) * L * ‖WithLp.toLp ⊤ a‖ := by
    intro k
    by_cases hk : k = 0
    · subst hk
      refine ⟨R₀, le_rfl, fun _ _ _ a ↦ ?_⟩
      have hn0 : ‖WithLp.toLp ⊤ a‖ = 0 := by rw [norm_eq_zero]; ext i; exact Fin.elim0 i
      simp [hn0]
    · classical
      let γ : ℝ := (δ * L) / (4 * (k : ℝ) * L + 2)
      have hγ_pos : 0 < γ := div_pos (mul_pos hδ_pos hL_pos) (by positivity)
      have hcomp : IsCompact (Metric.sphere (0 : WithLp ⊤ (Fin k → ℝ)) 1) := isCompact_sphere 0 1
      obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
        Metric.finite_approx_of_totallyBounded hcomp.totallyBounded γ hγ_pos
      have hNb_ex : ∀ b : F, ∃ N : ℕ, ∀ idx : Fin k → ℕ, StrictMono idx →
          (∀ i : Fin k, N ≤ idx i) →
          |‖∑ i : Fin k, b.1.ofLp i • wRaw (idx i)‖ - μ (finToFinsupp (blk b.1.ofLp))| <
            (δ * L) / 2 := fun b ↦ hblk_lim k b.1.ofLp ((δ * L) / 2) (by positivity)
      choose Nb hNb using hNb_ex
      let Ffin : Finset (WithLp ⊤ (Fin k → ℝ)) := hF_fin.toFinset
      let T : ℕ := max R₀ (Ffin.sup fun b ↦ if hb : b ∈ F then Nb ⟨b, hb⟩ else 0)
      refine ⟨T, le_max_left _ _, fun idx hsm hge a ↦ ?_⟩
      set α : ℝ := ‖WithLp.toLp ⊤ a‖
      by_cases hα : α = 0
      · have ha0 : a = 0 := by
          have h0 : WithLp.toLp ⊤ a = 0 := norm_eq_zero.mp hα
          ext i; exact congrFun (congrArg WithLp.ofLp h0) i
        simp [ha0, hα]
      · have hα_pos : 0 < α := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα)
        let a₁ : WithLp ⊤ (Fin k → ℝ) := α⁻¹ • WithLp.toLp ⊤ a
        have ha₁_norm : ‖a₁‖ = 1 := by
          dsimp only [a₁]
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hα_pos,
            inv_mul_cancel₀ hα_pos.ne']
        obtain ⟨b, hbF, hb_ball⟩ :=
          Set.mem_iUnion₂.mp (hF_cov (mem_sphere_zero_iff_norm.mpr ha₁_norm))
        have hb_norm : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp (hF_sub hbF)
        have hdist_ab : ‖a₁ - b‖ < γ := by
          simpa [dist_eq_norm] using Metric.mem_ball.mp hb_ball
        have hNb_le : Nb ⟨b, hbF⟩ ≤ T := by
          have hb_fin : b ∈ Ffin := hF_fin.mem_toFinset.mpr hbF
          have hsup := Finset.le_sup (f := fun z ↦ if hz : z ∈ F then Nb ⟨z, hz⟩ else 0) hb_fin
          simp only [hbF, ↓reduceDIte] at hsup
          exact le_trans hsup (le_max_right _ _)
        have hlim_b := hNb ⟨b, hbF⟩ idx hsm fun i ↦ le_trans hNb_le (hge i)
        have hmu_lo : (1 - δ) * L ≤ μ (finToFinsupp (blk b.ofLp)) := by
          have hlo := hblk_lower b.ofLp
          simpa only [WithLp.toLp_ofLp, hb_norm, mul_one] using hlo
        have hmu_hi : μ (finToFinsupp (blk b.ofLp)) ≤ (1 + δ) * L := by
          have h1 := hblk_upper b.ofLp
          rw [WithLp.toLp_ofLp, hb_norm, mul_one] at h1
          linarith
        have hdiff_ab : |‖∑ i : Fin k, a₁.ofLp i • wRaw (idx i)‖ -
            ‖∑ i : Fin k, b.ofLp i • wRaw (idx i)‖| < (δ * L) / 2 := by
          have htri : |‖∑ i : Fin k, a₁.ofLp i • wRaw (idx i)‖ -
              ‖∑ i : Fin k, b.ofLp i • wRaw (idx i)‖| ≤
              ‖∑ i : Fin k, (a₁.ofLp i - b.ofLp i) • wRaw (idx i)‖ := by
            have hsub : (∑ i : Fin k, a₁.ofLp i • wRaw (idx i)) -
                ∑ i : Fin k, b.ofLp i • wRaw (idx i) =
                ∑ i : Fin k, (a₁.ofLp i - b.ofLp i) • wRaw (idx i) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
            rw [← hsub]
            exact abs_norm_sub_norm_le _ _
          have hsum_le : ‖∑ i : Fin k, (a₁.ofLp i - b.ofLp i) • wRaw (idx i)‖ ≤
              (k : ℝ) * (2 * L) * γ := by
            calc ‖∑ i : Fin k, (a₁.ofLp i - b.ofLp i) • wRaw (idx i)‖
                ≤ ∑ i : Fin k, ‖(a₁.ofLp i - b.ofLp i) • wRaw (idx i)‖ := norm_sum_le _ _
              _ ≤ ∑ _i : Fin k, γ * (2 * L) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [norm_smul, Real.norm_eq_abs]
                  have hc1 : |a₁.ofLp i - b.ofLp i| ≤ γ := by
                    have hcoord := PiLp.norm_apply_le (a₁ - b) i
                    simpa [Real.norm_eq_abs] using le_trans hcoord hdist_ab.le
                  have hc2 : ‖wRaw (idx i)‖ ≤ 2 * L :=
                    (hR₀_bounds (idx i) (le_trans (le_max_left _ _) (hge i))).2.le
                  exact mul_le_mul hc1 hc2 (norm_nonneg _) hγ_pos.le
              _ = (k : ℝ) * (2 * L) * γ := by simp; ring
          have hlt_half : (k : ℝ) * (2 * L) * γ < (δ * L) / 2 := by
            dsimp only [γ]
            have hden : 0 < 4 * (k : ℝ) * L + 2 := by positivity
            rw [mul_div_assoc', div_lt_div_iff₀ hden zero_lt_two]
            have hdl : 0 < δ * L := mul_pos hδ_pos hL_pos
            nlinarith
          exact lt_of_le_of_lt (le_trans htri hsum_le) hlt_half
        have h1_bounds : (1 - 2 * δ) * L ≤ ‖∑ i : Fin k, a₁.ofLp i • wRaw (idx i)‖ ∧
            ‖∑ i : Fin k, a₁.ofLp i • wRaw (idx i)‖ ≤ (1 + 2 * δ) * L := by
          have hb1 := abs_lt.mp hlim_b
          have hb2 := abs_lt.mp hdiff_ab
          exact ⟨by linarith, by linarith⟩
        have hscale : ‖∑ i : Fin k, a i • wRaw (idx i)‖ =
            α * ‖∑ i : Fin k, a₁.ofLp i • wRaw (idx i)‖ := by
          have hrew : (∑ i : Fin k, a i • wRaw (idx i)) =
              α • ∑ i : Fin k, a₁.ofLp i • wRaw (idx i) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [a₁]
            rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul,
              smul_smul, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
          rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
        rw [hscale]
        exact ⟨by nlinarith [h1_bounds.1], by nlinarith [h1_bounds.2]⟩
  choose T hT_R₀ hT_spec using hT_ex
  have hS_ex : ∀ n : ℕ, ∃ S : ℕ, ∀ r : ℕ, S ≤ r →
      |‖wRaw r‖ - L| ≤ δ * L * (1 / 2 : ℝ) ^ (n + 2) := fun n ↦ by
    obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hwRaw_norm_lim)
      (δ * L * (1 / 2 : ℝ) ^ (n + 2)) (by positivity)
    exact ⟨S, fun r hr ↦ by simpa [Real.dist_eq] using (hS r hr).le⟩
  choose Sn hSn using hS_ex
  let q : ℕ → ℕ := Nat.rec (max R₀ (max (T 0) (Sn 0)))
    (fun n prev ↦ max (prev + 1) (max (T (n + 1)) (Sn (n + 1))))
  have hq_sm : StrictMono q := strictMono_nat_of_lt_succ fun n ↦ by
    change q n < max (q n + 1) (max (T (n + 1)) (Sn (n + 1)))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hq_T : ∀ n : ℕ, T n ≤ q n := fun n ↦ by
    cases n with
    | zero => exact le_trans (le_max_left _ _) (le_max_right _ _)
    | succ n => exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hq_Sn : ∀ n : ℕ, Sn n ≤ q n := fun n ↦ by
    cases n with
    | zero => exact le_trans (le_max_right _ _) (le_max_right _ _)
    | succ n => exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hq_R₀ : ∀ n : ℕ, R₀ ≤ q n := fun n ↦ le_trans (hT_R₀ n) (hq_T n)
  let x : ℕ → X := fun n ↦ ‖wRaw (q n)‖⁻¹ • wRaw (q n)
  have hx_norm : ∀ n : ℕ, ‖x n‖ = 1 := fun n ↦ by
    have hpos : 0 < ‖wRaw (q n)‖ := lt_trans (half_pos hL_pos) (hR₀_bounds (q n) (hq_R₀ n)).1
    dsimp only [x]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hx_wn : ∀ f : StrongDual ℝ X, Tendsto (fun n : ℕ ↦ f (x n)) atTop (𝓝 0) := fun f ↦ by
    have hrew : (fun n : ℕ ↦ f (x n)) = fun n : ℕ ↦ ‖wRaw (q n)‖⁻¹ * f (wRaw (q n)) := by
      ext n; simp [x, map_smul, smul_eq_mul]
    rw [hrew]
    have h1 : Tendsto (fun n : ℕ ↦ ‖wRaw (q n)‖⁻¹) atTop (𝓝 L⁻¹) :=
      (hwRaw_norm_lim.comp hq_sm.tendsto_atTop).inv₀ hL_pos.ne'
    have h2 : Tendsto (fun n : ℕ ↦ f (wRaw (q n))) atTop (𝓝 0) :=
      (hwRaw_wn f).comp hq_sm.tendsto_atTop
    simpa only [mul_zero] using h1.mul h2
  have hx_approx : ∀ n : ℕ, ‖x n - L⁻¹ • wRaw (q n)‖ ≤ δ * (1 / 2 : ℝ) ^ (n + 2) := fun n ↦ by
    have hpos : 0 < ‖wRaw (q n)‖ := lt_trans (half_pos hL_pos) (hR₀_bounds (q n) (hq_R₀ n)).1
    have hrew : x n - L⁻¹ • wRaw (q n) = (‖wRaw (q n)‖⁻¹ - L⁻¹) • wRaw (q n) := by
      dsimp only [x]; rw [sub_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs]
    have hcalc : |‖wRaw (q n)‖⁻¹ - L⁻¹| * ‖wRaw (q n)‖ = L⁻¹ * |‖wRaw (q n)‖ - L| := by
      have hid : (‖wRaw (q n)‖⁻¹ - L⁻¹) * ‖wRaw (q n)‖ = -(L⁻¹ * (‖wRaw (q n)‖ - L)) := by
        field_simp [hpos.ne', hL_pos.ne']
        ring
      calc |‖wRaw (q n)‖⁻¹ - L⁻¹| * ‖wRaw (q n)‖
          = |‖wRaw (q n)‖⁻¹ - L⁻¹| * |‖wRaw (q n)‖| := by rw [abs_of_pos hpos]
        _ = |(‖wRaw (q n)‖⁻¹ - L⁻¹) * ‖wRaw (q n)‖| := (abs_mul _ _).symm
        _ = |-(L⁻¹ * (‖wRaw (q n)‖ - L))| := by rw [hid]
        _ = |L⁻¹ * (‖wRaw (q n)‖ - L)| := abs_neg _
        _ = |L⁻¹| * |‖wRaw (q n)‖ - L| := abs_mul _ _
        _ = L⁻¹ * |‖wRaw (q n)‖ - L| := by rw [abs_of_pos (inv_pos.mpr hL_pos)]
    rw [hcalc]
    calc L⁻¹ * |‖wRaw (q n)‖ - L|
        ≤ L⁻¹ * (δ * L * (1 / 2 : ℝ) ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left (hSn n (q n) (hq_Sn n)) (inv_pos.mpr hL_pos).le
      _ = δ * (1 / 2 : ℝ) ^ (n + 2) := by field_simp [hL_pos.ne']
  refine ⟨x, hx_norm, hx_wn, fun k idx hsm hge a ↦ ?_⟩
  have hcomp_sm : StrictMono (fun i : Fin k ↦ q (idx i)) := hq_sm.comp hsm
  have hcomp_ge : ∀ i : Fin k, T k ≤ q (idx i) := fun i ↦
    le_trans (hq_T k) (hq_sm.monotone (hge i))
  have hraw := hT_spec k (fun i ↦ q (idx i)) hcomp_sm hcomp_ge a
  have hL_sum : ‖∑ i : Fin k, a i • (L⁻¹ • wRaw (q (idx i)))‖ =
      L⁻¹ * ‖∑ i : Fin k, a i • wRaw (q (idx i))‖ := by
    have hrew : (∑ i : Fin k, a i • (L⁻¹ • wRaw (q (idx i)))) =
        L⁻¹ • ∑ i : Fin k, a i • wRaw (q (idx i)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm (a i) L⁻¹ _
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
  have hL_lo : (1 - 2 * δ) * ‖WithLp.toLp ⊤ a‖ ≤
      ‖∑ i : Fin k, a i • (L⁻¹ • wRaw (q (idx i)))‖ := by
    rw [hL_sum]
    calc (1 - 2 * δ) * ‖WithLp.toLp ⊤ a‖
        = L⁻¹ * ((1 - 2 * δ) * L * ‖WithLp.toLp ⊤ a‖) := by field_simp [hL_pos.ne']
      _ ≤ L⁻¹ * ‖∑ i : Fin k, a i • wRaw (q (idx i))‖ :=
          mul_le_mul_of_nonneg_left hraw.1 (inv_pos.mpr hL_pos).le
  have hL_hi : ‖∑ i : Fin k, a i • (L⁻¹ • wRaw (q (idx i)))‖ ≤
      (1 + 2 * δ) * ‖WithLp.toLp ⊤ a‖ := by
    rw [hL_sum]
    calc L⁻¹ * ‖∑ i : Fin k, a i • wRaw (q (idx i))‖
        ≤ L⁻¹ * ((1 + 2 * δ) * L * ‖WithLp.toLp ⊤ a‖) :=
          mul_le_mul_of_nonneg_left hraw.2 (inv_pos.mpr hL_pos).le
      _ = (1 + 2 * δ) * ‖WithLp.toLp ⊤ a‖ := by field_simp [hL_pos.ne']
  have hpert : ‖(∑ i : Fin k, a i • x (idx i)) -
      ∑ i : Fin k, a i • (L⁻¹ • wRaw (q (idx i)))‖ ≤ δ * ‖WithLp.toLp ⊤ a‖ := by
    have hrew : (∑ i : Fin k, a i • x (idx i)) - ∑ i : Fin k, a i • (L⁻¹ • wRaw (q (idx i))) =
        ∑ i : Fin k, a i • (x (idx i) - L⁻¹ • wRaw (q (idx i))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [hrew]
    have hidx_ge_i : ∀ i : Fin k, i.1 ≤ idx i := fun i ↦ by
      have h1 : i.1 ≤ k := i.2.le
      exact le_trans h1 (hge i)
    calc ‖∑ i : Fin k, a i • (x (idx i) - L⁻¹ • wRaw (q (idx i)))‖
        ≤ ∑ i : Fin k, ‖a i • (x (idx i) - L⁻¹ • wRaw (q (idx i)))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin k, ‖WithLp.toLp ⊤ a‖ * (δ * (1 / 2 : ℝ) ^ (i.1 + 2)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hpow : (1 / 2 : ℝ) ^ (idx i + 2) ≤ (1 / 2 : ℝ) ^ (i.1 + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hidx_ge_i i; omega)
          exact mul_le_mul (abs_le_norm_toLp_top a i)
            (le_trans (hx_approx (idx i)) (mul_le_mul_of_nonneg_left hpow hδ_pos.le))
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖WithLp.toLp ⊤ a‖ * δ * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 2) := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ ‖WithLp.toLp ⊤ a‖ * (δ * (1 / 2 : ℝ) ^ (i + 2)))]
          simp only [← mul_assoc, ← Finset.mul_sum]
      _ ≤ ‖WithLp.toLp ⊤ a‖ * δ * 1 := by
          rw [sum_half_pow_add_two_eq]
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (norm_nonneg _) hδ_pos.le)
      _ = δ * ‖WithLp.toLp ⊤ a‖ := by ring
  have htri_lo := norm_sub_norm_le (∑ i : Fin k, a i • (L⁻¹ • wRaw (q (idx i))))
    (∑ i : Fin k, a i • x (idx i))
  rw [norm_sub_rev] at htri_lo
  have htri_hi := norm_sub_norm_le (∑ i : Fin k, a i • x (idx i))
    (∑ i : Fin k, a i • (L⁻¹ • wRaw (q (idx i))))
  have hδ_le_eps : δ ≤ ε / (4 * (1 + ε)) := min_le_left _ _
  have h3δ_le : 3 * δ ≤ ε := by
    have hq : ε / (4 * (1 + ε)) ≤ ε / 4 :=
      div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    linarith
  have hinv_le : (1 + ε)⁻¹ ≤ 1 - 3 * δ := by
    have hinv_eq : (1 + ε)⁻¹ = 1 - ε / (1 + ε) := by
      have hpos : (1 + ε) ≠ 0 := by linarith
      field_simp [hpos]; ring
    rw [hinv_eq]
    have hle : 3 * δ ≤ ε / (1 + ε) := by
      have h1 : 3 * (ε / (4 * (1 + ε))) = (3 / 4) * (ε / (1 + ε)) := by field_simp
      have h2 : 0 ≤ ε / (1 + ε) := div_nonneg hε.le (by linarith)
      nlinarith
    linarith
  have ha_nn : 0 ≤ ‖WithLp.toLp ⊤ a‖ := norm_nonneg _
  refine ⟨?_, ?_⟩
  · calc (1 + ε)⁻¹ * ‖WithLp.toLp ⊤ a‖
        ≤ (1 - 3 * δ) * ‖WithLp.toLp ⊤ a‖ := mul_le_mul_of_nonneg_right hinv_le ha_nn
      _ ≤ ‖∑ i : Fin k, a i • x (idx i)‖ := by linarith
  · calc ‖∑ i : Fin k, a i • x (idx i)‖
        ≤ (1 + 3 * δ) * ‖WithLp.toLp ⊤ a‖ := by linarith
      _ ≤ (1 + ε) * ‖WithLp.toLp ⊤ a‖ := mul_le_mul_of_nonneg_right (by linarith) ha_nn

private theorem exists_weakNull_unrooted_ellInfty_of_box
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hBox : HasC0SpreadingBox X) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : NonRootTreeSeq n → X,
      IsWeakNullUnrootedTree x ∧ (∀ s, ‖x s‖ = 1) ∧
      ∀ (s : CountableTreeSeq n) (hs : s.1.length = n),
        AreEquivTuples ((1 + δ) ^ 2)
          (fun i : Fin n ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
          (lpBasis ⊤ n) := by
  obtain ⟨y, hy_norm, hy_wn, hy_box⟩ := hasC0SpreadingBox_iff.mp hBox δ hδ
  let φ : CountableTreeSeq n → ℕ := fun s ↦ n + s.1.length + s.1.sum
  let x : NonRootTreeSeq n → X := fun s ↦ y (φ s.1)
  refine ⟨x, ?_, fun s ↦ hy_norm _, fun s hs ↦ ?_⟩
  · rw [isWeakNullUnrootedTree_iff]
    intro t ht f
    have hshift : Tendsto (fun m : ℕ ↦ φ (childTreeSeq t m ht)) atTop atTop := by
      refine tendsto_atTop_mono (fun m ↦ ?_) tendsto_id
      dsimp only [φ, id_eq]
      simp only [val_childTreeSeq, List.length_append, List.length_singleton,
        List.sum_append, List.sum_singleton]
      omega
    exact (hy_wn f).comp hshift
  · let idx : Fin n → ℕ := fun i ↦ φ (truncTreeSeq s (i.1 + 1))
    have hidx_sm : StrictMono idx := fun i j hij ↦ by
      have hanc : IsTreeStrictAncestor (truncTreeSeq s (i.1 + 1)) (truncTreeSeq s (j.1 + 1)) := by
        rw [isTreeStrictAncestor_iff_prefix_and_length_lt]
        refine ⟨?_, ?_⟩
        · rw [val_truncTreeSeq, val_truncTreeSeq]
          have htake : (s.1.take (j.1 + 1)).take (i.1 + 1) = s.1.take (i.1 + 1) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [← htake]
          exact List.take_prefix _ _
        · rw [val_truncTreeSeq, val_truncTreeSeq,
            List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
          exact Nat.add_lt_add_right hij 1
      have hlt := strictAncestor_length_add_sum hanc
      dsimp only [idx, φ]
      omega
    have hidx_ge : ∀ i : Fin n, n ≤ idx i := fun i ↦ by dsimp only [idx, φ]; omega
    rw [areEquivTuples_iff]
    refine ⟨1 + δ, 1 + δ, by linarith, by linarith, by ring_nf; exact le_rfl, fun a ↦ ?_⟩
    simpa only [sum_smul_lpBasis] using hy_box n idx hidx_sm hidx_ge a

private theorem linearIndependent_lpBasis (p : ℝ≥0∞) (n : ℕ) :
    LinearIndependent ℝ (lpBasis p n) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [sum_smul_lpBasis] at ha
  exact congrFun (congrArg WithLp.ofLp ha) i

private theorem norm_lpBasis_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (i : Fin n) :
    ‖lpBasis p n i‖ = 1 := by
  rw [lpBasis_apply, PiLp.toLp_single, PiLp.norm_single]
  simp

/-- **Asymptotic $\ell_\infty^n$ from a $c_0$-spreading model**: if `X` has a $c_0$-spreading model,
then $\ell_\infty^n \in \{X\}_n$ for every `n ≥ 1` (requiring no dual separability). -/
theorem inWeakAsymptoticStructureExact_ellInfty_of_hasC0SpreadingModel
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasC0SpreadingModel X) :
    ∀ n : ℕ, 1 ≤ n → InWeakAsymptoticStructureExact (X := X) (lpBasis ⊤ n) := by
  have hBox := hasC0SpreadingBox_of_hasC0SpreadingModel h
  intro n _hn
  rw [inWeakAsymptoticStructureExact_iff]
  refine inWeakAsymptoticStructure_of_exists_tree le_rfl (linearIndependent_lpBasis ⊤ n)
    (norm_lpBasis_apply ⊤) fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hsq : (1 + δ) ^ 2 ≤ 1 * (1 + ε) := by
    have h1 : δ ≤ ε / 3 := min_le_left _ _
    have h2 : δ ≤ 1 := min_le_right _ _
    nlinarith
  obtain ⟨x, hx_null, hx_norm, hx_branch⟩ :=
    exists_weakNull_unrooted_ellInfty_of_box hBox n hδ
  exact ⟨x, hx_null, hx_norm, fun s hs ↦ areEquivTuples_mono_const hsq (hx_branch s hs)⟩

/-- **Good $\ell_\infty$-trees from a $c_0$-spreading model**: if `X` has a $c_0$-spreading model,
then `X` contains good $\ell_\infty$-trees of arbitrary height almost isometrically (requiring no
dual separability). -/
theorem hasAlmostIsometricGoodLpTrees_top_of_hasC0SpreadingModel
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasC0SpreadingModel X) :
    NormedSpace.HasAlmostIsometricGoodLpTrees ⊤ X := by
  have hBox := hasC0SpreadingBox_of_hasC0SpreadingModel h
  rw [hasAlmostIsometricGoodLpTrees_iff]
  intro n hn ε hε
  obtain ⟨x, hx_null, hx_norm, hx_branch⟩ :=
    exists_weakNull_unrooted_ellInfty_of_box hBox (n + 1) hε
  exact goodLpTree_of_unrooted_weak hn ⊤ hε x hx_null hx_norm hx_branch

/-- **Bundle-graph embeddability from a $c_0$-spreading model**: if a normed space `X` has a
$c_0$-spreading model, then $\ell_\infty^n \in \{X\}_n$ for every `n ≥ 1`, and every non-trivial
countably branching bundle graph bi-Lipschitz embeds into `X` with distortion strictly less than
`6 + ε` for every `ε > 0`. -/
theorem theorem_4_12_c0SpreadingModel
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HasC0SpreadingModel X) :
    (∀ n : ℕ, 1 ≤ n → InWeakAsymptoticStructureExact (X := X) (lpBasis ⊤ n)) ∧
      ∀ (G : SimpleGraph.BundleGraph), G.IsNonTrivial → ∀ ε : ℝ, 0 < ε →
        ∃ (D : ℝ) (f : G.Vert → X), D < 6 + ε ∧ Metric.IsBiLipschitzDistortion D f :=
  ⟨inWeakAsymptoticStructureExact_ellInfty_of_hasC0SpreadingModel h,
    fun G hG _ε hε ↦
      SimpleGraph.BundleGraph.exists_biLipschitz_lt_six_add_of_hasAlmostIsometricGoodLpTrees_top
        (hasAlmostIsometricGoodLpTrees_top_of_hasC0SpreadingModel h) G hG hε⟩

end C0SpreadingModels

end Papers.arxiv_2104_10494

end
