module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08257.AtomicFourier
public import Papers.arxiv_2112_08257.ContinuousAKNS

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Pole Gaps, Spike Step Approximations, and Piecewise-Constant AKNS Propagation

Extended pole sequences, gap decompositions, spike step approximations $u_\varepsilon$,
distributional convergence to finite sums of Dirac delta functions, exact piecewise-constant AKNS
propagation, and $\varepsilon \to 0$ factor limits in Section 3 of Pavle Saksida, *Discrete
nonlinear Fourier transforms and their inverses*, `arXiv:2112.08257`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Poles, gaps & atomic measures**: `deltaExtPole`, `strictMono_deltaExtPole`, `deltaGap`,
  `sum_deltaGap`, `deltaGap_pos`, `deltaMeasure`, `fourierAtomic_deltaMeasure`.
- **Spike approximation & distributional limit**: `spikeStep`, `pairwise_disjoint_spikeIcc`,
  `spikeStep_of_mem_Icc`, `spikeStep_of_notMem`, `integrableOn_spikeStep`,
  `tendsto_integral_spikeStep_mul`.
- **Step-product propagation & factor limits**: `spikeFreeLen`, `spikeFreeFactor`,
  `spikeRotFactor`, `spikeRotFactor_eq_qsuMatrix`, `aknsTransform_spikeStep`,
  `tendsto_spikeFreeFactor`, `tendsto_spikeRotFactor`.

## Source correspondence

- Section 3 (, , ,
  , lines 373--465).

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Function MeasureTheory Set
open scoped Interval Matrix Real Topology

namespace Papers.arxiv_2112_08257

/-! ### 1. Extended Poles, Gap Sequence, and Atomic Distribution -/

section PolesAndGaps

/-- Extended pole sequence $(0, x_0, \dots, x_{N-1}, 1)$ on `Fin (N + 2)`. -/
def deltaExtPole {N : ℕ} (x : Fin N → ℝ) (k : Fin (N + 2)) : ℝ :=
  if hk0 : (k : ℕ) = 0 then 0 else if hkN : (k : ℕ) = N + 1 then 1 else x ⟨(k : ℕ) - 1, by omega⟩

/-- Definitional unfolding of `deltaExtPole`. -/
theorem deltaExtPole_def {N : ℕ} (x : Fin N → ℝ) (k : Fin (N + 2)) :
    deltaExtPole x k = if hk0 : (k : ℕ) = 0 then 0
      else if hkN : (k : ℕ) = N + 1 then 1 else x ⟨(k : ℕ) - 1, by omega⟩ := by rfl

@[simp, grind =] theorem deltaExtPole_zero {N : ℕ} (x : Fin N → ℝ) : deltaExtPole x 0 = 0 := by
  simp [deltaExtPole_def]
@[simp, grind =] theorem deltaExtPole_last {N : ℕ} (x : Fin N → ℝ) :
    deltaExtPole x (Fin.last (N + 1)) = 1 := by simp [deltaExtPole_def, Fin.val_last]
@[simp, grind =] theorem deltaExtPole_succ_castSucc {N : ℕ} (x : Fin N → ℝ) (k : Fin N) :
    deltaExtPole x k.castSucc.succ = x k := by
  rw [deltaExtPole_def]
  have hk0 : ((k.castSucc.succ : Fin (N + 2)) : ℕ) ≠ 0 := by simp
  have hkN : ((k.castSucc.succ : Fin (N + 2)) : ℕ) ≠ N + 1 := by simp [Fin.val_succ]; omega
  simp only [hk0, hkN, ↓reduceDIte]; simp

/-- Every extended pole `deltaExtPole x k` lies in `[0, 1]` when `x` maps into `(0, 1)`. -/
theorem deltaExtPole_mem_Icc {N : ℕ} {x : Fin N → ℝ} (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1)
    (k : Fin (N + 2)) : deltaExtPole x k ∈ Icc (0 : ℝ) 1 := by
  rw [deltaExtPole_def]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact Ioo_subset_Icc_self (hx_mem _)

/-- Strict monotonicity of `deltaExtPole x` for strictly increasing `x` in `(0, 1)`. -/
theorem strictMono_deltaExtPole {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) : StrictMono (deltaExtPole x) := by
  rw [Fin.strictMono_iff_lt_succ]; intro i
  have hi : (i : ℕ) < N + 1 := i.isLt
  have hcs : ((i.castSucc : Fin (N + 2)) : ℕ) = (i : ℕ) := rfl
  have hsu : ((i.succ : Fin (N + 2)) : ℕ) = (i : ℕ) + 1 := rfl
  rw [deltaExtPole_def, deltaExtPole_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  · exact zero_lt_one
  · exact (hx_mem _).1
  · exact (hx_mem _).2
  · exact hx_mono (by rw [Fin.lt_def]; dsimp; omega)

/-- Consecutive pole gap $\Delta x_n = \mathrm{deltaExtPole}\,x\,(n + 1) -
\mathrm{deltaExtPole}\,x\,n$. -/
def deltaGap {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) : ℝ :=
  deltaExtPole x n.succ - deltaExtPole x n.castSucc

/-- Definitional unfolding of `deltaGap`. -/
theorem deltaGap_def {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) :
    deltaGap x n = deltaExtPole x n.succ - deltaExtPole x n.castSucc := by rfl

@[simp, grind =] theorem deltaGap_zero_len (x : Fin 0 → ℝ) : deltaGap x 0 = 1 := by
  change deltaExtPole x (Fin.last 1) - deltaExtPole x 0 = 1
  rw [deltaExtPole_last, deltaExtPole_zero, sub_zero]

/-- Initial gap formula $\Delta x_0 = x_0$ for `0 < N`. -/
theorem deltaGap_zero_of_pos {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    deltaGap x 0 = x ⟨0, hN⟩ := by
  rw [deltaGap_def, Fin.castSucc_zero, deltaExtPole_zero, sub_zero,
    show (0 : Fin (N + 1)).succ = (⟨0, hN⟩ : Fin N).castSucc.succ by ext; simp,
    deltaExtPole_succ_castSucc]

/-- Terminal gap formula $\Delta x_N = 1 - x_{N-1}$ for `0 < N`. -/
theorem deltaGap_last_of_pos {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    deltaGap x (Fin.last N) = 1 - x ⟨N - 1, by omega⟩ := by
  rw [deltaGap_def, Fin.succ_last, deltaExtPole_last,
    show (Fin.last N).castSucc = (⟨N - 1, by omega⟩ : Fin N).castSucc.succ by ext; simp; omega,
    deltaExtPole_succ_castSucc]

/-- Interior gap formula $\Delta x_{n+1} = x_{n+1} - x_n$ for `n : Fin (N - 1)`. -/
theorem deltaGap_succ_of_lt {N : ℕ} (x : Fin N → ℝ) (n : Fin (N - 1)) :
    deltaGap x ⟨(n : ℕ) + 1, by omega⟩ =
      x ⟨(n : ℕ) + 1, by omega⟩ - x ⟨(n : ℕ), by omega⟩ := by
  rw [deltaGap_def,
    show (⟨(n : ℕ) + 1, by omega⟩ : Fin (N + 1)).succ =
      (⟨(n : ℕ) + 1, by omega⟩ : Fin N).castSucc.succ by ext; simp,
    show (⟨(n : ℕ) + 1, by omega⟩ : Fin (N + 1)).castSucc =
      (⟨(n : ℕ), by omega⟩ : Fin N).castSucc.succ by ext; simp,
    deltaExtPole_succ_castSucc, deltaExtPole_succ_castSucc]

/-- Telescoping partial sum of `deltaGap x` up to `k : Fin (N + 2)`. -/
theorem sum_fin_deltaGap {N : ℕ} (x : Fin N → ℝ) (k : Fin (N + 2)) :
    (∑ j : Fin (k : ℕ), deltaGap x ⟨(j : ℕ), by omega⟩) = deltaExtPole x k := by
  rcases k with ⟨m, hm⟩; induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega), deltaGap_def]
    change deltaExtPole x ⟨m, by omega⟩ +
      (deltaExtPole x ⟨m + 1, hm⟩ - deltaExtPole x ⟨m, by omega⟩) = _; ring

/-- Cumulative sum $\sum_{k \le m} \Delta x_k = x_m$ recovering the `m`-th pole. -/
theorem sum_filter_le_deltaGap {N : ℕ} (x : Fin N → ℝ) (m : Fin N) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ (k : ℕ) ≤ (m : ℕ)), deltaGap x k) = x m := by
  rw [← deltaExtPole_succ_castSucc x m, ← sum_fin_deltaGap x m.castSucc.succ]
  have hm : ((m.castSucc.succ : Fin (N + 2)) : ℕ) = (m : ℕ) + 1 := rfl
  refine Finset.sum_bij (fun k hk ↦ ⟨(k : ℕ), by rw [hm]; simp at hk; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨(j : ℕ), by have := j.isLt; omega⟩, by have := j.isLt; simp; omega, rfl⟩)
    fun _ _ ↦ rfl

@[simp, grind =] theorem sum_deltaGap {N : ℕ} (x : Fin N → ℝ) :
    (∑ n : Fin (N + 1), deltaGap x n) = 1 := by
  simpa using sum_fin_deltaGap x (Fin.last (N + 1))

/-- Every pole gap `deltaGap x n` is strictly positive for strictly increasing `x` in `(0, 1)`. -/
theorem deltaGap_pos {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (n : Fin (N + 1)) : 0 < deltaGap x n :=
  sub_pos.mpr (strictMono_deltaExtPole hx_mono hx_mem Fin.castSucc_lt_succ)

/-- Every pole gap `deltaGap x n` is at most `1` when `x` maps into `(0, 1)`. -/
theorem deltaGap_le_one {N : ℕ} {x : Fin N → ℝ} (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1)
    (n : Fin (N + 1)) : deltaGap x n ≤ 1 := by
  rw [deltaGap_def]
  linarith [(deltaExtPole_mem_Icc hx_mem n.succ).2, (deltaExtPole_mem_Icc hx_mem n.castSucc).1]

/-- For `0 < N`, every pole gap `deltaGap x n` is strictly less than `1`. -/
theorem deltaGap_lt_one {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ m, x m ∈ Ioo (0 : ℝ) 1) (n : Fin (N + 1)) : deltaGap x n < 1 := by
  let m : Fin (N + 1) := if (n : ℕ) = 0 then ⟨1, by omega⟩ else 0
  have hmn : m ≠ n := by
    by_cases hn0 : (n : ℕ) = 0 <;> simp [m, hn0, Fin.ext_iff]; omega
  have hsum : deltaGap x n + deltaGap x m ≤ ∑ k : Fin (N + 1), deltaGap x k := by
    rw [← Finset.sum_pair hmn.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      (deltaGap_pos hx_mono hx_mem k).le
  linarith [sum_deltaGap x, deltaGap_pos hx_mono hx_mem m]

/-- Existence of a positive uniform lower bound on `deltaGap x`. -/
theorem exists_pos_le_deltaGap {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) : ∃ δ > 0, ∀ n : Fin (N + 1), δ ≤ deltaGap x n := by
  let s : Finset ℝ := Finset.univ.image (deltaGap x)
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  refine ⟨s.min' hs, ?_, fun n ↦ s.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ n))⟩
  obtain ⟨n, _, hmin⟩ := Finset.mem_image.mp (s.min'_mem hs)
  exact hmin ▸ deltaGap_pos hx_mono hx_mem n

/-- Finitely supported complex atomic distribution $\sum_{n=0}^{N-1} u_n \delta_{x_n}$ on `ℝ`. -/
noncomputable def deltaMeasure {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) : ℝ →₀ ℂ :=
  ∑ n : Fin N, Finsupp.single (x n) (u n)

/-- Definitional unfolding of `deltaMeasure`. -/
theorem deltaMeasure_def {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) :
    deltaMeasure x u = ∑ n : Fin N, Finsupp.single (x n) (u n) := by rfl

@[simp, grind =] theorem deltaMeasure_zero_len (x : Fin 0 → ℝ) (u : Fin 0 → ℂ) :
    deltaMeasure x u = 0 := by simp [deltaMeasure_def]
@[simp, grind =] theorem deltaMeasure_zero_weights {N : ℕ} (x : Fin N → ℝ) :
    deltaMeasure x 0 = 0 := by simp [deltaMeasure_def]
@[simp, grind =] theorem deltaMeasure_snoc {N : ℕ} (x₀ : Fin N → ℝ) (y : ℝ) (u₀ : Fin N → ℂ)
    (w : ℂ) : deltaMeasure (Fin.snoc x₀ y) (Fin.snoc u₀ w) =
      deltaMeasure x₀ u₀ + Finsupp.single y w := by
  simp [deltaMeasure_def, Fin.sum_univ_castSucc]
@[simp, grind =] theorem fourierAtomic_deltaMeasure {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ)
    (z : ℝ) : fourierAtomic (deltaMeasure x u) z =
      ∑ n : Fin N, u n * Complex.exp (-2 * Real.pi * Complex.I * x n * z) := by
  rw [deltaMeasure_def, fourierAtomic_finset_sum]; simp

/-- Evaluation of `deltaMeasure x u` at `x n` for injective `x`. -/
theorem deltaMeasure_apply_of_injective {N : ℕ} {x : Fin N → ℝ} (hx : Injective x)
    (u : Fin N → ℂ) (n : Fin N) : deltaMeasure x u (x n) = u n := by
  have hsum : ∀ s : Finset (Fin N), (∑ m ∈ s, Finsupp.single (x m) (u m)) (x n) =
      ∑ m ∈ s, (Finsupp.single (x m) (u m)) (x n) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih => rw [Finset.sum_insert hm, Finsupp.add_apply, ih, Finset.sum_insert hm]
  rw [deltaMeasure_def, hsum, Finset.sum_eq_single n]
  · simp
  · exact fun m _ hmn ↦ Finsupp.single_eq_of_ne (hx.ne hmn.symm)
  · exact fun hn ↦ absurd (Finset.mem_univ n) hn

/-- Evaluation of `deltaMeasure x u` at `x n` for strictly increasing `x`. -/
theorem deltaMeasure_apply_of_strictMono {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (u : Fin N → ℂ) (n : Fin N) : deltaMeasure x u (x n) = u n :=
  deltaMeasure_apply_of_injective hx.injective u n

end PolesAndGaps

/-! ### 2. Spike Step Approximation and Distributional Convergence -/

section SpikeStep

/-- Piecewise-constant spike step function
$u_\varepsilon(t) = \sum_{n=0}^{N-1} \varepsilon^{-1} u_n
\mathbf{1}_{[x_n - \varepsilon/2,\, x_n + \varepsilon/2]}(t)$. -/
noncomputable def spikeStep {N : ℕ} (ε : ℝ) (x : Fin N → ℝ) (u : Fin N → ℂ) (t : ℝ) : ℂ :=
  ∑ n : Fin N, if t ∈ Icc (x n - ε / 2) (x n + ε / 2) then (ε : ℂ)⁻¹ * u n else 0

/-- Definitional unfolding of `spikeStep`. -/
theorem spikeStep_def {N : ℕ} (ε : ℝ) (x : Fin N → ℝ) (u : Fin N → ℂ) (t : ℝ) :
    spikeStep ε x u t =
      ∑ n : Fin N, if t ∈ Icc (x n - ε / 2) (x n + ε / 2) then (ε : ℂ)⁻¹ * u n else 0 := by rfl

@[simp, grind =] theorem spikeStep_zero_len (ε : ℝ) (x : Fin 0 → ℝ) (u : Fin 0 → ℂ) (t : ℝ) :
    spikeStep ε x u t = 0 := by simp [spikeStep_def]
@[simp, grind =] theorem spikeStep_zero_eps {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (t : ℝ) :
    spikeStep 0 x u t = 0 := by simp [spikeStep_def]

/-- Every spike interval `[x n - ε / 2, x n + ε / 2]` lies inside `(0, 1)` when
`ε < deltaGap x k`. -/
theorem spikeIcc_subset_Ioo {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_gap : ∀ k : Fin (N + 1), ε < deltaGap x k) (n : Fin N) :
    Icc (x n - ε / 2) (x n + ε / 2) ⊆ Ioo (0 : ℝ) 1 := by
  have hN : 0 < N := n.pos
  have h0 : ε < x ⟨0, hN⟩ := by simpa [deltaGap_zero_of_pos hN x] using hε_gap 0
  have hlast : ε < 1 - x ⟨N - 1, by omega⟩ := by
    simpa [deltaGap_last_of_pos hN x] using hε_gap (Fin.last N)
  have hle0 : x ⟨0, hN⟩ ≤ x n := hx_mono.monotone (by simp only [Fin.le_def]; omega)
  have hleN : x n ≤ x ⟨N - 1, by omega⟩ := hx_mono.monotone (by simp only [Fin.le_def]; omega)
  exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma spike_right_lt_spike_left {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    {ε : ℝ} (hε_gap : ∀ k : Fin (N + 1), ε < deltaGap x k) {m n : Fin N} (hmn : m < n) :
    x m + ε / 2 < x n - ε / 2 := by
  have hm1 : (m : ℕ) + 1 < N := by omega
  have hgap : ε < x ⟨(m : ℕ) + 1, hm1⟩ - x m :=
    (hε_gap ⟨(m : ℕ) + 1, by omega⟩).trans_eq (deltaGap_succ_of_lt x ⟨(m : ℕ), by omega⟩)
  have hle : x ⟨(m : ℕ) + 1, hm1⟩ ≤ x n := hx_mono.monotone (by simp only [Fin.le_def]; omega)
  linarith

/-- Pairwise disjointness of the closed spike intervals `[x n - ε / 2, x n + ε / 2]`. -/
theorem pairwise_disjoint_spikeIcc {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    {ε : ℝ} (hε_gap : ∀ k : Fin (N + 1), ε < deltaGap x k) :
    Pairwise fun m n : Fin N ↦
      Disjoint (Icc (x m - ε / 2) (x m + ε / 2)) (Icc (x n - ε / 2) (x n + ε / 2)) := by
  intro m n hmn; rw [Set.disjoint_iff]; rintro t ⟨htm, htn⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · linarith [spike_right_lt_spike_left hx_mono hε_gap hlt, htm.2, htn.1]
  · exact hmn rfl
  · linarith [spike_right_lt_spike_left hx_mono hε_gap hgt, htn.2, htm.1]

/-- Value of `spikeStep ε x u` on the `n`-th spike interval `[x n - ε / 2, x n + ε / 2]`. -/
theorem spikeStep_of_mem_Icc {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (u : Fin N → ℂ) {ε : ℝ} (hε_gap : ∀ k : Fin (N + 1), ε < deltaGap x k) {n : Fin N} {t : ℝ}
    (ht : t ∈ Icc (x n - ε / 2) (x n + ε / 2)) :
    spikeStep ε x u t = (ε : ℂ)⁻¹ * u n := by
  rw [spikeStep_def, Finset.sum_eq_single n]
  · simp [ht]
  · intro m _ hmn
    simp [show t ∉ Icc (x m - ε / 2) (x m + ε / 2) from
      fun htm ↦ Set.disjoint_left.mp (pairwise_disjoint_spikeIcc hx_mono hε_gap hmn) htm ht]
  · exact fun hn ↦ absurd (Finset.mem_univ n) hn

/-- Vanishing of `spikeStep ε x u` outside the union of spike intervals. -/
theorem spikeStep_of_notMem {N : ℕ} (ε : ℝ) (x : Fin N → ℝ) (u : Fin N → ℂ) {t : ℝ}
    (ht : t ∉ ⋃ n : Fin N, Icc (x n - ε / 2) (x n + ε / 2)) :
    spikeStep ε x u t = 0 := by
  rw [spikeStep_def]; refine Finset.sum_eq_zero fun n _ ↦ ?_
  simp [show t ∉ Icc (x n - ε / 2) (x n + ε / 2) from fun h ↦ ht (Set.mem_iUnion.mpr ⟨n, h⟩)]

/-- Lebesgue integrability of `spikeStep ε x u` on `[0, 1]`. -/
theorem integrableOn_spikeStep {N : ℕ} (ε : ℝ) (x : Fin N → ℝ) (u : Fin N → ℂ) :
    IntegrableOn (spikeStep ε x u) (Icc 0 1) := by
  suffices ∀ s : Finset (Fin N), IntegrableOn (fun t ↦ ∑ n ∈ s,
      (Icc (x n - ε / 2) (x n + ε / 2)).indicator (fun _ ↦ (ε : ℂ)⁻¹ * u n) t) (Icc 0 1) from
    (this Finset.univ).congr_fun (fun t _ ↦ by simp [spikeStep_def, Set.indicator_apply])
      measurableSet_Icc
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert n s hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc).add ih

private lemma intervalIntegral_indicator_Icc_of_subset {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1) (g : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, if t ∈ Icc a b then g t else 0) = ∫ t in a..b, g t := by
  have hind : (fun t ↦ if t ∈ Icc a b then g t else 0) = (Icc a b).indicator g := by
    ext t; simp [Set.indicator_apply]
  have hinter : Icc a b ∩ Ioc 0 1 = Icc a b :=
    inter_eq_left.mpr fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  rw [intervalIntegral.integral_of_le zero_le_one, hind,
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Icc, hinter,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma tendsto_single_spike_integral {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1,
      if t ∈ Icc (x₀ - ε / 2) (x₀ + ε / 2) then (ε : ℂ)⁻¹ * φ t else 0) (𝓝[>] 0) (𝓝 (φ x₀)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousAt_iff.mp (hφ.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)) (δ / 2) (half_pos hδ)
  have hη : 0 < min (2 * r) (min (2 * x₀) (2 * (1 - x₀))) :=
    lt_min (by positivity) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  filter_upwards [Ioo_mem_nhdsGT hη] with ε ⟨hε_pos, hε_lt⟩
  have hε_r : ε < 2 * r := hε_lt.trans_le (min_le_left _ _)
  have ha : 0 < x₀ - ε / 2 := by
    linarith [hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hb : x₀ + ε / 2 ≤ 1 := by
    linarith [hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have hab : x₀ - ε / 2 ≤ x₀ + ε / 2 := by linarith
  have hφ_int : IntervalIntegrable φ volume (x₀ - ε / 2) (x₀ + ε / 2) :=
    (hφ.mono (Icc_subset_Icc ha.le hb)).intervalIntegrable_of_Icc hab
  have hconst : (ε : ℂ)⁻¹ * (∫ _ in (x₀ - ε / 2)..(x₀ + ε / 2), φ x₀) = φ x₀ := by
    rw [intervalIntegral.integral_const, show (x₀ + ε / 2) - (x₀ - ε / 2) = ε by ring,
      Complex.real_smul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hε_pos.ne')]
  rw [intervalIntegral_indicator_Icc_of_subset ha hab hb, intervalIntegral.integral_const_mul,
    dist_eq_norm, ← hconst, ← mul_sub,
    ← intervalIntegral.integral_sub hφ_int intervalIntegrable_const, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
  have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / 2)
    (a := x₀ - ε / 2) (b := x₀ + ε / 2) (f := fun t ↦ φ t - φ x₀) fun t ht ↦ by
      rw [uIoc_of_le hab] at ht; rw [← dist_eq_norm]
      exact (hr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).le
  rw [show (x₀ + ε / 2) - (x₀ - ε / 2) = ε by ring, abs_of_pos hε_pos] at hbnd
  calc ε⁻¹ * ‖∫ t in (x₀ - ε / 2)..(x₀ + ε / 2), (φ t - φ x₀)‖
    _ ≤ ε⁻¹ * ((δ / 2) * ε) := mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr hε_pos.le)
    _ = δ / 2 := by field_simp [hε_pos.ne']
    _ < δ := half_lt_self hδ

/-- Distributional convergence of `spikeStep ε x u` to $\sum_{n=0}^{N-1} u_n \delta_{x_n}$ on
continuous test functions `φ` on `[0, 1]`. -/
theorem tendsto_integral_spikeStep_mul {N : ℕ} {x : Fin N → ℝ}
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1, spikeStep ε x u t * φ t)
      (𝓝[>] 0) (𝓝 (∑ n : Fin N, u n * φ (x n))) := by
  have hrewrite : ∀ ε : ℝ, (∫ t in (0 : ℝ)..1, spikeStep ε x u t * φ t) =
      ∑ n : Fin N, u n * ∫ t in (0 : ℝ)..1,
        if t ∈ Icc (x n - ε / 2) (x n + ε / 2) then (ε : ℂ)⁻¹ * φ t else 0 := fun ε ↦ by
    have hfun : (fun t ↦ spikeStep ε x u t * φ t) = fun t ↦ ∑ n : Fin N,
        u n * (if t ∈ Icc (x n - ε / 2) (x n + ε / 2) then (ε : ℂ)⁻¹ * φ t else 0) := by
      ext t; rw [spikeStep_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_const_mul _ _
    · intro n _; rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      have hind : (fun t ↦ u n *
          if t ∈ Icc (x n - ε / 2) (x n + ε / 2) then (ε : ℂ)⁻¹ * φ t else 0) =
          (Icc (x n - ε / 2) (x n + ε / 2)).indicator (fun t ↦ u n * ((ε : ℂ)⁻¹ * φ t)) := by
        ext t; simp [Set.indicator_apply]
      rw [hind]
      exact ((continuousOn_const.mul (continuousOn_const.mul hφ)).integrableOn_Icc).indicator
        measurableSet_Icc
  suffices ∀ s : Finset (Fin N), Tendsto (fun ε : ℝ ↦ ∑ n ∈ s, u n * ∫ t in (0 : ℝ)..1,
      if t ∈ Icc (x n - ε / 2) (x n + ε / 2) then (ε : ℂ)⁻¹ * φ t else 0)
      (𝓝[>] 0) (𝓝 (∑ n ∈ s, u n * φ (x n))) by simpa [hrewrite] using this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert n s hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact ((tendsto_single_spike_integral (hx_mem n) hφ).const_mul (u n)).add ih

end SpikeStep

/-! ### 3. Step-Product AKNS Propagation and $\varepsilon \to 0$ Factor Limits -/

section StepProductAndLimits

/-- Length of the `n`-th spike-free subinterval of `[0, 1]` for `spikeStep ε x u`. -/
noncomputable def spikeFreeLen {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) (ε : ℝ) : ℝ :=
  (if (n : ℕ) = N then 1 else deltaExtPole x n.succ - ε / 2) -
    (if (n : ℕ) = 0 then 0 else deltaExtPole x n.castSucc + ε / 2)

/-- Definitional unfolding of `spikeFreeLen`. -/
theorem spikeFreeLen_def {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) (ε : ℝ) :
    spikeFreeLen x n ε = (if (n : ℕ) = N then 1 else deltaExtPole x n.succ - ε / 2) -
      (if (n : ℕ) = 0 then 0 else deltaExtPole x n.castSucc + ε / 2) := by rfl

@[simp, grind =] theorem spikeFreeLen_zero_len (x : Fin 0 → ℝ) (ε : ℝ) :
    spikeFreeLen x 0 ε = 1 := by simp [spikeFreeLen_def]
@[simp, grind =] theorem spikeFreeLen_zero_eps {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) :
    spikeFreeLen x n 0 = deltaGap x n := by
  rw [spikeFreeLen_def, deltaGap_def]; split_ifs with hN h0 h0'
  · rw [show n = Fin.last N from Fin.ext hN, Fin.succ_last, deltaExtPole_last,
      show Fin.last N = (0 : Fin (N + 1)) from Fin.ext (hN.symm ▸ h0), Fin.castSucc_zero,
      deltaExtPole_zero]
  · rw [show n = Fin.last N from Fin.ext hN, Fin.succ_last, deltaExtPole_last]; ring
  · rw [show n = 0 from Fin.ext h0', Fin.castSucc_zero, deltaExtPole_zero]; ring
  · ring

/-- Decomposition `spikeFreeLen x n ε = deltaGap x n - ε̃` for `0 < N`. -/
theorem spikeFreeLen_eq_deltaGap_sub {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (n : Fin (N + 1))
    (ε : ℝ) :
    spikeFreeLen x n ε = deltaGap x n - (if (n : ℕ) = 0 ∨ (n : ℕ) = N then ε / 2 else ε) := by
  rw [spikeFreeLen_def, deltaGap_def]
  by_cases hn0 : (n : ℕ) = 0
  · simp only [hn0, hN.ne, true_or, ↓reduceIte, show n.castSucc = 0 from Fin.ext (by simp [hn0]),
      deltaExtPole_zero]; ring
  · by_cases hnN : (n : ℕ) = N
    · simp only [hnN, hN.ne', or_true, ↓reduceIte,
        show n.succ = Fin.last (N + 1) from Fin.ext (by simp [hnN]), deltaExtPole_last]; ring
    · simp only [hn0, hnN, or_self, ↓reduceIte]; ring

section ExpFactors
open scoped Matrix.Norms.L2Operator

/-- Free propagation factor $\mathcal{E}_n(\varepsilon, z)$ across the `n`-th spike-free
subinterval. -/
noncomputable def spikeFreeFactor {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) (ε z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (spikeFreeLen x n ε • aknsLax 0 z)

/-- Definitional unfolding of `spikeFreeFactor`. -/
theorem spikeFreeFactor_def {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) (ε z : ℝ) :
    spikeFreeFactor x n ε z = NormedSpace.exp (spikeFreeLen x n ε • aknsLax 0 z) := by rfl

/-- Diagonal phase-matrix evaluation of `spikeFreeFactor x n ε z`. -/
theorem spikeFreeFactor_eq_phaseMatrix {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) (ε z : ℝ) :
    spikeFreeFactor x n ε z = phaseMatrix (spikeFreeLen x n ε) z := by
  rw [spikeFreeFactor_def, exp_smul_aknsLax_zero]

@[simp, grind =] theorem spikeFreeFactor_zero_eps {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1))
    (z : ℝ) : spikeFreeFactor x n 0 z = phaseMatrix (deltaGap x n) z := by
  rw [spikeFreeFactor_eq_phaseMatrix, spikeFreeLen_zero_eps]

/-- Spike rotation factor $\mathcal{R}_n(\varepsilon, z) =
\exp(\mathrm{qsuMatrix}(\varepsilon \pi i z, u))$. -/
noncomputable def spikeRotFactor (u : ℂ) (ε z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (qsuMatrix (ε * Real.pi * Complex.I * z) u)

/-- Definitional unfolding of `spikeRotFactor`. -/
theorem spikeRotFactor_def (u : ℂ) (ε z : ℝ) :
    spikeRotFactor u ε z = NormedSpace.exp (qsuMatrix (ε * Real.pi * Complex.I * z) u) := by rfl

/-- Identification of `exp(ε • aknsLax (ε⁻¹ * u) z)` with `spikeRotFactor u ε z` for `ε ≠ 0`. -/
theorem spikeRotFactor_eq_exp_smul_aknsLax (u : ℂ) {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    NormedSpace.exp (ε • aknsLax ((ε : ℂ)⁻¹ * u) z) = spikeRotFactor u ε z := by
  rw [aknsLax_def, qsuMatrix_real_smul, spikeRotFactor_def]; congr 2
  · simp [Complex.real_smul]; ring
  · rw [Complex.real_smul, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hε)]

/-- Explicit quaternionic block closed form of `spikeRotFactor u ε z`. -/
theorem spikeRotFactor_eq_qsuMatrix (u : ℂ) (ε z : ℝ) :
    spikeRotFactor u ε z = qsuMatrix
      ((Real.cos (Real.sqrt (‖u‖ ^ 2 + (ε * Real.pi * z) ^ 2)) : ℂ) +
        Complex.I * (ε * Real.pi * z) * Real.sinc (Real.sqrt (‖u‖ ^ 2 + (ε * Real.pi * z) ^ 2)))
      (u * Real.sinc (Real.sqrt (‖u‖ ^ 2 + (ε * Real.pi * z) ^ 2))) := by
  rw [spikeRotFactor_def, exp_aknsLax_spike]

@[simp, grind =] theorem spikeRotFactor_zero_eps (u : ℂ) (z : ℝ) :
    spikeRotFactor u 0 z = rotMatrix u := by
  rw [spikeRotFactor_def]; simpa using exp_aknsLax_zero_freq u

private noncomputable def spikeFreeLeft {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) (ε : ℝ) : ℝ :=
  if (n : ℕ) = 0 then 0 else deltaExtPole x n.castSucc + ε / 2
private noncomputable def spikeFreeRight {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) (ε : ℝ) : ℝ :=
  if (n : ℕ) = N then 1 else deltaExtPole x n.succ - ε / 2

private lemma spikeStep_eq_zero_on_freeIoo {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (u : Fin N → ℂ) (n : Fin (N + 1)) (ε : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (spikeFreeLeft x n ε) (spikeFreeRight x n ε)) : spikeStep ε x u t = 0 := by
  refine spikeStep_of_notMem ε x u fun hmem ↦ ?_
  obtain ⟨m, htm⟩ := Set.mem_iUnion.mp hmem
  rcases lt_or_ge (m : ℕ) (n : ℕ) with hlt | hge
  · have hn0 : (n : ℕ) ≠ 0 := by omega
    have hcs : n.castSucc = (⟨(n : ℕ) - 1, by omega⟩ : Fin N).castSucc.succ := by ext; simp; omega
    have hl : spikeFreeLeft x n ε = x ⟨(n : ℕ) - 1, by omega⟩ + ε / 2 := by
      simp only [spikeFreeLeft, hn0, ↓reduceIte, hcs, deltaExtPole_succ_castSucc]
    linarith [ht.1, htm.2, hl, hx_mono.monotone (show m ≤ ⟨(n : ℕ) - 1, by omega⟩ by
      simp only [Fin.le_def]; omega)]
  · have hnN : (n : ℕ) ≠ N := by omega
    have hs : n.succ = (⟨(n : ℕ), by omega⟩ : Fin N).castSucc.succ := by ext; simp
    have hr : spikeFreeRight x n ε = x ⟨(n : ℕ), by omega⟩ - ε / 2 := by
      simp only [spikeFreeRight, hnN, ↓reduceIte, hs, deltaExtPole_succ_castSucc]
    linarith [ht.2, htm.1, hr, hx_mono.monotone (show (⟨(n : ℕ), by omega⟩ : Fin N) ≤ m by
      simp only [Fin.le_def]; exact hge)]

private lemma spikeFree_bounds {N : ℕ} {x : Fin N → ℝ} (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_gap : ∀ n : Fin (N + 1), ε < deltaGap x n) (n : Fin (N + 1)) :
    0 ≤ spikeFreeLeft x n ε ∧ spikeFreeLeft x n ε ≤ spikeFreeRight x n ε ∧
      spikeFreeRight x n ε ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · fin_cases n; simp [spikeFreeLeft, spikeFreeRight]
  · have hlen : 0 ≤ spikeFreeLen x n ε := by
      rw [spikeFreeLen_eq_deltaGap_sub (Nat.pos_of_ne_zero hN0)]
      have hg := hε_gap n; split_ifs <;> linarith
    have h0 : 0 ≤ spikeFreeLeft x n ε := by
      dsimp [spikeFreeLeft]; split_ifs
      · exact le_rfl
      · linarith [(deltaExtPole_mem_Icc hx_mem n.castSucc).1]
    have h1 : spikeFreeRight x n ε ≤ 1 := by
      dsimp [spikeFreeRight]; split_ifs
      · exact le_rfl
      · linarith [(deltaExtPole_mem_Icc hx_mem n.succ).2]
    exact ⟨h0, by change 0 ≤ spikeFreeRight x n ε - spikeFreeLeft x n ε at hlen; linarith, h1⟩

/-- Exact piecewise-constant AKNS matrix-exponential product representation of
`aknsTransform (spikeStep ε x u) z`. -/
theorem aknsTransform_spikeStep {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_gap : ∀ n : Fin (N + 1), ε < deltaGap x n) (z : ℝ) :
    aknsTransform (spikeStep ε x u) z =
      ((List.finRange N).reverse.map fun n ↦
        spikeFreeFactor x n.succ ε z * spikeRotFactor (u n) ε z).prod *
        spikeFreeFactor x 0 ε z := by
  have hint := integrableOn_spikeStep ε x u
  have hfree : ∀ k : Fin (N + 1), aknsPropagator (spikeStep ε x u) z (spikeFreeRight x k ε) =
      spikeFreeFactor x k ε z * aknsPropagator (spikeStep ε x u) z (spikeFreeLeft x k ε) :=
    fun k ↦ let ⟨h0, hle, h1⟩ := spikeFree_bounds hx_mem hε_pos hε_gap k
      aknsPropagator_eq_exp_mul_of_eqOn_Ioo hint h0 hle h1
        (fun _ ht ↦ spikeStep_eq_zero_on_freeIoo hx_mono u k ε ht) z
  have hspike : ∀ n : Fin N, aknsPropagator (spikeStep ε x u) z (spikeFreeLeft x n.succ ε) =
      spikeRotFactor (u n) ε z *
        aknsPropagator (spikeStep ε x u) z (spikeFreeRight x n.castSucc ε) := fun n ↦ by
    have hn0 : ((n.succ : Fin (N + 1)) : ℕ) ≠ 0 := by simp
    have hs : (n.succ : Fin (N + 1)).castSucc = n.castSucc.succ := by ext; simp
    have hnN : (n.castSucc : ℕ) ≠ N := by simp; omega
    have hsub := spikeIcc_subset_Ioo hx_mono hε_pos hε_gap n
    simp only [spikeFreeLeft, hn0, ↓reduceIte, hs, spikeFreeRight, hnN,
      deltaExtPole_succ_castSucc]
    rw [aknsPropagator_eq_exp_mul_of_eqOn_Ioo hint (hsub ⟨le_rfl, by linarith⟩).1.le (by linarith)
      (hsub ⟨by linarith, le_rfl⟩).2.le
      (fun _ ht ↦ spikeStep_of_mem_Icc hx_mono u hε_gap (Ioo_subset_Icc_self ht)) z,
      show (x n + ε / 2) - (x n - ε / 2) = ε by ring,
      spikeRotFactor_eq_exp_smul_aknsLax (u n) hε_pos.ne' z]
  have hind : ∀ m : ℕ, (hm : m ≤ N) →
      aknsPropagator (spikeStep ε x u) z (spikeFreeRight x ⟨m, by omega⟩ ε) =
        (((List.finRange N).take m).reverse.map fun n ↦
          spikeFreeFactor x n.succ ε z * spikeRotFactor (u n) ε z).prod *
          spikeFreeFactor x 0 ε z := fun m hm ↦ by
    induction m with
    | zero =>
      rw [show (⟨0, by omega⟩ : Fin (N + 1)) = 0 from rfl, hfree 0,
        show spikeFreeLeft x 0 ε = 0 by simp [spikeFreeLeft], aknsPropagator_zero]; simp
    | succ m ih =>
      have hmlt : m < (List.finRange N).length := by rw [List.length_finRange]; omega
      let nm : Fin N := ⟨m, by omega⟩
      rw [show (⟨m + 1, by omega⟩ : Fin (N + 1)) = nm.succ from rfl, hfree nm.succ, hspike nm,
        show nm.castSucc = (⟨m, by omega⟩ : Fin (N + 1)) from rfl, ih (by omega),
        List.take_succ_eq_append_getElem hmlt, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.prod_cons, List.getElem_finRange]
      change spikeFreeFactor x nm.succ ε z * (spikeRotFactor (u nm) ε z * _) =
        (spikeFreeFactor x nm.succ ε z * spikeRotFactor (u nm) ε z) * _ * _
      simp only [mul_assoc]
  have htop := hind N le_rfl
  rwa [show spikeFreeRight x ⟨N, by omega⟩ ε = 1 by simp [spikeFreeRight],
    show (List.finRange N).take N = List.finRange N by simp [List.length_finRange],
    ← aknsTransform_def] at htop

end ExpFactors

private lemma continuous_qsuMatrix_uncurry : Continuous (fun p : ℂ × ℂ ↦ qsuMatrix p.1 p.2) := by
  simp_rw [qsuMatrix_def]; refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [Matrix.of_apply] <;> fun_prop
private lemma continuous_phaseMatrix_left (z : ℝ) : Continuous (fun t : ℝ ↦ phaseMatrix t z) := by
  simp_rw [phaseMatrix_def]; exact continuous_qsuMatrix_uncurry.comp
    (f := fun t : ℝ ↦ (Complex.exp (Real.pi * Complex.I * t * z), (0 : ℂ))) (by fun_prop)
/-- Limit $\lim_{\varepsilon \to 0} \mathcal{E}_n(\varepsilon, z) = E(\Delta x_n, z)$. -/
theorem tendsto_spikeFreeFactor {N : ℕ} (x : Fin N → ℝ) (n : Fin (N + 1)) (z : ℝ) :
    Tendsto (fun ε : ℝ ↦ spikeFreeFactor x n ε z) (𝓝 0) (𝓝 (phaseMatrix (deltaGap x n) z)) := by
  have hlen : Continuous (spikeFreeLen x n) := by
    rw [show spikeFreeLen x n = _ from funext (spikeFreeLen_def x n)]; split_ifs <;> fun_prop
  have hcont : Continuous (fun ε : ℝ ↦ spikeFreeFactor x n ε z) := by
    simp_rw [spikeFreeFactor_eq_phaseMatrix]; exact (continuous_phaseMatrix_left z).comp hlen
  simpa [spikeFreeFactor_zero_eps] using hcont.tendsto 0

/-- Limit $\lim_{\varepsilon \to 0} \mathcal{R}_n(\varepsilon, z) = R(u)$. -/
theorem tendsto_spikeRotFactor (u : ℂ) (z : ℝ) :
    Tendsto (fun ε : ℝ ↦ spikeRotFactor u ε z) (𝓝 0) (𝓝 (rotMatrix u)) := by
  let A : ℝ → ℝ := fun ε ↦ Real.sqrt (‖u‖ ^ 2 + (ε * Real.pi * z) ^ 2)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hsinc : Continuous (fun ε ↦ Real.sinc (A ε)) := Real.continuous_sinc.comp hA
  have hcont : Continuous (fun ε : ℝ ↦ spikeRotFactor u ε z) := by
    simp_rw [spikeRotFactor_eq_qsuMatrix]
    refine continuous_qsuMatrix_uncurry.comp (f := fun ε : ℝ ↦
      ((Real.cos (A ε) : ℂ) + Complex.I * (ε * Real.pi * z) * (Real.sinc (A ε) : ℂ),
        u * (Real.sinc (A ε) : ℂ))) (Continuous.prodMk ?_ (continuous_const.mul
          (Complex.continuous_ofReal.comp hsinc)))
    exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hA)).add
      ((by fun_prop : Continuous fun ε : ℝ ↦ Complex.I * (ε * Real.pi * z)).mul
        (Complex.continuous_ofReal.comp hsinc))
  simpa [spikeRotFactor_zero_eps] using hcont.tendsto 0

end StepProductAndLimits

end Papers.arxiv_2112_08257

end
