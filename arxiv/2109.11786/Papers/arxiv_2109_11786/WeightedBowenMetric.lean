module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.ExpGrowth

/-!
# Weighted Bowen Tower Metrics and Time Horizons

This module develops the metric and topological apparatus for finite factor towers of dynamical
systems `(X i, T i)` (`i : Fin (m + 1)`, with `m : ℕ` so the tower has `m + 1 ≥ 1` levels,
covering `k ≥ 2` when `1 ≤ m`) linked by factor maps `π i : X i.castSucc → X i.succ` and weighted
by `a : Fin (m + 1) → ℝ`:

- composed tower projections `towerProj` from `X 0` to `X i`, continuity, semiconjugacy, and
  iterate commutation;
- weight prefix sums `weightPrefixSum` and weighted time horizons `weightedHorizon`;
- the weighted Bowen dynamical distance `weightedBowenDist`, open weighted Bowen balls
  `weightedBowenBall`, pseudometric and metric space structures `weightedBowenPseudoMetricSpace`
  and `weightedBowenMetricSpace`, and topology compatibility (`isOpen_iff_weightedBowenDist`,
  `weightedBowenMetricSpace_toTopologicalSpace`, `weightedBowenMetricSpaceWithTopology`).

## Main declarations

- `Papers.arxiv_2109_11786.towerProj`, `Papers.arxiv_2109_11786.continuous_towerProj`,
  `Papers.arxiv_2109_11786.semiconj_towerProj`, `Papers.arxiv_2109_11786.towerProj_iterate`:
  tower factor projections and equivariance.
- `Papers.arxiv_2109_11786.weightPrefixSum`, `Papers.arxiv_2109_11786.weightedHorizon`,
  `Papers.arxiv_2109_11786.weightedHorizon_mul_ge`,
  `Papers.arxiv_2109_11786.weightedHorizon_mul_le`,
  `Papers.arxiv_2109_11786.weightedHorizon_le_mul`: prefix weights and horizons.
- `Papers.arxiv_2109_11786.weightedBowenDist`, `Papers.arxiv_2109_11786.weightedBowenBall`,
  `Papers.arxiv_2109_11786.weightedBowenPseudoMetricSpace`,
  `Papers.arxiv_2109_11786.weightedBowenMetricSpace`,
  `Papers.arxiv_2109_11786.isOpen_iff_weightedBowenDist`,
  `Papers.arxiv_2109_11786.weightedBowenMetricSpace_toTopologicalSpace`,
  `Papers.arxiv_2109_11786.weightedBowenMetricSpaceWithTopology`: weighted Bowen metric, balls,
  and induced topology.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 70–95):

- Tower setup and factor projections `τ_i`: `Papers.arxiv_2109_11786.towerProj`,
  `Papers.arxiv_2109_11786.semiconj_towerProj`, `Papers.arxiv_2109_11786.towerProj_iterate`.
- Definition `` ($\mathbf{a}$-weighted Bowen ball $B_n^{\mathbf{a}}(x, \epsilon)$):
  `Papers.arxiv_2109_11786.weightedBowenBall`,
  `Papers.arxiv_2109_11786.mem_weightedBowenBall_iff_weightedBowenDist_lt`.
- Weighted Bowen metric $d_n^{\mathbf{a}}$: `Papers.arxiv_2109_11786.weightedBowenDist`,
  `Papers.arxiv_2109_11786.weightedBowenMetricSpace`,
  `Papers.arxiv_2109_11786.weightedBowenMetricSpace_toTopologicalSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Set Filter Topology ExpGrowth ENNReal
open scoped NNReal ENNReal

variable {m : ℕ} {X : Fin (m + 1) → Type*}

section TowerAndHorizons

/-- Composed factor projection `X 0 → X i` along a finite tower of maps
`π : ∀ i : Fin m, X i.castSucc → X i.succ`, defined recursively with `towerProj π 0 = id` and
`towerProj π i.succ = π i ∘ towerProj π i.castSucc`. -/
def towerProj (π : ∀ i : Fin m, X i.castSucc → X i.succ) (i : Fin (m + 1)) : X 0 → X i :=
  Fin.induction id (fun i f ↦ π i ∘ f) i

/-- Definitional unfolding of `towerProj`. -/
lemma towerProj_def (π : ∀ i : Fin m, X i.castSucc → X i.succ) (i : Fin (m + 1)) :
    towerProj π i = Fin.induction id (fun i f ↦ π i ∘ f) i := rfl

@[simp, grind =]
lemma towerProj_zero (π : ∀ i : Fin m, X i.castSucc → X i.succ) : towerProj π 0 = id :=
  Fin.induction_zero _ _

@[grind =]
lemma towerProj_zero_apply (π : ∀ i : Fin m, X i.castSucc → X i.succ) (x : X 0) :
    towerProj π 0 x = x := rfl

@[simp, grind =]
lemma towerProj_succ (π : ∀ i : Fin m, X i.castSucc → X i.succ) (i : Fin m) :
    towerProj π i.succ = π i ∘ towerProj π i.castSucc :=
  Fin.induction_succ _ _ i

@[grind =]
lemma towerProj_succ_apply (π : ∀ i : Fin m, X i.castSucc → X i.succ) (i : Fin m) (x : X 0) :
    towerProj π i.succ x = π i (towerProj π i.castSucc x) := by
  rw [towerProj_succ]; rfl

/-- Each composed tower projection `towerProj π i` is continuous whenever every step map
`π j` is continuous. -/
theorem continuous_towerProj [∀ i, TopologicalSpace (X i)]
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    (i : Fin (m + 1)) : Continuous (towerProj π i) := by
  induction i using Fin.induction with
  | zero => simpa using continuous_id
  | succ i ih => rw [towerProj_succ]; exact (hπ i).comp ih

/-- Each composed tower projection `towerProj π i` semiconjugates `T 0` to `T i` when
every step map `π j` semiconjugates `T j.castSucc` to `T j.succ`. -/
theorem semiconj_towerProj {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ}
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    (i : Fin (m + 1)) : Function.Semiconj (towerProj π i) (T 0) (T i) := by
  induction i using Fin.induction with
  | zero => rw [towerProj_zero]; exact fun _ ↦ rfl
  | succ i ih => rw [towerProj_succ]; exact (hcomm i).comp_left ih

/-- Iterates of `T i` commute with `towerProj π i` under step-wise semiconjugacy. -/
theorem towerProj_iterate {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ}
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    (i : Fin (m + 1)) (j : ℕ) (x : X 0) :
    (T i)^[j] (towerProj π i x) = towerProj π i ((T 0)^[j] x) :=
  ((semiconj_towerProj hcomm i).iterate_right j).eq x |>.symm

/-- Cumulative prefix sum `∑ l ≤ i, a l` of tower weights `a : Fin (m + 1) → ℝ`. -/
def weightPrefixSum (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  ∑ l : Fin (m + 1), if l ≤ i then a l else 0

/-- Definitional unfolding of `weightPrefixSum`. -/
lemma weightPrefixSum_def (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    weightPrefixSum a i = ∑ l : Fin (m + 1), if l ≤ i then a l else 0 := rfl

@[simp, grind =]
lemma weightPrefixSum_zero (a : Fin (m + 1) → ℝ) : weightPrefixSum a 0 = a 0 := by
  rw [weightPrefixSum_def]
  have h0 : ∀ l : Fin (m + 1), (if l ≤ (0 : Fin (m + 1)) then a l else 0) =
      if l = 0 then a l else 0 := fun l ↦ by
    simp only [Fin.le_zero_iff]
  simp_rw [h0]
  simp

/-- Step recurrence `weightPrefixSum a i.succ = weightPrefixSum a i.castSucc + a i.succ`. -/
theorem weightPrefixSum_succ (a : Fin (m + 1) → ℝ) (i : Fin m) :
    weightPrefixSum a i.succ = weightPrefixSum a i.castSucc + a i.succ := by
  rw [weightPrefixSum_def, weightPrefixSum_def]
  have hsplit : ∀ l : Fin (m + 1),
      (if l ≤ i.succ then a l else 0) =
        (if l ≤ i.castSucc then a l else 0) + (if l = i.succ then a l else 0) := by
    intro l
    have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hiff : l ≤ i.succ ↔ l ≤ i.castSucc ∨ l = i.succ := by
      simp only [Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    by_cases hl1 : l ≤ i.castSucc
    · have hl2 : l ≤ i.succ := hl1.trans hlt.le
      have hne : l ≠ i.succ := (lt_of_le_of_lt hl1 hlt).ne
      simp [hl1, hl2, hne]
    · by_cases hl2 : l = i.succ
      · subst hl2; simp [hl1]
      · have hnot : ¬ l ≤ i.succ := by rw [hiff]; exact fun h ↦ h.elim hl1 hl2
        simp [hl1, hl2, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  simp

/-- Monotonicity of `weightPrefixSum a` when `a l.succ ≥ 0` for all `l : Fin m`. -/
theorem weightPrefixSum_mono {a : Fin (m + 1) → ℝ}
    (ha : ∀ l : Fin m, 0 ≤ a l.succ) : Monotone (weightPrefixSum a) := by
  intro i j hij
  rw [weightPrefixSum_def, weightPrefixSum_def]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  induction l using Fin.cases with
  | zero => simp
  | succ k =>
    by_cases hli : k.succ ≤ i
    · have hlj : k.succ ≤ j := hli.trans hij
      simp [hli, hlj]
    · simp only [hli, ↓reduceIte]
      split_ifs
      · exact ha k
      · exact le_rfl

/-- Strict positivity of `weightPrefixSum a i` when `0 < a 0` and `0 ≤ a l.succ`. -/
theorem weightPrefixSum_pos {a : Fin (m + 1) → ℝ}
    (ha₀ : 0 < a 0) (ha : ∀ l : Fin m, 0 ≤ a l.succ) (i : Fin (m + 1)) :
    0 < weightPrefixSum a i := by
  have h0 : 0 < weightPrefixSum a 0 := by simpa using ha₀
  exact h0.trans_le (weightPrefixSum_mono ha (Fin.zero_le i))

/-- Weighted Bowen time horizon `⌈(a₀ + ... + aᵢ) * n⌉` at tower level `i` and step `n`. -/
noncomputable def weightedHorizon (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (n : ℕ) : ℕ :=
  Nat.ceil (weightPrefixSum a i * (n : ℝ))

/-- Definitional unfolding of `weightedHorizon`. -/
lemma weightedHorizon_def (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (n : ℕ) :
    weightedHorizon a i n = Nat.ceil (weightPrefixSum a i * (n : ℝ)) := rfl

@[simp, grind =]
lemma weightedHorizon_zero (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    weightedHorizon a i 0 = 0 := by
  simp [weightedHorizon_def]

/-- At the base level `i = 0`, `weightedHorizon a 0 n` is positive whenever `0 < n` and
`0 < a 0`. -/
theorem weightedHorizon_zero_pos {a : Fin (m + 1) → ℝ} {n : ℕ}
    (hn : 0 < n) (ha₀ : 0 < a 0) : 0 < weightedHorizon a 0 n := by
  rw [weightedHorizon_def]
  exact Nat.ceil_pos.mpr (mul_pos (by simpa using ha₀) (Nat.cast_pos.mpr hn))

/-- Positivity of `weightedHorizon a i n` for `0 < n`, `0 < a 0`, and `0 ≤ a l.succ`. -/
theorem weightedHorizon_pos {a : Fin (m + 1) → ℝ} {n : ℕ}
    (hn : 0 < n) (ha₀ : 0 < a 0) (ha : ∀ l : Fin m, 0 ≤ a l.succ) (i : Fin (m + 1)) :
    0 < weightedHorizon a i n := by
  rw [weightedHorizon_def]
  exact Nat.ceil_pos.mpr (mul_pos (weightPrefixSum_pos ha₀ ha i) (Nat.cast_pos.mpr hn))

/-- Monotonicity of `n ↦ weightedHorizon a i n` for any weights `a`. -/
theorem weightedHorizon_mono_time (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    Monotone (weightedHorizon a i) := by
  intro p q hpq
  rw [weightedHorizon_def, weightedHorizon_def]
  rcases le_or_gt (weightPrefixSum a i) 0 with hle | hpos
  · have hp0 : weightPrefixSum a i * (p : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle p.cast_nonneg'
    rw [Nat.ceil_eq_zero.mpr hp0]
    exact Nat.zero_le _
  · exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpq) hpos.le)

/-- Monotonicity of `i ↦ weightedHorizon a i n` when `0 ≤ a l.succ` for all `l`. -/
theorem weightedHorizon_mono_level {a : Fin (m + 1) → ℝ}
    (ha : ∀ l : Fin m, 0 ≤ a l.succ) (n : ℕ) :
    Monotone fun i ↦ weightedHorizon a i n := by
  intro i j hij
  dsimp only
  rw [weightedHorizon_def, weightedHorizon_def]
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (weightPrefixSum_mono ha hij) n.cast_nonneg')

/-- Supermultiplicative lower bound on shifted horizons:
`q * (weightedHorizon a i p - 1) ≤ weightedHorizon a i (p * q) - 1` for `0 < p`, `0 < q`,
`0 < a 0`, and `0 ≤ a l.succ`. -/
theorem weightedHorizon_mul_ge {a : Fin (m + 1) → ℝ} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (ha₀ : 0 < a 0) (ha : ∀ l : Fin m, 0 ≤ a l.succ)
    (i : Fin (m + 1)) :
    q * (weightedHorizon a i p - 1) ≤ weightedHorizon a i (p * q) - 1 := by
  have hk_pos : 0 < weightedHorizon a i p := weightedHorizon_pos hp ha₀ ha i
  have hlt : ((weightedHorizon a i p - 1 : ℕ) : ℝ) < weightPrefixSum a i * (p : ℝ) := by
    by_contra! hle
    have hceil := Nat.ceil_le.mpr hle
    rw [← weightedHorizon_def] at hceil
    omega
  have hlt_mul :
      ((q * (weightedHorizon a i p - 1) : ℕ) : ℝ) < (weightedHorizon a i (p * q) : ℝ) := by
    calc ((q * (weightedHorizon a i p - 1) : ℕ) : ℝ)
        = (q : ℝ) * ((weightedHorizon a i p - 1 : ℕ) : ℝ) := by push_cast; rfl
      _ < (q : ℝ) * (weightPrefixSum a i * (p : ℝ)) :=
          mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hq)
      _ = weightPrefixSum a i * ((p * q : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (weightedHorizon a i (p * q) : ℝ) := by
          rw [weightedHorizon_def]; exact Nat.le_ceil _
  have hnat : q * (weightedHorizon a i p - 1) < weightedHorizon a i (p * q) :=
    Nat.cast_lt.mp hlt_mul
  omega

/-- Submultiplicative upper bound `weightedHorizon a i (q * p) ≤ weightedHorizon a i p * q`. -/
theorem weightedHorizon_mul_le (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (p q : ℕ) :
    weightedHorizon a i (q * p) ≤ weightedHorizon a i p * q := by
  rw [weightedHorizon_def, Nat.ceil_le]
  calc weightPrefixSum a i * ((q * p : ℕ) : ℝ)
      = (weightPrefixSum a i * (p : ℝ)) * (q : ℝ) := by push_cast; ring
    _ ≤ (weightedHorizon a i p : ℝ) * (q : ℝ) := by
        rw [weightedHorizon_def]
        exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) q.cast_nonneg'
    _ = ((weightedHorizon a i p * q : ℕ) : ℝ) := by push_cast; rfl

/-- Linear growth bound `weightedHorizon a i N ≤ N * weightedHorizon a i 1`. -/
theorem weightedHorizon_le_mul (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (N : ℕ) :
    weightedHorizon a i N ≤ N * weightedHorizon a i 1 := by
  simpa [Nat.mul_one, Nat.mul_comm] using weightedHorizon_mul_le a i 1 N

end TowerAndHorizons

section WeightedBowenMetric

variable (d : ∀ i : Fin (m + 1), MetricSpace (X i))
  (T : ∀ i : Fin (m + 1), X i → X i)
  (π : ∀ i : Fin m, X i.castSucc → X i.succ)

/-- Weighted Bowen dynamical distance `d_n^{\mathbf{a}}(x, y)` on `X 0`, defined as the supremum
of `dist ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y))` over `i : Fin (m + 1)` and
`0 ≤ j < weightedHorizon a i n`. -/
noncomputable def weightedBowenDist (a : Fin (m + 1) → ℝ) (n : ℕ) (x y : X 0) : ℝ :=
  ((Finset.univ.sup fun i : Fin (m + 1) ↦
    (Finset.range (weightedHorizon a i n)).sup fun j ↦
      @nndist (X i) (@PseudoMetricSpace.toNNDist _ (d i).toPseudoMetricSpace)
        ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `weightedBowenDist`. -/
lemma weightedBowenDist_def (a : Fin (m + 1) → ℝ) (n : ℕ) (x y : X 0) :
    weightedBowenDist d T π a n x y =
      ((Finset.univ.sup fun i : Fin (m + 1) ↦
        (Finset.range (weightedHorizon a i n)).sup fun j ↦
          @nndist (X i) (@PseudoMetricSpace.toNNDist _ (d i).toPseudoMetricSpace)
            ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) : ℝ≥0) : ℝ) := rfl

@[simp, grind =]
lemma weightedBowenDist_zero (a : Fin (m + 1) → ℝ) (x y : X 0) :
    weightedBowenDist d T π a 0 x y = 0 := by
  simp [weightedBowenDist_def]

@[simp, grind =]
lemma weightedBowenDist_self (a : Fin (m + 1) → ℝ) (n : ℕ) (x : X 0) :
    weightedBowenDist d T π a n x x = 0 := by
  rw [weightedBowenDist_def]
  have h0 : ∀ i : Fin (m + 1),
      ((Finset.range (weightedHorizon a i n)).sup fun j ↦
        @nndist (X i) (@PseudoMetricSpace.toNNDist _ (d i).toPseudoMetricSpace)
          ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i x))) = 0 := fun i ↦ by
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) bot_le
    let _ : MetricSpace (X i) := d i
    simp
  exact_mod_cast le_antisymm (Finset.sup_le fun i _ ↦ (h0 i).le) bot_le

/-- Symmetry of `weightedBowenDist`. -/
theorem weightedBowenDist_comm (a : Fin (m + 1) → ℝ) (n : ℕ) (x y : X 0) :
    weightedBowenDist d T π a n x y = weightedBowenDist d T π a n y x := by
  rw [weightedBowenDist_def, weightedBowenDist_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ Finset.sup_congr rfl fun j _ ↦ ?_
  let _ : MetricSpace (X i) := d i
  exact nndist_comm _ _

/-- Nonnegativity of `weightedBowenDist`. -/
theorem weightedBowenDist_nonneg (a : Fin (m + 1) → ℝ) (n : ℕ) (x y : X 0) :
    0 ≤ weightedBowenDist d T π a n x y :=
  NNReal.coe_nonneg _

/-- Coordinatewise bound `dist ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) ≤
weightedBowenDist d T π a n x y` for every `j < weightedHorizon a i n`. -/
theorem dist_iterate_towerProj_le_weightedBowenDist
    {a : Fin (m + 1) → ℝ} {n : ℕ} {i : Fin (m + 1)} {j : ℕ}
    (hj : j < weightedHorizon a i n) (x y : X 0) :
    @dist (X i) (d i).toPseudoMetricSpace.toDist
      ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) ≤
      weightedBowenDist d T π a n x y := by
  let _ : MetricSpace (X i) := d i
  rw [weightedBowenDist_def, dist_nndist]
  norm_cast
  refine (Finset.le_sup (f := fun k ↦
    @nndist (X i) (@PseudoMetricSpace.toNNDist _ (d i).toPseudoMetricSpace)
      ((T i)^[k] (towerProj π i x)) ((T i)^[k] (towerProj π i y)))
    (Finset.mem_range.mpr hj)).trans ?_
  exact Finset.le_sup (f := fun i ↦
    (Finset.range (weightedHorizon a i n)).sup fun k ↦
      @nndist (X i) (@PseudoMetricSpace.toNNDist _ (d i).toPseudoMetricSpace)
        ((T i)^[k] (towerProj π i x)) ((T i)^[k] (towerProj π i y)))
    (Finset.mem_univ i)

/-- Equivalence `weightedBowenDist d T π a n x y ≤ r` with coordinatewise `dist ≤ r` for `0 ≤ r`. -/
theorem weightedBowenDist_le_iff
    {a : Fin (m + 1) → ℝ} {n : ℕ} {x y : X 0} {r : ℝ} (hr : 0 ≤ r) :
    weightedBowenDist d T π a n x y ≤ r ↔
      ∀ i : Fin (m + 1), ∀ j < weightedHorizon a i n,
        @dist (X i) (d i).toPseudoMetricSpace.toDist
          ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) ≤ r := by
  let r' : ℝ≥0 := ⟨r, hr⟩
  have hr' : (r' : ℝ) = r := rfl
  rw [weightedBowenDist_def, ← hr', NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i j hj ↦ ?_, fun h i _ ↦ Finset.sup_le fun j hj ↦ ?_⟩
  · let _ : MetricSpace (X i) := d i
    rw [dist_nndist]
    exact_mod_cast (Finset.le_sup (Finset.mem_range.mpr hj)).trans (h i (Finset.mem_univ i))
  · let _ : MetricSpace (X i) := d i
    rw [← NNReal.coe_le_coe, ← dist_nndist, hr']
    exact h i j (Finset.mem_range.mp hj)

/-- Equivalence `weightedBowenDist d T π a n x y < r` with coordinatewise `dist < r` for `0 < r`. -/
theorem weightedBowenDist_lt_iff
    {a : Fin (m + 1) → ℝ} {n : ℕ} {x y : X 0} {r : ℝ} (hr : 0 < r) :
    weightedBowenDist d T π a n x y < r ↔
      ∀ i : Fin (m + 1), ∀ j < weightedHorizon a i n,
        @dist (X i) (d i).toPseudoMetricSpace.toDist
          ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) < r := by
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : (r' : ℝ) = r := rfl
  have hpos : (⊥ : ℝ≥0) < r' := hr
  rw [weightedBowenDist_def, ← hr', NNReal.coe_lt_coe, Finset.sup_lt_iff hpos]
  refine ⟨fun h i j hj ↦ ?_, fun h i _ ↦ (Finset.sup_lt_iff hpos).mpr fun j hj ↦ ?_⟩
  · let _ : MetricSpace (X i) := d i
    rw [dist_nndist]
    exact_mod_cast lt_of_le_of_lt (Finset.le_sup (Finset.mem_range.mpr hj))
      (h i (Finset.mem_univ i))
  · let _ : MetricSpace (X i) := d i
    rw [← NNReal.coe_lt_coe, ← dist_nndist, hr']
    exact h i j (Finset.mem_range.mp hj)

/-- Triangle inequality for `weightedBowenDist`. -/
theorem weightedBowenDist_triangle (a : Fin (m + 1) → ℝ) (n : ℕ) (x y z : X 0) :
    weightedBowenDist d T π a n x z ≤
      weightedBowenDist d T π a n x y + weightedBowenDist d T π a n y z := by
  have hnonneg : 0 ≤ weightedBowenDist d T π a n x y + weightedBowenDist d T π a n y z :=
    add_nonneg (weightedBowenDist_nonneg d T π a n x y) (weightedBowenDist_nonneg d T π a n y z)
  rw [weightedBowenDist_le_iff d T π hnonneg]
  intro i j hj
  let _ : MetricSpace (X i) := d i
  exact (dist_triangle _ ((T i)^[j] (towerProj π i y)) _).trans
    (add_le_add (dist_iterate_towerProj_le_weightedBowenDist d T π hj x y)
      (dist_iterate_towerProj_le_weightedBowenDist d T π hj y z))

/-- Nondegeneracy of `weightedBowenDist`: for `0 < n` and `0 < a 0`,
`weightedBowenDist d T π a n x y = 0 ↔ x = y`. -/
theorem weightedBowenDist_eq_zero_iff
    {a : Fin (m + 1) → ℝ} {n : ℕ} (hn : 0 < n) (ha₀ : 0 < a 0) {x y : X 0} :
    weightedBowenDist d T π a n x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedBowenDist_self d T π a n x⟩
  have hpos : 0 < weightedHorizon a 0 n := weightedHorizon_zero_pos hn ha₀
  have hle : @dist (X 0) (d 0).toPseudoMetricSpace.toDist x y ≤ 0 := by
    have h0 := dist_iterate_towerProj_le_weightedBowenDist d T π hpos x y
    simpa [h] using h0
  let _ : MetricSpace (X 0) := d 0
  exact eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)

/-- Monotonicity of `n ↦ weightedBowenDist d T π a n x y`. -/
theorem weightedBowenDist_mono_time (a : Fin (m + 1) → ℝ) (x y : X 0) :
    Monotone fun n ↦ weightedBowenDist d T π a n x y := by
  intro n₁ n₂ hn
  rw [weightedBowenDist_le_iff d T π (weightedBowenDist_nonneg d T π a n₂ x y)]
  intro i j hj
  exact dist_iterate_towerProj_le_weightedBowenDist d T π
    (lt_of_lt_of_le hj (weightedHorizon_mono_time a i hn)) x y

/-- Open `n`-th `a`-weighted Bowen ball `B_n^{\mathbf{a}}(x, ε)` of radius `ε` centered at
`x : X 0`. -/
def weightedBowenBall (a : Fin (m + 1) → ℝ) (n : ℕ) (x : X 0) (ε : ℝ) : Set (X 0) :=
  {y : X 0 | ∀ i : Fin (m + 1), ∀ j < weightedHorizon a i n,
    @dist (X i) (d i).toPseudoMetricSpace.toDist
      ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) < ε}

/-- Definitional unfolding of `weightedBowenBall`. -/
lemma weightedBowenBall_def (a : Fin (m + 1) → ℝ) (n : ℕ) (x : X 0) (ε : ℝ) :
    weightedBowenBall d T π a n x ε =
      {y : X 0 | ∀ i : Fin (m + 1), ∀ j < weightedHorizon a i n,
        @dist (X i) (d i).toPseudoMetricSpace.toDist
          ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) < ε} := rfl

@[simp, grind =]
lemma mem_weightedBowenBall_iff (a : Fin (m + 1) → ℝ) (n : ℕ) (x y : X 0) (ε : ℝ) :
    y ∈ weightedBowenBall d T π a n x ε ↔
      ∀ i : Fin (m + 1), ∀ j < weightedHorizon a i n,
        @dist (X i) (d i).toPseudoMetricSpace.toDist
          ((T i)^[j] (towerProj π i x)) ((T i)^[j] (towerProj π i y)) < ε := Iff.rfl

/-- For `0 < ε`, membership in `weightedBowenBall d T π a n x ε` is equivalent to
`weightedBowenDist d T π a n x y < ε`. -/
theorem mem_weightedBowenBall_iff_weightedBowenDist_lt
    (a : Fin (m + 1) → ℝ) (n : ℕ) (x y : X 0) {ε : ℝ} (hε : 0 < ε) :
    y ∈ weightedBowenBall d T π a n x ε ↔ weightedBowenDist d T π a n x y < ε :=
  (weightedBowenDist_lt_iff d T π hε).symm

/-- Each open weighted Bowen ball `weightedBowenBall d T π a n x ε` is open in `X 0` when
the level metrics `d i` are compatible with `[∀ i, TopologicalSpace (X i)]` and all `T i` and
`π i` are continuous. -/
theorem isOpen_weightedBowenBall [instTop : ∀ i, TopologicalSpace (X i)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) (x : X 0) (ε : ℝ) :
    IsOpen (weightedBowenBall d T π a n x ε) := by
  have heq : weightedBowenBall d T π a n x ε =
      ⋂ i : Fin (m + 1), ⋂ j ∈ Finset.range (weightedHorizon a i n),
        (fun y ↦ (T i)^[j] (towerProj π i y)) ⁻¹'
          (@Metric.ball (X i) (d i).toPseudoMetricSpace ((T i)^[j] (towerProj π i x)) ε) := by
    ext y
    simp only [mem_weightedBowenBall_iff, mem_iInter, Finset.mem_range, mem_preimage]
    refine forall_congr' fun i ↦ forall₂_congr fun j _ ↦ ?_
    let _ : MetricSpace (X i) := d i
    rw [Metric.mem_ball, dist_comm]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦
    (Finset.finite_toSet (Finset.range (weightedHorizon a i n))).isOpen_biInter fun j _ ↦ ?_
  have hball : IsOpen (@Metric.ball (X i) (d i).toPseudoMetricSpace
      ((T i)^[j] (towerProj π i x)) ε) := by
    rw [hd i]
    exact @Metric.isOpen_ball (X i) (d i).toPseudoMetricSpace _ _
  exact hball.preimage (((hT i).iterate j).comp (continuous_towerProj hπ i))

/-- Pseudometric space structure on `X 0` defined by `weightedBowenDist d T π a n`. -/
@[instance_reducible]
noncomputable def weightedBowenPseudoMetricSpace
    (a : Fin (m + 1) → ℝ) (n : ℕ) : PseudoMetricSpace (X 0) where
  dist := weightedBowenDist d T π a n
  dist_self := weightedBowenDist_self d T π a n
  dist_comm := weightedBowenDist_comm d T π a n
  dist_triangle := weightedBowenDist_triangle d T π a n

/-- Distance of `weightedBowenPseudoMetricSpace` equals `weightedBowenDist`. -/
theorem weightedBowenPseudoMetricSpace_dist
    (a : Fin (m + 1) → ℝ) (n : ℕ) (x y : X 0) :
    @dist (X 0) (weightedBowenPseudoMetricSpace d T π a n).toDist x y =
      weightedBowenDist d T π a n x y := rfl

/-- Metric space structure on `X 0` defined by `weightedBowenDist d T π a n` when `0 < n`
and `0 < a 0`. -/
@[instance_reducible]
noncomputable def weightedBowenMetricSpace
    (a : Fin (m + 1) → ℝ) (n : ℕ) (hn : 0 < n) (ha₀ : 0 < a 0) : MetricSpace (X 0) where
  toPseudoMetricSpace := weightedBowenPseudoMetricSpace d T π a n
  eq_of_dist_eq_zero h := (weightedBowenDist_eq_zero_iff d T π hn ha₀).mp h

/-- Distance of `weightedBowenMetricSpace` equals `weightedBowenDist`. -/
theorem weightedBowenMetricSpace_dist
    (a : Fin (m + 1) → ℝ) (n : ℕ) (hn : 0 < n) (ha₀ : 0 < a 0) (x y : X 0) :
    @dist (X 0) (weightedBowenMetricSpace d T π a n hn ha₀).toPseudoMetricSpace.toDist x y =
      weightedBowenDist d T π a n x y := rfl

/-- Open-set characterization of `weightedBowenDist` under compatible metrics `d i`,
continuous `T i` and `π i`, `0 < n`, and `0 < a 0`. -/
theorem isOpen_iff_weightedBowenDist [instTop : ∀ i, TopologicalSpace (X i)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    {a : Fin (m + 1) → ℝ} {n : ℕ} (hn : 0 < n) (ha₀ : 0 < a 0) (s : Set (X 0)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, weightedBowenDist d T π a n x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun hs ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
  · have hs0 : @IsOpen (X 0) (d 0).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s := by
      rw [← hd 0]
      exact hs
    obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff (X 0) (d 0).toPseudoMetricSpace s).mp hs0 x hx
    refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
    have h0 : 0 < weightedHorizon a 0 n := weightedHorizon_zero_pos hn ha₀
    have hle := dist_iterate_towerProj_le_weightedBowenDist d T π h0 x y
    simp only [Function.iterate_zero, id_eq, towerProj_zero] at hle
    let _ : MetricSpace (X 0) := d 0
    rw [@Metric.mem_ball (X 0) (d 0).toPseudoMetricSpace, dist_comm]
    exact hle.trans_lt hy
  · obtain ⟨ε, hε, hsub⟩ := hs x hx
    have hball_open : IsOpen (weightedBowenBall d T π a n x ε) :=
      isOpen_weightedBowenBall d T π hd hT hπ a n x ε
    have hx_mem : x ∈ weightedBowenBall d T π a n x ε := by
      rw [mem_weightedBowenBall_iff_weightedBowenDist_lt d T π a n x x hε,
        weightedBowenDist_self]
      exact hε
    refine mem_of_superset (hball_open.mem_nhds hx_mem) fun y hy ↦ hsub y ?_
    exact (mem_weightedBowenBall_iff_weightedBowenDist_lt d T π a n x y hε).mp hy

/-- Under compatible metrics `d i`, continuous `T i` and `π i`, `0 < n`, and `0 < a 0`, the
topology induced by `weightedBowenMetricSpace` equals `[TopologicalSpace (X 0)]`. -/
theorem weightedBowenMetricSpace_toTopologicalSpace [instTop : ∀ i, TopologicalSpace (X i)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    {a : Fin (m + 1) → ℝ} {n : ℕ} (hn : 0 < n) (ha₀ : 0 < a 0) :
    (weightedBowenMetricSpace
      d T π a n hn ha₀).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = instTop 0 := by
  refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
  rw [@Metric.isOpen_iff (X 0) (weightedBowenMetricSpace d T π a n hn ha₀).toPseudoMetricSpace s,
    isOpen_iff_weightedBowenDist d T π hd hT hπ hn ha₀ s]
  refine forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun y ↦ ?_
  change (weightedBowenDist d T π a n y x < ε → y ∈ s) ↔
    (weightedBowenDist d T π a n x y < ε → y ∈ s)
  rw [weightedBowenDist_comm]

/-- Weighted Bowen metric space structure on `X 0` whose underlying topology is definitionally
`[TopologicalSpace (X 0)]`, built via `MetricSpace.replaceTopology`. -/
@[instance_reducible]
noncomputable def weightedBowenMetricSpaceWithTopology [instTop : ∀ i, TopologicalSpace (X i)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) (hn : 0 < n) (ha₀ : 0 < a 0) : MetricSpace (X 0) :=
  (weightedBowenMetricSpace d T π a n hn ha₀).replaceTopology
    (weightedBowenMetricSpace_toTopologicalSpace d T π hd hT hπ hn ha₀).symm

/-- Distance of `weightedBowenMetricSpaceWithTopology` equals
`weightedBowenDist`. -/
theorem weightedBowenMetricSpaceWithTopology_dist [instTop : ∀ i, TopologicalSpace (X i)]
    (hd : ∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (hT : ∀ i, Continuous (T i)) (hπ : ∀ i, Continuous (π i))
    (a : Fin (m + 1) → ℝ) (n : ℕ) (hn : 0 < n) (ha₀ : 0 < a 0) (x y : X 0) :
    @dist (X 0)
      (weightedBowenMetricSpaceWithTopology d T π hd hT hπ a n hn ha₀).toPseudoMetricSpace.toDist
      x y = weightedBowenDist d T π a n x y := rfl

end WeightedBowenMetric

end Papers.arxiv_2109_11786
