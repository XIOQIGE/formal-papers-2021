module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Pronzato, Anatoly Zhigljavsky,
   "Quasi-uniform designs with optimal and near-optimal uniformity constant", arXiv:2112.10401v1,
   https://arxiv.org/abs/2112.10401v1, DOI: https://doi.org/10.1016/j.jat.2023.105931. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10401.GreedyPacking
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Exact Greedy Packing Performance on the Two-Dimensional Unit Square

This module formalizes the exact cycle decomposition and asymptotic packing, covering, and
mesh-ratio performance of Euclidean greedy packing (the coffee-house algorithm) initialized at
the center $(1/2, 1/2)$ of the unit square $[0, 1]^2 \subset \mathbb{R}^2$.

## Main declarations

* **Domain, cycle counts, step sizes, and cycle index**:
  `Papers.arxiv_2112_10401.unitSquare`, `Papers.arxiv_2112_10401.squareCenter`,
  `Papers.arxiv_2112_10401.squareCycleStart`, `Papers.arxiv_2112_10401.squareCycleMid`,
  `Papers.arxiv_2112_10401.squareStepSize`, `Papers.arxiv_2112_10401.squareCycleIndex`,
  `Papers.arxiv_2112_10401.squareCycleStart_lt_squareCycleMid`,
  `Papers.arxiv_2112_10401.squareCycleMid_lt_squareCycleStart_succ`,
  `Papers.arxiv_2112_10401.squareCycleIndex_spec`.
* **Self-replicating grid, center, and midpoint sets**:
  `Papers.arxiv_2112_10401.squareGrid`, `Papers.arxiv_2112_10401.squareCenters`,
  `Papers.arxiv_2112_10401.squareMidpoints`,
  `Papers.arxiv_2112_10401.fillDistance_eq_of_grid_union_centers`,
  `Papers.arxiv_2112_10401.fillDistance_eq_of_grid_succ`,
  `Papers.arxiv_2112_10401.designPrefix_five_eq`.
* **Exact square greedy packing performance**:
  `Papers.arxiv_2112_10401.exists_greedyPackingSeq_unitSquare`,
  `Papers.arxiv_2112_10401.greedyPacking_unitSquare_exact`,
  `Papers.arxiv_2112_10401.meshRatio_greedyPacking_unitSquare_mem`.

## Source correspondence

`mcom_PZ_hal.tex` (`arXiv:2112.10401`):
* Section 3.1, Theorem 3.3 (`\label{Th:CH-in-the-square}`, `mcom_PZ_hal.tex:361–389`):
  `unitSquare`, `squareCenter`, `squareCycleStart`, `squareCycleMid`, `squareStepSize`,
  `squareCycleIndex`, `squareCycleIndex_spec`, `greedyPacking_unitSquare_exact`,
  `meshRatio_greedyPacking_unitSquare_mem`.
-/

public section

namespace Papers.arxiv_2112_10401

open Set Function Metric

/-! ### 1. Unit square, cycle counts, step sizes, and cycle index -/

section SquareCycleIndex

/-- The two-dimensional unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The center $(1/2, 1/2)$ of the unit square $[0, 1]^2$. -/
noncomputable def squareCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

theorem squareCenter_def :
    squareCenter = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by rfl

@[simp, grind =] theorem squareCenter_apply (j : Fin 2) : squareCenter j = 1 / 2 := by rfl

/-- The center $(1/2, 1/2)$ belongs to `unitSquare`. -/
theorem squareCenter_mem_unitSquare : squareCenter ∈ unitSquare :=
  mem_unitSquare_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `unitSquare` is nonempty. -/
theorem unitSquare_nonempty : unitSquare.Nonempty := ⟨squareCenter, squareCenter_mem_unitSquare⟩

/-- `unitSquare` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  have heq : unitSquare =
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm '' Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc 0 1) := by
    ext x; simp only [mem_unitSquare_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩ j; exact hy j⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous

/-- `unitSquare` is bounded. -/
theorem isBounded_unitSquare : Bornology.IsBounded unitSquare := isCompact_unitSquare.isBounded

/-- `unitSquare` is infinite. -/
theorem unitSquare_infinite : unitSquare.Infinite := by
  have hinj : Function.Injective (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ t)) := fun _ _ h ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  refine ((Set.Icc_infinite (zero_lt_one (α := ℝ))).image hinj.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩; exact mem_unitSquare_iff.mpr fun _ ↦ ht

/-- Initial design size $n_m = (2^m + 1)^2 + 4^m$ at the start of cycle $m \ge 0$. -/
def squareCycleStart (m : ℕ) : ℕ := (2 ^ m + 1) ^ 2 + 4 ^ m

theorem squareCycleStart_def (m : ℕ) : squareCycleStart m = (2 ^ m + 1) ^ 2 + 4 ^ m := by rfl

@[simp] theorem squareCycleStart_zero : squareCycleStart 0 = 5 := by norm_num [squareCycleStart_def]

/-- Mid-cycle design size $k_m = (2^{m+1} + 1)^2$ after adding all edge midpoints in cycle $m$. -/
def squareCycleMid (m : ℕ) : ℕ := (2 ^ (m + 1) + 1) ^ 2

theorem squareCycleMid_def (m : ℕ) : squareCycleMid m = (2 ^ (m + 1) + 1) ^ 2 := by rfl

@[simp] theorem squareCycleMid_zero : squareCycleMid 0 = 9 := by norm_num [squareCycleMid_def]

/-- Grid spacing $\gamma_m = 2^{-m}$ during cycle $m \ge 0$. -/
noncomputable def squareStepSize (m : ℕ) : ℝ := (2 : ℝ) ^ (-(m : ℤ))

theorem squareStepSize_def (m : ℕ) : squareStepSize m = (2 : ℝ) ^ (-(m : ℤ)) := by rfl

@[simp] theorem squareStepSize_zero : squareStepSize 0 = 1 := by simp [squareStepSize_def]

/-- The grid spacing $\gamma_m = 2^{-m}$ is strictly positive. -/
theorem squareStepSize_pos (m : ℕ) : 0 < squareStepSize m := by rw [squareStepSize_def]; positivity

/-- Halving relation $\gamma_{m+1} = \gamma_m / 2$. -/
theorem squareStepSize_succ (m : ℕ) : squareStepSize (m + 1) = squareStepSize m / 2 := by
  rw [squareStepSize_def, squareStepSize_def, Nat.cast_add, Nat.cast_one, neg_add,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring

/-- Product identity $2^m \gamma_m = 1$. -/
theorem two_pow_mul_squareStepSize (m : ℕ) : (2 : ℝ) ^ m * squareStepSize m = 1 := by
  rw [squareStepSize_def, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp

/-- Cycle index $m(n) = \lfloor \log_2(\sqrt{n/2 - 1/4} - 1/2) \rfloor$ for $n \ge 5$. -/
noncomputable def squareCycleIndex (n : ℕ) : ℕ :=
  Int.toNat ⌊Real.logb 2 (Real.sqrt ((n : ℝ) / 2 - 1 / 4) - 1 / 2)⌋

theorem squareCycleIndex_def (n : ℕ) :
    squareCycleIndex n =
      Int.toNat ⌊Real.logb 2 (Real.sqrt ((n : ℝ) / 2 - 1 / 4) - 1 / 2)⌋ := by rfl

/-- Strict inequality $n_m < k_m$ between cycle start and cycle midpoint counts. -/
theorem squareCycleStart_lt_squareCycleMid (m : ℕ) : squareCycleStart m < squareCycleMid m := by
  rw [squareCycleStart_def, squareCycleMid_def]
  have h4 : (4 : ℕ) ^ m = (2 ^ m) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [h4, h2]; nlinarith

/-- Strict inequality $k_m < n_{m+1}$ between cycle midpoint and next cycle start counts. -/
theorem squareCycleMid_lt_squareCycleStart_succ (m : ℕ) :
    squareCycleMid m < squareCycleStart (m + 1) := by
  rw [squareCycleMid_def, squareCycleStart_def]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by norm_num))

private lemma squareCycleStart_strictMono : StrictMono squareCycleStart :=
  strictMono_nat_of_lt_succ fun m ↦
    (squareCycleStart_lt_squareCycleMid m).trans (squareCycleMid_lt_squareCycleStart_succ m)

private lemma five_le_squareCycleStart (m : ℕ) : 5 ≤ squareCycleStart m := by
  simpa using squareCycleStart_strictMono.monotone (Nat.zero_le m)

/-- For every $n \ge 5$, $m = \mathrm{squareCycleIndex}(n)$ satisfies $n_m \le n < n_{m+1}$. -/
theorem squareCycleIndex_spec {n : ℕ} (hn : 5 ≤ n) :
    squareCycleStart (squareCycleIndex n) ≤ n ∧ n < squareCycleStart (squareCycleIndex n + 1) := by
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  set x : ℝ := Real.sqrt ((n : ℝ) / 2 - 1 / 4) - 1 / 2
  have hx_pos : 0 < x := by
    have h2 : (3 / 2 : ℝ) ≤ Real.sqrt ((n : ℝ) / 2 - 1 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
    dsimp [x]; linarith
  have hiff : ∀ m : ℕ, squareCycleStart m ≤ n ↔ (m : ℝ) ≤ Real.logb 2 x := fun m ↦ by
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m + 1 / 2 := by positivity
    have hcast : (squareCycleStart m : ℝ) = 2 * ((2 : ℝ) ^ m + 1 / 2) ^ 2 + 1 / 2 := by
      rw [squareCycleStart_def]; push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]; ring
    rw [← Nat.cast_le (α := ℝ), hcast]
    calc 2 * ((2 : ℝ) ^ m + 1 / 2) ^ 2 + 1 / 2 ≤ (n : ℝ)
        ↔ ((2 : ℝ) ^ m + 1 / 2) ^ 2 ≤ (n : ℝ) / 2 - 1 / 4 :=
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      _ ↔ (2 : ℝ) ^ m + 1 / 2 ≤ Real.sqrt ((n : ℝ) / 2 - 1 / 4) :=
          ⟨fun h ↦ Real.le_sqrt_of_sq_le h, fun h ↦ by
            have := pow_le_pow_left₀ hm_pos.le h 2; rwa [Real.sq_sqrt (by linarith)] at this⟩
      _ ↔ (2 : ℝ) ^ m ≤ x := ⟨fun h ↦ by dsimp [x]; linarith, fun h ↦ by dsimp [x] at h; linarith⟩
      _ ↔ (2 : ℝ) ^ (m : ℝ) ≤ x := by rw [Real.rpow_natCast]
      _ ↔ (m : ℝ) ≤ Real.logb 2 x :=
          (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hx_pos).symm
  have h0_le : 0 ≤ ⌊Real.logb 2 x⌋ :=
    Int.floor_nonneg.mpr (by simpa using (hiff 0).mp (by simpa using hn))
  have hm_cast : (squareCycleIndex n : ℝ) = (⌊Real.logb 2 x⌋ : ℝ) := by
    rw [squareCycleIndex_def, ← Int.cast_natCast, Int.toNat_of_nonneg h0_le]
  refine ⟨(hiff _).mpr (hm_cast ▸ Int.floor_le _), ?_⟩
  by_contra! hle
  have h1 := (hiff (squareCycleIndex n + 1)).mp hle
  rw [Nat.cast_add, Nat.cast_one, hm_cast] at h1
  linarith [Int.lt_floor_add_one (Real.logb 2 x)]

end SquareCycleIndex

/-! ### 2. Self-replicating grid, center, and midpoint decomposition -/

section SquareDecomposition

private noncomputable def sqPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then x else y

private lemma eq_sqPt (p : EuclideanSpace ℝ (Fin 2)) : p = sqPt (p 0) (p 1) := by
  ext j; fin_cases j <;> rfl

private lemma pt_eq_of_coords {p q : EuclideanSpace ℝ (Fin 2)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext j; fin_cases j <;> dsimp only <;> assumption

private lemma dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Regular $(2^m + 1) \times (2^m + 1)$ grid of spacing $\gamma_m = 2^{-m}$ on $[0, 1]^2$. -/
def squareGrid (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ (i : ℕ) (j : ℕ), i ≤ 2 ^ m ∧ j ≤ 2 ^ m ∧
    p 0 = (i : ℝ) * squareStepSize m ∧ p 1 = (j : ℝ) * squareStepSize m}

/-- Set of $4^m$ sub-square centers $((i + 1/2)\gamma_m, (j + 1/2)\gamma_m)$ at cycle $m$. -/
def squareCenters (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ (i : ℕ) (j : ℕ), i < 2 ^ m ∧ j < 2 ^ m ∧
    p 0 = ((i : ℝ) + 1 / 2) * squareStepSize m ∧
    p 1 = ((j : ℝ) + 1 / 2) * squareStepSize m}

/-- Set of $2^{m+1}(2^m + 1)$ sub-square edge midpoints added during phase (i) of cycle $m$. -/
def squareMidpoints (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  squareGrid (m + 1) \ (squareGrid m ∪ squareCenters m)

private lemma grid_union_centers_subset_unitSquare (m : ℕ) :
    squareGrid m ∪ squareCenters m ⊆ unitSquare := by
  have hpos := (squareStepSize_pos m).le
  have hprod : ((2 ^ m : ℕ) : ℝ) * squareStepSize m = 1 := by
    push_cast; exact two_pow_mul_squareStepSize m
  rintro p (⟨i, j, hi, hj, hp0, hp1⟩ | ⟨i, j, hi, hj, hp0, hp1⟩)
  · have hb : ∀ r : ℕ, r ≤ 2 ^ m → (r : ℝ) * squareStepSize m ∈ Icc (0 : ℝ) 1 := fun r hr ↦
      ⟨mul_nonneg (Nat.cast_nonneg r) hpos,
        (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hr) hpos).trans_eq hprod⟩
    exact mem_unitSquare_iff.mpr (Fin.forall_fin_two.mpr ⟨hp0 ▸ hb i hi, hp1 ▸ hb j hj⟩)
  · have hb : ∀ r : ℕ, r < 2 ^ m → ((r : ℝ) + 1 / 2) * squareStepSize m ∈ Icc (0 : ℝ) 1 :=
      fun r hr ↦ by
        have hcast : ((r + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := (Nat.cast_le (α := ℝ)).mpr hr
        rw [Nat.cast_add, Nat.cast_one] at hcast
        exact ⟨mul_nonneg (by positivity) hpos,
          (mul_le_mul_of_nonneg_right (by linarith) hpos).trans_eq hprod⟩
    exact mem_unitSquare_iff.mpr (Fin.forall_fin_two.mpr ⟨hp0 ▸ hb i hi, hp1 ▸ hb j hj⟩)

private lemma squareGrid_subset_unitSquare (m : ℕ) : squareGrid m ⊆ unitSquare :=
  Set.subset_union_left.trans (grid_union_centers_subset_unitSquare m)

private lemma squareGrid_subset_succ (m : ℕ) : squareGrid m ⊆ squareGrid (m + 1) := by
  rintro p ⟨i, j, hi, hj, hp0, hp1⟩; have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  exact ⟨2 * i, 2 * j, by omega, by omega,
    by rw [hp0, squareStepSize_succ]; push_cast; ring,
    by rw [hp1, squareStepSize_succ]; push_cast; ring⟩

private lemma squareCenters_subset_grid_succ (m : ℕ) :
    squareCenters m ⊆ squareGrid (m + 1) := by
  rintro p ⟨i, j, hi, hj, hp0, hp1⟩; have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  exact ⟨2 * i + 1, 2 * j + 1, by omega, by omega,
    by rw [hp0, squareStepSize_succ]; push_cast; ring,
    by rw [hp1, squareStepSize_succ]; push_cast; ring⟩

private lemma disjoint_squareGrid_squareCenters (m : ℕ) :
    Disjoint (squareGrid m) (squareCenters m) := by
  rw [Set.disjoint_left]; rintro p ⟨i₁, _, _, _, hp0, _⟩ ⟨i₂, _, _, _, hq0, _⟩
  rw [hp0] at hq0; have heq := mul_right_cancel₀ (squareStepSize_pos m).ne' hq0
  rcases le_or_gt i₁ i₂ with hle | hgt
  · have : (i₁ : ℝ) ≤ (i₂ : ℝ) := (Nat.cast_le (α := ℝ)).mpr hle; linarith
  · have : ((i₂ + 1 : ℕ) : ℝ) ≤ (i₁ : ℝ) := (Nat.cast_le (α := ℝ)).mpr hgt
    push_cast at this; linarith

private lemma finite_and_ncard_sqPt_range {α : Type*} [Finite α]
    (S : Set (EuclideanSpace ℝ (Fin 2))) (f : α → ℝ × ℝ) (hf : Function.Injective f)
    (heq : S = Set.range (fun a ↦ sqPt (f a).1 (f a).2)) :
    S.Finite ∧ S.ncard = Nat.card α := by
  have hinj : Function.Injective (fun a ↦ sqPt (f a).1 (f a).2) := fun _ _ h ↦
    hf (Prod.ext (congrArg (· 0) h) (congrArg (· 1) h))
  rw [heq]; exact ⟨Set.finite_range _, Set.ncard_range_of_injective hinj⟩

private lemma finite_and_ncard_squareGrid (m : ℕ) :
    (squareGrid m).Finite ∧ (squareGrid m).ncard = (2 ^ m + 1) ^ 2 := by
  simpa [Nat.card_prod, Nat.card_fin, sq] using finite_and_ncard_sqPt_range (squareGrid m)
    (fun ab : Fin (2 ^ m + 1) × Fin (2 ^ m + 1) ↦
      ((ab.1 : ℝ) * squareStepSize m, (ab.2 : ℝ) * squareStepSize m))
    (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ Prod.ext
      (Fin.ext (Nat.cast_injective
        (mul_right_cancel₀ (squareStepSize_pos m).ne' (Prod.mk.inj h).1)))
      (Fin.ext (Nat.cast_injective
        (mul_right_cancel₀ (squareStepSize_pos m).ne' (Prod.mk.inj h).2))))
    (by
      ext p; refine ⟨fun ⟨i, j, hi, hj, hp0, hp1⟩ ↦
        ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩), by rw [eq_sqPt p, hp0, hp1]⟩,
        fun ⟨⟨i, j⟩, hp⟩ ↦ hp ▸ ⟨i, j, Nat.le_of_lt_succ i.2, Nat.le_of_lt_succ j.2, rfl, rfl⟩⟩)

private lemma ncard_squareGrid_succ (m : ℕ) : (squareGrid (m + 1)).ncard = squareCycleMid m := by
  rw [(finite_and_ncard_squareGrid (m + 1)).2, squareCycleMid_def]

private lemma finite_and_ncard_squareCenters (m : ℕ) :
    (squareCenters m).Finite ∧ (squareCenters m).ncard = 4 ^ m := by
  have hcard : 2 ^ m * 2 ^ m = 4 ^ m := by rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  simpa [Nat.card_prod, Nat.card_fin, hcard] using finite_and_ncard_sqPt_range (squareCenters m)
    (fun ab : Fin (2 ^ m) × Fin (2 ^ m) ↦
      (((ab.1 : ℝ) + 1 / 2) * squareStepSize m, ((ab.2 : ℝ) + 1 / 2) * squareStepSize m))
    (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ Prod.ext
      (Fin.ext (Nat.cast_injective (add_right_cancel
        (mul_right_cancel₀ (squareStepSize_pos m).ne' (Prod.mk.inj h).1))))
      (Fin.ext (Nat.cast_injective (add_right_cancel
        (mul_right_cancel₀ (squareStepSize_pos m).ne' (Prod.mk.inj h).2)))))
    (by
      ext p; refine ⟨fun ⟨i, j, hi, hj, hp0, hp1⟩ ↦
        ⟨(⟨i, hi⟩, ⟨j, hj⟩), by rw [eq_sqPt p, hp0, hp1]⟩,
        fun ⟨⟨i, j⟩, hp⟩ ↦ hp ▸ ⟨i, j, i.2, j.2, rfl, rfl⟩⟩)

private lemma finite_squareGrid_union_centers (m : ℕ) :
    (squareGrid m ∪ squareCenters m).Finite :=
  (finite_and_ncard_squareGrid m).1.union (finite_and_ncard_squareCenters m).1

private lemma ncard_squareGrid_union_centers (m : ℕ) :
    (squareGrid m ∪ squareCenters m).ncard = squareCycleStart m := by
  rw [Set.ncard_union_eq (disjoint_squareGrid_squareCenters m)
      (finite_and_ncard_squareGrid m).1 (finite_and_ncard_squareCenters m).1,
    (finite_and_ncard_squareGrid m).2, (finite_and_ncard_squareCenters m).2, squareCycleStart_def]

private lemma one_le_int_diff_sq {u v : ℤ} (huv : u ≠ v) : (1 : ℝ) ≤ ((u : ℝ) - (v : ℝ)) ^ 2 := by
  have h1 : (1 : ℤ) ≤ (u - v) ^ 2 := by
    rcases (show 1 ≤ u - v ∨ u - v ≤ -1 by omega) with h | h <;> nlinarith
  exact_mod_cast h1

private lemma dist_ge_of_mem_grid {m : ℕ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ squareGrid m) (hq : q ∈ squareGrid m) (hpq : p ≠ q) :
    squareStepSize m ≤ dist p q := by
  obtain ⟨i₁, j₁, _, _, hp0, hp1⟩ := hp; obtain ⟨i₂, j₂, _, _, hq0, hq1⟩ := hq
  have hij : i₁ ≠ i₂ ∨ j₁ ≠ j₂ := by
    by_contra! h; exact hpq (pt_eq_of_coords (by rw [hp0, hq0, h.1]) (by rw [hp1, hq1, h.2]))
  have hdiff : (1 : ℝ) ≤ ((i₁ : ℝ) - (i₂ : ℝ)) ^ 2 + ((j₁ : ℝ) - (j₂ : ℝ)) ^ 2 := by
    rcases hij with hne | hne
    · have h1 := one_le_int_diff_sq (by exact_mod_cast hne : (i₁ : ℤ) ≠ i₂)
      push_cast at h1; linarith [sq_nonneg ((j₁ : ℝ) - (j₂ : ℝ))]
    · have h1 := one_le_int_diff_sq (by exact_mod_cast hne : (j₁ : ℤ) ≠ j₂)
      push_cast at h1; linarith [sq_nonneg ((i₁ : ℝ) - (i₂ : ℝ))]
  have hpos : 0 ≤ squareStepSize m := (squareStepSize_pos m).le
  have hsq : squareStepSize m ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_sq_eq, hp0, hp1, hq0, hq1]
    calc squareStepSize m ^ 2 = 1 * squareStepSize m ^ 2 := by ring
      _ ≤ (((i₁ : ℝ) - (i₂ : ℝ)) ^ 2 + ((j₁ : ℝ) - (j₂ : ℝ)) ^ 2) * squareStepSize m ^ 2 :=
          mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
      _ = ((i₁ : ℝ) * squareStepSize m - (i₂ : ℝ) * squareStepSize m) ^ 2 +
            ((j₁ : ℝ) * squareStepSize m - (j₂ : ℝ) * squareStepSize m) ^ 2 := by ring
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma dist_ge_of_mem_grid_union_centers_succ {m : ℕ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ squareGrid (m + 1) ∪ squareCenters (m + 1))
    (hq : q ∈ squareGrid (m + 1) ∪ squareCenters (m + 1)) (hpq : p ≠ q) :
    squareStepSize m * Real.sqrt 2 / 4 ≤ dist p q := by
  have hpar : ∀ w ∈ squareGrid (m + 1) ∪ squareCenters (m + 1),
      ∃ a b : ℤ, a % 2 = b % 2 ∧
        w 0 = (a : ℝ) * (squareStepSize m / 4) ∧ w 1 = (b : ℝ) * (squareStepSize m / 4) := by
    have hstep := squareStepSize_succ m
    rintro w (⟨i, j, _, _, hw0, hw1⟩ | ⟨i, j, _, _, hw0, hw1⟩)
    · exact ⟨2 * i, 2 * j, by omega, by rw [hw0, hstep]; push_cast; ring,
        by rw [hw1, hstep]; push_cast; ring⟩
    · exact ⟨2 * i + 1, 2 * j + 1, by omega, by rw [hw0, hstep]; push_cast; ring,
        by rw [hw1, hstep]; push_cast; ring⟩
  obtain ⟨a₁, b₁, _, hp0, hp1⟩ := hpar p hp; obtain ⟨a₂, b₂, _, hq0, hq1⟩ := hpar q hq
  have hab : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
    by_contra! h
    exact hpq (pt_eq_of_coords (by rw [hp0, hq0, h.1]) (by rw [hp1, hq1, h.2]))
  have h2real : (2 : ℝ) ≤ ((a₁ : ℝ) - (a₂ : ℝ)) ^ 2 + ((b₁ : ℝ) - (b₂ : ℝ)) ^ 2 := by
    by_cases ha : a₁ = a₂
    · have hb : b₁ ≠ b₂ := hab.resolve_left (not_not.mpr ha)
      have h4 : (4 : ℤ) ≤ (b₁ - b₂) ^ 2 := by
        rcases (show 2 ≤ b₁ - b₂ ∨ b₁ - b₂ ≤ -2 by omega) with h | h <;> nlinarith
      have : (4 : ℝ) ≤ ((b₁ : ℝ) - (b₂ : ℝ)) ^ 2 := by exact_mod_cast h4
      linarith [sq_nonneg ((a₁ : ℝ) - (a₂ : ℝ))]
    · by_cases hb : b₁ = b₂
      · have h4 : (4 : ℤ) ≤ (a₁ - a₂) ^ 2 := by
          rcases (show 2 ≤ a₁ - a₂ ∨ a₁ - a₂ ≤ -2 by omega) with h | h <;> nlinarith
        have : (4 : ℝ) ≤ ((a₁ : ℝ) - (a₂ : ℝ)) ^ 2 := by exact_mod_cast h4
        linarith [sq_nonneg ((b₁ : ℝ) - (b₂ : ℝ))]
      · linarith [one_le_int_diff_sq ha, one_le_int_diff_sq hb]
  have hpos : 0 ≤ squareStepSize m * Real.sqrt 2 / 4 := by
    have := squareStepSize_pos m; positivity
  have hsq : (squareStepSize m * Real.sqrt 2 / 4) ^ 2 ≤ dist p q ^ 2 := by
    rw [dist_sq_eq, hp0, hp1, hq0, hq1]
    calc (squareStepSize m * Real.sqrt 2 / 4) ^ 2
        = Real.sqrt 2 ^ 2 * (squareStepSize m / 4) ^ 2 := by ring
      _ = 2 * (squareStepSize m / 4) ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (((a₁ : ℝ) - (a₂ : ℝ)) ^ 2 + ((b₁ : ℝ) - (b₂ : ℝ)) ^ 2) *
            (squareStepSize m / 4) ^ 2 := mul_le_mul_of_nonneg_right h2real (sq_nonneg _)
      _ = ((a₁ : ℝ) * (squareStepSize m / 4) - (a₂ : ℝ) * (squareStepSize m / 4)) ^ 2 +
            ((b₁ : ℝ) * (squareStepSize m / 4) - (b₂ : ℝ) * (squareStepSize m / 4)) ^ 2 := by ring
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma exists_cell_coord {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ i : ℕ, i < 2 ^ m ∧
      let γ := squareStepSize m
      let a := γ / 2
      let u := |t - ((i : ℝ) + 1 / 2) * γ|
      u ≤ a ∧ ∃ i' : ℕ, i' ≤ 2 ^ m ∧ |t - (i' : ℝ) * γ| = a - u := by
  set γ := squareStepSize m; have hγ : 0 < γ := squareStepSize_pos m
  set k := Nat.floor (t / γ); set i := min k (2 ^ m - 1)
  have hi_lt : i < 2 ^ m :=
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos m) one_pos)
  have hlo : (i : ℝ) * γ ≤ t :=
    (mul_le_mul_of_nonneg_right (((Nat.cast_le (α := ℝ)).mpr (Nat.min_le_left _ _)).trans
      (Nat.floor_le (div_nonneg ht0 hγ.le))) hγ.le).trans_eq (div_mul_cancel₀ t hγ.ne')
  have hhi : t ≤ ((i : ℝ) + 1) * γ := by
    rcases le_or_gt k (2 ^ m - 1) with hk | hk
    · have hik : i = k := Nat.min_eq_left hk; rw [hik]
      have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / γ)) hγ
      rw [div_mul_cancel₀ t hγ.ne'] at hmul; exact hmul.le
    · have hik : i = 2 ^ m - 1 := Nat.min_eq_right (by omega)
      have hcast : ((i : ℝ) + 1) = (2 : ℝ) ^ m := by
        rw [hik, Nat.cast_sub (Nat.one_le_two_pow (n := m)), Nat.cast_one]; push_cast; ring
      rw [hcast, two_pow_mul_squareStepSize m]; exact ht1
  refine ⟨i, hi_lt, ?_⟩; dsimp only
  set a := γ / 2; set c := ((i : ℝ) + 1 / 2) * γ; set u := |t - c|
  have hu_le : u ≤ a := abs_le.mpr ⟨by dsimp [c, a]; linarith, by dsimp [c, a]; linarith⟩
  refine ⟨hu_le, ?_⟩
  rcases le_or_gt t c with htc | htc
  · refine ⟨i, hi_lt.le, ?_⟩; dsimp only [u]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; dsimp [c, a]; ring
  · refine ⟨i + 1, hi_lt, ?_⟩; dsimp only [u]; push_cast
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; dsimp [c, a]; ring

private lemma infDist_le_of_dist_sq_le {X : Set (EuclideanSpace ℝ (Fin 2))}
    {z p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ X) {r : ℝ} (hr : 0 ≤ r)
    (hsq : dist z p ^ 2 ≤ r ^ 2) : Metric.infDist z X ≤ r := by
  have h1 := Metric.infDist_le_dist_of_mem hp (x := z)
  have h2 : 0 ≤ Metric.infDist z X := Metric.infDist_nonneg
  nlinarith [dist_nonneg (x := z) (y := p)]

private lemma fillDistance_and_argmax_of_pointwise {X B : Set (EuclideanSpace ℝ (Fin 2))}
    (hBsub : B ⊆ unitSquare) (hhi : X ⊆ B) (hne : X ≠ B) {r : ℝ}
    (hpt : ∀ z ∈ unitSquare, Metric.infDist z X ≤ r ∧ (Metric.infDist z X = r ↔ z ∈ B \ X)) :
    Metric.fillDistance X unitSquare = r ∧ {z ∈ unitSquare | Metric.infDist z X = r} = B \ X := by
  obtain ⟨z₀, hz₀⟩ := Set.sdiff_nonempty.mpr fun hsub ↦ hne (Set.Subset.antisymm hhi hsub)
  have hz₀_sq : z₀ ∈ unitSquare := hBsub hz₀.1
  have hfd : Metric.fillDistance X unitSquare = r := by
    refine le_antisymm ((Metric.fillDistance_le_iff unitSquare_nonempty isBounded_unitSquare).mpr
      fun z hz ↦ (hpt z hz).1) ?_
    rw [← ((hpt z₀ hz₀_sq).2.mpr hz₀)]
    exact Metric.le_fillDistance_of_mem isBounded_unitSquare hz₀_sq
  refine ⟨hfd, ?_⟩; ext z; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hz, heq⟩ ↦ (hpt z hz).2.mp heq, fun hd ↦ ⟨hBsub hd.1, (hpt z (hBsub hd.1)).2.mpr hd⟩⟩

/-- Fill distance and exact argmax locus during phase (i) of cycle $m$, when $X$ lies strictly
between `squareGrid m ∪ squareCenters m` and `squareGrid (m + 1)`. -/
theorem fillDistance_eq_of_grid_union_centers {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hlo : squareGrid m ∪ squareCenters m ⊆ X) (hhi : X ⊆ squareGrid (m + 1))
    (hne : X ≠ squareGrid (m + 1)) :
    Metric.fillDistance X unitSquare = squareStepSize m / 2 ∧
      {z ∈ unitSquare | Metric.infDist z X = squareStepSize m / 2} = squareGrid (m + 1) \ X := by
  set γ := squareStepSize m; set a := γ / 2
  have ha_pos : 0 < a := by dsimp [a, γ]; linarith [squareStepSize_pos m]
  have hX_ne : X.Nonempty := ⟨sqPt 0 0, hlo (Or.inl ⟨0, 0, Nat.zero_le _, Nat.zero_le _,
    by dsimp [sqPt]; simp, by dsimp [sqPt]; simp⟩)⟩
  refine fillDistance_and_argmax_of_pointwise (squareGrid_subset_unitSquare (m + 1)) hhi hne ?_
  intro z hz
  have hz0 := mem_unitSquare_iff.mp hz 0; have hz1 := mem_unitSquare_iff.mp hz 1
  obtain ⟨i, hi, hu_le, i', hi', hgu⟩ := exists_cell_coord hz0.1 hz0.2
  obtain ⟨j, hj, hv_le, j', hj', hgv⟩ := exists_cell_coord hz1.1 hz1.2
  set u := |z 0 - ((i : ℝ) + 1 / 2) * γ|; set v := |z 1 - ((j : ℝ) + 1 / 2) * γ|
  let c := sqPt (((i : ℝ) + 1 / 2) * γ) (((j : ℝ) + 1 / 2) * γ)
  let g := sqPt ((i' : ℝ) * γ) ((j' : ℝ) * γ)
  have hcX : c ∈ X := hlo (Or.inr ⟨i, j, hi, hj, rfl, rfl⟩)
  have hgX : g ∈ X := hlo (Or.inl ⟨i', j', hi', hj', rfl, rfl⟩)
  have hdc_sq : dist z c ^ 2 = u ^ 2 + v ^ 2 := by
    rw [dist_sq_eq]; dsimp [c, u, v, sqPt]; rw [sq_abs, sq_abs]
  have hdg_sq : dist z g ^ 2 = (a - u) ^ 2 + (a - v) ^ 2 := by
    rw [dist_sq_eq]; dsimp [g, sqPt]; rw [← sq_abs (z 0 - _), ← sq_abs (z 1 - _), hgu, hgv]
  change u ≤ a at hu_le; change v ≤ a at hv_le
  have hu0 : 0 ≤ u := abs_nonneg _; have hv0 : 0 ≤ v := abs_nonneg _
  have hmin_le : Metric.infDist z X ≤ a := by
    rcases le_or_gt (u ^ 2 + v ^ 2) ((a - u) ^ 2 + (a - v) ^ 2) with hcg | hcg
    · exact infDist_le_of_dist_sq_le hcX ha_pos.le (by rw [hdc_sq]; nlinarith)
    · exact infDist_le_of_dist_sq_le hgX ha_pos.le (by rw [hdg_sq]; nlinarith)
  refine ⟨hmin_le, ⟨fun heq ↦ ?_, fun hdiff ↦ ?_⟩⟩
  · have ha_csq : a ^ 2 ≤ u ^ 2 + v ^ 2 :=
      hdc_sq ▸ pow_le_pow_left₀ ha_pos.le (heq ▸ Metric.infDist_le_dist_of_mem hcX) 2
    have ha_gsq : a ^ 2 ≤ (a - u) ^ 2 + (a - v) ^ 2 :=
      hdg_sq ▸ pow_le_pow_left₀ ha_pos.le (heq ▸ Metric.infDist_le_dist_of_mem hgX) 2
    have huv_zero : u * (a - u) = 0 ∧ v * (a - v) = 0 := ⟨by nlinarith, by nlinarith⟩
    have hstep : squareStepSize (m + 1) = a := squareStepSize_succ m
    have hcoord : ∀ (t : ℝ) (r : ℕ) (hr : r < 2 ^ m) (r' : ℕ) (hr' : r' ≤ 2 ^ m),
        let w := |t - ((r : ℝ) + 1 / 2) * γ|
        w ≤ a → |t - (r' : ℝ) * γ| = a - w → w * (a - w) = 0 →
        ∃ k : ℕ, k ≤ 2 ^ (m + 1) ∧ t = (k : ℝ) * squareStepSize (m + 1) := by
      intro t r hr r' hr' w hw hgr' hprod0
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rcases mul_eq_zero.mp hprod0 with hw0 | hwa
      · exact ⟨2 * r + 1, by omega,
          by rw [sub_eq_zero.mp (abs_eq_zero.mp hw0), hstep]; push_cast; dsimp [a]; ring⟩
      · have htr' : t = (r' : ℝ) * γ := by
          rw [hwa] at hgr'; exact sub_eq_zero.mp (abs_eq_zero.mp hgr')
        exact ⟨2 * r', by omega, by rw [htr', hstep]; push_cast; dsimp [a]; ring⟩
    obtain ⟨k₀, hk₀, hz0_eq⟩ := hcoord (z 0) i hi i' hi' hu_le hgu huv_zero.1
    obtain ⟨k₁, hk₁, hz1_eq⟩ := hcoord (z 1) j hj j' hj' hv_le hgv huv_zero.2
    refine ⟨⟨k₀, k₁, hk₀, hk₁, hz0_eq, hz1_eq⟩, fun hzX ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hzX] at heq; linarith
  · refine le_antisymm hmin_le ((Metric.le_infDist hX_ne).mpr fun w hw ↦ ?_)
    dsimp only [a, γ]; rw [← squareStepSize_succ m]
    exact dist_ge_of_mem_grid hdiff.1 (hhi hw) (fun h ↦ hdiff.2 (h ▸ hw))

/-- Fill distance and exact argmax locus during phase (ii) of cycle $m$, when $X$ lies strictly
between `squareGrid (m + 1)` and `squareGrid (m + 1) ∪ squareCenters (m + 1)`. -/
theorem fillDistance_eq_of_grid_succ {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hlo : squareGrid (m + 1) ⊆ X) (hhi : X ⊆ squareGrid (m + 1) ∪ squareCenters (m + 1))
    (hne : X ≠ squareGrid (m + 1) ∪ squareCenters (m + 1)) :
    Metric.fillDistance X unitSquare = squareStepSize m * Real.sqrt 2 / 4 ∧
      {z ∈ unitSquare | Metric.infDist z X = squareStepSize m * Real.sqrt 2 / 4} =
        (squareGrid (m + 1) ∪ squareCenters (m + 1)) \ X := by
  set γ := squareStepSize m; set r := γ * Real.sqrt 2 / 4
  have hr_pos : 0 < r := by dsimp [r, γ]; have := squareStepSize_pos m; positivity
  have hX_ne : X.Nonempty := ⟨sqPt 0 0, hlo ⟨0, 0, Nat.zero_le _, Nat.zero_le _,
    by dsimp [sqPt]; simp, by dsimp [sqPt]; simp⟩⟩
  refine fillDistance_and_argmax_of_pointwise
    (grid_union_centers_subset_unitSquare (m + 1)) hhi hne ?_
  intro z hz
  have hz0 := mem_unitSquare_iff.mp hz 0; have hz1 := mem_unitSquare_iff.mp hz 1
  obtain ⟨i, hi, hu_le, i', hi', hgu⟩ := exists_cell_coord (m := m + 1) hz0.1 hz0.2
  obtain ⟨j, hj, hv_le, j', hj', hgv⟩ := exists_cell_coord (m := m + 1) hz1.1 hz1.2
  set γ₁ := squareStepSize (m + 1); set a₁ := γ₁ / 2
  set u := |z 0 - ((i : ℝ) + 1 / 2) * γ₁|; set v := |z 1 - ((j : ℝ) + 1 / 2) * γ₁|
  let g := sqPt ((i' : ℝ) * γ₁) ((j' : ℝ) * γ₁)
  have hgX : g ∈ X := hlo ⟨i', j', hi', hj', rfl, rfl⟩
  have ha₁_sq : 2 * a₁ ^ 2 = r ^ 2 := by
    dsimp [a₁, γ₁, r]; rw [squareStepSize_succ m]; dsimp [γ]
    calc 2 * (squareStepSize m / 2 / 2) ^ 2
        = Real.sqrt 2 ^ 2 * (squareStepSize m / 4) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      _ = (squareStepSize m * Real.sqrt 2 / 4) ^ 2 := by ring
  have hdg_sq : dist z g ^ 2 = (a₁ - u) ^ 2 + (a₁ - v) ^ 2 := by
    rw [dist_sq_eq]; dsimp [g, sqPt]; rw [← sq_abs (z 0 - _), ← sq_abs (z 1 - _), hgu, hgv]
  have hu0 : 0 ≤ u := abs_nonneg _; have hv0 : 0 ≤ v := abs_nonneg _
  have hmin_le : Metric.infDist z X ≤ r :=
    infDist_le_of_dist_sq_le hgX hr_pos.le (by rw [hdg_sq, ← ha₁_sq]; nlinarith)
  refine ⟨hmin_le, ⟨fun heq ↦ ?_, fun hdiff ↦ ?_⟩⟩
  · have hr_gsq : r ^ 2 ≤ dist z g ^ 2 :=
      pow_le_pow_left₀ hr_pos.le (heq ▸ Metric.infDist_le_dist_of_mem hgX) 2
    have huv0 : u = 0 ∧ v = 0 := by rw [hdg_sq, ← ha₁_sq] at hr_gsq; constructor <;> nlinarith
    refine ⟨Or.inr ⟨i, j, hi, hj, sub_eq_zero.mp (abs_eq_zero.mp huv0.1),
      sub_eq_zero.mp (abs_eq_zero.mp huv0.2)⟩, fun hzX ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hzX] at heq; linarith
  · exact le_antisymm hmin_le ((Metric.le_infDist hX_ne).mpr fun w hw ↦
      dist_ge_of_mem_grid_union_centers_succ hdiff.1 (hhi hw) (fun h ↦ hdiff.2 (h ▸ hw)))

end SquareDecomposition

/-! ### 3. Initial 5-point cycle start and inductive cycle characterization -/

section SquareCycleEvolution

private lemma fillDistance_eq_of_center_subset_zero {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hcenter : squareCenter ∈ X) (hsub : X ⊆ squareGrid 0 ∪ squareCenters 0)
    (hne : X ≠ squareGrid 0 ∪ squareCenters 0) :
    Metric.fillDistance X unitSquare = Real.sqrt 2 / 2 ∧
      {z ∈ unitSquare | Metric.infDist z X = Real.sqrt 2 / 2} =
        (squareGrid 0 ∪ squareCenters 0) \ X := by
  set r := Real.sqrt 2 / 2; have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_sq : r ^ 2 = 1 / 2 := by
    dsimp [r]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine fillDistance_and_argmax_of_pointwise
    (grid_union_centers_subset_unitSquare 0) hsub hne fun z hz ↦ ?_
  have hz0 := mem_unitSquare_iff.mp hz 0; have hz1 := mem_unitSquare_iff.mp hz 1
  have hsq_q : ∀ t ∈ Icc (0 : ℝ) 1, (t - 1 / 2) ^ 2 ≤ 1 / 4 := fun t ht ↦ by
    have := ht.1; have := ht.2; nlinarith
  have h0_sq_le := hsq_q (z 0) hz0; have h1_sq_le := hsq_q (z 1) hz1
  have hdc_sq : dist z squareCenter ^ 2 = (z 0 - 1 / 2) ^ 2 + (z 1 - 1 / 2) ^ 2 := by
    rw [dist_sq_eq, squareCenter_apply, squareCenter_apply]
  have hmin_le : Metric.infDist z X ≤ r :=
    infDist_le_of_dist_sq_le hcenter hr_pos.le (by rw [hdc_sq, hr_sq]; linarith)
  refine ⟨hmin_le, ⟨fun heq ↦ ?_, fun hdiff ↦ ?_⟩⟩
  · have hr_csq : r ^ 2 ≤ dist z squareCenter ^ 2 :=
      pow_le_pow_left₀ hr_pos.le (heq ▸ Metric.infDist_le_dist_of_mem hcenter) 2
    rw [hdc_sq, hr_sq] at hr_csq
    have hcorner : ∀ t : ℝ, (t - 1 / 2) ^ 2 = 1 / 4 →
        ∃ i : ℕ, i ≤ 2 ^ 0 ∧ t = (i : ℝ) * squareStepSize 0 := fun t ht ↦ by
      rcases mul_eq_zero.mp (show (t - 0) * (t - 1) = 0 by linarith) with ht0' | ht1'
      · exact ⟨0, by norm_num, by simp [sub_eq_zero.mp ht0']⟩
      · exact ⟨1, by norm_num, by simp [sub_eq_zero.mp ht1']⟩
    obtain ⟨i, hi, hz0_eq⟩ := hcorner (z 0) (by linarith)
    obtain ⟨j, hj, hz1_eq⟩ := hcorner (z 1) (by linarith)
    refine ⟨Or.inl ⟨i, j, hi, hj, hz0_eq, hz1_eq⟩, fun hzX ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hzX] at heq; linarith
  · refine le_antisymm hmin_le ((Metric.le_infDist ⟨squareCenter, hcenter⟩).mpr fun w hw ↦ ?_)
    have hmem_g0 : ∀ p ∈ squareGrid 0 ∪ squareCenters 0, p ≠ squareCenter → p ∈ squareGrid 0 := by
      rintro p (hpg | ⟨i, j, hi, hj, hp0, hp1⟩) hne'
      · exact hpg
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        exact absurd (pt_eq_of_coords
          (by rw [hp0, hi0, squareStepSize_zero, squareCenter_apply]; norm_num)
          (by rw [hp1, hj0, squareStepSize_zero, squareCenter_apply]; norm_num)) hne'
    have hz_g0 : z ∈ squareGrid 0 := hmem_g0 z hdiff.1 (fun h ↦ hdiff.2 (h ▸ hcenter))
    by_cases hwc : w = squareCenter
    · rw [hwc]; obtain ⟨i, j, hi, hj, hz0_eq, hz1_eq⟩ := hz_g0
      have hsq_eq : dist z squareCenter ^ 2 = r ^ 2 := by
        rw [hdc_sq, hr_sq, hz0_eq, hz1_eq, squareStepSize_zero]
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num
      nlinarith [dist_nonneg (x := z) (y := squareCenter)]
    · have hge := dist_ge_of_mem_grid hz_g0 (hmem_g0 w (hsub hw) hwc) (fun h ↦ hdiff.2 (h ▸ hw))
      rw [squareStepSize_zero] at hge
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      dsimp [r]; linarith

private lemma ne_of_ncard_lt {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx_des : IsDesignSeq unitSquare x) {B : Set (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} (hlt : n < B.ncard) : designPrefix x n ≠ B := fun h ↦ by
  have hc := congrArg Set.ncard h
  rw [(hx_des.isPointDesign_designPrefix n).ncard_eq] at hc; omega

/-- For any greedy packing sequence in `unitSquare` initialized at `squareCenter`, the 5-point
prefix equals `squareGrid 0 ∪ squareCenters 0` (the four corners and center of $[0, 1]^2$). -/
theorem designPrefix_five_eq {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGreedyPackingSeq unitSquare x) (hx0 : x 0 = squareCenter) :
    designPrefix x 5 = squareGrid 0 ∪ squareCenters 0 := by
  have hx_des : IsDesignSeq unitSquare x :=
    hx.isDesignSeq isBounded_unitSquare unitSquare_infinite
  have hstep : ∀ k ≤ 4, squareCenter ∈ designPrefix x (k + 1) ∧
      designPrefix x (k + 1) ⊆ squareGrid 0 ∪ squareCenters 0 := by
    intro k hk; induction k with
    | zero =>
      rw [designPrefix_one, hx0]
      exact ⟨Set.mem_singleton _, Set.singleton_subset_iff.mpr
        (Or.inr ⟨0, 0, by norm_num, by norm_num, by simp, by simp⟩)⟩
    | succ l ih =>
      obtain ⟨hcen, hsub⟩ := ih (by omega)
      have hne : designPrefix x (l + 1) ≠ squareGrid 0 ∪ squareCenters 0 :=
        ne_of_ncard_lt hx_des (by rw [ncard_squareGrid_union_centers, squareCycleStart_zero]; omega)
      obtain ⟨hfd, harg⟩ := fillDistance_eq_of_center_subset_zero hcen hsub hne
      have hx_mem : x (l + 1) ∈ (squareGrid 0 ∪ squareCenters 0) \ designPrefix x (l + 1) := by
        rw [← harg]; refine ⟨((isGreedyPackingSeq_iff.mp hx).2 l).1, ?_⟩
        rw [(hx.upTo (l + 2)).infDist_eq_fillDistance isBounded_unitSquare (by omega), hfd]
      rw [designPrefix_succ]
      exact ⟨Set.mem_insert_of_mem _ hcen, Set.insert_subset hx_mem.1 hsub⟩
  refine Set.eq_of_subset_of_ncard_le (hstep 4 le_rfl).2 ?_ (finite_squareGrid_union_centers 0)
  rw [(hx_des.isPointDesign_designPrefix 5).ncard_eq, ncard_squareGrid_union_centers,
    squareCycleStart_zero]

private lemma greedy_phase_induction {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGreedyPackingSeq unitSquare x)
    {A B : Set (EuclideanSpace ℝ (Fin 2))} (hAB : A ⊆ B)
    {d : ℝ} (hstep : ∀ X, A ⊆ X → X ⊆ B → X ≠ B →
      Metric.fillDistance X unitSquare = d ∧
        {z ∈ unitSquare | Metric.infDist z X = d} = B \ X)
    {n₀ n : ℕ} (hn₀ : 5 ≤ n₀) (hstart : designPrefix x n₀ = A)
    (hlo : n₀ ≤ n) (hhi : n ≤ B.ncard) :
    A ⊆ designPrefix x n ∧ designPrefix x n ⊆ B := by
  have hx_des : IsDesignSeq unitSquare x :=
    hx.isDesignSeq isBounded_unitSquare unitSquare_infinite
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlo; clear hlo
  induction r with
  | zero => simp only [Nat.add_zero, hstart]; exact ⟨Set.Subset.rfl, hAB⟩
  | succ k ih =>
    obtain ⟨hsub_lo, hsub_hi⟩ := ih (by omega)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n₀ + k by omega)
    obtain ⟨hfd, harg⟩ := hstep _ hsub_lo hsub_hi (ne_of_ncard_lt hx_des (by omega))
    rw [hl] at harg hsub_lo hsub_hi
    have hx_mem : x (l + 1) ∈ B \ designPrefix x (l + 1) := by
      rw [← harg]; refine ⟨((isGreedyPackingSeq_iff.mp hx).2 l).1, ?_⟩
      rw [(hx.upTo (l + 2)).infDist_eq_fillDistance isBounded_unitSquare (by omega), ← hl, hfd]
    have hstep_eq : n₀ + (k + 1) = (l + 1) + 1 := by omega
    rw [hstep_eq, designPrefix_succ]
    exact ⟨hsub_lo.trans (Set.subset_insert _ _), Set.insert_subset hx_mem.1 hsub_hi⟩

private lemma phase1_between {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGreedyPackingSeq unitSquare x) {m : ℕ}
    (hstart : designPrefix x (squareCycleStart m) = squareGrid m ∪ squareCenters m)
    {n : ℕ} (hlo : squareCycleStart m ≤ n) (hhi : n ≤ squareCycleMid m) :
    squareGrid m ∪ squareCenters m ⊆ designPrefix x n ∧
      designPrefix x n ⊆ squareGrid (m + 1) :=
  greedy_phase_induction hx
    (Set.union_subset (squareGrid_subset_succ m) (squareCenters_subset_grid_succ m))
    (fun _ h1 h2 h3 ↦ fillDistance_eq_of_grid_union_centers h1 h2 h3)
    (five_le_squareCycleStart m) hstart hlo (by rwa [ncard_squareGrid_succ])

private lemma phase2_between {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGreedyPackingSeq unitSquare x) {m : ℕ}
    (hmid : designPrefix x (squareCycleMid m) = squareGrid (m + 1))
    {n : ℕ} (hlo : squareCycleMid m ≤ n) (hhi : n ≤ squareCycleStart (m + 1)) :
    squareGrid (m + 1) ⊆ designPrefix x n ∧
      designPrefix x n ⊆ squareGrid (m + 1) ∪ squareCenters (m + 1) :=
  greedy_phase_induction hx Set.subset_union_left
    (fun _ h1 h2 h3 ↦ fillDistance_eq_of_grid_succ h1 h2 h3)
    (le_trans (five_le_squareCycleStart m) (squareCycleStart_lt_squareCycleMid m).le)
    hmid hlo (by rwa [ncard_squareGrid_union_centers])

private lemma designPrefix_cycle_eq {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGreedyPackingSeq unitSquare x) (hx0 : x 0 = squareCenter) (m : ℕ) :
    designPrefix x (squareCycleStart m) = squareGrid m ∪ squareCenters m ∧
      designPrefix x (squareCycleMid m) = squareGrid (m + 1) := by
  have hx_des : IsDesignSeq unitSquare x :=
    hx.isDesignSeq isBounded_unitSquare unitSquare_infinite
  have hmid_of_start : ∀ k,
      designPrefix x (squareCycleStart k) = squareGrid k ∪ squareCenters k →
      designPrefix x (squareCycleMid k) = squareGrid (k + 1) := fun k hs ↦ by
    refine Set.eq_of_subset_of_ncard_le
      (phase1_between hx hs (squareCycleStart_lt_squareCycleMid k).le le_rfl).2 ?_
      (finite_and_ncard_squareGrid (k + 1)).1
    rw [(hx_des.isPointDesign_designPrefix (squareCycleMid k)).ncard_eq, ncard_squareGrid_succ]
  have hstart : ∀ k, designPrefix x (squareCycleStart k) = squareGrid k ∪ squareCenters k := by
    intro k; induction k with
    | zero => rw [squareCycleStart_zero]; exact designPrefix_five_eq hx hx0
    | succ k ih =>
      refine Set.eq_of_subset_of_ncard_le
        (phase2_between hx (hmid_of_start k ih)
          (squareCycleMid_lt_squareCycleStart_succ k).le le_rfl).2 ?_
        (finite_squareGrid_union_centers (k + 1))
      rw [(hx_des.isPointDesign_designPrefix (squareCycleStart (k + 1))).ncard_eq,
        ncard_squareGrid_union_centers]
  exact ⟨hstart m, hmid_of_start m (hstart m)⟩

end SquareCycleEvolution

/-! ### 4. Exact packing, covering, and mesh-ratio performance on $[0, 1]^2$ -/

section MainTheorem

/-- On the compact unit square $[0, 1]^2 \subset \mathbb{R}^2$, greedy packing initialized at
`squareCenter` admits an infinite sequence. -/
theorem exists_greedyPackingSeq_unitSquare :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2), x 0 = squareCenter ∧ IsGreedyPackingSeq unitSquare x :=
  exists_isGreedyPackingSeq isCompact_unitSquare squareCenter_mem_unitSquare

/-- Exact packing radius, fill distance, and mesh ratio for Euclidean greedy packing initialized
at $(1/2, 1/2)$ on $[0, 1]^2$ across all four regimes of each cycle $m = m(n)$ ($n \ge 5$). -/
theorem greedyPacking_unitSquare_exact {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGreedyPackingSeq unitSquare x) (hx0 : x 0 = squareCenter) {n : ℕ} (hn : 5 ≤ n) :
    let m := squareCycleIndex n
    let γ := squareStepSize m
    let nm := squareCycleStart m
    let km := squareCycleMid m
    (n = nm →
      Metric.separationRadius (designPrefix x n) = γ * Real.sqrt 2 / 4 ∧
        Metric.fillDistance (designPrefix x n) unitSquare = γ / 2 ∧
        Metric.meshRatio (designPrefix x n) unitSquare = Real.sqrt 2) ∧
    (nm + 1 ≤ n ∧ n ≤ km - 1 →
      Metric.separationRadius (designPrefix x n) = γ / 4 ∧
        Metric.fillDistance (designPrefix x n) unitSquare = γ / 2 ∧
        Metric.meshRatio (designPrefix x n) unitSquare = 2) ∧
    (n = km →
      Metric.separationRadius (designPrefix x n) = γ / 4 ∧
        Metric.fillDistance (designPrefix x n) unitSquare = γ * Real.sqrt 2 / 4 ∧
        Metric.meshRatio (designPrefix x n) unitSquare = Real.sqrt 2) ∧
    (km + 1 ≤ n ∧ n ≤ squareCycleStart (m + 1) - 1 →
      Metric.separationRadius (designPrefix x n) = γ * Real.sqrt 2 / 8 ∧
        Metric.fillDistance (designPrefix x n) unitSquare = γ * Real.sqrt 2 / 4 ∧
        Metric.meshRatio (designPrefix x n) unitSquare = 2) := by
  dsimp only
  set m := squareCycleIndex n; set γ := squareStepSize m
  set nm := squareCycleStart m; set km := squareCycleMid m
  have hγ : 0 < γ := squareStepSize_pos m
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h5 : 5 ≤ nm := five_le_squareCycleStart m
  have hlt1 : nm < km := squareCycleStart_lt_squareCycleMid m
  have hlt2 : km < squareCycleStart (m + 1) := squareCycleMid_lt_squareCycleStart_succ m
  obtain ⟨hstart, hmid⟩ := designPrefix_cycle_eq hx hx0 m
  have hsr_eq : ∀ k ≥ 2, Metric.separationRadius (designPrefix x k) =
      Metric.fillDistance (designPrefix x (k - 1)) unitSquare / 2 := fun k hk ↦
    separationRadius_greedyPackingSeq hx isBounded_unitSquare unitSquare_infinite hk
  have hx_des : IsDesignSeq unitSquare x :=
    hx.isDesignSeq isBounded_unitSquare unitSquare_infinite
  have hfd_p1 : ∀ k, nm ≤ k → k < km →
      Metric.fillDistance (designPrefix x k) unitSquare = γ / 2 := fun k hlo hhi ↦ by
    obtain ⟨h1, h2⟩ := phase1_between hx hstart hlo hhi.le
    exact (fillDistance_eq_of_grid_union_centers h1 h2
      (ne_of_ncard_lt hx_des (by rwa [ncard_squareGrid_succ]))).1
  have hfd_p2 : ∀ k, km ≤ k → k < squareCycleStart (m + 1) →
      Metric.fillDistance (designPrefix x k) unitSquare = γ * Real.sqrt 2 / 4 := fun k hlo hhi ↦ by
    obtain ⟨h1, h2⟩ := phase2_between hx hmid hlo hhi.le
    exact (fillDistance_eq_of_grid_succ h1 h2
      (ne_of_ncard_lt hx_des (by rwa [ncard_squareGrid_union_centers]))).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnm; rw [hnm]
    have hfd_n := hfd_p1 nm le_rfl hlt1
    have hfd_prev : Metric.fillDistance (designPrefix x (nm - 1)) unitSquare =
        γ * Real.sqrt 2 / 2 := by
      cases hm : m with
      | zero =>
        have hnm0 : nm = 5 := by dsimp [nm]; rw [hm, squareCycleStart_zero]
        have hγ0 : γ = 1 := by dsimp [γ]; rw [hm, squareStepSize_zero]
        rw [hnm0, hγ0]
        have hsub4 : designPrefix x 4 ⊆ squareGrid 0 ∪ squareCenters 0 := by
          rw [← designPrefix_five_eq hx hx0]; exact designPrefix_mono (by omega)
        have hne4 : designPrefix x 4 ≠ squareGrid 0 ∪ squareCenters 0 :=
          ne_of_ncard_lt hx_des
            (by rw [ncard_squareGrid_union_centers, squareCycleStart_zero]; omega)
        simpa using (fillDistance_eq_of_center_subset_zero
          (mem_designPrefix_iff.mpr ⟨0, by omega, hx0⟩) hsub4 hne4).1
      | succ m' =>
        have hnm_eq : nm = squareCycleStart (m' + 1) := by dsimp [nm]; rw [hm]
        have hlt_prev : squareCycleMid m' ≤ squareCycleStart (m' + 1) - 1 :=
          Nat.le_sub_one_of_lt (squareCycleMid_lt_squareCycleStart_succ m')
        obtain ⟨hlo', hhi'⟩ := phase2_between hx (designPrefix_cycle_eq hx hx0 m').2
          hlt_prev (Nat.sub_le _ _)
        have hne' : designPrefix x (squareCycleStart (m' + 1) - 1) ≠
            squareGrid (m' + 1) ∪ squareCenters (m' + 1) :=
          ne_of_ncard_lt hx_des (by
            rw [ncard_squareGrid_union_centers]; have := five_le_squareCycleStart (m' + 1); omega)
        have hfd' := (fillDistance_eq_of_grid_succ hlo' hhi' hne').1
        have hstep' : squareStepSize m' = 2 * γ := by
          dsimp [γ]; rw [hm, squareStepSize_succ]; ring
        rw [hnm_eq, hfd', hstep']; ring
    have hsr_n : Metric.separationRadius (designPrefix x nm) = γ * Real.sqrt 2 / 4 := by
      rw [hsr_eq nm (by omega), hfd_prev]; ring
    refine ⟨hsr_n, hfd_n, ?_⟩; rw [Metric.meshRatio_def, hfd_n, hsr_n]
    calc (γ / 2) / (γ * Real.sqrt 2 / 4)
        = 2 / Real.sqrt 2 := by field_simp; norm_num
      _ = Real.sqrt 2 ^ 2 / Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt 2 := by field_simp
  · rintro ⟨hlo, hhi⟩
    have hfd_n := hfd_p1 n (by omega) (by omega)
    have hsr_n : Metric.separationRadius (designPrefix x n) = γ / 4 := by
      rw [hsr_eq n (by omega), hfd_p1 (n - 1) (by omega) (by omega)]; ring
    refine ⟨hsr_n, hfd_n, ?_⟩; rw [Metric.meshRatio_def, hfd_n, hsr_n]; field_simp; norm_num
  · intro hkm; rw [hkm]
    have hfd_n := hfd_p2 km le_rfl hlt2
    have hsr_n : Metric.separationRadius (designPrefix x km) = γ / 4 := by
      rw [hsr_eq km (by omega), hfd_p1 (km - 1) (by omega) (by omega)]; ring
    refine ⟨hsr_n, hfd_n, ?_⟩; rw [Metric.meshRatio_def, hfd_n, hsr_n]; field_simp
  · rintro ⟨hlo, hhi⟩
    have hfd_n := hfd_p2 n (by omega) (by omega)
    have hsr_n : Metric.separationRadius (designPrefix x n) = γ * Real.sqrt 2 / 8 := by
      rw [hsr_eq n (by omega), hfd_p2 (n - 1) (by omega) (by omega)]; ring
    refine ⟨hsr_n, hfd_n, ?_⟩; rw [Metric.meshRatio_def, hfd_n, hsr_n]; field_simp; norm_num

/-- For every $n \ge 5$, the mesh ratio $\rho(\mathbf{X}_n, [0, 1]^2)$ of Euclidean greedy packing
initialized at $(1/2, 1/2)$ takes only the two values $\sqrt{2}$ or $2$. -/
theorem meshRatio_greedyPacking_unitSquare_mem {x : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsGreedyPackingSeq unitSquare x) (hx0 : x 0 = squareCenter) {n : ℕ} (hn : 5 ≤ n) :
    Metric.meshRatio (designPrefix x n) unitSquare = Real.sqrt 2 ∨
      Metric.meshRatio (designPrefix x n) unitSquare = 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := greedyPacking_unitSquare_exact hx hx0 hn
  obtain ⟨hlo, hhi⟩ := squareCycleIndex_spec hn
  set m := squareCycleIndex n
  have hlt1 := squareCycleStart_lt_squareCycleMid m
  have hlt2 := squareCycleMid_lt_squareCycleStart_succ m
  by_cases hn_start : n = squareCycleStart m
  · exact Or.inl (h1 hn_start).2.2
  · by_cases hn_lt_mid : n < squareCycleMid m
    · exact Or.inr (h2 ⟨by omega, by omega⟩).2.2
    · by_cases hn_mid : n = squareCycleMid m
      · exact Or.inl (h3 hn_mid).2.2
      · exact Or.inr (h4 ⟨by omega, by omega⟩).2.2

end MainTheorem

end Papers.arxiv_2112_10401
