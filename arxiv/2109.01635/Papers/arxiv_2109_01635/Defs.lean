module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Core Symmetric Norm, Heavy-Hitter, and Level-Set Definitions (`arXiv:2109.01635`)

Defines symmetric norms, `L_p` and top-`k` norms, dual norms, `Q`-norms and `Q'`-norms, sliding
window frequency vectors, `ν`-approximate `η`-heavy hitters, and the level-set decomposition for
Braverman–Wei–Zhou (`arXiv:2109.01635`).

## Main definitions

- `Papers.arxiv_2109_01635.SymmetricNorm`: permutation- and sign-flip-invariant norms on
  `EuclideanSpace ℝ (Fin n)` (`main.tex:227-229`).
- `Papers.arxiv_2109_01635.lpVecNorm`, `l0VecNorm`, `lpSymmetricNorm`, `topKSymmetricNorm`:
  `L_p` norms (`main.tex:357-360`) and top-`k` norms (`main.tex:848-850`).
- `Papers.arxiv_2109_01635.dualSymmetricNorm`, `IsQNorm`, `IsQPrimeNorm`: dual norms,
  `Q`-norms, and `Q'`-norms (`main.tex:811-814`).
- `Papers.arxiv_2109_01635.activeWindow`, `freqVec`, `windowFreqVec`, `IsApproxHeavyHitters`:
  sliding-window frequency vectors and `ν`-approximate `η`-heavy hitters (`main.tex:241-306`).
- `Papers.arxiv_2109_01635.levelSet`, `levelCount`, `IsImportantLevel`, `levelVector`,
  `levelBucket`, `IsContributingLevel`: level-set decomposition (`main.tex:919-952`).
-/

public section

namespace Papers.arxiv_2109_01635

open Metric Set Finset
open scoped BigOperators RealInnerProductSpace

/-! ### Coordinate Operations on `EuclideanSpace ℝ (Fin n)` -/

/-- Permute the coordinates of a Euclidean vector by `σ : Equiv.Perm (Fin n)`. -/
def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ x (σ i))

theorem permVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : permVec σ x i = x (σ i) := by
  rfl

/-- Coordinatewise absolute value of a Euclidean vector. -/
def absVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ |x i|)

theorem absVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    absVec x i = |x i| := by
  rfl

/-- Coordinatewise square of a Euclidean vector (`x²` in the definition of `Q`-norms). -/
def sqVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (x i) ^ 2)

theorem sqVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sqVec x i = (x i) ^ 2 := by
  rfl

/-- Coordinatewise scaling/sign-flip of a Euclidean vector by `s : Fin n → ℝ`. -/
def signVec {n : ℕ} (s : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ s i * x i)

theorem signVec_apply {n : ℕ} (s : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signVec s x i = s i * x i := by
  rfl

/-- Embed `EuclideanSpace ℝ (Fin k)` into `EuclideanSpace ℝ (Fin n)` by zero-padding
for `k ≤ n` (`main.tex:749`). -/
def embedPrefix {k n : ℕ} (_hk : k ≤ n) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ if h : i.val < k then x ⟨i.val, h⟩ else 0)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem embedPrefix_apply {k n : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    embedPrefix hk x i = if h : i.val < k then x ⟨i.val, h⟩ else 0 := by
  rfl

theorem embedPrefix_apply_lt {k n : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin k))
    (i : Fin n) (hi : i.val < k) : embedPrefix hk x i = x ⟨i.val, hi⟩ := by
  simp [embedPrefix_apply, hi]

theorem embedPrefix_apply_ge {k n : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin k))
    (i : Fin n) (hi : k ≤ i.val) : embedPrefix hk x i = 0 := by
  simp [embedPrefix_apply, Nat.not_lt.mpr hi]

theorem norm_embedPrefix {k n : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin k)) :
    ‖embedPrefix hk x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hsum :
      ∑ i : Fin n, ‖embedPrefix hk x i‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), ‖embedPrefix hk x i‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp [embedPrefix_apply_ge hk x i hi]
  rw [hsum]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro j _
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, ?_, rfl⟩
    simp [j.isLt]
  · intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    simp [embedPrefix_apply_lt hk x i hlt]

theorem embedPrefix_injective {k n : ℕ} (hk : k ≤ n) :
    Function.Injective (embedPrefix hk) := by
  intro x y hxy
  ext j
  let i : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hxy
  rw [embedPrefix_apply_lt hk x i j.isLt, embedPrefix_apply_lt hk y i j.isLt] at h
  exact h

/-- Indicator vector with `1` on the first `k` coordinates and `0` elsewhere. -/
def prefixOnesVec (n k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i.val < k then 1 else 0)

theorem prefixOnesVec_apply (n k : ℕ) (i : Fin n) :
    prefixOnesVec n k i = if i.val < k then 1 else 0 := by
  rfl

theorem norm_prefixOnesVec {n k : ℕ} (hk : k ≤ n) :
    ‖prefixOnesVec n k‖ = Real.sqrt k := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  have hsum :
      ∑ i : Fin n, ‖prefixOnesVec n k i‖ ^ 2 =
        ((Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < k <;> simp [prefixOnesVec_apply, hi]
  rw [hsum]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
    calc
      (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card
          = (Finset.univ : Finset (Fin k)).card := by
            refine Finset.card_bij
              (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
            · intro j _
              exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], rfl⟩
      _ = k := Finset.card_fin k
  rw [hcard]

/-! ### Symmetric Norms (`main.tex:227-229`) -/

/-- A **symmetric norm** on `ℝⁿ` (`main.tex:227-229`): a norm on `EuclideanSpace ℝ (Fin n)` that is
invariant under coordinate permutations and coordinatewise absolute values. -/
@[ext]
structure SymmetricNorm (n : ℕ) where
  /-- The underlying seminorm on `EuclideanSpace ℝ (Fin n)`. -/
  toSeminorm : Seminorm ℝ (EuclideanSpace ℝ (Fin n))
  /-- Positive definiteness: only the zero vector has norm zero. -/
  eq_zero_of_apply_eq_zero : ∀ x, toSeminorm x = 0 → x = 0
  /-- Invariance under coordinate permutations. -/
  map_perm : ∀ (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
    toSeminorm (permVec σ x) = toSeminorm x
  /-- Invariance under coordinatewise absolute value. -/
  map_abs : ∀ x : EuclideanSpace ℝ (Fin n), toSeminorm (absVec x) = toSeminorm x

instance (n : ℕ) : FunLike (SymmetricNorm n) (EuclideanSpace ℝ (Fin n)) ℝ where
  coe ℓ := ℓ.toSeminorm
  coe_injective ℓ₁ ℓ₂ h := by
    cases ℓ₁
    cases ℓ₂
    congr 1
    exact DFunLike.coe_injective h

namespace SymmetricNorm

variable {n : ℕ} (ℓ : SymmetricNorm n)

@[simp]
theorem map_zero : ℓ 0 = 0 :=
  _root_.map_zero ℓ.toSeminorm

theorem map_add_le (x y : EuclideanSpace ℝ (Fin n)) : ℓ (x + y) ≤ ℓ x + ℓ y :=
  map_add_le_add ℓ.toSeminorm x y

theorem map_smul_eq_mul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℓ (c • x) = |c| * ℓ x :=
  ℓ.toSeminorm.smul' c x

@[simp]
theorem map_neg_eq (x : EuclideanSpace ℝ (Fin n)) : ℓ (-x) = ℓ x :=
  map_neg_eq_map ℓ.toSeminorm x

theorem apply_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ℓ x := by
  have h0 : ℓ (x + -x) ≤ ℓ x + ℓ (-x) := ℓ.map_add_le x (-x)
  rw [add_neg_cancel, ℓ.map_zero, ℓ.map_neg_eq] at h0
  linarith

theorem apply_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < ℓ x :=
  lt_of_le_of_ne (ℓ.apply_nonneg x) fun h ↦ hx (ℓ.eq_zero_of_apply_eq_zero x h.symm)

theorem apply_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} : ℓ x = 0 ↔ x = 0 :=
  ⟨ℓ.eq_zero_of_apply_eq_zero x, fun h ↦ by simp [h]⟩

theorem abs_sub_le (x y : EuclideanSpace ℝ (Fin n)) : |ℓ x - ℓ y| ≤ ℓ (x - y) :=
  abs_sub_map_le_sub ℓ.toSeminorm x y

@[fun_prop]
theorem continuous : Continuous ℓ :=
  ℓ.toSeminorm.continuous_of_finiteDimensional

theorem map_perm' (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ℓ (permVec σ x) = ℓ x :=
  ℓ.map_perm σ x

theorem map_abs' (x : EuclideanSpace ℝ (Fin n)) : ℓ (absVec x) = ℓ x :=
  ℓ.map_abs x

/-- Subadditivity over finite sums. -/
theorem map_sum_le {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n)) :
    ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ℓ.map_add_le _ _).trans (add_le_add_right ih _)

/-- Invariance of a symmetric norm under arbitrary coordinatewise sign flips `|s i| = 1`. -/
theorem map_signVec {s : Fin n → ℝ} (hs : ∀ i, |s i| = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ℓ (signVec s x) = ℓ x := by
  rw [← ℓ.map_abs' (signVec s x), ← ℓ.map_abs' x]
  congr 1
  ext i
  simp [absVec_apply, signVec_apply, abs_mul, hs i]

private theorem map_single_coord_scale_le (x : EuclideanSpace ℝ (Fin n)) (i₀ : Fin n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ℓ (WithLp.toLp 2 (fun i ↦ if i = i₀ then t * x i else x i)) ≤ ℓ x := by
  let s : Fin n → ℝ := fun i ↦ if i = i₀ then -1 else 1
  have hs : ∀ i, |s i| = 1 := by
    intro i
    by_cases h : i = i₀ <;> simp [s, h]
  have hcomb :
      WithLp.toLp 2 (fun i ↦ if i = i₀ then t * x i else x i) =
        ((1 + t) / 2) • x + ((1 - t) / 2) • signVec s x := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, signVec_apply, s]
    by_cases h : i = i₀ <;> simp [h] <;> ring
  rw [hcomb]
  calc
    ℓ (((1 + t) / 2) • x + ((1 - t) / 2) • signVec s x)
        ≤ ℓ (((1 + t) / 2) • x) + ℓ (((1 - t) / 2) • signVec s x) := ℓ.map_add_le _ _
    _ = |(1 + t) / 2| * ℓ x + |(1 - t) / 2| * ℓ (signVec s x) := by
          rw [ℓ.map_smul_eq_mul, ℓ.map_smul_eq_mul]
    _ = ((1 + t) / 2) * ℓ x + ((1 - t) / 2) * ℓ x := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), ℓ.map_signVec hs]
    _ = ℓ x := by ring

/-- **Coordinatewise monotonicity** of symmetric norms: if `|x i| ≤ |y i|` for every coordinate
`i`, then `ℓ x ≤ ℓ y`. -/
theorem le_of_abs_le {x y : EuclideanSpace ℝ (Fin n)} (h : ∀ i, |x i| ≤ |y i|) :
    ℓ x ≤ ℓ y := by
  classical
  rw [← ℓ.map_abs' x, ← ℓ.map_abs' y]
  let t : Fin n → ℝ := fun i ↦ if |y i| = 0 then 0 else |x i| / |y i|
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ by
    dsimp [t]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  have ht1 : ∀ i, t i ≤ 1 := fun i ↦ by
    dsimp [t]
    split_ifs with hy
    · exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy))).mpr (h i)
  have hstep : ∀ S : Finset (Fin n),
      ℓ (WithLp.toLp 2 (fun i ↦ if i ∈ S then t i * |y i| else |y i|)) ≤ ℓ (absVec y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have heq : WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ (∅ : Finset (Fin n)) then t i * |y i|
          else |y i|) = absVec y := by
        ext i; simp [absVec_apply]
      rw [heq]
    | @insert a S ha ih =>
      let z : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun i ↦ if i ∈ S then t i * |y i| else |y i|)
      have heq :
          WithLp.toLp 2 (fun i ↦ if i ∈ insert a S then t i * |y i| else |y i|) =
            WithLp.toLp 2 (fun i ↦ if i = a then t a * z i else z i) := by
        ext i
        by_cases hia : i = a
        · subst hia
          simp [z, ha]
        · simp [z, hia]
      rw [heq]
      exact (ℓ.map_single_coord_scale_le z a (ht0 a) (ht1 a)).trans ih
  have huniv :
      WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ (Finset.univ : Finset (Fin n)) then t i * |y i|
          else |y i|) = absVec x := by
    ext i
    simp only [Finset.mem_univ, ↓reduceIte, absVec_apply, t]
    by_cases hy : |y i| = 0
    · have hx : |x i| = 0 := le_antisymm ((h i).trans hy.le) (abs_nonneg _)
      simp [hy, hx]
    · simp [hy, div_mul_cancel₀ _ hy]
  have hfin := hstep Finset.univ
  rw [huniv] at hfin
  exact hfin

/-- Restrict a symmetric norm on `ℝⁿ` to `ℝᵏ` (`k ≤ n`) by zero-padding (`main.tex:749`). -/
def restrict {k : ℕ} (hk : k ≤ n) : SymmetricNorm k where
  toSeminorm := ℓ.toSeminorm.comp (embedPrefix hk)
  eq_zero_of_apply_eq_zero x hx := by
    have h0 := ℓ.eq_zero_of_apply_eq_zero (embedPrefix hk x) hx
    exact embedPrefix_injective hk (by simpa using h0)
  map_perm σ x := by
    classical
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ if h : i.val < k then
            ⟨(σ ⟨i.val, h⟩).val, lt_of_lt_of_le (σ ⟨i.val, h⟩).isLt hk⟩
          else i
        invFun := fun i ↦ if h : i.val < k then
            ⟨(σ.symm ⟨i.val, h⟩).val, lt_of_lt_of_le (σ.symm ⟨i.val, h⟩).isLt hk⟩
          else i
        left_inv := fun i ↦ by
          by_cases h : i.val < k
          · simp [h, (σ ⟨i.val, h⟩).isLt]
          · simp [h]
        right_inv := fun i ↦ by
          by_cases h : i.val < k
          · simp [h, (σ.symm ⟨i.val, h⟩).isLt]
          · simp [h] }
    have hvec : embedPrefix hk (permVec σ x) = permVec τ (embedPrefix hk x) := by
      ext i
      by_cases h : i.val < k
      · simp [embedPrefix_apply, permVec_apply, τ, h, (σ ⟨i.val, h⟩).isLt]
      · simp [embedPrefix_apply, permVec_apply, τ, h]
    change ℓ (embedPrefix hk (permVec σ x)) = ℓ (embedPrefix hk x)
    rw [hvec, ℓ.map_perm']
  map_abs x := by
    have hvec : embedPrefix hk (absVec x) = absVec (embedPrefix hk x) := by
      ext i
      by_cases h : i.val < k <;> simp [embedPrefix_apply, absVec_apply, h]
    change ℓ (embedPrefix hk (absVec x)) = ℓ (embedPrefix hk x)
    rw [hvec, ℓ.map_abs']

theorem restrict_apply {k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin k)) :
    ℓ.restrict hk x = ℓ (embedPrefix hk x) := by
  rfl

/-- Average of a finite family of permutations of a vector has norm at most the original norm. -/
theorem map_avg_perm_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (σ : ι → Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ℓ (((s.card : ℝ)⁻¹) • ∑ r ∈ s, permVec (σ r) x) ≤ ℓ x := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [ℓ.map_smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hcard.le)]
  have hsum : ℓ (∑ r ∈ s, permVec (σ r) x) ≤ ∑ r ∈ s, ℓ (permVec (σ r) x) :=
    ℓ.map_sum_le s _
  calc
    (s.card : ℝ)⁻¹ * ℓ (∑ r ∈ s, permVec (σ r) x)
        ≤ (s.card : ℝ)⁻¹ * ∑ r ∈ s, ℓ (permVec (σ r) x) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
    _ = (s.card : ℝ)⁻¹ * ∑ _r ∈ s, ℓ x := by
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ ℓ.map_perm' (σ r) x
    _ = (s.card : ℝ)⁻¹ * (s.card * ℓ x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ℓ x := by field_simp [hcard.ne']

/-- **Averaging bound**: `((∑ i, |x i|) / n) * ℓ(1) ≤ ℓ x` for every `x ∈ ℝⁿ` (`n ≥ 1`). -/
theorem sum_div_card_mul_ones_le (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ((∑ i : Fin n, |x i|) / (n : ℝ)) * ℓ (prefixOnesVec n n) ≤ ℓ x := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  let y : EuclideanSpace ℝ (Fin n) := absVec x
  have havg :
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin n), permVec σ y =
        ((∑ i : Fin n, |x i|) / (n : ℝ)) • prefixOnesVec n n := by
    ext i
    have hsum_i :
        (∑ σ : Equiv.Perm (Fin n), permVec σ y) i =
          ∑ σ : Equiv.Perm (Fin n), |x (σ i)| := by
      have h1 : (∑ σ : Equiv.Perm (Fin n), permVec σ y).ofLp =
          ∑ σ : Equiv.Perm (Fin n), (permVec σ y).ofLp := by
        exact map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) _ _
      have h2 : (∑ σ : Equiv.Perm (Fin n), permVec σ y) i =
          (∑ σ : Equiv.Perm (Fin n), (permVec σ y).ofLp) i := congrFun h1 i
      rw [h2, Finset.sum_apply]
      rfl
    simp only [PiLp.smul_apply, smul_eq_mul, prefixOnesVec_apply, i.isLt, ↓reduceIte, mul_one]
    rw [hsum_i]
    have hperm_sum :
        ∑ σ : Equiv.Perm (Fin n), |x (σ i)| =
          (Nat.factorial (n - 1) : ℝ) * ∑ j : Fin n, |x j| := by
      have hgroup :
          ∑ σ : Equiv.Perm (Fin n), |x (σ i)| =
            ∑ j : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
              |x (σ i)| := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) ↦ σ i)
          (fun _ _ ↦ Finset.mem_univ _)]
      rw [hgroup, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconst :
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j), |x (σ i)| =
            ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)).card : ℝ) * |x j| := by
        rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      congr 1
      have hcard_eq :
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)).card =
            Nat.factorial (n - 1) := by
        let τ₀ : Equiv.Perm (Fin n) := Equiv.swap i j
        have h1 :
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)).card =
              (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = i)).card := by
          refine Finset.card_bij (fun σ _ ↦ τ₀ * σ) ?_ ?_ ?_
          · intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
            simp [τ₀, Equiv.Perm.mul_apply, hσ]
          · intro σ₁ _ σ₂ _ h
            exact mul_left_cancel h
          · intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            refine ⟨τ₀ * σ, ?_, by simp [← mul_assoc, τ₀]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp [τ₀, Equiv.Perm.mul_apply, hσ]
        have h2 :
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = i)).card =
              Fintype.card (Equiv.Perm {k : Fin n // k ≠ i}) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun σ hσ ↦ Equiv.Perm.subtypePerm σ (fun k ↦ by
              have hfix : σ i = i := (Finset.mem_filter.mp hσ).2
              constructor
              · intro hk heq
                exact hk (by rw [heq, hfix])
              · intro hk heq
                exact hk (σ.injective (heq.trans hfix.symm)))) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro σ₁ hσ₁ σ₂ hσ₂ h
            ext k
            by_cases hk : k = i
            · rw [hk, (Finset.mem_filter.mp hσ₁).2, (Finset.mem_filter.mp hσ₂).2]
            · have hk' := congrArg (fun e : Equiv.Perm {k : Fin n // k ≠ i} ↦ (e ⟨k, hk⟩).val) h
              exact congrArg Fin.val hk'
          · intro e _
            refine ⟨Equiv.Perm.ofSubtype e, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Equiv.Perm.ofSubtype_apply_of_not_mem e (by simp)
            · ext ⟨k, hk⟩
              have h := Equiv.Perm.ofSubtype_apply_coe e ⟨k, hk⟩
              exact congrArg Fin.val h
        rw [h1, h2, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique]
      exact_mod_cast hcard_eq
    rw [hperm_sum, Fintype.card_perm, Fintype.card_fin]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfac : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
      have hnat : Nat.factorial n = n * Nat.factorial (n - 1) := by
        cases n with
        | zero => omega
        | succ m => exact Nat.factorial_succ m
      exact_mod_cast hnat
    have hfac_pos : (0 : ℝ) < (Nat.factorial (n - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hfac]
    field_simp [hn_pos.ne', hfac_pos.ne']
  have hle := ℓ.map_avg_perm_le Finset.univ hne (fun σ ↦ σ) y
  rw [Finset.card_univ, havg, ℓ.map_smul_eq_mul] at hle
  have hnn : 0 ≤ (∑ i : Fin n, |x i|) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg hnn, ℓ.map_abs'] at hle
  exact hle

/-- Lower bound `c * ‖x‖ ≤ ℓ x` on the Euclidean norm via compactness of `S^{n-1}`. -/
theorem exists_pos_mul_norm_le :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ≤ ℓ x := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hn1⟩ 1, by simp⟩
    obtain ⟨u, hu, hmin⟩ := hcomp.exists_isMinOn hne ℓ.continuous.continuousOn
    have hu0 : u ≠ 0 := by
      intro h0
      have hnorm := mem_sphere_zero_iff_norm.mp hu
      simp [h0] at hnorm
    refine ⟨ℓ u, ℓ.apply_pos_of_ne_zero hu0, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hv : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hle : ℓ u ≤ ℓ (‖x‖⁻¹ • x) := hmin hv
      rw [ℓ.map_smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), le_inv_mul_iff₀ hpos,
        mul_comm] at hle
      exact hle

end SymmetricNorm

/-! ### `L_p` Norms and `L_0` (`main.tex:357-360`) -/

/-- The `L_p` norm `(∑ i, |x i| ^ p) ^ (1 / p)` for `p > 0` (`main.tex:357-360`). -/
noncomputable def lpVecNorm {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, |x i| ^ p) ^ (1 / p)

theorem lpVecNorm_eq {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpVecNorm p x = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) := by
  rfl

/-- The `L_0` "norm" (support cardinality) `|{i ∈ [n] : x i ≠ 0}|` (`main.tex:359`). -/
noncomputable def l0VecNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card

theorem lpVecNorm_nonneg {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lpVecNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

theorem lpVecNorm_two {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lpVecNorm 2 x = ‖x‖ := by
  rw [lpVecNorm, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs]
  exact Real.rpow_two |x i|

theorem lpVecNorm_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lpVecNorm 1 x = ∑ i : Fin n, |x i| := by
  simp [lpVecNorm]

theorem lpVecNorm_eq_zero_iff {n : ℕ} {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin n)} :
    lpVecNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsum_nn : 0 ≤ ∑ i : Fin n, |x i| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsum0 : ∑ i : Fin n, |x i| ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∑ i : Fin n, |x i| ^ p := lt_of_le_of_ne hsum_nn (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos (1 / p)) h
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hsum0 i (Finset.mem_univ i)
    have habs : |x i| = 0 := by
      by_contra hne
      exact ne_of_gt (Real.rpow_pos_of_pos (abs_pos.mpr (abs_ne_zero.mp hne)) p) hi
    exact abs_eq_zero.mp habs
  · rintro rfl
    simp [lpVecNorm, Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

/-- The `L_p` symmetric norm on `ℝⁿ` for `p ≥ 1` (`main.tex:357-360`). -/
noncomputable def lpSymmetricNorm (n : ℕ) {p : ℝ} (hp : 1 ≤ p) : SymmetricNorm n where
  toSeminorm :=
    { toFun := lpVecNorm p
      map_zero' := (lpVecNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hp)).mpr rfl
      add_le' := fun x y ↦ Real.Lp_add_le (s := Finset.univ) (f := fun i ↦ x i)
        (g := fun i ↦ y i) hp
      neg' := fun x ↦ by
        simp only [lpVecNorm, PiLp.neg_apply, abs_neg]
      smul' := fun c x ↦ by
        have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
        simp only [lpVecNorm, PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
        have hmul :
            ∑ i : Fin n, (|c| * |x i|) ^ p = |c| ^ p * ∑ i : Fin n, |x i| ^ p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
        rw [hmul, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] }
  eq_zero_of_apply_eq_zero x hx :=
    (lpVecNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hp)).mp hx
  map_perm σ x := by
    change lpVecNorm p (permVec σ x) = lpVecNorm p x
    simp only [lpVecNorm, permVec_apply]
    congr 1
    exact Equiv.sum_comp σ (fun i ↦ |x i| ^ p)
  map_abs x := by
    change lpVecNorm p (absVec x) = lpVecNorm p x
    simp [lpVecNorm, absVec_apply]

theorem lpSymmetricNorm_apply (n : ℕ) {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin n)) :
    lpSymmetricNorm n hp x = lpVecNorm p x := by
  rfl

/-! ### Top-`k` Norm (`main.tex:848-850`) -/

/-- The top-`k` norm of `x ∈ ℝⁿ`: the maximum sum of `|x i|` over subsets of size at most `k`,
equivalently the sum of the `min k n` largest coordinates of `|x|` (`main.tex:848-850`). -/
noncomputable def topKNormFun {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Finset.univ.powerset.filter (fun s : Finset (Fin n) ↦ s.card ≤ k)).image
    (fun s ↦ ∑ i ∈ s, |x i|)).sup'
    (by
      refine Finset.Nonempty.image ?_ _
      exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        Nat.zero_le _⟩⟩) id

theorem sum_le_topKNormFun {n : ℕ} {k : ℕ} {s : Finset (Fin n)} (hs : s.card ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i ∈ s, |x i| ≤ topKNormFun k x := by
  refine Finset.le_sup' id ?_
  exact Finset.mem_image.mpr
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hs⟩, rfl⟩

theorem topKNormFun_le_iff {n : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    topKNormFun k x ≤ c ↔ ∀ s : Finset (Fin n), s.card ≤ k → ∑ i ∈ s, |x i| ≤ c := by
  constructor
  · intro h s hs
    exact (sum_le_topKNormFun hs x).trans h
  · intro h
    refine Finset.sup'_le _ _ ?_
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
    exact h s (Finset.mem_filter.mp hs).2

theorem topKNormFun_nonneg {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ topKNormFun k x := by
  simpa using sum_le_topKNormFun (s := (∅ : Finset (Fin n))) (Nat.zero_le k) x

/-- The top-`k` symmetric norm on `ℝⁿ` for `k ≥ 1` (`main.tex:848-850`). -/
noncomputable def topKSymmetricNorm (n k : ℕ) (hk : 1 ≤ k) : SymmetricNorm n where
  toSeminorm :=
    { toFun := topKNormFun k
      map_zero' := le_antisymm (topKNormFun_le_iff.mpr fun s _ ↦ by simp) (topKNormFun_nonneg k 0)
      add_le' := fun x y ↦ topKNormFun_le_iff.mpr fun s hs ↦ by
        calc
          ∑ i ∈ s, |x i + y i| ≤ ∑ i ∈ s, (|x i| + |y i|) :=
            Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
          _ = (∑ i ∈ s, |x i|) + ∑ i ∈ s, |y i| := Finset.sum_add_distrib
          _ ≤ topKNormFun k x + topKNormFun k y :=
            add_le_add (sum_le_topKNormFun hs x) (sum_le_topKNormFun hs y)
      neg' := fun x ↦ by
        refine le_antisymm ?_ ?_
        · refine topKNormFun_le_iff.mpr fun s hs ↦ ?_
          simpa [PiLp.neg_apply, abs_neg] using sum_le_topKNormFun hs x
        · refine topKNormFun_le_iff.mpr fun s hs ↦ ?_
          simpa [PiLp.neg_apply, abs_neg] using sum_le_topKNormFun hs (-x)
      smul' := fun c x ↦ by
        refine le_antisymm ?_ ?_
        · refine topKNormFun_le_iff.mpr fun s hs ↦ ?_
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_topKNormFun hs x) (abs_nonneg _)
        · by_cases hc : c = 0
          · simp [hc, topKNormFun_nonneg]
          · have hpos : 0 < |c| := abs_pos.mpr hc
            rw [Real.norm_eq_abs, ← le_div_iff₀' hpos]
            refine topKNormFun_le_iff.mpr fun s hs ↦ ?_
            rw [le_div_iff₀' hpos]
            have hle := sum_le_topKNormFun hs (c • x)
            simpa [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum] using hle }
  eq_zero_of_apply_eq_zero x hx := by
    ext i
    have hx' : topKNormFun k x = 0 := hx
    have hi : |x i| ≤ 0 := by
      have h1 := sum_le_topKNormFun (s := {i}) (by simpa using hk) x
      rw [Finset.sum_singleton, hx'] at h1
      exact h1
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  map_perm σ x := by
    change topKNormFun k (permVec σ x) = topKNormFun k x
    refine le_antisymm ?_ ?_
    · refine topKNormFun_le_iff.mpr fun s hs ↦ ?_
      have hsum : ∑ i ∈ s, |permVec σ x i| = ∑ j ∈ s.map σ.toEmbedding, |x j| := by
        rw [Finset.sum_map]; rfl
      rw [hsum]
      exact sum_le_topKNormFun (by simpa using hs) x
    · refine topKNormFun_le_iff.mpr fun s hs ↦ ?_
      have hsum : ∑ i ∈ s, |x i| = ∑ j ∈ s.map σ.symm.toEmbedding, |permVec σ x j| := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [permVec_apply]
      rw [hsum]
      exact sum_le_topKNormFun (by simpa using hs) (permVec σ x)
  map_abs x := by
    change topKNormFun k (absVec x) = topKNormFun k x
    refine le_antisymm ?_ ?_
    · refine topKNormFun_le_iff.mpr fun s hs ↦ ?_
      simpa [absVec_apply] using sum_le_topKNormFun hs x
    · refine topKNormFun_le_iff.mpr fun s hs ↦ ?_
      simpa [absVec_apply] using sum_le_topKNormFun hs (absVec x)

theorem topKSymmetricNorm_apply (n k : ℕ) (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    topKSymmetricNorm n k hk x = topKNormFun k x := by
  rfl

/-! ### Dual Norm, `Q`-Norms, and `Q'`-Norms (`main.tex:811-814`) -/

/-- The dual norm value `ℓ*(y) = sup { ⟪x, y⟫ | ℓ(x) ≤ 1 }`. -/
noncomputable def dualNormFun {n : ℕ} (ℓ : SymmetricNorm n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ℓ x ≤ 1 ∧ r = ⟪x, y⟫}

theorem dualNormFun_bddAbove {n : ℕ} (ℓ : SymmetricNorm n) (y : EuclideanSpace ℝ (Fin n)) :
    BddAbove {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ℓ x ≤ 1 ∧ r = ⟪x, y⟫} := by
  obtain ⟨c, hc, hle⟩ := ℓ.exists_pos_mul_norm_le
  refine ⟨c⁻¹ * ‖y‖, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  calc
    ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    _ ≤ c⁻¹ * ‖y‖ := by
      gcongr
      have h1 : c * ‖x‖ ≤ 1 := (hle x).trans hx
      have h2 : ‖x‖ ≤ 1 / c := (le_div_iff₀' hc).mpr h1
      simpa [one_div] using h2

theorem inner_le_dualNormFun {n : ℕ} (ℓ : SymmetricNorm n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ℓ x ≤ 1) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ ≤ dualNormFun ℓ y :=
  le_csSup (dualNormFun_bddAbove ℓ y) ⟨x, hx, rfl⟩

theorem dualNormFun_nonneg {n : ℕ} (ℓ : SymmetricNorm n) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dualNormFun ℓ y := by
  simpa using inner_le_dualNormFun ℓ (x := 0) (by simp) y

theorem inner_le_mul_dualNormFun {n : ℕ} (ℓ : SymmetricNorm n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ ≤ ℓ x * dualNormFun ℓ y := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ℓ x := ℓ.apply_pos_of_ne_zero hx
    have hunit : ℓ ((ℓ x)⁻¹ • x) ≤ 1 := by
      rw [ℓ.map_smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := inner_le_dualNormFun ℓ hunit y
    rw [inner_smul_left, RCLike.conj_to_real, inv_mul_le_iff₀ hpos] at hle
    exact hle

/-- The dual symmetric norm `ℓ*` of a symmetric norm `ℓ` (`main.tex:813`). -/
noncomputable def dualSymmetricNorm {n : ℕ} (ℓ : SymmetricNorm n) : SymmetricNorm n where
  toSeminorm :=
    { toFun := dualNormFun ℓ
      map_zero' := le_antisymm
        (csSup_le ⟨0, 0, by simp, by simp⟩ (by rintro _ ⟨x, -, rfl⟩; simp))
        (dualNormFun_nonneg ℓ 0)
      add_le' := fun y₁ y₂ ↦ csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ by
        rcases hr with ⟨x, hx, rfl⟩
        rw [inner_add_right]
        exact add_le_add (inner_le_dualNormFun ℓ hx y₁) (inner_le_dualNormFun ℓ hx y₂)
      neg' := fun y ↦ by
        refine le_antisymm ?_ ?_
        · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
          rcases hr with ⟨x, hx, rfl⟩
          have hx' : ℓ (-x) ≤ 1 := by rwa [ℓ.map_neg_eq]
          simpa [inner_neg_right, inner_neg_left] using inner_le_dualNormFun ℓ hx' y
        · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
          rcases hr with ⟨x, hx, rfl⟩
          have hx' : ℓ (-x) ≤ 1 := by rwa [ℓ.map_neg_eq]
          simpa [inner_neg_right, inner_neg_left] using inner_le_dualNormFun ℓ hx' (-y)
      smul' := fun c y ↦ by
        refine le_antisymm ?_ ?_
        · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
          rcases hr with ⟨x, hx, rfl⟩
          rw [inner_smul_right, Real.norm_eq_abs]
          by_cases hc : 0 ≤ c
          · rw [abs_of_nonneg hc]
            exact mul_le_mul_of_nonneg_left (inner_le_dualNormFun ℓ hx y) hc
          · push Not at hc
            rw [abs_of_neg hc]
            have hneg : ℓ (-x) ≤ 1 := by rwa [ℓ.map_neg_eq]
            have hle := inner_le_dualNormFun ℓ hneg y
            rw [inner_neg_left] at hle
            nlinarith
        · by_cases hc : c = 0
          · simp [hc, dualNormFun_nonneg]
          · have hpos : 0 < |c| := abs_pos.mpr hc
            rw [Real.norm_eq_abs, ← le_div_iff₀' hpos]
            refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
            rcases hr with ⟨x, hx, rfl⟩
            rw [le_div_iff₀' hpos]
            by_cases hc0 : 0 ≤ c
            · rw [abs_of_nonneg hc0]
              simpa [inner_smul_right] using inner_le_dualNormFun ℓ hx (c • y)
            · push Not at hc0
              rw [abs_of_neg hc0]
              have hneg : ℓ (-x) ≤ 1 := by rwa [ℓ.map_neg_eq]
              have hle := inner_le_dualNormFun ℓ hneg (c • y)
              rw [inner_neg_left, inner_smul_right] at hle
              linarith }
  eq_zero_of_apply_eq_zero y hy := by
    by_contra hy0
    have hpos : 0 < ℓ y := ℓ.apply_pos_of_ne_zero hy0
    have hunit : ℓ ((ℓ y)⁻¹ • y) ≤ 1 := by
      rw [ℓ.map_smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := inner_le_dualNormFun ℓ hunit y
    have hy' : dualNormFun ℓ y = 0 := hy
    rw [hy', inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hle
    have hsq : 0 < (ℓ y)⁻¹ * ‖y‖ ^ 2 :=
      mul_pos (inv_pos.mpr hpos) (sq_pos_of_pos (norm_pos_iff.mpr hy0))
    linarith
  map_perm σ y := by
    change dualNormFun ℓ (permVec σ y) = dualNormFun ℓ y
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
      rcases hr with ⟨x, hx, rfl⟩
      have hx' : ℓ (permVec σ.symm x) ≤ 1 := by rwa [ℓ.map_perm']
      have hinner : ⟪x, permVec σ y⟫ = ⟪permVec σ.symm x, y⟫ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, permVec_apply]
        have hbij := Equiv.sum_comp σ (fun i ↦ y i * x (σ.symm i))
        simpa [Equiv.symm_apply_apply] using hbij
      rw [hinner]
      exact inner_le_dualNormFun ℓ hx' y
    · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
      rcases hr with ⟨x, hx, rfl⟩
      have hx' : ℓ (permVec σ x) ≤ 1 := by rwa [ℓ.map_perm']
      have hinner : ⟪x, y⟫ = ⟪permVec σ x, permVec σ y⟫ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, permVec_apply]
        exact (Equiv.sum_comp σ (fun i ↦ y i * x i)).symm
      rw [hinner]
      exact inner_le_dualNormFun ℓ hx' (permVec σ y)
  map_abs y := by
    change dualNormFun ℓ (absVec y) = dualNormFun ℓ y
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
      rcases hr with ⟨x, hx, rfl⟩
      let s : Fin n → ℝ := fun i ↦ if 0 ≤ y i then 1 else -1
      have hs : ∀ i, |s i| = 1 := fun i ↦ by dsimp [s]; split_ifs <;> simp
      have hx' : ℓ (signVec s (absVec x)) ≤ 1 := by
        rwa [ℓ.map_signVec hs, ℓ.map_abs']
      have hle : ⟪x, absVec y⟫ ≤ ⟪signVec s (absVec x), y⟫ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, absVec_apply,
          signVec_apply]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp [s]
        split_ifs with hy
        · rw [abs_of_nonneg hy, one_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) hy
        · push Not at hy
          rw [abs_of_neg hy]
          have h1 : (-y i) * x i ≤ (-y i) * |x i| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
          linarith
      exact hle.trans (inner_le_dualNormFun ℓ hx' y)
    · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
      rcases hr with ⟨x, hx, rfl⟩
      have hx' : ℓ (absVec x) ≤ 1 := by rwa [ℓ.map_abs']
      have hle : ⟪x, y⟫ ≤ ⟪absVec x, absVec y⟫ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, absVec_apply]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← abs_mul]
        exact le_abs_self _
      exact hle.trans (inner_le_dualNormFun ℓ hx' (absVec y))

theorem dualSymmetricNorm_apply {n : ℕ} (ℓ : SymmetricNorm n) (y : EuclideanSpace ℝ (Fin n)) :
    dualSymmetricNorm ℓ y = dualNormFun ℓ y := by
  rfl

theorem dualSymmetricNorm_le_iff {n : ℕ} {ℓ : SymmetricNorm n}
    {y : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    dualSymmetricNorm ℓ y ≤ c ↔ ∀ x : EuclideanSpace ℝ (Fin n), ℓ x ≤ 1 → ⟪x, y⟫ ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_dualNormFun ℓ hx y).trans h
  · intro h
    rw [dualSymmetricNorm_apply, dualNormFun]
    refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    exact h x hx

/-- Bipolar identity: `(ℓ*)* = ℓ` for every symmetric norm `ℓ` on `ℝⁿ`. -/
theorem dualSymmetricNorm_dualSymmetricNorm {n : ℕ} (ℓ : SymmetricNorm n) :
    dualSymmetricNorm (dualSymmetricNorm ℓ) = ℓ := by
  ext x
  change dualNormFun (dualSymmetricNorm ℓ) x = ℓ x
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
    rcases hr with ⟨y, hy, rfl⟩
    rw [real_inner_comm]
    calc
      ⟪x, y⟫ ≤ ℓ x * dualSymmetricNorm ℓ y := inner_le_mul_dualNormFun ℓ x y
      _ ≤ ℓ x * 1 := mul_le_mul_of_nonneg_left hy (ℓ.apply_nonneg x)
      _ = ℓ x := mul_one _
  · by_cases hx : x = 0
    · simp [hx, dualNormFun_nonneg]
    · let f : EuclideanSpace ℝ (Fin n) →ₗ.[ℝ] ℝ :=
        { domain := Submodule.span ℝ {x}
          toFun :=
            { toFun := fun v ↦ (⟪(v : EuclideanSpace ℝ (Fin n)), x⟫ / ‖x‖ ^ 2) * ℓ x
              map_add' := fun u v ↦ by
                simp only [Submodule.coe_add, inner_add_left, add_div, add_mul]
              map_smul' := fun c v ↦ by
                simp only [Submodule.coe_smul, inner_smul_left, RCLike.conj_to_real,
                  RingHom.id_apply, smul_eq_mul]
                ring } }
      have hf_le : ∀ v : f.domain, f v ≤ ℓ (v : EuclideanSpace ℝ (Fin n)) := by
        intro v
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.property
        have hcoe : (v : EuclideanSpace ℝ (Fin n)) = c • x := hc.symm
        have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        change (⟪(v : EuclideanSpace ℝ (Fin n)), x⟫ / ‖x‖ ^ 2) * ℓ x ≤
          ℓ (v : EuclideanSpace ℝ (Fin n))
        rw [hcoe, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          mul_div_cancel_right₀ _ hpos.ne', ℓ.map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (le_abs_self c) (ℓ.apply_nonneg x)
      obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f ℓ
        (fun c hc v ↦ by rw [ℓ.map_smul_eq_mul, abs_of_pos hc])
        (fun u v ↦ ℓ.map_add_le u v) hf_le
      let y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun i ↦ g (EuclideanSpace.single i 1))
      have hgy : ∀ v : EuclideanSpace ℝ (Fin n), g v = ⟪v, y⟫ := by
        intro v
        have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
          ext j
          have hsum_j :
              (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) j =
                ∑ i : Fin n, (v i • EuclideanSpace.single i (1 : ℝ)) j := by
            have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
              (fun i : Fin n ↦ v i • EuclideanSpace.single i (1 : ℝ)) Finset.univ
            have h2 := congrFun h1 j
            exact h2.trans (Finset.sum_apply j Finset.univ _)
          rw [hsum_j]
          simp [PiLp.smul_apply, EuclideanSpace.single]
        conv_lhs => rw [hv]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, y]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hy_dual : dualSymmetricNorm ℓ y ≤ 1 := by
        refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
        rcases hr with ⟨v, hv, rfl⟩
        rw [← hgy v]
        exact (hg_le v).trans hv
      have hge := inner_le_dualNormFun (dualSymmetricNorm ℓ) hy_dual x
      have hgx : g x = ℓ x := by
        have hxmem : x ∈ f.domain := Submodule.subset_span (Set.mem_singleton x)
        have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        have h := hg_ext ⟨x, hxmem⟩
        change g x = (⟪x, x⟫ / ‖x‖ ^ 2) * ℓ x at h
        rw [real_inner_self_eq_norm_sq, div_self hpos.ne', one_mul] at h
        exact h
      rw [real_inner_comm, ← hgy x, hgx] at hge
      exact hge

/-- A symmetric norm `ℓ` is a **`Q`-norm** if `ℓ(x) = √(L(x²))` for some symmetric norm `L`
(`main.tex:811-812`). -/
def IsQNorm {n : ℕ} (ℓ : SymmetricNorm n) : Prop :=
  ∃ L : SymmetricNorm n, ∀ x : EuclideanSpace ℝ (Fin n), ℓ x = Real.sqrt (L (sqVec x))

theorem isQNorm_iff {n : ℕ} {ℓ : SymmetricNorm n} :
    IsQNorm ℓ ↔
      ∃ L : SymmetricNorm n, ∀ x : EuclideanSpace ℝ (Fin n), ℓ x = Real.sqrt (L (sqVec x)) := by
  rfl

/-- A symmetric norm `ℓ` is a **`Q'`-norm** if its dual norm `ℓ*` is a `Q`-norm
(`main.tex:813-814`). -/
def IsQPrimeNorm {n : ℕ} (ℓ : SymmetricNorm n) : Prop :=
  IsQNorm (dualSymmetricNorm ℓ)

theorem isQPrimeNorm_iff {n : ℕ} {ℓ : SymmetricNorm n} :
    IsQPrimeNorm ℓ ↔ IsQNorm (dualSymmetricNorm ℓ) := by
  rfl

theorem dual_restrict_eq_restrict_dual {n k : ℕ} (hk : k ≤ n) (ℓ : SymmetricNorm n) :
    dualSymmetricNorm (ℓ.restrict hk) = (dualSymmetricNorm ℓ).restrict hk := by
  ext y
  change dualNormFun (ℓ.restrict hk) y = dualNormFun ℓ (embedPrefix hk y)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
    rcases hr with ⟨x, hx, rfl⟩
    have hinner : ⟪x, y⟫ = ⟪embedPrefix hk x, embedPrefix hk y⟫ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
      have h0 :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k),
            embedPrefix hk y i * embedPrefix hk x i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hge : k ≤ i.val := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
        simp [embedPrefix_apply_ge hk _ i hge]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], rfl⟩
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        simp [embedPrefix_apply_lt hk _ i hlt]
    rw [hinner]
    exact inner_le_dualNormFun ℓ hx (embedPrefix hk y)
  · refine csSup_le ⟨0, 0, by simp, by simp⟩ fun r hr ↦ ?_
    rcases hr with ⟨x, hx, rfl⟩
    let xk : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 (fun j : Fin k ↦ x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
    have hxk_le : ℓ.restrict hk xk ≤ 1 := by
      have hdom : ∀ i : Fin n, |embedPrefix hk xk i| ≤ |x i| := by
        intro i
        by_cases hi : i.val < k
        · simp [embedPrefix_apply_lt hk xk i hi, xk]
        · simp [embedPrefix_apply_ge hk xk i (Nat.not_lt.mp hi)]
      exact (ℓ.le_of_abs_le hdom).trans hx
    have hinner : ⟪x, embedPrefix hk y⟫ = ⟪xk, y⟫ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
      have h0 :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k),
            embedPrefix hk y i * x i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hge : k ≤ i.val := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
        simp [embedPrefix_apply_ge hk _ i hge]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], rfl⟩
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        simp [embedPrefix_apply_lt hk _ i hlt, xk]
    rw [hinner]
    exact inner_le_dualNormFun (ℓ.restrict hk) hxk_le y

/-- Restriction of a `Q'`-norm to a lower-dimensional coordinate subspace is still a `Q'`-norm. -/
theorem IsQPrimeNorm.restrict {n k : ℕ} (hk : k ≤ n) {ℓ : SymmetricNorm n} (h : IsQPrimeNorm ℓ) :
    IsQPrimeNorm (ℓ.restrict hk) := by
  rcases h with ⟨L, hL⟩
  refine ⟨L.restrict hk, fun x ↦ ?_⟩
  rw [dual_restrict_eq_restrict_dual hk ℓ, SymmetricNorm.restrict_apply,
    SymmetricNorm.restrict_apply, hL (embedPrefix hk x)]
  congr 2
  ext i
  by_cases hi : i.val < k
  · simp [sqVec_apply, embedPrefix_apply_lt hk _ i hi]
  · simp [sqVec_apply, embedPrefix_apply_ge hk _ i (Nat.not_lt.mp hi)]

/-! ### Sliding Window Streams & Heavy Hitters (`main.tex:241-306`) -/

/-- The active sliding window of size `W`: the `W` most recent updates of a stream `s`
(`main.tex:245`). -/
def activeWindow {α : Type*} (W : ℕ) (s : List α) : List α :=
  s.drop (s.length - W)

theorem activeWindow_eq_drop {α : Type*} (W : ℕ) (s : List α) :
    activeWindow W s = s.drop (s.length - W) := by
  rfl

@[simp]
theorem activeWindow_zero {α : Type*} (s : List α) : activeWindow 0 s = [] := by
  simp [activeWindow]

@[simp]
theorem activeWindow_nil {α : Type*} (W : ℕ) : activeWindow W ([] : List α) = [] := by
  simp [activeWindow]

theorem activeWindow_length_le {α : Type*} (W : ℕ) (s : List α) :
    (activeWindow W s).length ≤ W := by
  simp only [activeWindow, List.length_drop]
  omega

theorem activeWindow_eq_self_of_length_le {α : Type*} {W : ℕ} {s : List α} (h : s.length ≤ W) :
    activeWindow W s = s := by
  simp [activeWindow, Nat.sub_eq_zero_of_le h]

theorem activeWindow_ne_nil {α : Type*} {W : ℕ} {s : List α} (hW : 1 ≤ W) (hs : s ≠ []) :
    activeWindow W s ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [activeWindow, List.length_drop, List.length_nil] at hlen
  have hs_pos : 1 ≤ s.length := List.length_pos_iff.mpr hs
  omega

/-- Frequency vector in `EuclideanSpace ℝ (Fin n)` induced by a stream `s : List (Fin n)`. -/
def freqVec {n : ℕ} (s : List (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ (s.count j : ℝ))

theorem freqVec_apply {n : ℕ} (s : List (Fin n)) (j : Fin n) :
    freqVec s j = (s.count j : ℝ) := by
  rfl

@[simp]
theorem freqVec_nil {n : ℕ} : freqVec ([] : List (Fin n)) = 0 := by
  ext j; simp [freqVec_apply]

theorem freqVec_nonneg {n : ℕ} (s : List (Fin n)) (j : Fin n) : 0 ≤ freqVec s j :=
  Nat.cast_nonneg _

theorem freqVec_norm_sq {n : ℕ} (s : List (Fin n)) :
    ‖freqVec s‖ ^ 2 = ∑ j : Fin n, (s.count j : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [freqVec_apply]

theorem freqVec_append {n : ℕ} (s t : List (Fin n)) :
    freqVec (s ++ t) = freqVec s + freqVec t := by
  ext j
  simp [freqVec_apply, List.count_append]

/-- Frequency vector induced by the active sliding window of size `W` (`main.tex:245`). -/
def windowFreqVec {n : ℕ} (W : ℕ) (s : List (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  freqVec (activeWindow W s)

theorem windowFreqVec_eq_freqVec {n : ℕ} (W : ℕ) (s : List (Fin n)) :
    windowFreqVec W s = freqVec (activeWindow W s) := by
  rfl

theorem windowFreqVec_ne_zero {n : ℕ} {W : ℕ} {s : List (Fin n)} (hW : 1 ≤ W) (hs : s ≠ []) :
    windowFreqVec W s ≠ 0 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (activeWindow_ne_nil hW hs)
  intro h0
  have hja := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v a) h0
  simp only [windowFreqVec, freqVec_apply, PiLp.zero_apply, Nat.cast_eq_zero] at hja
  exact (List.count_pos_iff.mpr ha).ne' hja

/-- **`ν`-approximate `η`-heavy hitters** (`main.tex:293-306`): a candidate set `H` and frequency
estimates `fHat` satisfy all three heavy-hitter guarantees with constant `C > 0`. -/
def IsApproxHeavyHitters {n : ℕ} (ν η C : ℝ) (f : EuclideanSpace ℝ (Fin n))
    (H : Finset (Fin n)) (fHat : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, η * ‖f‖ ≤ f i → i ∈ H) ∧
    (∀ i : Fin n, f i ≤ (C * η / 2) * ‖f‖ → i ∉ H) ∧
    (∀ i ∈ H, (1 - ν) * f i ≤ fHat i ∧ fHat i ≤ (1 + ν) * f i)

theorem isApproxHeavyHitters_iff {n : ℕ} {ν η C : ℝ} {f : EuclideanSpace ℝ (Fin n)}
    {H : Finset (Fin n)} {fHat : Fin n → ℝ} :
    IsApproxHeavyHitters ν η C f H fHat ↔
      (∀ i : Fin n, η * ‖f‖ ≤ f i → i ∈ H) ∧
        (∀ i : Fin n, f i ≤ (C * η / 2) * ‖f‖ → i ∉ H) ∧
        (∀ i ∈ H, (1 - ν) * f i ≤ fHat i ∧ fHat i ≤ (1 + ν) * f i) := by
  rfl

/-! ### Level Sets, Level Vectors, Important & Contributing Levels (`main.tex:919-952`) -/

/-- Level `i` of a vector `x ∈ ℝⁿ` with base `α > 1` (`main.tex:920`):
half-open intervals `B_i = {j ∈ [n] | α ^ (i - 1) ≤ |x j| < α ^ i}` (for `i ≥ 1`, empty at `0`). -/
noncomputable def levelSet {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    Finset (Fin n) := by
  classical
  exact if i = 0 then ∅
    else Finset.univ.filter fun j : Fin n ↦ α ^ (i - 1) ≤ |x j| ∧ |x j| < α ^ i

@[simp]
theorem levelSet_zero {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    levelSet α x 0 = ∅ := by
  simp [levelSet]

theorem mem_levelSet_iff {n : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)} {i : ℕ} (hi : i ≠ 0)
    {j : Fin n} :
    j ∈ levelSet α x i ↔ α ^ (i - 1) ≤ |x j| ∧ |x j| < α ^ i := by
  simp [levelSet, hi]

/-- Size `b_i = |B_i|` of level `i` (`main.tex:921`). -/
noncomputable def levelCount {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) : ℕ :=
  (levelSet α x i).card

theorem levelCount_eq {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    levelCount α x i = (levelSet α x i).card := by
  rfl

/-- Level `i` (among levels `1..K`) is **`β`-important** (`main.tex:922-923`). -/
def IsImportantLevel {n : ℕ} (α β : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) : Prop :=
  β * (∑ j ∈ Finset.Ioc i K, (levelCount α x j : ℝ)) < (levelCount α x i : ℝ) ∧
    β * (∑ j ∈ Finset.Icc 1 i, (levelCount α x j : ℝ) * α ^ (2 * j)) ≤
      (levelCount α x i : ℝ) * α ^ (2 * i)

theorem isImportantLevel_iff {n : ℕ} {α β : ℝ} {K : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : ℕ} :
    IsImportantLevel α β K x i ↔
      β * (∑ j ∈ Finset.Ioc i K, (levelCount α x j : ℝ)) < (levelCount α x i : ℝ) ∧
        β * (∑ j ∈ Finset.Icc 1 i, (levelCount α x j : ℝ) * α ^ (2 * j)) ≤
          (levelCount α x i : ℝ) * α ^ (2 * i) := by
  rfl

/-- The **level vector** `V(x)` constructed from level counts `b : ℕ → ℕ` across levels `1..K`
with base `α` (`main.tex:927-935`). -/
noncomputable def levelVectorOfCounts (n : ℕ) (α : ℝ) (K : ℕ) (b : ℕ → ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun idx : Fin n ↦
    let s := (Finset.Icc 1 K).filter (fun i ↦
      (∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧ idx.val < ∑ j ∈ Finset.Icc 1 i, b j)
    if h : s.Nonempty then α ^ (s.min' h) else 0)

theorem levelVectorOfCounts_apply (n : ℕ) (α : ℝ) (K : ℕ) (b : ℕ → ℕ) (idx : Fin n) :
    levelVectorOfCounts n α K b idx =
      let s := (Finset.Icc 1 K).filter (fun i ↦
        (∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧ idx.val < ∑ j ∈ Finset.Icc 1 i, b j)
      if h : s.Nonempty then α ^ (s.min' h) else 0 := by
  rfl

/-- The `i`-th bucket `V_i` of the level vector (`main.tex:936-943`). -/
noncomputable def levelBucketOfCounts (n : ℕ) (α : ℝ) (b : ℕ → ℕ) (i : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun idx : Fin n ↦
    if (∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧ idx.val < ∑ j ∈ Finset.Icc 1 i, b j then
      α ^ i
    else 0)

theorem levelBucketOfCounts_apply (n : ℕ) (α : ℝ) (b : ℕ → ℕ) (i : ℕ) (idx : Fin n) :
    levelBucketOfCounts n α b i idx =
      if (∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧ idx.val < ∑ j ∈ Finset.Icc 1 i, b j then
        α ^ i
      else 0 := by
  rfl

/-- The level vector `V(x)` of `x ∈ ℝⁿ` with base `α` and `K` levels (`main.tex:928`). -/
noncomputable def levelVector {n : ℕ} (α : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  levelVectorOfCounts n α K (levelCount α x)

theorem levelVector_eq {n : ℕ} (α : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    levelVector α K x = levelVectorOfCounts n α K (levelCount α x) := by
  rfl

/-- The `i`-th bucket `V_i(x)` of `V(x)` (`main.tex:936`). -/
noncomputable def levelBucket {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  levelBucketOfCounts n α (levelCount α x) i

theorem levelBucket_eq {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    levelBucket α x i = levelBucketOfCounts n α (levelCount α x) i := by
  rfl

/-- Level `i` of `x ∈ ℝⁿ` is **`β`-contributing** if `ℓ(V_i(x)) ≥ β ℓ(V(x))`
(`main.tex:950-952`). -/
def IsContributingLevel {n : ℕ} (ℓ : SymmetricNorm n) (α β : ℝ) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (i : ℕ) : Prop :=
  β * ℓ (levelVector α K x) ≤ ℓ (levelBucket α x i)

theorem isContributingLevel_iff {n : ℕ} {ℓ : SymmetricNorm n} {α β : ℝ} {K : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {i : ℕ} :
    IsContributingLevel ℓ α β K x i ↔ β * ℓ (levelVector α K x) ≤ ℓ (levelBucket α x i) := by
  rfl

end Papers.arxiv_2109_01635
