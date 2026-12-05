module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00287.CoordOracles

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Junta Access (§4.2)

Formalizes Section 4.2 (`alg:sampling`, Theorems 4.8–4.10, `main-no-comments.tex:638-697`) of Iyer,
Tal, and Whitmeyer (`arXiv:2106.00287`) under standard Lean axioms:

* `embedCoord` and `implicitJunta`: conditional expectation
  $g(x) = \mathbb{E}_y[f(y) \mid y_{j_1} = x_1, \dots, y_{j_m} = x_m]$ with exact Fourier transfer
  `fourierCoeff_implicitJunta` and fiber-average equivalence `implicitJunta_eq_fiber_expect`.
* **Algorithm 1 (`algSampling`, `main-no-comments.tex:648-664`)**, **Theorem 4.8
  (`theorem_sampling_complexity`)**, **Theorem 4.9 (`theorem_sampling_uniform`)**, and **Theorem
  4.10 (`theorem_implicit_junta_access`)**.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section ImplicitJuntaAndSampling

local instance instNeZeroMaxOneImplicit (n : ℕ) : NeZero (max 1 n) := ⟨by positivity⟩
local instance instNeZeroTwoPowImplicit (d : ℕ) : NeZero (2 ^ d) := ⟨by positivity⟩

/-- Partition of a `Finset` into its intersection and set difference with another `Finset`. -/
public theorem inter_union_sdiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    s ∩ t ∪ s \ t = s := by
  ext x
  simp only [mem_union, mem_inter, mem_sdiff]
  exact ⟨fun h ↦ h.elim And.left And.left,
    fun hxs ↦ if hxt : x ∈ t then Or.inl ⟨hxs, hxt⟩ else Or.inr ⟨hxs, hxt⟩⟩

/-! ### Coordinate Embedding and Implicit Junta Spectrum -/

/-- Embeds `x : Fin m → Bool` onto the coordinates `jFn : Fin m → ι` and fills all remaining
coordinates from `z : ι → Bool`. -/
@[expose] noncomputable def embedCoord {ι : Type*} [DecidableEq ι] {m : ℕ}
    (jFn : Fin m → ι) (x : Fin m → Bool) (z : ι → Bool) (i : ι) : Bool :=
  if h : ∃ r : Fin m, jFn r = i then x (Classical.choose h) else z i

@[simp]
theorem embedCoord_apply_jFn {ι : Type*} [DecidableEq ι] {m : ℕ}
    {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (x : Fin m → Bool) (z : ι → Bool) (r : Fin m) :
    embedCoord jFn x z (jFn r) = x r := by
  have hex : ∃ r' : Fin m, jFn r' = jFn r := ⟨r, rfl⟩
  simp only [embedCoord, dite_eq_left hex]
  exact congrArg x (hinj (Classical.choose_spec hex))

theorem embedCoord_apply_not_mem {ι : Type*} [DecidableEq ι] {m : ℕ}
    (jFn : Fin m → ι) (x : Fin m → Bool) (z : ι → Bool) {i : ι}
    (hi : i ∉ univ.image jFn) :
    embedCoord jFn x z i = z i := by
  have hno : ¬∃ r : Fin m, jFn r = i := by
    rintro ⟨r, rfl⟩
    exact hi (mem_image_of_mem jFn (mem_univ r))
  simp [embedCoord, dite_eq_right hno]

/-- Product-uniform decomposition under `embedCoord`: for injective `jFn`, independent uniform
`x : Fin m → Bool` and `z : ι → Bool` make `embedCoord jFn x z` uniform on `ι → Bool`. -/
theorem expect_expect_embedCoord {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {jFn : Fin m → ι} (hinj : Function.Injective jFn) (Φ : (ι → Bool) → ℝ) :
    (𝔼 x : Fin m → Bool, 𝔼 z : ι → Bool, Φ (embedCoord jFn x z)) = 𝔼 y : ι → Bool, Φ y := by
  set U := univ.image jFn
  have hchi_eq (S : Finset ι) :
      (𝔼 x : Fin m → Bool, 𝔼 z : ι → Bool, chi ℝ S (embedCoord jFn x z)) =
        𝔼 y : ι → Bool, chi ℝ S y := by
    set W : Finset (Fin m) := univ.filter fun r ↦ jFn r ∈ S
    have hW_img : W.image jFn = S ∩ U := by
      ext i
      simp only [W, U, mem_image, mem_filter, mem_univ, true_and, mem_inter]
      exact ⟨by rintro ⟨r, hrS, rfl⟩; exact ⟨hrS, r, rfl⟩,
        by rintro ⟨hiS, r, rfl⟩; exact ⟨r, hiS, rfl⟩⟩
    have hpt (x : Fin m → Bool) (z : ι → Bool) :
        chi ℝ S (embedCoord jFn x z) = chi ℝ W x * chi ℝ (S \ U) z := by
      conv_lhs => rw [← inter_union_sdiff S U]
      rw [chi_union disjoint_inf_sdiff, ← hW_img]
      congr 1
      · rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_image hinj.injOn]
        exact prod_congr rfl fun r _ ↦ by rw [embedCoord_apply_jFn hinj]
      · refine prod_congr rfl fun i hi ↦ ?_
        rw [embedCoord_apply_not_mem jFn x z (mem_sdiff.mp hi).2]
    simp_rw [hpt, ← mul_expect, ← expect_mul, expect_chi]
    by_cases hS : S = ∅
    · subst hS; simp [W]
    · rw [ite_eq_right hS]
      by_cases hW : W = ∅
      · rw [ite_eq_left hW, one_mul, ite_eq_right]
        intro hdiff
        apply hS
        rw [← inter_union_sdiff S U, ← hW_img, hW, image_empty, hdiff, empty_union]
      · simp [hW]
  have hexp (y : ι → Bool) : Φ y = ∑ S, fourierCoeff Φ S * chi ℝ S y :=
    (sum_fourierCoeff_mul_chi Φ y).symm
  conv_lhs =>
    arg 2; ext x; arg 2; ext z; rw [hexp (embedCoord jFn x z)]
  conv_rhs =>
    arg 2; ext y; rw [hexp y]
  simp_rw [expect_sum_comm, ← mul_expect, hchi_eq]

/-- Implicit junta $g : (\mathrm{Fin}\;m \to \mathrm{Bool}) \to [-1, 1]$ induced by `f` and
coordinate map `jFn`, defined by averaging `toRealSign f` over all outside coordinates
(`main-no-comments.tex:644,692`). -/
@[expose] noncomputable def implicitJunta {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : (ι → Bool) → Bool) (jFn : Fin m → ι) (x : Fin m → Bool) : ℝ :=
  𝔼 z : ι → Bool, toRealSign f (embedCoord jFn x z)

/-- `implicitJunta` takes values in `[-1, 1]`. -/
theorem abs_implicitJunta_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : (ι → Bool) → Bool) (jFn : Fin m → ι) (x : Fin m → Bool) :
    |implicitJunta f jFn x| ≤ 1 :=
  (abs_expect_le _ _).trans ((expect_le_expect fun _ _ ↦ (abs_toRealSign f _).le).trans (by simp))

/-- For the identity coordinate map `id : Fin m → Fin m`, `implicitJunta f id = toRealSign f`. -/
public theorem implicitJunta_id {m : ℕ} (f : (Fin m → Bool) → Bool) :
    implicitJunta f id = toRealSign f := by
  funext y
  have hid : ∀ z : Fin m → Bool, embedCoord (id : Fin m → Fin m) y z = y :=
    fun z ↦ funext fun i ↦ embedCoord_apply_jFn Function.injective_id y z i
  dsimp [implicitJunta]
  simp_rw [hid]
  exact expect_const univ_nonempty _

private theorem dictator_embedCoord_jFn {ι : Type*} [DecidableEq ι] {m : ℕ}
    {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (x : Fin m → Bool) (z : ι → Bool) (r : Fin m) :
    dictator (jFn r) (embedCoord jFn x z) = x r :=
  embedCoord_apply_jFn hinj x z r

/-- Exact Fourier correspondence: for injective `jFn`, the `W`-Fourier coefficient of
`implicitJunta f jFn` equals `fourierCoeff (toRealSign f) (W.image jFn)`. -/
theorem fourierCoeff_implicitJunta {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (W : Finset (Fin m)) :
    fourierCoeff (implicitJunta f jFn) W = fourierCoeff (toRealSign f) (W.image jFn) := by
  have hchi (x : Fin m → Bool) (z : ι → Bool) :
      chi ℝ W x = chi ℝ (W.image jFn) (embedCoord jFn x z) := by
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal, prod_image hinj.injOn]
    exact prod_congr rfl fun r _ ↦ by rw [embedCoord_apply_jFn hinj]
  change (𝔼 x : Fin m → Bool, (𝔼 z : ι → Bool, toRealSign f (embedCoord jFn x z)) * chi ℝ W x) = _
  have hpt (x : Fin m → Bool) :
      (𝔼 z : ι → Bool, toRealSign f (embedCoord jFn x z)) * chi ℝ W x =
        𝔼 z : ι → Bool,
          toRealSign f (embedCoord jFn x z) * chi ℝ (W.image jFn) (embedCoord jFn x z) := by
    rw [expect_mul]
    exact expect_congr rfl fun z _ ↦ by rw [hchi x z]
  simp_rw [hpt]
  exact expect_expect_embedCoord hinj (fun y ↦ toRealSign f y * chi ℝ (W.image jFn) y)

/-- `implicitJunta f jFn x` equals the uniform average of `toRealSign f` over the fiber
`{y : ι → Bool | ∀ r, dictator (jFn r) y = x r}` (`main-no-comments.tex:644,692`). -/
theorem implicitJunta_eq_fiber_expect {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (x : Fin m → Bool) :
    implicitJunta f jFn x =
      (univ.filter fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r).expect (toRealSign f) := by
  set Fib := univ.filter fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r
  have hkey (Φ : (ι → Bool) → ℝ) :
      (1 / (2 : ℝ) ^ m) * (𝔼 z : ι → Bool, Φ (embedCoord jFn x z)) =
        (#Fib : ℝ) / (Fintype.card (ι → Bool) : ℝ) * Fib.expect Φ := by
    let Ψ (y : ι → Bool) : ℝ := if ∀ r, dictator (jFn r) y = x r then Φ y else 0
    have hlhs : (𝔼 x' : Fin m → Bool, 𝔼 z : ι → Bool, Ψ (embedCoord jFn x' z)) =
        (1 / (2 : ℝ) ^ m) * (𝔼 z : ι → Bool, Φ (embedCoord jFn x z)) := by
      have hcond (x' : Fin m → Bool) (z : ι → Bool) :
          (∀ r, dictator (jFn r) (embedCoord jFn x' z) = x r) ↔ x' = x := by
        simp [dictator_embedCoord_jFn hinj, funext_iff]
      simp_rw [Ψ, hcond]
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      have hsum : (∑ x' : Fin m → Bool,
          𝔼 z : ι → Bool, if x' = x then Φ (embedCoord jFn x' z) else 0) =
          𝔼 z : ι → Bool, Φ (embedCoord jFn x z) := by
        rw [sum_eq_single x]
        · simp
        · intro x' _ hx'; simp [hx']
        · simp
      rw [hsum]; ring
    have hrhs : (𝔼 y : ι → Bool, Ψ y) =
        (#Fib : ℝ) / (Fintype.card (ι → Bool) : ℝ) * Fib.expect Φ := by
      have hFib_ne : Fib.Nonempty := ⟨embedCoord jFn x (fun _ ↦ false),
        mem_filter.mpr ⟨mem_univ _, dictator_embedCoord_jFn hinj x _⟩⟩
      have hFib_pos : (0 : ℝ) < #Fib := Nat.cast_pos.mpr hFib_ne.card_pos
      rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← sum_filter]
      change (∑ y ∈ Fib, Φ y) / (Fintype.card (ι → Bool) : ℝ) =
        (#Fib : ℝ) / (Fintype.card (ι → Bool) : ℝ) * ((∑ y ∈ Fib, Φ y) / (#Fib : ℝ))
      field_simp
    rw [← hlhs, ← hrhs]
    exact expect_expect_embedCoord hinj Ψ
  have h1 := hkey (fun _ ↦ 1)
  have hFib_ne : Fib.Nonempty := ⟨embedCoord jFn x (fun _ ↦ false),
    mem_filter.mpr ⟨mem_univ _, dictator_embedCoord_jFn hinj x _⟩⟩
  simp only [expect_const univ_nonempty, expect_const hFib_ne, mul_one] at h1
  have hF := hkey (toRealSign f)
  rw [← h1] at hF
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
  exact mul_left_cancel₀ hpos.ne' hF

/-- For injective `jFn` with image `U = univ.image jFn`, `𝔼 x, |implicitJunta f jFn x|` equals
`corrWithClass (toRealSign f) (juntasSub U)`. -/
theorem expect_abs_implicitJunta_eq_corrWithClass {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn) :
    (𝔼 x : Fin m → Bool, |implicitJunta f jFn x|) =
      corrWithClass (toRealSign f) (juntasSub (univ.image jFn)) := by
  set U := univ.image jFn
  set F := toRealSign f
  have hpt (x : Fin m → Bool) (z : ι → Bool) :
      implicitJunta f jFn x = projAvg U F (embedCoord jFn x z) := by
    rw [projAvg_eq_sum_fourierCoeff,
      ← sum_fourierCoeff_mul_chi (implicitJunta f jFn) x]
    have himg : univ.filter (· ⊆ U) = univ.image (fun W : Finset (Fin m) ↦ W.image jFn) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hSU
        refine ⟨univ.filter fun r ↦ jFn r ∈ S, ?_⟩
        ext i
        simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
          fun hiS ↦ by
            obtain ⟨r, _, rfl⟩ := mem_image.mp (hSU hiS)
            exact ⟨r, hiS, rfl⟩⟩
      · rintro ⟨W, rfl⟩ i hi
        obtain ⟨r, _, rfl⟩ := mem_image.mp hi
        exact mem_image_of_mem jFn (mem_univ r)
    have hinj_set : Function.Injective (fun W : Finset (Fin m) ↦ W.image jFn) :=
      fun W₁ W₂ h ↦ by
        ext r
        have := Finset.ext_iff.mp h (jFn r)
        simpa [hinj.eq_iff] using this
    rw [himg, sum_image hinj_set.injOn]
    refine sum_congr rfl fun W _ ↦ ?_
    rw [fourierCoeff_implicitJunta f hinj W, chi_eq_prod_signVal, chi_eq_prod_signVal,
      prod_image hinj.injOn]
    congr 1
    exact prod_congr rfl fun r _ ↦ congrArg signVal (embedCoord_apply_jFn hinj x z r).symm
  have hexp_z (x : Fin m → Bool) :
      |implicitJunta f jFn x| = 𝔼 z : ι → Bool, |projAvg U F (embedCoord jFn x z)| := by
    have hconst (z : ι → Bool) :
        |projAvg U F (embedCoord jFn x z)| = |implicitJunta f jFn x| := by rw [← hpt x z]
    simp_rw [hconst]
    exact (expect_const univ_nonempty _).symm
  simp_rw [hexp_z]
  rw [expect_expect_embedCoord hinj (fun y ↦ |projAvg U F y|)]
  exact (claim_maximum_correlation_junta F U).2.2.symm

/-! ### Algorithm 1 (`algSampling`) and Theorems 4.8, 4.9, 4.10 -/

/-- Query all `m` coordinate oracles on input `y : ι → Bool`. -/
def evalAllCoords {ι : Type} {m : ℕ} (y : ι → Bool) : WithCoordAlg ι m (Fin m → Bool) :=
  finMapM fun r : Fin m ↦ queryDictCoord r y

theorem evalAllCoords_spec {ι : Type} {m : ℕ} (f : (ι → Bool) → Bool)
    (jFn : Fin m → ι) (y : ι → Bool) :
    ProbOracleComp.IsQueryBounded (evalAllCoords (m := m) y) m ∧
      evalWithCoord (evalAllCoords y) f jFn = PMF.pure (fun r ↦ dictator (jFn r) y) := by
  have hq : ProbOracleComp.IsQueryBounded (evalAllCoords (m := m) y) m := by
    dsimp [evalAllCoords]
    simpa using isQueryBounded_finMapM fun r : Fin m ↦ isQueryBounded_queryDictCoord r y
  refine ⟨hq, ?_⟩
  rw [evalAllCoords, evalWithCoord_finMapM]
  simp_rw [evalWithCoord_queryDictCoord f jFn _ y]
  ext z
  simp only [Cslib.Probability.PMF.pi_apply, PMF.pure_apply, funext_iff]
  by_cases hall : ∀ r : Fin m, z r = dictator (jFn r) y
  · simp [hall]
  · push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    have hnot : ¬∀ r : Fin m, z r = dictator (jFn r) y := fun h ↦ hr₀ (h r₀)
    rw [ite_eq_right hnot]
    exact prod_eq_zero (mem_univ r₀) (by simp [hr₀])

/-- Apply coordinatewise bit flips selected by `(flips i : ℕ) < 1`. -/
@[expose] def flipBits {ι : Type*} {q : ℕ} (y : ι → Bool) (flips : ι → Fin q) (i : ι) : Bool :=
  if (flips i : ℕ) < 1 then !(y i) else y i

/-- Inner `repeat` loop of Algorithm 1 (`main-no-comments.tex:654-657`) truncated at `t` attempts:
stops immediately if `z = x` or as soon as a `1 / m`-bit-flip strictly decreases
`hammingDist x z`. -/
noncomputable def algSamplingRepeat {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ℕ) : ℕ → (Fin m → Bool) → (ι → Bool) × (Fin m → Bool) →
      WithCoordAlg ι m ((ι → Bool) × (Fin m → Bool))
  | 0, _, yz => pure yz
  | t + 1, x, yz =>
    if yz.2 = x then pure yz
    else
      sampleUniform (ι → Fin (max 1 m)) >>= fun flips ↦
        let y' := flipBits yz.1 flips
        evalAllCoords y' >>= fun z' ↦
          if hammingDist x z' < hammingDist x yz.2 then pure (y', z')
          else algSamplingRepeat m t x yz

/-- Outer `while z ≠ x` loop of Algorithm 1 (`main-no-comments.tex:653-660`), executing up to `s`
stages of `algSamplingRepeat m R x`. -/
noncomputable def algSamplingStages {ι : Type} [Fintype ι] [DecidableEq ι]
    (m R : ℕ) (x : Fin m → Bool) :
    ℕ → (ι → Bool) × (Fin m → Bool) → WithCoordAlg ι m ((ι → Bool) × (Fin m → Bool))
  | 0, yz => pure yz
  | s + 1, yz =>
    algSamplingRepeat m R x yz >>= fun yz' ↦ algSamplingStages m R x s yz'

/-- Algorithm 1 (`alg:sampling`, `main-no-comments.tex:648-664`): samples a vector `y : ι → Bool`
consistent with `(g_1(y), ..., g_m(y)) = x` using `R` inner `1 / m`-bit-flip attempts per outer
stage. -/
noncomputable def algSampling {ι : Type} [Fintype ι] [DecidableEq ι]
    (m R : ℕ) (x : Fin m → Bool) : WithCoordAlg ι m (ι → Bool) :=
  sampleUniform (ι → Bool) >>= fun y₀ ↦
  evalAllCoords y₀ >>= fun z₀ ↦
  Prod.fst <$> algSamplingStages m R x m (y₀, z₀)

/-- Inner-loop repetition count `⌈4 * m * ln(max 1 m / δ)⌉ + 1` for Algorithm 1. -/
@[expose] noncomputable def samplingInnerReps (m : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (4 * (m : ℝ) * Real.log (max 1 (m : ℝ) / δ)) + 1

/-- `samplingInnerReps m δ` is always at least `1`. -/
public theorem samplingInnerReps_pos (m : ℕ) (δ : ℝ) : 1 ≤ samplingInnerReps m δ :=
  Nat.le_add_left 1 _

/-- Real-cast upper bound `(samplingInnerReps m δ : ℝ) ≤ 4 * m * log (max 1 m / δ) + 2`. -/
public theorem samplingInnerReps_cast_le_add_two {m : ℕ} {δ : ℝ}
    (h : 0 ≤ 4 * (m : ℝ) * Real.log (max 1 (m : ℝ) / δ)) :
    (samplingInnerReps m δ : ℝ) ≤ 4 * (m : ℝ) * Real.log (max 1 (m : ℝ) / δ) + 2 := by
  rw [samplingInnerReps, Nat.cast_add, Nat.cast_one]
  linarith [(Nat.ceil_lt_add_one h).le]

private theorem one_sub_inv_pow_pred_ge_quarter (m : ℕ) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := by
  by_cases hm1 : m ≤ 1
  · have h0 : m - 1 = 0 := by omega
    rw [h0, pow_zero]
    norm_num
  · have hm2 : 2 ≤ m := by omega
    set t : ℝ := ((m - 1 : ℕ) : ℝ)
    have ht_pos : 0 < t := by dsimp [t]; exact_mod_cast (show 0 < m - 1 by omega)
    have hm_eq : (m : ℝ) = t + 1 := by
      dsimp [t]; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
    have hbase : 1 - 1 / (m : ℝ) = t / (t + 1) := by rw [hm_eq]; field_simp; ring
    rw [hbase]
    have hrec_le : ((t + 1) / t) ^ (m - 1) ≤ Real.exp 1 := by
      have h1 : (t + 1) / t ≤ Real.exp (1 / t) := by
        have heq : (t + 1) / t = 1 / t + 1 := by field_simp; ring
        rw [heq]
        exact Real.add_one_le_exp (1 / t)
      calc ((t + 1) / t) ^ (m - 1)
          ≤ (Real.exp (1 / t)) ^ (m - 1) := pow_le_pow_left₀ (by positivity) h1 (m - 1)
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            change t * (1 / t) = 1
            field_simp
    have hexp_quarter : (1 / 4 : ℝ) * Real.exp 1 ≤ 1 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp (-1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      calc (1 / 4 : ℝ) * Real.exp 1
          ≤ Real.exp (-1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos 1).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hpos_pow : 0 < ((t + 1) / t) ^ (m - 1) := by positivity
    have hprod1 : (t / (t + 1)) ^ (m - 1) * ((t + 1) / t) ^ (m - 1) = 1 := by
      rw [← mul_pow]
      have hmul1 : t / (t + 1) * ((t + 1) / t) = 1 := by field_simp
      rw [hmul1, one_pow]
    exact le_of_mul_le_mul_right (by nlinarith) hpos_pow

/-- Query bound of `evalAllCoords` without needing a coordinate map. -/
private theorem isQueryBounded_evalAllCoords {ι : Type} {m : ℕ} (y : ι → Bool) :
    ProbOracleComp.IsQueryBounded (evalAllCoords (m := m) y) m := by
  dsimp [evalAllCoords]
  simpa using isQueryBounded_finMapM fun r : Fin m ↦ isQueryBounded_queryDictCoord r y

private theorem algSamplingRepeat_queryBounded {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ℕ) : ∀ (t : ℕ) (x : Fin m → Bool) (yz : (ι → Bool) × (Fin m → Bool)),
      ProbOracleComp.IsQueryBounded (algSamplingRepeat m t x yz) (t * m)
  | 0, _, yz => by
    simp only [algSamplingRepeat, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure yz 0
  | t + 1, x, yz => by
    simp only [algSamplingRepeat]
    split_ifs
    · exact (OracleComp.IsCostBounded.pure yz 0).mono (Nat.zero_le _)
    · rw [show (t + 1) * m = 0 + (m + t * m) by ring]
      refine (isQueryBounded_sampleUniform _).bind fun flips ↦ ?_
      refine (isQueryBounded_evalAllCoords _).bind fun z' ↦ ?_
      split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · exact algSamplingRepeat_queryBounded m t x yz

private theorem algSamplingStages_queryBounded {ι : Type} [Fintype ι] [DecidableEq ι]
    (m R : ℕ) (x : Fin m → Bool) :
    ∀ (s : ℕ) (yz : (ι → Bool) × (Fin m → Bool)),
      ProbOracleComp.IsQueryBounded (algSamplingStages m R x s yz) (s * (R * m))
  | 0, yz => by
    simp only [algSamplingStages, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure yz 0
  | s + 1, yz => by
    simp only [algSamplingStages]
    rw [show (s + 1) * (R * m) = R * m + s * (R * m) by ring]
    exact (algSamplingRepeat_queryBounded m R x yz).bind fun yz' ↦
      algSamplingStages_queryBounded m R x s yz'

/-- Worst-case query bound of `algSampling m R x` for arbitrary `R`. -/
public theorem isQueryBounded_algSampling {ι : Type} [Fintype ι] [DecidableEq ι]
    (m R : ℕ) (x : Fin m → Bool) :
    ProbOracleComp.IsQueryBounded (algSampling (ι := ι) m R x) (m + m ^ 2 * R) := by
  rw [show m + m ^ 2 * R = 0 + (m + m * (R * m)) by ring]
  exact (isQueryBounded_sampleUniform _).bind fun y₀ ↦
    (isQueryBounded_evalAllCoords y₀).bind fun z₀ ↦
      isQueryBounded_map Prod.fst (algSamplingStages_queryBounded m R x m (y₀, z₀))

private def coordVec {ι : Type*} {m : ℕ} (jFn : Fin m → ι) (y : ι → Bool) : Fin m → Bool :=
  fun r ↦ y (jFn r)

private theorem algSampling_step_hit_prob {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (x : Fin m → Bool) (y : ι → Bool) (hne : coordVec jFn y ≠ x) :
    1 / (4 * (m : ℝ)) ≤
      ((PMF.uniformOfFintype (ι → Fin (max 1 m))).toOuterMeasure
        {flips | hammingDist x (coordVec jFn (flipBits y flips)) <
          hammingDist x (coordVec jFn y)}).toReal := by
  have hex_r : ∃ r₀ : Fin m, coordVec jFn y r₀ ≠ x r₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨r₀, hr₀⟩ := hex_r
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt r₀.pos
  have hmax : max 1 m = m := max_eq_right hm1
  let Hit : Set (ι → Fin (max 1 m)) :=
    {flips | (flips (jFn r₀) : ℕ) < 1 ∧
      ∀ r : Fin m, r ≠ r₀ → ¬((flips (jFn r) : ℕ) < 1)}
  have hsub : Hit ⊆ {flips | hammingDist x (coordVec jFn (flipBits y flips)) <
      hammingDist x (coordVec jFn y)} := by
    intro flips hflips
    obtain ⟨h0, hrest⟩ := hflips
    simp only [Set.mem_ofPred_eq]
    have hz_r0 : coordVec jFn (flipBits y flips) r₀ = x r₀ := by
      simp only [coordVec, flipBits, h0, ↓reduceIte]
      revert hr₀
      simp only [coordVec]
      cases y (jFn r₀) <;> cases x r₀ <;> simp
    have hz_other (r : Fin m) (hr : r ≠ r₀) :
         coordVec jFn (flipBits y flips) r = coordVec jFn y r := by
      simp [coordVec, flipBits, hrest r hr]
    set S_old := univ.filter fun r : Fin m ↦ decide (x r ≠ coordVec jFn y r) = true
    set S_new := univ.filter fun r : Fin m ↦
      decide (x r ≠ coordVec jFn (flipBits y flips) r) = true
    have hr0_mem : r₀ ∈ S_old := by simp [S_old, hr₀.symm]
    have hS_sub : S_new ⊆ S_old.erase r₀ := by
      intro r hr
      have hne_new : x r ≠ coordVec jFn (flipBits y flips) r := by
        simpa [S_new] using hr
      have hr_ne : r ≠ r₀ := by
        intro heq; subst heq; exact hne_new hz_r0.symm
      refine mem_erase.mpr ⟨hr_ne, ?_⟩
      rw [hz_other r hr_ne] at hne_new
      simpa [S_old] using hne_new
    change S_new.card < S_old.card
    exact (card_le_card hS_sub).trans_lt (card_erase_lt_of_mem hr0_mem)
  have hhit_ge : 1 / (4 * (m : ℝ)) ≤
      ((PMF.uniformOfFintype (ι → Fin (max 1 m))).toOuterMeasure Hit).toReal := by
    classical
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
      Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
    let gFac (i : ι) (bit : Bool) : ℝ :=
      if i = jFn r₀ then (if bit then 1 else 0)
      else if i ∈ (univ.erase r₀).image jFn then (if bit then 0 else 1) else 1
    have hfn_eq : (fun flips : ι → Fin (max 1 m) ↦ if flips ∈ Hit then (1 : ℝ) else 0) =
        fun flips ↦ ∏ i : ι, gFac i (decide ((flips i : ℕ) < 1)) := by
      ext flips
      by_cases hH : flips ∈ Hit
      · rw [ite_eq_left hH]
        symm
        refine prod_eq_one fun i _ ↦ ?_
        dsimp [gFac]
        by_cases hi0 : i = jFn r₀
        · subst hi0; simp [hH.1]
        · rw [ite_eq_right hi0]
          by_cases hi_rest : i ∈ (univ.erase r₀).image jFn
          · obtain ⟨r, hr_er, rfl⟩ := mem_image.mp hi_rest
            have hnr : ¬((flips (jFn r) : ℕ) < 1) := hH.2 r (mem_erase.mp hr_er).1
            simp [hi_rest, hnr]
          · simp [hi_rest]
      · rw [ite_eq_right hH]
        symm
        by_cases h0 : (flips (jFn r₀) : ℕ) < 1
        · have hex_bad : ∃ r : Fin m, r ≠ r₀ ∧ (flips (jFn r) : ℕ) < 1 := by
            by_contra hall
            exact hH ⟨h0, fun r hr hlt ↦ hall ⟨r, hr, hlt⟩⟩
          obtain ⟨r, hr_ne, hr_lt⟩ := hex_bad
          have hj_ne : jFn r ≠ jFn r₀ := hinj.ne hr_ne
          have hj_mem : jFn r ∈ (univ.erase r₀).image jFn :=
            mem_image_of_mem jFn (mem_erase.mpr ⟨hr_ne, mem_univ r⟩)
          exact prod_eq_zero (mem_univ (jFn r))
            (by dsimp [gFac]; rw [ite_eq_right hj_ne, ite_eq_left hj_mem]; simp [hr_lt])
        · exact prod_eq_zero (mem_univ (jFn r₀)) (by simp [gFac, h0])
    rw [hfn_eq]
    have hbern := expect_fin_lt_eq_bernoulliAverage (ι := ι) (q := max 1 m) (a := 1)
      (by positivity) (by omega) (fun b ↦ ∏ i : ι, gFac i (b i))
    simp only [Nat.cast_one] at hbern
    rw [hbern, hmax, bernoulliAverage_prod (1 / (m : ℝ)) gFac]
    have hr0_not_img : jFn r₀ ∉ (univ.erase r₀).image jFn := by
      intro hmem
      obtain ⟨r, hr_er, heq⟩ := mem_image.mp hmem
      exact (mem_erase.mp hr_er).1 (hinj heq)
    have hterm (i : ι) :
        ((1 - 1 / (m : ℝ)) * gFac i false + (1 / (m : ℝ)) * gFac i true) =
          if i = jFn r₀ then 1 / (m : ℝ)
          else if i ∈ (univ.erase r₀).image jFn then 1 - 1 / (m : ℝ) else 1 := by
      dsimp [gFac]
      by_cases hi0 : i = jFn r₀
      · simp [hi0]
      · by_cases hi_rest : i ∈ (univ.erase r₀).image jFn <;> simp [hi0, hi_rest]
    simp_rw [hterm]
    rw [← prod_filter_mul_prod_filter_not univ (· = jFn r₀)]
    have hf0 : univ.filter (· = jFn r₀) = {jFn r₀} := by ext i; simp
    rw [hf0, prod_singleton, ite_eq_left rfl]
    set U_rest := univ.filter (· ≠ jFn r₀)
    have hcongr_rest : (∏ i ∈ U_rest,
        if i = jFn r₀ then 1 / (m : ℝ)
        else if i ∈ (univ.erase r₀).image jFn then 1 - 1 / (m : ℝ) else 1) =
        ∏ i ∈ U_rest, if i ∈ (univ.erase r₀).image jFn then 1 - 1 / (m : ℝ) else 1 :=
      prod_congr rfl fun i hi ↦ by rw [ite_eq_right (mem_filter.mp hi).2]
    rw [hcongr_rest, ← prod_filter_mul_prod_filter_not U_rest (· ∈ (univ.erase r₀).image jFn)]
    have hf_img : U_rest.filter (· ∈ (univ.erase r₀).image jFn) = (univ.erase r₀).image jFn := by
      ext i
      simp only [U_rest, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hr0_not_img (heq ▸ h), h⟩⟩
    have hp_one : (∏ i ∈ U_rest.filter (· ∉ (univ.erase r₀).image jFn),
        if i ∈ (univ.erase r₀).image jFn then 1 - 1 / (m : ℝ) else 1) = 1 :=
      prod_eq_one fun i hi ↦ by simp [(mem_filter.mp hi).2]
    have hcard_img : #((univ.erase r₀).image jFn) = m - 1 := by
      rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ r₀), card_univ,
        Fintype.card_fin]
    rw [hf_img, hp_one, mul_one,
      prod_congr rfl (g := fun _ ↦ 1 - 1 / (m : ℝ)) fun i hi ↦ by simp [hi],
      prod_const, hcard_img]
    calc 1 / (4 * (m : ℝ))
        = (1 / (m : ℝ)) * (1 / 4) := by ring
      _ ≤ (1 / (m : ℝ)) * (1 - 1 / (m : ℝ)) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (one_sub_inv_pow_pred_ge_quarter m) (by positivity)
  exact hhit_ge.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hsub))

private theorem algSamplingRepeat_fail_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm1 : 1 ≤ m) (f : (ι → Bool) → Bool) {jFn : Fin m → ι}
    (hinj : Function.Injective jFn) (x : Fin m → Bool) :
    ∀ (t : ℕ) (yz : (ι → Bool) × (Fin m → Bool)),
      yz.2 = coordVec jFn yz.1 →
      ((evalWithCoord (algSamplingRepeat m t x yz) f jFn).toOuterMeasure
        {yz' | ¬(yz'.2 = coordVec jFn yz'.1 ∧
          hammingDist x yz'.2 ≤ hammingDist x yz.2 - 1)}).toReal ≤
        (1 - 1 / (4 * (m : ℝ))) ^ t
  | 0, yz, _ => by
    simp only [pow_zero]
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one
        (evalWithCoord (algSamplingRepeat m 0 x yz) f jFn)
        {yz' | ¬(yz'.2 = coordVec jFn yz'.1 ∧
          hammingDist x yz'.2 ≤ hammingDist x yz.2 - 1)})
    rwa [ENNReal.toReal_one] at h1
  | t + 1, yz, hyz => by
    have hbase_nn : 0 ≤ 1 - 1 / (4 * (m : ℝ)) := by
      have : 1 / (4 * (m : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num)
          (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hm1])
      linarith
    simp only [algSamplingRepeat]
    split_ifs with heq
    · have h0 : hammingDist x yz.2 = 0 := by rw [heq, hammingDist_self]
      have hmem : yz ∉ {yz' : (ι → Bool) × (Fin m → Bool) |
          ¬(yz'.2 = coordVec jFn yz'.1 ∧
            hammingDist x yz'.2 ≤ hammingDist x yz.2 - 1)} := by
        simp only [Set.mem_ofPred_eq, not_not]
        exact ⟨hyz, by omega⟩
      rw [evalWithCoord_pure, PMF.toOuterMeasure_pure_apply,
        ite_eq_right hmem, ENNReal.toReal_zero]
      exact pow_nonneg hbase_nn (t + 1)
    · set Bad := {yz' : (ι → Bool) × (Fin m → Bool) |
        ¬(yz'.2 = coordVec jFn yz'.1 ∧ hammingDist x yz'.2 ≤ hammingDist x yz.2 - 1)}
      set pRec := evalWithCoord (algSamplingRepeat m t x yz) f jFn
      have heval_step : evalWithCoord
          (sampleUniform (ι → Fin (max 1 m)) >>= fun flips ↦
            let y' := flipBits yz.1 flips
            evalAllCoords y' >>= fun z' ↦
              if hammingDist x z' < hammingDist x yz.2 then pure (y', z')
              else algSamplingRepeat m t x yz) f jFn =
          (PMF.uniformOfFintype (ι → Fin (max 1 m))).bind fun flips ↦
            let y' := flipBits yz.1 flips
            let z' := coordVec jFn y'
            if hammingDist x z' < hammingDist x yz.2 then PMF.pure (y', z') else pRec := by
        simp only [evalWithCoord_bind, evalWithCoord_sampleUniform]
        congr 1; funext flips
        rw [(evalAllCoords_spec f jFn (flipBits yz.1 flips)).2, PMF.pure_bind]
        have hc0 : (fun r ↦ dictator (jFn r) (flipBits yz.1 flips)) =
            coordVec jFn (flipBits yz.1 flips) := rfl
        rw [hc0]
        by_cases hlt : hammingDist x (coordVec jFn (flipBits yz.1 flips)) < hammingDist x yz.2 <;>
          simp [hlt, pRec, evalWithCoord_pure]
      rw [heval_step, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      let decEvent : Set (ι → Fin (max 1 m)) :=
        {flips | hammingDist x (coordVec jFn (flipBits yz.1 flips)) < hammingDist x yz.2}
      have hterm (flips : ι → Fin (max 1 m)) :
          (((PMF.uniformOfFintype (ι → Fin (max 1 m))) flips).toReal *
            ((if hammingDist x (coordVec jFn (flipBits yz.1 flips)) < hammingDist x yz.2 then
                PMF.pure (flipBits yz.1 flips, coordVec jFn (flipBits yz.1 flips))
              else pRec).toOuterMeasure Bad).toReal) =
          ((PMF.uniformOfFintype (ι → Fin (max 1 m))) flips).toReal *
            (if flips ∈ decEventᶜ then 1 else 0) * (pRec.toOuterMeasure Bad).toReal := by
        by_cases hlt : hammingDist x (coordVec jFn (flipBits yz.1 flips)) < hammingDist x yz.2
        · have hnot_c : flips ∉ decEventᶜ := by simp [decEvent, hlt]
          have hnot_bad : (flipBits yz.1 flips, coordVec jFn (flipBits yz.1 flips)) ∉ Bad := by
            intro hmem_b
            exact hmem_b ⟨rfl, by dsimp only; omega⟩
          rw [ite_eq_left hlt, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot_bad,
            ite_eq_right hnot_c]
          simp
        · have hmem_c : flips ∈ decEventᶜ := hlt
          rw [ite_eq_right hlt, ite_eq_left hmem_c]
          ring
      simp_rw [hterm]
      rw [← sum_mul, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      have hne_coord : coordVec jFn yz.1 ≠ x := fun h ↦ heq (hyz.trans h)
      have hhit := algSampling_step_hit_prob hinj x yz.1 hne_coord
      rw [← hyz] at hhit
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (PMF.uniformOfFintype (ι → Fin (max 1 m))) decEvent
      have hmiss : ((PMF.uniformOfFintype (ι → Fin (max 1 m))).toOuterMeasure decEventᶜ).toReal ≤
          1 - 1 / (4 * (m : ℝ)) := by linarith
      have hih := algSamplingRepeat_fail_le hm1 f hinj x t yz hyz
      rw [pow_succ']
      exact mul_le_mul hmiss hih ENNReal.toReal_nonneg hbase_nn

private theorem algSamplingStages_fail_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm1 : 1 ≤ m) (f : (ι → Bool) → Bool) {jFn : Fin m → ι}
    (hinj : Function.Injective jFn) (R : ℕ) (x : Fin m → Bool) :
    ∀ (s : ℕ) (yz : (ι → Bool) × (Fin m → Bool)),
      yz.2 = coordVec jFn yz.1 →
      ((evalWithCoord (algSamplingStages m R x s yz) f jFn).toOuterMeasure
        {yz' | ¬(yz'.2 = coordVec jFn yz'.1 ∧
          hammingDist x yz'.2 ≤ hammingDist x yz.2 - s)}).toReal ≤
        (s : ℝ) * (1 - 1 / (4 * (m : ℝ))) ^ R
  | 0, yz, hyz => by
    have hnot : yz ∉ {yz' : (ι → Bool) × (Fin m → Bool) |
        ¬(yz'.2 = coordVec jFn yz'.1 ∧ hammingDist x yz'.2 ≤ hammingDist x yz.2 - 0)} :=
      fun h ↦ h ⟨hyz, le_rfl⟩
    rw [algSamplingStages, evalWithCoord_pure, PMF.toOuterMeasure_pure_apply,
      ite_eq_right hnot, ENNReal.toReal_zero, Nat.cast_zero, zero_mul]
  | s + 1, yz, hyz => by
    have hbase_nn : 0 ≤ (1 - 1 / (4 * (m : ℝ))) ^ R := by
      refine pow_nonneg ?_ R
      have : 1 / (4 * (m : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num)
          (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hm1])
      linarith
    simp only [algSamplingStages, evalWithCoord_bind, Nat.cast_add,
      Nat.cast_one]
    rw [show ((s : ℝ) + 1) * (1 - 1 / (4 * (m : ℝ))) ^ R =
      (1 - 1 / (4 * (m : ℝ))) ^ R + (s : ℝ) * (1 - 1 / (4 * (m : ℝ))) ^ R by ring]
    let G1 : Set ((ι → Bool) × (Fin m → Bool)) :=
      {yz₁ | yz₁.2 = coordVec jFn yz₁.1 ∧ hammingDist x yz₁.2 ≤ hammingDist x yz.2 - 1}
    have hG1_c : G1ᶜ = {yz₁ | ¬(yz₁.2 = coordVec jFn yz₁.1 ∧
        hammingDist x yz₁.2 ≤ hammingDist x yz.2 - 1)} := rfl
    refine toOuterMeasure_bind_le_add _ _ G1 _
      (hG1_c ▸ algSamplingRepeat_fail_le hm1 f hinj x R yz hyz)
      (mul_nonneg (Nat.cast_nonneg s) hbase_nn)
      fun yz₁ hyz₁ ↦ ?_
    refine le_trans ?_ (algSamplingStages_fail_le hm1 f hinj R x s yz₁ hyz₁.1)
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun yz' hyz'_bad hyz'_good ↦ hyz'_bad ?_)
    exact ⟨hyz'_good.1, by have := hyz₁.2; have := hyz'_good.2; omega⟩

/-- Theorem 4.8 (`alg:sampling` query & success bound, `main-no-comments.tex:666-677`):
`algSampling m R x` makes at most `m + m^2 * R` queries (`poly(m, log(1/δ))` for
`R = samplingInnerReps m δ`), and for injective `jFn` with `R ≥ samplingInnerReps m δ` (`0 < δ`),
returns `y` satisfying `∀ r, dictator (jFn r) y = x r` with failure probability at most `δ`. -/
public theorem theorem_sampling_complexity {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (x : Fin m → Bool) {R : ℕ} {δ : ℝ} (hδ : 0 < δ) (hR : samplingInnerReps m δ ≤ R) :
    ProbOracleComp.IsQueryBounded (algSampling (ι := ι) m R x) (m + m ^ 2 * R) ∧
      ((evalWithCoord (algSampling m R x) f jFn).toOuterMeasure
        {y | ¬∀ r, dictator (jFn r) y = x r}).toReal ≤ δ := by
  refine ⟨isQueryBounded_algSampling m R x, ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hempty : {y : ι → Bool | ¬∀ r : Fin 0, dictator (jFn r) y = x r} = ∅ := by
      ext y; simp
    rw [hempty]
    simp [hδ.le]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_pos : (0 : ℝ) < m := by positivity
    have heval_init : evalWithCoord (algSampling m R x) f jFn =
        (PMF.uniformOfFintype (ι → Bool)).bind fun y₀ ↦
          Prod.fst <$> evalWithCoord (algSamplingStages m R x m (y₀, coordVec jFn y₀)) f jFn := by
      simp only [algSampling, evalWithCoord_bind, evalWithCoord_map,
        evalWithCoord_sampleUniform]
      congr 1; funext y₀
      rw [(evalAllCoords_spec f jFn y₀).2, PMF.pure_bind]; rfl
    rw [heval_init, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    have hy₀_le (y₀ : ι → Bool) :
        (((evalWithCoord (algSamplingStages m R x m (y₀, coordVec jFn y₀)) f jFn).map
            Prod.fst).toOuterMeasure {y | ¬∀ r, dictator (jFn r) y = x r}).toReal ≤
          (m : ℝ) * (1 - 1 / (4 * (m : ℝ))) ^ R := by
      rw [PMF.toOuterMeasure_map_apply]
      have hhd_le : hammingDist x (coordVec jFn y₀) ≤ m := by
        have h1 : hammingDist x (coordVec jFn y₀) ≤ Fintype.card (Fin m) := by
          simpa [hammingDist] using
            card_filter_le (univ : Finset (Fin m)) (fun r ↦ x r ≠ coordVec jFn y₀ r)
        simpa using h1
      refine le_trans ?_ (algSamplingStages_fail_le hm1 f hinj R x m (y₀, coordVec jFn y₀) rfl)
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun yz' hbad hgood ↦ hbad ?_)
      have hle_m : hammingDist x yz'.2 ≤ hammingDist x (coordVec jFn y₀) - m := hgood.2
      have hhd0 : hammingDist x yz'.2 = 0 := by omega
      have heq_z : x = yz'.2 := hammingDist_eq_zero.mp hhd0
      intro r
      have hr := congrFun (heq_z.trans hgood.1) r
      exact hr.symm
    have hsum_le :
        (∑ y₀ : ι → Bool, ((PMF.uniformOfFintype (ι → Bool)) y₀).toReal *
          (((evalWithCoord (algSamplingStages m R x m (y₀, coordVec jFn y₀)) f jFn).map
              Prod.fst).toOuterMeasure {y | ¬∀ r, dictator (jFn r) y = x r}).toReal) ≤
          (m : ℝ) * (1 - 1 / (4 * (m : ℝ))) ^ R := by
      calc ∑ y₀, ((PMF.uniformOfFintype (ι → Bool)) y₀).toReal * _
          ≤ ∑ y₀, ((PMF.uniformOfFintype (ι → Bool)) y₀).toReal *
              ((m : ℝ) * (1 - 1 / (4 * (m : ℝ))) ^ R) :=
            sum_le_sum fun y₀ _ ↦ mul_le_mul_of_nonneg_left (hy₀_le y₀) ENNReal.toReal_nonneg
        _ = (m : ℝ) * (1 - 1 / (4 * (m : ℝ))) ^ R := by
            rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    refine hsum_le.trans ?_
    have hbase_nn : 0 ≤ 1 - 1 / (4 * (m : ℝ)) := by
      have : 1 / (4 * (m : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num)
          (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hm1])
      linarith
    have hpow_exp : (1 - 1 / (4 * (m : ℝ))) ^ R ≤ Real.exp (-(R : ℝ) / (4 * (m : ℝ))) := by
      have h1 : 1 - 1 / (4 * (m : ℝ)) ≤ Real.exp (-(1 / (4 * (m : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(1 / (4 * (m : ℝ))))]
      calc (1 - 1 / (4 * (m : ℝ))) ^ R
          ≤ (Real.exp (-(1 / (4 * (m : ℝ))))) ^ R := pow_le_pow_left₀ hbase_nn h1 R
        _ = Real.exp (-(R : ℝ) / (4 * (m : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hmax_m : max 1 (m : ℝ) = m :=
      max_eq_right ((Nat.one_le_cast (α := ℝ)).mpr hm1)
    have hR_ge : 4 * (m : ℝ) * Real.log ((m : ℝ) / δ) ≤ R := by
      have hc := (Nat.le_ceil (4 * (m : ℝ) * Real.log (max 1 (m : ℝ) / δ))).trans
        (Nat.cast_le.mpr ((Nat.le_succ _).trans hR))
      rwa [hmax_m] at hc
    have hexp_le : Real.exp (-(R : ℝ) / (4 * (m : ℝ))) ≤ δ / (m : ℝ) := by
      rw [← Real.exp_log (by positivity : 0 < δ / (m : ℝ))]
      refine Real.exp_le_exp.mpr ?_
      have hinv : Real.log (δ / (m : ℝ)) = -Real.log ((m : ℝ) / δ) := by
        rw [show δ / (m : ℝ) = ((m : ℝ) / δ)⁻¹ by field_simp, Real.log_inv]
      rw [div_le_iff₀ (by positivity), hinv]
      nlinarith
    calc (m : ℝ) * (1 - 1 / (4 * (m : ℝ))) ^ R
        ≤ (m : ℝ) * (δ / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpow_exp.trans hexp_le) (by positivity)
      _ = δ := mul_div_cancel₀ δ hm_pos.ne'

/-! ### Equivariance and Uniformity on Fibers (Theorems 4.9 & 4.10) -/

private theorem coordVec_add_of_eq_false {ι : Type*} {m : ℕ} {jFn : Fin m → ι}
    {w : ι → Bool} (hw : ∀ r : Fin m, w (jFn r) = false) (y : ι → Bool) :
    coordVec jFn (y + w) = coordVec jFn y := by
  ext r
  change xor (y (jFn r)) (w (jFn r)) = y (jFn r)
  rw [hw r]
  cases y (jFn r) <;> rfl

private theorem flipBits_add_right {ι : Type*} {q : ℕ} (y w : ι → Bool) (flips : ι → Fin q) :
    flipBits (y + w) flips = flipBits y flips + w := by
  ext i
  change (if (flips i : ℕ) < 1 then !(xor (y i) (w i)) else xor (y i) (w i)) =
    xor (if (flips i : ℕ) < 1 then !(y i) else y i) (w i)
  split_ifs <;> cases y i <;> cases w i <;> rfl

private theorem evalWithCoord_algSamplingRepeat_add {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} {w : ι → Bool}
    (hw : ∀ r : Fin m, w (jFn r) = false) (x : Fin m → Bool) :
    ∀ (t : ℕ) (yz : (ι → Bool) × (Fin m → Bool)),
      evalWithCoord (algSamplingRepeat m t x (yz.1 + w, yz.2)) f jFn =
        (evalWithCoord (algSamplingRepeat m t x yz) f jFn).map
          (fun yz' ↦ (yz'.1 + w, yz'.2))
  | 0, yz => by
    simp [algSamplingRepeat, evalWithCoord_pure]
  | t + 1, yz => by
    simp only [algSamplingRepeat]
    split_ifs with heq
    · simp [evalWithCoord_pure]
    · simp only [evalWithCoord_bind, evalWithCoord_sampleUniform]
      rw [PMF.map_bind]
      congr 1; funext flips
      rw [(evalAllCoords_spec f jFn (flipBits (yz.1 + w) flips)).2,
        (evalAllCoords_spec f jFn (flipBits yz.1 flips)).2, PMF.pure_bind, PMF.pure_bind]
      have hcw : (fun r ↦ dictator (jFn r) (flipBits (yz.1 + w) flips)) =
          coordVec jFn (flipBits yz.1 flips) := by
        rw [flipBits_add_right]; exact coordVec_add_of_eq_false hw (flipBits yz.1 flips)
      have hc0 : (fun r ↦ dictator (jFn r) (flipBits yz.1 flips)) =
          coordVec jFn (flipBits yz.1 flips) := rfl
      rw [hcw, hc0]
      by_cases hlt : hammingDist x (coordVec jFn (flipBits yz.1 flips)) < hammingDist x yz.2
      · simp [hlt, flipBits_add_right, evalWithCoord_pure]
      · simp only [hlt, ↓reduceIte]
        exact evalWithCoord_algSamplingRepeat_add f hw x t yz

private theorem evalWithCoord_algSamplingStages_add {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} {w : ι → Bool}
    (hw : ∀ r : Fin m, w (jFn r) = false) (R : ℕ) (x : Fin m → Bool) :
    ∀ (s : ℕ) (yz : (ι → Bool) × (Fin m → Bool)),
      evalWithCoord (algSamplingStages m R x s (yz.1 + w, yz.2)) f jFn =
        (evalWithCoord (algSamplingStages m R x s yz) f jFn).map
          (fun yz' ↦ (yz'.1 + w, yz'.2))
  | 0, yz => by
    simp [algSamplingStages, evalWithCoord_pure]
  | s + 1, yz => by
    have hrep := evalWithCoord_algSamplingRepeat_add f hw x R yz
    simp only [algSamplingStages, evalWithCoord_bind]
    rw [hrep, PMF.map_bind, PMF.bind_map]
    congr 1; funext yz'
    exact evalWithCoord_algSamplingStages_add f hw R x s yz'

private theorem evalWithCoord_algSampling_map_add {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} {w : ι → Bool}
    (hw : ∀ r : Fin m, w (jFn r) = false) (R : ℕ) (x : Fin m → Bool) :
    (evalWithCoord (algSampling m R x) f jFn).map (· + w) =
      evalWithCoord (algSampling m R x) f jFn := by
  have heval :
      evalWithCoord (algSampling m R x) f jFn =
        (PMF.uniformOfFintype (ι → Bool)).bind fun y₀ ↦
          (evalWithCoord (algSamplingStages m R x m (y₀, coordVec jFn y₀)) f jFn).map Prod.fst := by
    simp only [algSampling, evalWithCoord_bind, evalWithCoord_map,
      evalWithCoord_sampleUniform]
    congr 1; funext y₀
    rw [(evalAllCoords_spec f jFn y₀).2, PMF.pure_bind]; rfl
  rw [heval]
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight w)]
  rw [PMF.bind_map, PMF.map_bind]
  congr 1; funext y₀
  dsimp only [Function.comp_def]
  change ((evalWithCoord (algSamplingStages m R x m (y₀, coordVec jFn y₀)) f jFn).map
      Prod.fst).map (· + w) =
    (evalWithCoord (algSamplingStages m R x m (y₀ + w, coordVec jFn (y₀ + w))) f jFn).map Prod.fst
  rw [coordVec_add_of_eq_false hw,
    evalWithCoord_algSamplingStages_add f hw R x m (y₀, coordVec jFn y₀),
    PMF.map_comp, PMF.map_comp]
  rfl

private theorem bitvec_add_self_right {ι : Type*} (y w : ι → Bool) : (y + w) + w = y := by
  ext i
  change xor (xor (y i) (w i)) (w i) = y i
  cases y i <;> cases w i <;> rfl

private theorem bitvec_add_self_left_cancel {ι : Type*} (y₁ y₂ : ι → Bool) :
    y₁ + (y₁ + y₂) = y₂ := by
  ext i
  change xor (y₁ i) (xor (y₁ i) (y₂ i)) = y₂ i
  cases y₁ i <;> cases y₂ i <;> rfl

private theorem evalWithCoord_algSamplingStages_fixed {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) (jFn : Fin m → ι) (R : ℕ) (x : Fin m → Bool)
    (y : ι → Bool) :
    ∀ s : ℕ, evalWithCoord (algSamplingStages m R x s (y, x)) f jFn = PMF.pure (y, x)
  | 0 => by simp [algSamplingStages, evalWithCoord_pure]
  | s + 1 => by
    have hrep : evalWithCoord (algSamplingRepeat m R x (y, x)) f jFn = PMF.pure (y, x) := by
      cases R <;> simp [algSamplingRepeat, evalWithCoord_pure]
    simp only [algSamplingStages, evalWithCoord_bind]
    rw [hrep, PMF.pure_bind]
    exact evalWithCoord_algSamplingStages_fixed f jFn R x y s

/-- Every target fiber `{y | ∀ r, dictator (jFn r) y = x r}` has positive support under
`algSampling m R x` for every `R : ℕ`. -/
public theorem algSampling_exists_mem_support {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (R : ℕ) (x : Fin m → Bool) :
    ∃ y ∈ {y : ι → Bool | ∀ r, dictator (jFn r) y = x r},
      y ∈ (evalWithCoord (algSampling m R x) f jFn).support := by
  let y₀ := embedCoord jFn x (fun _ ↦ false)
  have hy₀_fib : ∀ r : Fin m, dictator (jFn r) y₀ = x r :=
    dictator_embedCoord_jFn hinj x _
  refine ⟨y₀, hy₀_fib, (PMF.mem_support_iff _ _).mpr ?_⟩
  have heval_pmf : evalWithCoord (algSampling m R x) f jFn =
      (PMF.uniformOfFintype (ι → Bool)).bind fun y ↦
        (evalWithCoord (algSamplingStages m R x m (y, coordVec jFn y)) f jFn).map Prod.fst := by
    simp only [algSampling, evalWithCoord_bind, evalWithCoord_map,
      evalWithCoord_sampleUniform]
    congr 1; funext y
    rw [(evalAllCoords_spec f jFn y).2, PMF.pure_bind]; rfl
  rw [heval_pmf, PMF.bind_apply]
  intro hz
  have h0 := (tsum_eq_zero_iff.mp hz) y₀
  have hcx : coordVec jFn y₀ = x := funext hy₀_fib
  rw [hcx, evalWithCoord_algSamplingStages_fixed f jFn R x y₀ m, PMF.pure_map,
    PMF.pure_apply_self, mul_one] at h0
  rw [PMF.uniformOfFintype_apply] at h0
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _) h0

/-- The coordinate fiber `{y : ι → Bool | ∀ r, dictator (jFn r) y = x r}` is always nonempty
for injective `jFn`. -/
public theorem coordFiber_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {jFn : Fin m → ι} (hinj : Function.Injective jFn) (x : Fin m → Bool) :
    (univ.filter fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r).Nonempty :=
  ⟨embedCoord jFn x (fun _ ↦ false),
    mem_filter.mpr ⟨mem_univ _, dictator_embedCoord_jFn hinj x _⟩⟩

/-- Theorem 4.9 (`alg:sampling` uniformity on the target fiber, `main-no-comments.tex:679-686`):
for injective `jFn`, `algSampling m R x` assigns equal probability to every `y` in the fiber
`{y | ∀ r, dictator (jFn r) y = x r}`, so conditioning its output on that fiber yields the exact
uniform distribution `PMF.uniformOfFinset`. -/
public theorem theorem_sampling_uniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    (R : ℕ) (x : Fin m → Bool) :
    (∀ y₁ y₂ : ι → Bool,
      (∀ r, dictator (jFn r) y₁ = x r) → (∀ r, dictator (jFn r) y₂ = x r) →
      evalWithCoord (algSampling m R x) f jFn y₁ =
        evalWithCoord (algSampling m R x) f jFn y₂) ∧
    (evalWithCoord (algSampling m R x) f jFn).filter
        {y | ∀ r, dictator (jFn r) y = x r}
        (algSampling_exists_mem_support f hinj R x) =
      Cslib.Probability.PMF.uniformOfFinset
        (univ.filter fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r)
        (coordFiber_nonempty hinj x) := by
  set pOut := evalWithCoord (algSampling m R x) f jFn
  have hpair (y₁ y₂ : ι → Bool)
      (hy₁ : ∀ r, dictator (jFn r) y₁ = x r) (hy₂ : ∀ r, dictator (jFn r) y₂ = x r) :
      pOut y₁ = pOut y₂ := by
    let w := y₁ + y₂
    have hw (r : Fin m) : w (jFn r) = false := by
      change xor (dictator (jFn r) y₁) (dictator (jFn r) y₂) = false
      rw [hy₁ r, hy₂ r]
      cases x r <;> rfl
    have hmap := congrArg (fun p ↦ p (y₁ + w)) (evalWithCoord_algSampling_map_add f hw R x)
    simp only [PMF.map_apply] at hmap
    rw [tsum_eq_single y₁] at hmap
    · simp only [↓reduceIte] at hmap
      rwa [bitvec_add_self_left_cancel] at hmap
    · intro y' hy'
      have hne : y₁ + w ≠ y' + w := fun heq ↦ by
        apply hy'
        have := congrArg (· + w) heq
        simpa [bitvec_add_self_right] using this.symm
      simp [hne]
  refine ⟨hpair, ?_⟩
  set Fib := univ.filter fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r
  let y₀ := embedCoord jFn x (fun _ ↦ false)
  have hy₀_mem : y₀ ∈ Fib :=
    mem_filter.mpr ⟨mem_univ _, dictator_embedCoord_jFn hinj x _⟩
  have hy₀_ne_zero : pOut y₀ ≠ 0 := by
    obtain ⟨y_s, hy_s_fib, hy_s_supp⟩ := algSampling_exists_mem_support f hinj R x
    rw [hpair y₀ y_s (mem_filter.mp hy₀_mem).2 hy_s_fib]
    exact (PMF.mem_support_iff _ _).mp hy_s_supp
  have hy₀_ne_top : pOut y₀ ≠ ⊤ := PMF.apply_ne_top pOut y₀
  ext y
  rw [PMF.filter_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases hy : y ∈ Fib
  · have hy_set : y ∈ {y : ι → Bool | ∀ r, dictator (jFn r) y = x r} := (mem_filter.mp hy).2
    rw [Set.indicator_of_mem hy_set, ite_eq_left hy, hpair y y₀ hy_set (mem_filter.mp hy₀_mem).2]
    have htsum : (∑' y', ({y : ι → Bool | ∀ r, dictator (jFn r) y = x r}.indicator pOut) y') =
        (#Fib : ℝ≥0∞) * pOut y₀ := by
      rw [tsum_fintype]
      have hind (y' : ι → Bool) :
          ({y : ι → Bool | ∀ r, dictator (jFn r) y = x r}.indicator pOut) y' =
            if y' ∈ Fib then pOut y₀ else 0 := by
        by_cases hy' : y' ∈ Fib
        · have hs : y' ∈ {y : ι → Bool | ∀ r, dictator (jFn r) y = x r} := (mem_filter.mp hy').2
          rw [Set.indicator_of_mem hs, ite_eq_left hy']
          exact hpair y' y₀ hs (mem_filter.mp hy₀_mem).2
        · have hs : y' ∉ {y : ι → Bool | ∀ r, dictator (jFn r) y = x r} :=
            fun h ↦ hy' (mem_filter.mpr ⟨mem_univ y', h⟩)
          rw [Set.indicator_of_notMem hs, ite_eq_right hy']
      simp_rw [hind, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have hFib_ne0 : (#Fib : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (coordFiber_nonempty hinj x).card_pos.ne'
    rw [htsum, ENNReal.mul_inv (Or.inl hFib_ne0) (Or.inl (ENNReal.natCast_ne_top #Fib)),
      mul_comm (#Fib : ℝ≥0∞)⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel hy₀_ne_zero hy₀_ne_top, one_mul]
  · have hy_not : y ∉ {y : ι → Bool | ∀ r, dictator (jFn r) y = x r} :=
      fun h ↦ hy (mem_filter.mpr ⟨mem_univ y, h⟩)
    rw [Set.indicator_of_notMem hy_not, zero_mul, ite_eq_right hy]

/-- Algorithm for implicit junta access (`theorem:implicit-junta-access`,
`main-no-comments.tex:689-697`): runs `algSampling m R x` to sample `y` consistent with `x` and
queries `f y`. -/
@[expose] public noncomputable def algImplicitJunta {ι : Type} [Fintype ι] [DecidableEq ι]
    (m R : ℕ) (x : Fin m → Bool) : WithCoordAlg ι m Bool :=
  algSampling m R x >>= queryFnCoord

/-- Every `Bool` distribution has `pmfSignExpect` bounded by `1` in absolute value, so every
family `A : (κ → Bool) → ProbOracleComp spec Bool` is an exact `IsRandomizedBoundedAlg` for its own
pointwise expectation. -/
public theorem isRandomizedBoundedAlg_of_prog {κ Query : Type*} {spec : Query → Type}
    (ora : (q : Query) → PMF (spec q))
    (A : (κ → Bool) → ProbOracleComp spec Bool) :
    IsRandomizedBoundedAlg ora
      (fun x ↦ pmfSignExpect
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora) (A x)))
      A where
  abs_le_one _ := abs_pmfSignExpect_le_one _
  expect_eq _ := rfl

/-- Theorem 4.10 (`theorem:implicit-junta-access`, `main-no-comments.tex:689-697`):
(1) conditioning `algSampling m R x` on the target fiber and querying `f` yields exact `{±1}`
expectation `implicitJunta f jFn x`; and
(2) for any `0 < δ` and `R ≥ samplingInnerReps m δ`, `algImplicitJunta m R x` makes at most
`m + m^2 * R + 1` (`poly(m, log(1/δ))`) queries and approximates `implicitJunta f jFn x` in `{±1}`
expectation within `± 2 * δ`. -/
public theorem theorem_implicit_junta_access {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn) :
    (∀ (R : ℕ) (x : Fin m → Bool),
      pmfSignExpect
        (((evalWithCoord (algSampling m R x) f jFn).filter
          {y | ∀ r, dictator (jFn r) y = x r}
          (algSampling_exists_mem_support f hinj R x)).map f) =
        implicitJunta f jFn x) ∧
    (∀ (x : Fin m → Bool) {R : ℕ} {δ : ℝ}, 0 < δ → samplingInnerReps m δ ≤ R →
      ProbOracleComp.IsQueryBounded (algImplicitJunta (ι := ι) m R x) (m + m ^ 2 * R + 1) ∧
        |pmfSignExpect (evalWithCoord (algImplicitJunta m R x) f jFn) -
          implicitJunta f jFn x| ≤ 2 * δ) := by
  refine ⟨fun R x ↦ ?_, fun x R δ hδ hR ↦ ?_⟩
  · rw [(theorem_sampling_uniform f hinj R x).2, pmfSignExpect_map_bool,
      implicitJunta_eq_fiber_expect f hinj x]
    set Fib := univ.filter fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r
    have hFib_ne : Fib.Nonempty := coordFiber_nonempty hinj x
    rw [Finset.expect_eq_sum_div_card]
    have hpt (y : ι → Bool) :
        ((Cslib.Probability.PMF.uniformOfFinset Fib hFib_ne y).toReal * toRealSign f y) =
          if y ∈ Fib then toRealSign f y / (#Fib : ℝ) else 0 := by
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]
      split_ifs
      · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
      · rw [ENNReal.toReal_zero, zero_mul]
    change (∑ y : ι → Bool, (Cslib.Probability.PMF.uniformOfFinset Fib hFib_ne y).toReal *
      toRealSign f y) = _
    rw [sum_congr rfl fun y _ ↦ hpt y]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
  · have hq : ProbOracleComp.IsQueryBounded (algImplicitJunta (ι := ι) m R x)
        (m + m ^ 2 * R + 1) :=
      (isQueryBounded_algSampling m R x).bind fun y ↦ isQueryBounded_queryFnCoord y
    refine ⟨hq, ?_⟩
    set pOut := evalWithCoord (algSampling m R x) f jFn
    have hev : evalWithCoord (algImplicitJunta m R x) f jFn = pOut.map f := by
      rw [algImplicitJunta, evalWithCoord_bind]
      congr 1; funext y
      exact evalWithCoord_queryFnCoord f jFn y
    rw [hev, pmfSignExpect_map_bool]
    set Fib := univ.filter fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r
    let y₀ := embedCoord jFn x (fun _ ↦ false)
    have hy₀_mem : y₀ ∈ Fib :=
      mem_filter.mpr ⟨mem_univ _, dictator_embedCoord_jFn hinj x _⟩
    have hFib_ne : Fib.Nonempty := ⟨y₀, hy₀_mem⟩
    have hpair := (theorem_sampling_uniform f hinj R x).1
    have hconst_fib (y : ι → Bool) (hy : y ∈ Fib) :
        (pOut y).toReal = (pOut y₀).toReal :=
      congrArg ENNReal.toReal (hpair y y₀ (mem_filter.mp hy).2 (mem_filter.mp hy₀_mem).2)
    set pFib := ∑ y ∈ Fib, (pOut y).toReal
    have hpFib_eq : pFib = (#Fib : ℝ) * (pOut y₀).toReal := by
      dsimp [pFib]
      rw [sum_congr rfl fun y hy ↦ hconst_fib y hy, sum_const, nsmul_eq_mul]
    have hsum_split := (sum_filter_add_sum_filter_not univ
      (fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r)
      (fun y ↦ (pOut y).toReal * toRealSign f y)).symm
    have hsum_fib : ∑ y ∈ Fib, (pOut y).toReal * toRealSign f y =
        pFib * implicitJunta f jFn x := by
      rw [implicitJunta_eq_fiber_expect f hinj x, Finset.expect_eq_sum_div_card, hpFib_eq]
      have hne_card : (#Fib : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hFib_ne.card_pos.ne'
      calc ∑ y ∈ Fib, (pOut y).toReal * toRealSign f y
          = ∑ y ∈ Fib, (pOut y₀).toReal * toRealSign f y :=
            sum_congr rfl fun y hy ↦ by rw [hconst_fib y hy]
        _ = (pOut y₀).toReal * ∑ y ∈ Fib, toRealSign f y := (mul_sum _ _ _).symm
        _ = (#Fib : ℝ) * (pOut y₀).toReal * ((∑ y ∈ Fib, toRealSign f y) / (#Fib : ℝ)) := by
            field_simp
    set FibC := univ.filter fun y : ι → Bool ↦ ¬∀ r, dictator (jFn r) y = x r
    have htot_prob : pFib + ∑ y ∈ FibC, (pOut y).toReal = 1 := by
      have h1 := sum_filter_add_sum_filter_not univ
        (fun y : ι → Bool ↦ ∀ r, dictator (jFn r) y = x r) (fun y ↦ (pOut y).toReal)
      rwa [Cslib.Probability.PMF.sum_toReal] at h1
    have hfail_prob : ∑ y ∈ FibC, (pOut y).toReal ≤ δ := by
      have heq_om : ∑ y ∈ FibC, (pOut y).toReal =
          (pOut.toOuterMeasure {y | ¬∀ r, dictator (jFn r) y = x r}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, sum_filter]
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hc : ∀ r, dictator (jFn r) y = x r <;> simp [hc]
      rw [heq_om]
      exact (theorem_sampling_complexity f hinj x hδ hR).2
    have habs_compl : |∑ y ∈ FibC, (pOut y).toReal * toRealSign f y| ≤ δ := by
      calc |∑ y ∈ FibC, (pOut y).toReal * toRealSign f y|
          ≤ ∑ y ∈ FibC, |(pOut y).toReal * toRealSign f y| := abs_sum_le_sum_abs _ _
        _ = ∑ y ∈ FibC, (pOut y).toReal :=
            sum_congr rfl fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_toRealSign, mul_one]
        _ ≤ δ := hfail_prob
    have h1_sub_pFib : 1 - pFib ≤ δ := by linarith
    have hpFib_le1 : pFib ≤ 1 := by
      have : 0 ≤ ∑ y ∈ FibC, (pOut y).toReal := sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      linarith
    have habs_g := abs_implicitJunta_le_one f jFn x
    change |(∑ y : ι → Bool, (pOut y).toReal * toRealSign f y) - implicitJunta f jFn x| ≤ 2 * δ
    rw [show (∑ y : ι → Bool, (pOut y).toReal * toRealSign f y) - implicitJunta f jFn x =
        (pFib - 1) * implicitJunta f jFn x + ∑ y ∈ FibC, (pOut y).toReal * toRealSign f y by
      linarith [hsum_split, hsum_fib]]
    calc |(pFib - 1) * implicitJunta f jFn x + ∑ y ∈ FibC, (pOut y).toReal * toRealSign f y|
        ≤ |(pFib - 1) * implicitJunta f jFn x| +
            |∑ y ∈ FibC, (pOut y).toReal * toRealSign f y| := abs_add_le _ _
      _ ≤ (1 - pFib) * 1 + δ := by
          gcongr
          rw [abs_mul, abs_of_nonpos (by linarith), neg_sub]
          exact mul_le_mul_of_nonneg_left habs_g (by linarith)
      _ ≤ 2 * δ := by linarith

end ImplicitJuntaAndSampling

end Papers.arxiv_2106_00287
