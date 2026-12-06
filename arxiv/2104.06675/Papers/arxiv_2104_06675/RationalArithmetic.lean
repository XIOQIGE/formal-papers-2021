module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Alejandro Carderera, and
   Sebastian Pokutta, "FrankWolfe.jl: A high-performance and flexible toolbox for Frank-Wolfe
   algorithms and Conditional Gradients", arXiv:2104.06675 (2021-04-14),
   https://arxiv.org/abs/2104.06675. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_06675.PolytopeLMO

/-!
# Exact Optimization with Rational Arithmetic

Formalizes Section 4.3 (*Exact optimization with rational arithmetic*, lines 457–495) of Besançon,
Carderera, and Pokutta (*FrankWolfe.jl*, `main.tex`):

1. **Canonical rational embedding (`ratToEuclidean`)**: linear injection of `Fin n → ℚ` into
   `EuclideanSpace ℝ (Fin n)`, preserving inner products (`⟪ratToEuclidean x, ratToEuclidean y⟫_ℝ`)
   and squared Euclidean norms (`‖ratToEuclidean x‖ ^ 2 = ((∑ i, x i ^ 2 : ℚ) : ℝ)`) over `ℚ`
   without square roots.
2. **Rational probability simplex and rational LMO (`ratSimplex`, `uniformRatSimplex`,
   `ratSimplexLMO`)**: exact correspondence with `scaledSimplex n (r : ℝ)`, the uniform initializer
   `fill(big(1)//n, n)` (specifically `n = 100`), and exact rational linear minimization valid for
   arbitrary real gradient directions `g : EuclideanSpace ℝ (Fin n)`.
3. **Agnostic stepsize rule (`ratAgnosticStepSize t = 2 / (t + 2)`)**: aligns with
   `TauCeti.frankWolfeStepSize` and guarantees that every Frank–Wolfe iterate remains rational and
   feasible in `scaledSimplex` whenever the LMO returns rational atoms, **even when the gradient
   `g (x t)` has irrational coordinates** (`isVanillaFWSeq_ratAgnostic`).
4. **Rational short-step rules (`rationalShortstepRaw`, `rationalShortstepHalfClamped`,
   `rationalShortstepSharp`)**:
   - Rationality preservation from rational gradients and rational Lipschitz upper bounds `L` via
     rationality of the squared Euclidean norm `‖x - v‖ ^ 2`.
   - Exact quadratic minimization of the `L`-smoothness upper bound over `γ ∈ [0, 1]` at the
     clamped stepsize `min 1 (⟪g x, x - v⟫_ℝ / (L * ‖x - v‖ ^ 2))` (`rationalShortstepSharp`), plus
     strict primal progress both for `rationalShortstepSharp` and for the clamped paper formula
     `min 1 (⟪g x, x - v⟫_ℝ / (2 * L * ‖x - v‖ ^ 2))` (`rationalShortstepHalfClamped`), where
     clamping to `[0, 1]` ensures iterate feasibility relative to the unclamped formula on
     `main.tex` line 491. See `README.md#formalization-notes` and
     `Papers/arxiv_2104_06675/WitnessesAndErrata.lean` for counterexamples to the unclamped rule.

## Main declarations

- `Papers.arxiv_2104_06675.ratToEuclidean`, `Papers.arxiv_2104_06675.ratToEuclidean_def`,
  `ratToEuclidean_apply`, `ratToEuclidean_injective`,
  `Papers.arxiv_2104_06675.inner_ratToEuclidean`, `Papers.arxiv_2104_06675.norm_sq_ratToEuclidean`,
  `Papers.arxiv_2104_06675.IsRationalVec`, `Papers.arxiv_2104_06675.isRationalVec_iff`.
- `Papers.arxiv_2104_06675.ratSimplex`,
  `Papers.arxiv_2104_06675.mem_ratToEuclidean_scaledSimplex_iff`,
  `Papers.arxiv_2104_06675.uniformRatSimplex`, `Papers.arxiv_2104_06675.uniformRatSimplex_mem`,
  `Papers.arxiv_2104_06675.ratSimplexLMO`,
  `Papers.arxiv_2104_06675.isLinearMin_ratToEuclidean_ratSimplexLMO`.
- `Papers.arxiv_2104_06675.ratAgnosticStepSize`,
  `Papers.arxiv_2104_06675.ratAgnosticStepSize_cast`, `Papers.arxiv_2104_06675.ratFWUpdate`,
  `Papers.arxiv_2104_06675.ratToEuclidean_ratFWUpdate`,
  `Papers.arxiv_2104_06675.ratAgnosticIterates`,
  `Papers.arxiv_2104_06675.isVanillaFWSeq_ratAgnostic`,
  `Papers.arxiv_2104_06675.sub_le_ratAgnostic_scaledSimplex`.
- `Papers.arxiv_2104_06675.rationalShortstepRaw`,
  `Papers.arxiv_2104_06675.rationalShortstepHalfClamped`,
  `Papers.arxiv_2104_06675.rationalShortstepSharp`,
  `Papers.arxiv_2104_06675.ratShortstepHalfClamped`,
  `Papers.arxiv_2104_06675.ratShortstepSharp`,
  `Papers.arxiv_2104_06675.rationalShortstepHalfClamped_cast_eq`,
  `Papers.arxiv_2104_06675.rationalShortstepSharp_cast_eq`,
  `Papers.arxiv_2104_06675.isMinOn_smooth_quad_rationalShortstepSharp`,
  `Papers.arxiv_2104_06675.apply_le_of_rationalShortstepSharp`,
  `Papers.arxiv_2104_06675.apply_le_of_rationalShortstepHalfClamped`.

## Source correspondence

- Section 4.3 (`main.tex`, lines 459–488): `ratSimplex`, `uniformRatSimplex`, `ratSimplexLMO`,
  `ratAgnosticStepSize`, `isVanillaFWSeq_ratAgnostic`, `sub_le_ratAgnostic_scaledSimplex`.
- Section 4.3 (`main.tex`, lines 489–494): `rationalShortstepRaw`, `rationalShortstepHalfClamped`,
  `rationalShortstepSharp`, `rationalShortstepHalfClamped_cast_eq`,
  `rationalShortstepSharp_cast_eq`, `isMinOn_smooth_quad_rationalShortstepSharp`,
  `apply_le_of_rationalShortstepSharp`, `apply_le_of_rationalShortstepHalfClamped`.
-/

public section

open Finset Set
open scoped InnerProductSpace

namespace Papers.arxiv_2104_06675

section RationalVectors

/-- Canonical `ℚ`-linear embedding of `Fin n → ℚ` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ratToEuclidean (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] EuclideanSpace ℝ (Fin n) where
  toFun q := WithLp.toLp 2 fun i ↦ (q i : ℝ)
  map_add' p q := by ext i; simp
  map_smul' r q := by ext i; simp [Rat.smul_def]

/-- Definitional unfolding of `ratToEuclidean`. -/
theorem ratToEuclidean_def (n : ℕ) (q : Fin n → ℚ) :
    ratToEuclidean n q = WithLp.toLp 2 fun i ↦ (q i : ℝ) := rfl

@[simp, grind =]
theorem ratToEuclidean_apply {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    ratToEuclidean n q i = (q i : ℝ) := rfl

/-- `ratToEuclidean n` is injective. -/
theorem ratToEuclidean_injective (n : ℕ) : Function.Injective (ratToEuclidean n) := by
  intro p q hpq
  ext i
  exact Rat.cast_injective (congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hpq)

/-- Euclidean inner product of two embedded rational vectors equals the cast of their `ℚ`-dot
product. -/
@[simp]
theorem inner_ratToEuclidean {n : ℕ} (p q : Fin n → ℚ) :
    ⟪ratToEuclidean n p, ratToEuclidean n q⟫_ℝ = ((∑ i : Fin n, p i * q i : ℚ) : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, ratToEuclidean_apply, Rat.cast_sum, Rat.cast_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Squared Euclidean norm of `ratToEuclidean n q` is the rational sum of squares `∑ i, q i ^ 2`. -/
@[simp]
theorem norm_sq_ratToEuclidean {n : ℕ} (q : Fin n → ℚ) :
    ‖ratToEuclidean n q‖ ^ 2 = ((∑ i : Fin n, q i ^ 2 : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_ratToEuclidean]
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ (sq (q i : ℝ)).symm

/-- Predicate asserting that a vector `x : EuclideanSpace ℝ (Fin n)` has all rational coordinates
(lies in the range of `ratToEuclidean n`). -/
@[expose, nolint defsWithUnderscore]
def IsRationalVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ q : Fin n → ℚ, ratToEuclidean n q = x

/-- Definitional unfolding of `IsRationalVec`. -/
theorem isRationalVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsRationalVec x = ∃ q : Fin n → ℚ, ratToEuclidean n q = x := rfl

@[simp, grind =]
theorem isRationalVec_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    IsRationalVec x ↔ ∃ q : Fin n → ℚ, ratToEuclidean n q = x := Iff.rfl

/-- Every embedded rational vector `ratToEuclidean n q` satisfies `IsRationalVec`. -/
theorem isRationalVec_ratToEuclidean {n : ℕ} (q : Fin n → ℚ) :
    IsRationalVec (ratToEuclidean n q) := ⟨q, rfl⟩

end RationalVectors

section RationalSimplexAndLMO

/-- Rational scaled probability simplex `{q : Fin n → ℚ | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = r}`
(Section 4.3, `ProbabilitySimplexOracle{Rational{BigInt}}(r)`). -/
@[expose, nolint defsWithUnderscore]
def ratSimplex (n : ℕ) (r : ℚ) : Set (Fin n → ℚ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i : Fin n, q i = r}

/-- Definitional unfolding of `ratSimplex`. -/
theorem ratSimplex_def (n : ℕ) (r : ℚ) :
    ratSimplex n r = {q : Fin n → ℚ | (∀ i, 0 ≤ q i) ∧ ∑ i : Fin n, q i = r} := rfl

@[simp, grind =]
theorem mem_ratSimplex_iff {n : ℕ} {r : ℚ} {q : Fin n → ℚ} :
    q ∈ ratSimplex n r ↔ (∀ i, 0 ≤ q i) ∧ ∑ i : Fin n, q i = r := Iff.rfl

/-- Compatibility of `ratSimplex n r` with `scaledSimplex n (r : ℝ)` under `ratToEuclidean`. -/
theorem mem_ratToEuclidean_scaledSimplex_iff {n : ℕ} {r : ℚ} {q : Fin n → ℚ} :
    ratToEuclidean n q ∈ scaledSimplex n (r : ℝ) ↔ q ∈ ratSimplex n r := by
  simp only [mem_scaledSimplex_iff, mem_ratSimplex_iff, ratToEuclidean_apply]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ by exact_mod_cast hnn i, ?_⟩,
    fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ by exact_mod_cast hnn i, ?_⟩⟩
  · apply Rat.cast_injective (α := ℝ)
    simpa [Rat.cast_sum] using hsum
  · simpa [Rat.cast_sum] using congrArg (Rat.cast : ℚ → ℝ) hsum

/-- Uniform rational vector `fill(1 // n, n)` on `Fin n` (Section 4.3, lines 484–486). -/
@[expose, nolint defsWithUnderscore]
def uniformRatSimplex (n : ℕ) : Fin n → ℚ :=
  fun _ ↦ 1 / (n : ℚ)

/-- Definitional unfolding of `uniformRatSimplex`. -/
theorem uniformRatSimplex_def (n : ℕ) :
    uniformRatSimplex n = fun _ : Fin n ↦ 1 / (n : ℚ) := rfl

@[simp, grind =]
theorem uniformRatSimplex_apply (n : ℕ) (i : Fin n) :
    uniformRatSimplex n i = 1 / (n : ℚ) := rfl

/-- For `0 < n`, `uniformRatSimplex n` lies in the unit rational probability simplex
`ratSimplex n 1` (covering `n = 100`, `x = fill(big(1)//100, 100)`). -/
theorem uniformRatSimplex_mem (n : ℕ) [NeZero n] :
    uniformRatSimplex n ∈ ratSimplex n 1 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  refine ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg n), ?_⟩
  simp only [uniformRatSimplex_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hn0

/-- Rational probability-simplex LMO: given any **real** (possibly irrational) direction
`c : EuclideanSpace ℝ (Fin n)` and rational radius `r : ℚ`, selects `i* ∈ argmin_i c i` and
returns the rational basis multiple `Pi.single i* r : Fin n → ℚ`. -/
@[nolint defsWithUnderscore]
noncomputable def ratSimplexLMO {n : ℕ} [NeZero n] (r : ℚ)
    (c : EuclideanSpace ℝ (Fin n)) : Fin n → ℚ :=
  let iStar := (Finset.exists_min_image Finset.univ (fun i : Fin n ↦ c i)
    Finset.univ_nonempty).choose
  Pi.single iStar r

/-- `ratSimplexLMO r c` lies in `ratSimplex n r` for `0 ≤ r`. -/
theorem ratSimplexLMO_mem {n : ℕ} [NeZero n] {r : ℚ} (hr : 0 ≤ r)
    (c : EuclideanSpace ℝ (Fin n)) :
    ratSimplexLMO r c ∈ ratSimplex n r := by
  set iStar := (Finset.exists_min_image Finset.univ (fun i : Fin n ↦ c i)
    Finset.univ_nonempty).choose
  refine ⟨fun i ↦ ?_, ?_⟩
  · change 0 ≤ (Pi.single iStar r : Fin n → ℚ) i
    by_cases h : i = iStar
    · subst h; simp [hr]
    · simp [Pi.single_eq_of_ne h]
  · change ∑ i : Fin n, (Pi.single iStar r : Fin n → ℚ) i = r
    rw [Finset.sum_eq_single iStar]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ iStar) h

/-- Embedding `ratSimplexLMO r c` via `ratToEuclidean n` coincides identically with the real
`simplexLMO (r : ℝ) c`. -/
theorem ratToEuclidean_ratSimplexLMO {n : ℕ} [NeZero n] (r : ℚ)
    (c : EuclideanSpace ℝ (Fin n)) :
    ratToEuclidean n (ratSimplexLMO r c) = simplexLMO (r : ℝ) c := by
  ext j
  let hmin := Finset.exists_min_image Finset.univ (fun i : Fin n ↦ c i) Finset.univ_nonempty
  change ((Pi.single hmin.choose r : Fin n → ℚ) j : ℝ) =
    (r : ℝ) * (EuclideanSpace.single hmin.choose (1 : ℝ) j)
  simp only [EuclideanSpace.single, PiLp.single_apply]
  by_cases hj : j = hmin.choose
  · subst hj; simp
  · rw [Pi.single_eq_of_ne hj, ite_eq_right hj, Rat.cast_zero, mul_zero]

/-- `ratToEuclidean n (ratSimplexLMO r c)` is an exact LMO minimizer over `scaledSimplex n (r : ℝ)`
for any `0 ≤ r` and any real direction `c` (rational or irrational). -/
theorem isLinearMin_ratToEuclidean_ratSimplexLMO {n : ℕ} [NeZero n] {r : ℚ} (hr : 0 ≤ r)
    (c : EuclideanSpace ℝ (Fin n)) :
    IsLinearMin (scaledSimplex n (r : ℝ)) c (ratToEuclidean n (ratSimplexLMO r c)) := by
  rw [ratToEuclidean_ratSimplexLMO]
  exact isLinearMin_simplexLMO (by exact_mod_cast hr) c

end RationalSimplexAndLMO

section AgnosticRationalTrajectory

/-- Rational agnostic stepsize `2 / (t + 2) : ℚ` (Section 4.3, line 478). -/
@[expose, nolint defsWithUnderscore]
def ratAgnosticStepSize (t : ℕ) : ℚ := 2 / ((t : ℚ) + 2)

/-- Definitional unfolding of `ratAgnosticStepSize`. -/
theorem ratAgnosticStepSize_def (t : ℕ) : ratAgnosticStepSize t = 2 / ((t : ℚ) + 2) := rfl

/-- Casting `ratAgnosticStepSize t` to `ℝ` recovers `TauCeti.frankWolfeStepSize t`. -/
@[simp]
theorem ratAgnosticStepSize_cast (t : ℕ) :
    (ratAgnosticStepSize t : ℝ) = TauCeti.frankWolfeStepSize t := by
  rw [ratAgnosticStepSize_def, TauCeti.frankWolfeStepSize_def]
  push_cast
  rfl

/-- `ratAgnosticStepSize t` lies in `[0, 1]` in `ℚ`. -/
theorem ratAgnosticStepSize_mem_Icc (t : ℕ) : ratAgnosticStepSize t ∈ Icc (0 : ℚ) 1 := by
  rw [ratAgnosticStepSize_def]
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  linarith [(Nat.cast_nonneg t : (0 : ℚ) ≤ t)]

/-- Single rational Frank–Wolfe update `q + γ • (v - q)` in `Fin n → ℚ`. -/
@[expose, nolint defsWithUnderscore]
def ratFWUpdate {n : ℕ} (γ : ℚ) (q v : Fin n → ℚ) : Fin n → ℚ :=
  q + γ • (v - q)

/-- Definitional unfolding of `ratFWUpdate`. -/
theorem ratFWUpdate_def {n : ℕ} (γ : ℚ) (q v : Fin n → ℚ) :
    ratFWUpdate γ q v = q + γ • (v - q) := rfl

/-- Compatibility of `ratFWUpdate` with the real Frank–Wolfe step under `ratToEuclidean`. -/
@[simp]
theorem ratToEuclidean_ratFWUpdate {n : ℕ} (γ : ℚ) (q v : Fin n → ℚ) :
    ratToEuclidean n (ratFWUpdate γ q v) =
      ratToEuclidean n q + (γ : ℝ) • (ratToEuclidean n v - ratToEuclidean n q) := by
  ext i
  simp [ratFWUpdate_def, Rat.smul_def]

/-- Rational Frank–Wolfe iterate sequence generated from `q₀ : Fin n → ℚ` using any LMO
`lmo : EuclideanSpace ℝ (Fin n) → (Fin n → ℚ)` returning rational atoms from real gradients `g`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ratAgnosticIterates {n : ℕ} (g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)) (lmo : EuclideanSpace ℝ (Fin n) → (Fin n → ℚ))
    (q₀ : Fin n → ℚ) : ℕ → (Fin n → ℚ)
  | 0 => q₀
  | t + 1 =>
    let qt := ratAgnosticIterates g lmo q₀ t
    ratFWUpdate (ratAgnosticStepSize t) qt (lmo (g (ratToEuclidean n qt)))

@[simp, grind =]
theorem ratAgnosticIterates_zero {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (lmo : EuclideanSpace ℝ (Fin n) → (Fin n → ℚ)) (q₀ : Fin n → ℚ) :
    ratAgnosticIterates g lmo q₀ 0 = q₀ := rfl

@[simp, grind =]
theorem ratAgnosticIterates_succ {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (lmo : EuclideanSpace ℝ (Fin n) → (Fin n → ℚ)) (q₀ : Fin n → ℚ) (t : ℕ) :
    ratAgnosticIterates g lmo q₀ (t + 1) =
      ratFWUpdate (ratAgnosticStepSize t) (ratAgnosticIterates g lmo q₀ t)
        (lmo (g (ratToEuclidean n (ratAgnosticIterates g lmo q₀ t)))) := rfl

/-- **Rationality preservation under irrational gradients (Section 4.3, lines 477–482)**:
with `agnostic` stepsize `2 / (2 + t)` and any rational-atom LMO for `C ⊆ ℝ^n` (such as
`ratSimplexLMO r`), the embedded sequence `t ↦ ratToEuclidean n (ratAgnosticIterates g lmo q₀ t)`
is a genuine real `IsVanillaFWSeq` trajectory whose iterates are all exact rational vectors —
requiring zero rationality assumptions on the gradient `g`. -/
theorem isVanillaFWSeq_ratAgnostic {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (lmo : EuclideanSpace ℝ (Fin n) → (Fin n → ℚ))
    (hlmo : ∀ d, IsLinearMin C d (ratToEuclidean n (lmo d)))
    {q₀ : Fin n → ℚ} (hq₀ : ratToEuclidean n q₀ ∈ C) :
    let x : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ ratToEuclidean n (ratAgnosticIterates g lmo q₀ t)
    let v : ℕ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ ratToEuclidean n (lmo (g (x t)))
    IsVanillaFWSeq C g TauCeti.frankWolfeStepSize x v ∧ ∀ t, IsRationalVec (x t) := by
  intro x v
  refine ⟨⟨hq₀, fun t ↦ ⟨hlmo (g (x t)), ?_⟩⟩,
    fun t ↦ ⟨ratAgnosticIterates g lmo q₀ t, rfl⟩⟩
  simp only [x, v, ratAgnosticIterates_succ, ratToEuclidean_ratFWUpdate, ratAgnosticStepSize_cast]

/-- End-to-end exact rational optimization theorem on `scaledSimplex n (r : ℝ)` (`0 ≤ r`):
starting from `uniformRatSimplex n` (when `r = 1`) or any `q₀ ∈ ratSimplex n r`, all agnostic FW
iterates remain in `ratSimplex n r` and enjoy the `O(1 / t)` primal convergence rate on any
convex `L`-smooth objective `f` (even with irrational gradients). -/
theorem sub_le_ratAgnostic_scaledSimplex {n : ℕ} [NeZero n] {r : ℚ} (hr : 0 ≤ r)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ConvexOn ℝ (scaledSimplex n (r : ℝ)) f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {q₀ : Fin n → ℚ} (hq₀ : q₀ ∈ ratSimplex n r)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ scaledSimplex n (r : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    let q := ratAgnosticIterates g (ratSimplexLMO r) q₀
    (∀ k, q k ∈ ratSimplex n r) ∧
      f (ratToEuclidean n (q t)) - f xStar ≤
        2 * (L * Metric.diam (scaledSimplex n (r : ℝ)) ^ 2) / ((t : ℝ) + 2) := by
  intro q
  have hCconv : Convex ℝ (scaledSimplex n (r : ℝ)) := convex_scaledSimplex n (r : ℝ)
  have hCbdd : Bornology.IsBounded (scaledSimplex n (r : ℝ)) :=
    (isCompact_scaledSimplex n (r : ℝ)).isBounded
  have hq0_real : ratToEuclidean n q₀ ∈ scaledSimplex n (r : ℝ) :=
    mem_ratToEuclidean_scaledSimplex_iff.2 hq₀
  have hfw := (isVanillaFWSeq_ratAgnostic g (ratSimplexLMO r)
    (isLinearMin_ratToEuclidean_ratSimplexLMO hr) hq0_real).1
  refine ⟨fun k ↦ mem_ratToEuclidean_scaledSimplex_iff.1
    (hfw.mem_of_mem_Icc hCconv TauCeti.frankWolfeStepSize_mem_Icc k), ?_⟩
  exact sub_le_of_isVanillaFWSeq_agnostic hCconv hCbdd hf hsmooth hfw hxStar ht

end AgnosticRationalTrajectory

section RationalShortStep

/-- Verbatim unclamped `rationalshortstep` formula from Section 4.3, line 491:
`⟪g, x - v⟫_ℝ / (2 * L * ‖x - v‖ ^ 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rationalShortstepRaw {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L : ℝ) (g x v : X) : ℝ :=
  ⟪g, x - v⟫_ℝ / (2 * L * ‖x - v‖ ^ 2)

/-- Definitional unfolding of `rationalShortstepRaw`. -/
theorem rationalShortstepRaw_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L : ℝ) (g x v : X) :
    rationalShortstepRaw L g x v = ⟪g, x - v⟫_ℝ / (2 * L * ‖x - v‖ ^ 2) := rfl

/-- Clamped variant of `main.tex` line 491 (bounded to `[0, 1]`):
`min 1 (⟪g, x - v⟫_ℝ / (2 * L * ‖x - v‖ ^ 2))` (`0` when `‖x - v‖ ^ 2 = 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rationalShortstepHalfClamped {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (L : ℝ) (g x v : X) : ℝ :=
  if ‖x - v‖ ^ 2 = 0 then 0 else min 1 (⟪g, x - v⟫_ℝ / (2 * L * ‖x - v‖ ^ 2))

/-- Definitional unfolding of `rationalShortstepHalfClamped`. -/
theorem rationalShortstepHalfClamped_def {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (L : ℝ) (g x v : X) :
    rationalShortstepHalfClamped L g x v =
      if ‖x - v‖ ^ 2 = 0 then 0 else min 1 (⟪g, x - v⟫_ℝ / (2 * L * ‖x - v‖ ^ 2)) := rfl

/-- Exact `L`-smoothness quadratic-minimizing clamped short-step:
`min 1 (⟪g, x - v⟫_ℝ / (L * ‖x - v‖ ^ 2))` (`0` when `‖x - v‖ ^ 2 = 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rationalShortstepSharp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (L : ℝ) (g x v : X) : ℝ :=
  if ‖x - v‖ ^ 2 = 0 then 0 else min 1 (⟪g, x - v⟫_ℝ / (L * ‖x - v‖ ^ 2))

/-- Definitional unfolding of `rationalShortstepSharp`. -/
theorem rationalShortstepSharp_def {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (L : ℝ) (g x v : X) :
    rationalShortstepSharp L g x v =
      if ‖x - v‖ ^ 2 = 0 then 0 else min 1 (⟪g, x - v⟫_ℝ / (L * ‖x - v‖ ^ 2)) := rfl

/-- Purely rational computation of `rationalShortstepHalfClamped` on `Fin n → ℚ`. -/
@[nolint defsWithUnderscore]
def ratShortstepHalfClamped {n : ℕ} (L : ℚ) (g x v : Fin n → ℚ) : ℚ :=
  let diffSq : ℚ := ∑ i : Fin n, (x i - v i) ^ 2
  if diffSq = 0 then 0
  else min 1 ((∑ i : Fin n, g i * (x i - v i)) / (2 * L * diffSq))

/-- Purely rational computation of `rationalShortstepSharp` on `Fin n → ℚ`. -/
@[nolint defsWithUnderscore]
def ratShortstepSharp {n : ℕ} (L : ℚ) (g x v : Fin n → ℚ) : ℚ :=
  let diffSq : ℚ := ∑ i : Fin n, (x i - v i) ^ 2
  if diffSq = 0 then 0
  else min 1 ((∑ i : Fin n, g i * (x i - v i)) / (L * diffSq))

/-- **Rationality of `rationalShortstepHalfClamped` (Section 4.3, lines 489–494)**: when `L`, `g`,
`x`, and `v` are rational, `rationalShortstepHalfClamped` equals the cast of
`ratShortstepHalfClamped L g x v : ℚ` (avoiding square roots because the denominator uses the
squared norm `‖x - v‖ ^ 2`). -/
theorem rationalShortstepHalfClamped_cast_eq {n : ℕ} (L : ℚ) (g x v : Fin n → ℚ) :
    rationalShortstepHalfClamped (L : ℝ) (ratToEuclidean n g)
      (ratToEuclidean n x) (ratToEuclidean n v) =
      (ratShortstepHalfClamped L g x v : ℝ) := by
  have hsub : ratToEuclidean n x - ratToEuclidean n v = ratToEuclidean n (x - v) :=
    (map_sub (ratToEuclidean n) x v).symm
  rw [rationalShortstepHalfClamped, ratShortstepHalfClamped, hsub, inner_ratToEuclidean,
    norm_sq_ratToEuclidean]
  by_cases hsq : (∑ i : Fin n, (x i - v i) ^ 2 : ℚ) = 0
  · have hsq_sub : ((∑ i : Fin n, (x - v) i ^ 2 : ℚ) : ℝ) = 0 := by exact_mod_cast hsq
    rw [ite_eq_left hsq_sub, ite_eq_left hsq, Rat.cast_zero]
  · have hsq_sub : ((∑ i : Fin n, (x - v) i ^ 2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hsq
    rw [ite_eq_right hsq_sub, ite_eq_right hsq]
    simp only [Pi.sub_apply]
    push_cast
    rfl

/-- **Rationality of `rationalShortstepSharp`**: when `L`, `g`, `x`, and `v` are rational,
`rationalShortstepSharp` equals the cast of `ratShortstepSharp L g x v : ℚ`. -/
theorem rationalShortstepSharp_cast_eq {n : ℕ} (L : ℚ) (g x v : Fin n → ℚ) :
    rationalShortstepSharp (L : ℝ) (ratToEuclidean n g)
      (ratToEuclidean n x) (ratToEuclidean n v) =
      (ratShortstepSharp L g x v : ℝ) := by
  have hsub : ratToEuclidean n x - ratToEuclidean n v = ratToEuclidean n (x - v) :=
    (map_sub (ratToEuclidean n) x v).symm
  rw [rationalShortstepSharp, ratShortstepSharp, hsub, inner_ratToEuclidean,
    norm_sq_ratToEuclidean]
  by_cases hsq : (∑ i : Fin n, (x i - v i) ^ 2 : ℚ) = 0
  · have hsq_sub : ((∑ i : Fin n, (x - v) i ^ 2 : ℚ) : ℝ) = 0 := by exact_mod_cast hsq
    rw [ite_eq_left hsq_sub, ite_eq_left hsq, Rat.cast_zero]
  · have hsq_sub : ((∑ i : Fin n, (x - v) i ^ 2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hsq
    rw [ite_eq_right hsq_sub, ite_eq_right hsq]
    simp only [Pi.sub_apply]
    push_cast
    rfl

/-- Both `rationalShortstepHalfClamped` and `rationalShortstepSharp` lie in `[0, 1]` whenever
`0 ≤ L` and `0 ≤ ⟪g, x - v⟫_ℝ` (in particular, whenever `x ∈ C` and `v` is an LMO atom). -/
theorem rationalShortstep_mem_Icc {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {L : ℝ} (hL : 0 ≤ L) {g x v : X} (hgap : 0 ≤ ⟪g, x - v⟫_ℝ) :
    rationalShortstepHalfClamped L g x v ∈ Icc (0 : ℝ) 1 ∧
      rationalShortstepSharp L g x v ∈ Icc (0 : ℝ) 1 := by
  constructor
  · unfold rationalShortstepHalfClamped
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨le_min zero_le_one (div_nonneg hgap (by positivity)), min_le_left _ _⟩
  · unfold rationalShortstepSharp
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨le_min zero_le_one (div_nonneg hgap (by positivity)), min_le_left _ _⟩

/-- **Exact minimization of the `L`-smoothness upper bound on `[0, 1]`**: for `0 < L` and
`0 ≤ ⟪g, x - v⟫_ℝ`, `γ* = rationalShortstepSharp L g x v` minimizes the quadratic smoothness
model `γ ↦ f x + γ * ⟪g, v - x⟫_ℝ + L / 2 * (γ ^ 2 * ‖v - x‖ ^ 2)` over `γ ∈ [0, 1]`. -/
theorem isMinOn_smooth_quad_rationalShortstepSharp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {L : ℝ} (hL : 0 < L) (f : X → ℝ) {g x v : X}
    (hgap : 0 ≤ ⟪g, x - v⟫_ℝ) :
    let γStar := rationalShortstepSharp L g x v
    γStar ∈ Icc (0 : ℝ) 1 ∧
      IsMinOn (fun γ : ℝ ↦ f x + γ * ⟪g, v - x⟫_ℝ + L / 2 * (γ ^ 2 * ‖v - x‖ ^ 2))
        (Icc 0 1) γStar := by
  intro γStar
  have hmem := (rationalShortstep_mem_Icc hL.le hgap).2
  refine ⟨hmem, fun γ hγ ↦ ?_⟩
  change f x + γStar * ⟪g, v - x⟫_ℝ + L / 2 * (γStar ^ 2 * ‖v - x‖ ^ 2) ≤
    f x + γ * ⟪g, v - x⟫_ℝ + L / 2 * (γ ^ 2 * ‖v - x‖ ^ 2)
  have hinner_neg : ⟪g, v - x⟫_ℝ = -⟪g, x - v⟫_ℝ := by
    rw [show v - x = -(x - v) by abel, inner_neg_right]
  have hnorm_symm : ‖v - x‖ = ‖x - v‖ := norm_sub_rev v x
  rw [hinner_neg, hnorm_symm]
  by_cases hsq0 : ‖x - v‖ ^ 2 = 0
  · have hxv : x = v := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
    subst hxv
    have hγ0 : γStar = 0 := by simp [γStar, rationalShortstepSharp]
    simp [hγ0]
  · have hsq_pos : 0 < ‖x - v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hsq0)
    set G := ⟪g, x - v⟫_ℝ
    set A := L * ‖x - v‖ ^ 2
    have hA_pos : 0 < A := mul_pos hL hsq_pos
    have hL_term (t : ℝ) : L / 2 * (t ^ 2 * ‖x - v‖ ^ 2) = (A / 2) * t ^ 2 := by
      dsimp only [A]; ring
    rw [hL_term γStar, hL_term γ]
    have hγStar : γStar = min 1 (G / A) := by
      simp [γStar, rationalShortstepSharp, hsq0, G, A]
    rw [hγStar]
    rcases le_total 1 (G / A) with hge | hle
    · rw [min_eq_left hge]
      have hGA : A ≤ G := by simpa only [one_mul] using (le_div_iff₀ hA_pos).1 hge
      have hdiff : (f x + γ * -G + A / 2 * γ ^ 2) - (f x + 1 * -G + A / 2 * 1 ^ 2) =
          (1 - γ) * (G - A * ((1 + γ) / 2)) := by ring
      have h1 : (1 + γ) / 2 ≤ 1 := by linarith [hγ.2]
      have h2 : A * ((1 + γ) / 2) ≤ A := by nlinarith [hA_pos]
      have h3 : 0 ≤ 1 - γ := sub_nonneg.2 hγ.2
      have h4 : 0 ≤ (1 - γ) * (G - A * ((1 + γ) / 2)) :=
        mul_nonneg h3 (by linarith)
      linarith
    · rw [min_eq_right hle]
      have hdiff : (f x + γ * -G + A / 2 * γ ^ 2) -
          (f x + (G / A) * -G + A / 2 * (G / A) ^ 2) =
          (A / 2) * (γ - G / A) ^ 2 := by
        field_simp [hA_pos.ne']
        ring
      have hnn : 0 ≤ (A / 2) * (γ - G / A) ^ 2 := by positivity
      linarith

/-- One-step descent guarantee for `rationalShortstepSharp` on an `L`-smooth objective (`0 < L`). -/
theorem apply_le_of_rationalShortstepSharp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {L : ℝ} (hL : 0 < L) {f : X → ℝ} {g : X → X}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {x v : X} (hgap : 0 ≤ ⟪g x, x - v⟫_ℝ) :
    let γ := rationalShortstepSharp L (g x) x v
    f (x + γ • (v - x)) ≤
      f x - (1 / 2) * min (⟪g x, x - v⟫_ℝ) (⟪g x, x - v⟫_ℝ ^ 2 / (L * ‖x - v‖ ^ 2)) := by
  intro γ
  have hmem := (rationalShortstep_mem_Icc hL.le hgap).2
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x (x + γ • (v - x))
  have hstep_sub : (x + γ • (v - x)) - x = γ • (v - x) := add_sub_cancel_left _ _
  have hinner_step : ⟪g x, (x + γ • (v - x)) - x⟫_ℝ = -γ * ⟪g x, x - v⟫_ℝ := by
    rw [hstep_sub, inner_smul_right, show v - x = -(x - v) by abel, inner_neg_right]
    ring
  have hnorm_step : ‖(x + γ • (v - x)) - x‖ ^ 2 = γ ^ 2 * ‖x - v‖ ^ 2 := by
    rw [hstep_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hmem.1, norm_sub_rev v x, mul_pow]
  rw [hinner_step, hnorm_step] at hquad
  by_cases hsq0 : ‖x - v‖ ^ 2 = 0
  · have hxv : x = v := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
    subst hxv
    have hγ0 : γ = 0 := by simp [γ, rationalShortstepSharp]
    simp [hγ0]
  · have hsq_pos : 0 < ‖x - v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hsq0)
    set G := ⟪g x, x - v⟫_ℝ
    set A := L * ‖x - v‖ ^ 2
    have hA_pos : 0 < A := mul_pos hL hsq_pos
    have hL_term : L / 2 * (γ ^ 2 * ‖x - v‖ ^ 2) = (A / 2) * γ ^ 2 := by
      dsimp only [A]; ring
    rw [hL_term] at hquad
    have hγ_eq : γ = min 1 (G / A) := by simp [γ, rationalShortstepSharp, hsq0, G, A]
    change f (x + γ • (v - x)) ≤ f x - (1 / 2) * min G (G ^ 2 / A)
    rcases le_total 1 (G / A) with hge | hle
    · have hγ1 : γ = 1 := by rw [hγ_eq, min_eq_left hge]
      have hGA : A ≤ G := by simpa only [one_mul] using (le_div_iff₀ hA_pos).1 hge
      have hmin_eq : min G (G ^ 2 / A) = G := min_eq_left (by
        rw [le_div_iff₀ hA_pos]; nlinarith)
      rw [hγ1] at hquad ⊢
      rw [hmin_eq]
      linarith
    · have hγ_div : γ = G / A := by rw [hγ_eq, min_eq_right hle]
      have hGA : G ≤ A := (div_le_one hA_pos).1 hle
      have hmin_eq : min G (G ^ 2 / A) = G ^ 2 / A := min_eq_right (by
        rw [div_le_iff₀ hA_pos]; nlinarith [hgap])
      have hval : -(G / A) * G + A / 2 * (G / A) ^ 2 = -(1 / 2) * (G ^ 2 / A) := by
        field_simp [hA_pos.ne']
        ring
      rw [hγ_div] at hquad ⊢
      rw [hmin_eq]
      linarith

/-- One-step descent guarantee for the clamped paper formula `rationalShortstepHalfClamped`
(`min 1 (⟪g x, x - v⟫_ℝ / (2 * L * ‖x - v‖ ^ 2))`) on an `L`-smooth objective (`0 < L`). -/
theorem apply_le_of_rationalShortstepHalfClamped {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {L : ℝ} (hL : 0 < L) {f : X → ℝ} {g : X → X}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {x v : X} (hgap : 0 ≤ ⟪g x, x - v⟫_ℝ) :
    let γ := rationalShortstepHalfClamped L (g x) x v
    f (x + γ • (v - x)) ≤
      f x - (3 / 8) * min (⟪g x, x - v⟫_ℝ) (⟪g x, x - v⟫_ℝ ^ 2 / (L * ‖x - v‖ ^ 2)) := by
  intro γ
  have hmem := (rationalShortstep_mem_Icc hL.le hgap).1
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x (x + γ • (v - x))
  have hstep_sub : (x + γ • (v - x)) - x = γ • (v - x) := add_sub_cancel_left _ _
  have hinner_step : ⟪g x, (x + γ • (v - x)) - x⟫_ℝ = -γ * ⟪g x, x - v⟫_ℝ := by
    rw [hstep_sub, inner_smul_right, show v - x = -(x - v) by abel, inner_neg_right]
    ring
  have hnorm_step : ‖(x + γ • (v - x)) - x‖ ^ 2 = γ ^ 2 * ‖x - v‖ ^ 2 := by
    rw [hstep_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hmem.1, norm_sub_rev v x, mul_pow]
  rw [hinner_step, hnorm_step] at hquad
  by_cases hsq0 : ‖x - v‖ ^ 2 = 0
  · have hxv : x = v := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
    subst hxv
    have hγ0 : γ = 0 := by simp [γ, rationalShortstepHalfClamped]
    simp [hγ0]
  · have hsq_pos : 0 < ‖x - v‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hsq0)
    set G := ⟪g x, x - v⟫_ℝ
    set A := L * ‖x - v‖ ^ 2
    have hA_pos : 0 < A := mul_pos hL hsq_pos
    have hL_term : L / 2 * (γ ^ 2 * ‖x - v‖ ^ 2) = (A / 2) * γ ^ 2 := by
      dsimp only [A]; ring
    rw [hL_term] at hquad
    have hγ_eq : γ = min 1 (G / (2 * A)) := by
      simp only [γ, rationalShortstepHalfClamped, hsq0, ↓reduceIte, G, A]
      ring_nf
    change f (x + γ • (v - x)) ≤ f x - (3 / 8) * min G (G ^ 2 / A)
    rcases le_total 1 (G / (2 * A)) with hge | hle
    · have hγ1 : γ = 1 := by rw [hγ_eq, min_eq_left hge]
      have h2A : 2 * A ≤ G := by simpa only [one_mul] using (le_div_iff₀ (by positivity)).1 hge
      have hmin_eq : min G (G ^ 2 / A) = G := min_eq_left (by
        rw [le_div_iff₀ hA_pos]; nlinarith)
      rw [hγ1] at hquad ⊢
      rw [hmin_eq]
      linarith
    · have hγ_div : γ = G / (2 * A) := by rw [hγ_eq, min_eq_right hle]
      have hmin_le : min G (G ^ 2 / A) ≤ G ^ 2 / A := min_le_right _ _
      have hval : -(G / (2 * A)) * G + A / 2 * (G / (2 * A)) ^ 2 = -(3 / 8) * (G ^ 2 / A) := by
        field_simp [hA_pos.ne']
        ring
      rw [hγ_div] at hquad ⊢
      linarith

end RationalShortStep

end Papers.arxiv_2104_06675
