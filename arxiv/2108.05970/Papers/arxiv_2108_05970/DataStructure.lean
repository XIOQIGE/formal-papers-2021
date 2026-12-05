module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Tom Gur, Igor Shinkar,
   "Derandomization of Cell Sampling", arXiv:2108.05970, https://arxiv.org/abs/2108.05970.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2108_05970.Defs
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_05970.HypergraphDense
import Papers.arxiv_2108_05970.MultigraphDense
import Papers.arxiv_2108_05970.Tadpole

/-!
# Data Structure Lower Bounds (Section 4 & Theorem 1)

This module formalizes Section 4 and **Theorem 1 (``)** of Alexander Golovnev,
Tom Gur, and Igor Shinkar, *Derandomization of Cell Sampling* (`arXiv:2108.05970`):

* **Counting lemma for `k`-wise independent problems**: any non-adaptive static data structure
  solving a `k`-wise independent function `f : (Fin n → F) → Fin m → F` cannot answer `|S| + 1`
  queries from any set `S` of `|S| < k` memory cells.
* **Parity-check matrices & explicit `k`-wise independent construction**: linear codes of minimum
  distance `≥ k + 1` yield `k`-wise independent linear problems; Vandermonde matrices over
  `FiniteField.Extension F p r` (with `r = max 1 (Nat.clog |F| m)`) yield an explicit
  `(n / r)`-wise independent problem over every finite field `F` (achieving `n`-wise independence
  when `m ≤ |F|`, and `Ω(n / log₂ n)`-wise independence for `m = poly(n)`).
* **Quantitative space lower bounds** for `t = 2` and `t ≥ 3` against any `k`-wise independent
  problem, combining with the explicit problem to prove **Theorem 1** (`thm_main_ds`).

## Main definitions

* `Papers.arxiv_2108_05970.explicitExtensionDegree`: extension degree
  `max 1 (Nat.clog (Fintype.card F) m)`.
* `Papers.arxiv_2108_05970.explicitKWiseMatrix`: explicit `n × m` parity-check matrix over `F`
  obtained by expanding a Vandermonde matrix over `FiniteField.Extension F (ringChar F) r`.
* `Papers.arxiv_2108_05970.explicitKWiseProblem`: explicit static data structure problem
  `fun x ↦ (explicitKWiseMatrix F n m)ᵀ *ᵥ x`.

## Main results

* `Papers.arxiv_2108_05970.spannedQueryCount_le_card_of_isKWiseIndependent`: no `S` with
  `|S| < k` spans `≥ |S| + 1` queries.
* `Papers.arxiv_2108_05970.isKWiseIndependentHash_of_isParityCheckMatrix`: parity-check matrix
  of a linear code with minimum distance `≥ k + 1` is `k`-wise independent.
* `Papers.arxiv_2108_05970.isKWiseIndependentHash_explicitKWiseProblem`: the explicit problem
  is `(n / explicitExtensionDegree F m)`-wise independent.
* `Papers.arxiv_2108_05970.space_lower_bound_two_of_isKWiseIndependent`: `t = 2` space bound
  `s ≥ m - 16 * m * log₂(s) / k`.
* `Papers.arxiv_2108_05970.space_lower_bound_ge_three_of_isKWiseIndependent`: `t ≥ 3` space
  bound `s ≥ (m / 3)^(1 / (t - 1)) * (k / (2^(t + 3) * log₂(s)))^((t - 2) / (t - 1))`.
* `Papers.arxiv_2108_05970.thm_main_ds_part1`, `Papers.arxiv_2108_05970.thm_main_ds_part2`,
  `Papers.arxiv_2108_05970.thm_main_ds`: **Theorem 1** (``).
-/

public section

namespace Papers.arxiv_2108_05970

open Finset Matrix
open scoped BigOperators

section KWiseCounting

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Every `k`-wise independent function `f : (Fin n → F) → Fin m → F` surjects onto `T → F` on
every subset `T` of at most `k` queries. -/
theorem surjective_restrict_of_isKWiseIndependent {k n m : ℕ}
    {f : (Fin n → F) → Fin m → F} (hf : Cslib.Probability.IsKWiseIndependentHash k f)
    {T : Finset (Fin m)} (hT : T.card ≤ k) :
    Function.Surjective fun x : Fin n → F ↦ T.restrict (f x) := by
  intro y
  have hdens : Finset.dens {x : Fin n → F | T.restrict (f x) = y} =
      ((Fintype.card F : ℚ≥0) ^ T.card)⁻¹ :=
    hf.dens_filter_restrict_eq hT y
  have hne : Finset.dens {x : Fin n → F | T.restrict (f x) = y} ≠ 0 := by
    rw [hdens]
    have hpos : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by
      exact_mod_cast Fintype.card_pos (α := F)
    exact inv_ne_zero (pow_ne_zero _ hpos.ne')
  obtain ⟨x, hx⟩ := Finset.dens_ne_zero.mp hne
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- **Counting lemma (Section 4)**: If a non-adaptive data structure `D` solves a `k`-wise
independent function `f : (Fin n → F) → Fin m → F`, then no subset `S` of fewer than `k` memory
cells can span more than `|S|` queries. -/
theorem spannedQueryCount_le_card_of_isKWiseIndependent {k n m s t : ℕ}
    {f : (Fin n → F) → Fin m → F} (hf : Cslib.Probability.IsKWiseIndependentHash k f)
    (D : NonAdaptiveStaticDS F n m s t) (hD : D.Solves f)
    (S : Finset (Fin s)) (hSk : S.card < k) :
    D.spannedQueryCount S ≤ S.card := by
  by_contra hgt
  push Not at hgt
  have hge : S.card + 1 ≤ (D.spannedQueries S).card := by
    rw [← D.spannedQueryCount_eq_card]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge
  have hT_le_k : T.card ≤ k := by omega
  have hsurj_f := surjective_restrict_of_isKWiseIndependent hf hT_le_k
  -- Factor `x ↦ T.restrict (f x)` through `x ↦ S.restrict (D.preprocess x)`.
  let decode : (S → F) → (T → F) := fun mem q ↦
    D.answer q.1 fun c ↦ mem ⟨c.1, (D.mem_spannedQueries_iff.mp (hT_sub q.2)) c.2⟩
  have hsurj_dec : Function.Surjective decode := by
    intro y
    obtain ⟨x, hx⟩ := hsurj_f y
    refine ⟨S.restrict (D.preprocess x), ?_⟩
    funext q
    have h1 : decode (S.restrict (D.preprocess x)) q = D.eval x q.1 := by
      rw [D.eval_eq]; rfl
    rw [h1, hD.eval_eq x q.1]
    exact congrFun hx q
  have hcard_le := Fintype.card_le_of_surjective decode hsurj_dec
  simp only [Fintype.card_fun, Fintype.card_coe, hT_card] at hcard_le
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hlt : Fintype.card F ^ S.card < Fintype.card F ^ (S.card + 1) :=
    Nat.pow_lt_pow_right hq_gt (Nat.lt_succ_self S.card)
  omega

/-- Immediate consequence of the counting lemma: any data structure solving a `k`-wise independent
problem with `m` queries uses at least `min m k` memory cells. -/
theorem min_le_space_of_isKWiseIndependent {k n m s t : ℕ}
    {f : (Fin n → F) → Fin m → F} (hf : Cslib.Probability.IsKWiseIndependentHash k f)
    (D : NonAdaptiveStaticDS F n m s t) (hD : D.Solves f) :
    min m k ≤ s := by
  by_cases hsk : s < k
  · have h := spannedQueryCount_le_card_of_isKWiseIndependent hf D hD Finset.univ
      (by simpa using hsk)
    rw [D.spannedQueryCount_univ, Finset.card_univ, Fintype.card_fin] at h
    exact (min_le_left m k).trans h
  · exact (min_le_right m k).trans (Nat.le_of_not_lt hsk)

end KWiseCounting

section ParityCheckConstruction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- If every `≤ k` columns of `M : Matrix (Fin n) (Fin m) F` are linearly independent over `F`,
then the linear map `x ↦ Mᵀ *ᵥ x` is `k`-wise independent. -/
theorem isKWiseIndependentHash_of_cols_linearIndependent {k n m : ℕ}
    (M : Matrix (Fin n) (Fin m) F)
    (hli : ∀ T : Finset (Fin m), T.card ≤ k → LinearIndependent F (fun j : T ↦ M.col j.1)) :
    Cslib.Probability.IsKWiseIndependentHash k (fun x : Fin n → F ↦ Mᵀ *ᵥ x) := by
  refine Cslib.Probability.isKWiseIndependentHash_of_surjective
    (Matrix.mulVecLin Mᵀ).toAddMonoidHom fun T hT ↦ ?_
  let N : Matrix (Fin n) T F := M.submatrix id Subtype.val
  let L : (Fin n → F) →ₗ[F] (T → F) := Matrix.mulVecLin Nᵀ
  have hL_eq : ∀ x : Fin n → F, L x = T.restrict (Mᵀ *ᵥ x) := by
    intro x; funext j
    simp [L, N, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  suffices hsurj : Function.Surjective L by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, (hL_eq x).symm.trans hx⟩
  -- Prove `L` is surjective via rank equality `Nᵀ.rank = N.rank = |T|`.
  have hN_inj : Function.Injective (Matrix.mulVecLin N) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hsum : ∑ j : T, v j • M.col j.1 = 0 := by
      funext i
      have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
      simpa [mul_comm] using hi
    have hzero := (Fintype.linearIndependent_iff.mp (hli T hT)) v hsum
    funext j
    exact hzero j
  have hrank_N : N.rank = Fintype.card T := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hN_inj, Module.finrank_fintype_fun_eq_card]
  have hrank_L : Module.finrank F (LinearMap.range L) = Module.finrank F (T → F) := by
    change Nᵀ.rank = Module.finrank F (T → F)
    rw [Matrix.rank_transpose, hrank_N, Module.finrank_fintype_fun_eq_card]
  have htop : LinearMap.range L = ⊤ := Submodule.eq_top_of_finrank_eq hrank_L
  rw [← LinearMap.range_eq_top]
  exact htop

/-- **Section 4 coding criterion**: The parity-check matrix `M : Matrix (Fin n) (Fin m) F` of a
linear code `C` with minimum Hamming distance at least `k + 1` defines a `k`-wise independent
function `x ↦ Mᵀ *ᵥ x`. -/
theorem isKWiseIndependentHash_of_isParityCheckMatrix {k n m : ℕ}
    {C : TauCeti.LinearCode F (Fin m)} {M : Matrix (Fin n) (Fin m) F}
    (hM : C.IsParityCheckMatrix M)
    (hd : k + 1 ≤ (C : Set (Fin m → F)).hammingMinDist) :
    Cslib.Probability.IsKWiseIndependentHash k (fun x : Fin n → F ↦ Mᵀ *ᵥ x) := by
  refine isKWiseIndependentHash_of_cols_linearIndependent M fun T hT ↦ ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let v : Fin m → F := fun i ↦ if hi : i ∈ T then c ⟨i, hi⟩ else 0
  have hv_mem : v ∈ C := by
    rw [← (TauCeti.LinearCode.isParityCheckMatrix_def C M).mp hM, Matrix.checkedBy_def,
      LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext r
    have hr := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Pi.zero_apply] at hr
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    calc ∑ i : Fin m, M r i * v i
        = ∑ i ∈ T, M r i * v i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ ?_
          simp [v, hi]
      _ = ∑ i : T, M r i.1 * c i := by
          rw [← Finset.sum_attach T (fun i ↦ M r i * v i)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [v, i.2]
      _ = ∑ i : T, c i * M r i.1 := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = 0 := hr
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hdist : (C : Set (Fin m → F)).hammingMinDist ≤ hammingNorm v :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hv_mem hv_ne
    have hnorm_le : hammingNorm v ≤ T.card := by
      rw [hammingNorm]
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      by_contra hiT
      exact hi.2 (by simp [v, hiT])
    omega
  have hj0 : v j.1 = 0 := congrFun hv_zero j.1
  simpa [v, j.2] using hj0

/-- Explicit `n × m` Vandermonde matrix associated with an injection `α : Fin m ↪ F`. -/
def vandermondeMatrix {n m : ℕ} (α : Fin m ↪ F) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦ (α j) ^ (i : ℕ)

/-- **Section 4 large-field Vandermonde remark**: When `m ≤ |F|` and `α : Fin m ↪ F`, the
Vandermonde linear map `x ↦ (vandermondeMatrix α)ᵀ *ᵥ x` is `n`-wise independent. -/
theorem isKWiseIndependentHash_vandermonde {n m : ℕ} (α : Fin m ↪ F) :
    Cslib.Probability.IsKWiseIndependentHash n
      (fun x : Fin n → F ↦ (vandermondeMatrix α)ᵀ *ᵥ x) := by
  refine isKWiseIndependentHash_of_cols_linearIndependent (vandermondeMatrix α) fun T hT ↦ ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f : Fin T.card → F := fun r ↦ α (e r).1
  let v : Fin T.card → F := fun r ↦ c (e r)
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦
    e.injective (Subtype.ext (α.injective h))
  have hv_zero : v = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj fun i ↦ ?_
    have hi_lt : (i : ℕ) < n := lt_of_lt_of_le i.2 hT
    have hrow := congrFun hc ⟨i.1, hi_lt⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      vandermondeMatrix, Matrix.of_apply, Pi.zero_apply] at hrow
    rw [← Equiv.sum_comp e fun j : T ↦ c j * α j.1 ^ (i : ℕ)] at hrow
    exact hrow
  intro j
  have h := congrFun hv_zero (e.symm j)
  simpa [v] using h

end ParityCheckConstruction

section ExplicitConstruction

/-- Extension degree `r = max 1 (Nat.clog |F| m)` chosen so that `|F|^r ≥ m`. -/
def explicitExtensionDegree (F : Type*) [Fintype F] (m : ℕ) : ℕ :=
  max 1 (Nat.clog (Fintype.card F) m)

/-- `explicitExtensionDegree F m` is always at least `1`. -/
theorem one_le_explicitExtensionDegree (F : Type*) [Fintype F] (m : ℕ) :
    1 ≤ explicitExtensionDegree F m :=
  le_max_left 1 _

/-- For every finite field `F` and every `m`, `m ≤ |F| ^ (explicitExtensionDegree F m)`. -/
theorem le_card_pow_explicitExtensionDegree (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    m ≤ Fintype.card F ^ explicitExtensionDegree F m :=
  (Nat.le_pow_clog Fintype.one_lt_card m).trans
    (Nat.pow_le_pow_right Fintype.card_pos (le_max_right 1 _))

/-- Expand the first `n / r` Vandermonde rows of `α : Fin m → E` in an `F`-basis `b` of `E`,
padding any remaining rows up to `n` with zeros. -/
private noncomputable def matrixFromExt {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (hr : 0 < r) (b : Module.Basis (Fin r) F E) (n : ℕ) {m : ℕ} (α : Fin m → E) :
    Matrix (Fin n) (Fin m) F :=
  Matrix.of fun row j ↦
    if row.1 / r < n / r then
      b.repr ((α j) ^ (row.1 / r)) ⟨row.1 % r, Nat.mod_lt _ hr⟩
    else 0

/-- Any `≤ n / r` columns of `matrixFromExt hr b n α` are linearly independent over `F` whenever
`α` is injective. -/
private lemma matrixFromExt_cols_linearIndependent {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (hr : 0 < r) (b : Module.Basis (Fin r) F E) (n : ℕ) {m : ℕ} (α : Fin m → E)
    (hα : Function.Injective α) (T : Finset (Fin m)) (hT : T.card ≤ n / r) :
    LinearIndependent F (fun j : T ↦ (matrixFromExt hr b n α).col j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set k := n / r
  have hsumE : ∀ a : ℕ, a < k → ∑ j : T, algebraMap F E (c j) * (α j.1) ^ a = 0 := by
    intro a ha
    apply b.repr.injective
    ext u
    rw [map_zero, Finsupp.zero_apply]
    have hrow_lt : a * r + u.1 < n := by
      have hkr : k * r ≤ n := Nat.div_mul_le_self n r
      have h1 : (a + 1) * r ≤ k * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt ha)
      have h2 : a * r + u.1 < (a + 1) * r := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left u.2 (a * r)
      omega
    have hdiv : (a * r + u.1) / r = a := by
      rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt u.2, add_zero]
    have hmod : (a * r + u.1) % r = u.1 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
    have hrow := congrFun hc ⟨a * r + u.1, hrow_lt⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Pi.zero_apply] at hrow
    have hmat_entry : ∀ j : T,
        matrixFromExt hr b n α ⟨a * r + u.1, hrow_lt⟩ j.1 = b.repr ((α j.1) ^ a) u := by
      intro j
      have ha' : a < n / r := ha
      simp only [matrixFromExt, Matrix.of_apply, hdiv, ha', ↓reduceIte]
      exact congrArg (fun idx ↦ b.repr ((α j.1) ^ a) idx) (Fin.ext hmod)
    let φ : E →ₗ[F] F := (Finsupp.lapply u).comp b.repr.toLinearMap
    have hlin : (b.repr (∑ j : T, algebraMap F E (c j) * (α j.1) ^ a)) u =
        ∑ j : T, c j * (b.repr ((α j.1) ^ a)) u := by
      have hsmul : ∑ j : T, algebraMap F E (c j) * (α j.1) ^ a =
          ∑ j : T, c j • (α j.1) ^ a := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]
      change φ (∑ j : T, algebraMap F E (c j) * (α j.1) ^ a) = _
      rw [hsmul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      rfl
    rw [hlin]
    simpa [hmat_entry] using hrow
  let eqT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let fE : Fin T.card → E := fun i ↦ α (eqT i).1
  let vE : Fin T.card → E := fun i ↦ algebraMap F E (c (eqT i))
  have hfE_inj : Function.Injective fE := fun i₁ i₂ h ↦
    eqT.injective (Subtype.ext (hα h))
  have hvE_zero : vE = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hfE_inj fun i ↦ ?_
    have hi_k : (i : ℕ) < k := lt_of_lt_of_le i.2 hT
    have h := hsumE i.1 hi_k
    rw [← Equiv.sum_comp eqT fun j : T ↦ algebraMap F E (c j) * (α j.1) ^ (i : ℕ)] at h
    exact h
  intro j
  have h := congrFun hvE_zero (eqT.symm j)
  have h0 : algebraMap F E (c j) = 0 := by simpa [vE] using h
  exact (RingHom.injective (algebraMap F E)) (h0.trans (map_zero _).symm)

/-- Explicit `n × m` parity-check matrix over any finite field `F`, obtained by taking the first
`n / r` powers of `m` distinct elements in `E = FiniteField.Extension F (ringChar F) r`
(where `r = explicitExtensionDegree F m`) and expanding each `E`-entry in an `F`-basis of `E`. -/
noncomputable def explicitKWiseMatrix (F : Type*) [Field F] [Fintype F] (n m : ℕ) :
    Matrix (Fin n) (Fin m) F :=
  let r := explicitExtensionDegree F m
  have : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  have : NeZero r := ⟨Nat.ne_of_gt (one_le_explicitExtensionDegree F m)⟩
  let E := FiniteField.Extension F (ringChar F) r
  have : Fintype E := Fintype.ofFinite E
  have : DecidableEq E := Classical.decEq E
  have hcardE : m ≤ Fintype.card E := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, ← Fintype.card_eq_nat_card]
    exact le_card_pow_explicitExtensionDegree F m
  let eE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  let α : Fin m → E := fun j ↦ eE.symm (Fin.castLE hcardE j)
  let b : Module.Basis (Fin r) F E :=
    (Module.finBasis F E).reindex (finCongr (FiniteField.finrank_extension F (ringChar F) r))
  matrixFromExt (one_le_explicitExtensionDegree F m) b n α

/-- Explicit static data structure problem over any finite field `F` with `n` inputs and `m`
queries: multiply the input vector `x ∈ F^n` by `(explicitKWiseMatrix F n m)ᵀ`. -/
noncomputable def explicitKWiseProblem (F : Type*) [Field F] [Fintype F] (n m : ℕ) :
    (Fin n → F) → Fin m → F :=
  fun x ↦ (explicitKWiseMatrix F n m)ᵀ *ᵥ x

/-- Any `≤ n / explicitExtensionDegree F m` columns of `explicitKWiseMatrix F n m` are linearly
independent over `F`. -/
private lemma explicitKWiseMatrix_cols_linearIndependent (F : Type*) [Field F] [Fintype F]
    (n m : ℕ) (T : Finset (Fin m)) (hT : T.card ≤ n / explicitExtensionDegree F m) :
    LinearIndependent F (fun j : T ↦ (explicitKWiseMatrix F n m).col j.1) := by
  have : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  have : NeZero (explicitExtensionDegree F m) :=
    ⟨Nat.ne_of_gt (one_le_explicitExtensionDegree F m)⟩
  unfold explicitKWiseMatrix
  dsimp only
  refine matrixFromExt_cols_linearIndependent (one_le_explicitExtensionDegree F m) _ n _ ?_ T hT
  intro j₁ j₂ h
  exact Fin.castLE_injective _ ((@Fintype.equivFin _ (Fintype.ofFinite _)).symm.injective h)

/-- **Main explicit `k`-wise independence theorem**: for every finite field `F` and all `n, m`,
`explicitKWiseProblem F n m` is `(n / explicitExtensionDegree F m)`-wise independent. -/
theorem isKWiseIndependentHash_explicitKWiseProblem (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n m : ℕ) :
    Cslib.Probability.IsKWiseIndependentHash (n / explicitExtensionDegree F m)
      (explicitKWiseProblem F n m) :=
  isKWiseIndependentHash_of_cols_linearIndependent (explicitKWiseMatrix F n m)
    (explicitKWiseMatrix_cols_linearIndependent F n m)

end ExplicitConstruction

section GeneralKWiseLowerBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Section 4, `t = 2` quantitative bound**: For any `k`-wise independent function `f` (`k ≥ 2`),
every `2`-probe non-adaptive data structure solving `f` satisfies
`s ≥ m - 16 * m * log₂(s) / k`. -/
theorem space_lower_bound_two_of_isKWiseIndependent {k n m s : ℕ} (hk : 2 ≤ k)
    {f : (Fin n → F) → Fin m → F} (hf : Cslib.Probability.IsKWiseIndependentHash k f)
    (D : NonAdaptiveStaticDS F n m s 2) (hD : D.Solves f) :
    (m : ℝ) - 16 * (m : ℝ) * Real.logb 2 s / (k : ℝ) ≤ (s : ℝ) := by
  by_cases hs2 : s < 2
  · have hsk : s < k := lt_of_lt_of_le hs2 hk
    have hcount := spannedQueryCount_le_card_of_isKWiseIndependent hf D hD Finset.univ
      (by simpa using hsk)
    rw [D.spannedQueryCount_univ, Finset.card_univ, Fintype.card_fin] at hcount
    have hms : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcount
    have hlog0 : Real.logb 2 (s : ℝ) = 0 := by
      interval_cases s
      · simp
      · simp
    rw [hlog0, mul_zero, zero_div, sub_zero]
    exact hms
  · push Not at hs2
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 s := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]
      exact_mod_cast hs2
    by_cases hk_small : (k : ℝ) ≤ 16 * Real.logb 2 s
    · have hge1 : (1 : ℝ) ≤ 16 * Real.logb 2 s / (k : ℝ) :=
        (one_le_div hk_pos).mpr hk_small
      have hmul : (m : ℝ) ≤ (m : ℝ) * (16 * Real.logb 2 s / (k : ℝ)) :=
        le_mul_of_one_le_right (Nat.cast_nonneg m) hge1
      have heq : (m : ℝ) * (16 * Real.logb 2 s / (k : ℝ)) =
          16 * (m : ℝ) * Real.logb 2 s / (k : ℝ) := by ring
      linarith
    · push Not at hk_small
      set ε : ℝ := 16 * Real.logb 2 s / (k : ℝ)
      have hε_pos : 0 < ε := by positivity
      have hε_lt1 : ε < 1 := (div_lt_one hk_pos).mpr hk_small
      have hm_lt : (m : ℝ) < (s : ℝ) * (1 + ε) := by
        by_contra hm_ge
        push Not at hm_ge
        let G := D.toMultigraph (by omega : 0 < s)
        have hV : 2 ≤ Fintype.card (Fin s) := by simpa using hs2
        have hE : (Fintype.card (Fin s) : ℝ) * (1 + ε) ≤ (Fintype.card (Fin m) : ℝ) := by
          simpa using hm_ge
        obtain ⟨S, hS_card, hS_edges⟩ := thm_main_graph_part1 G ⟨hε_pos, hε_lt1.le⟩ hV hE
        simp only [Fintype.card_fin] at hS_card
        have h1_lt : (1 : ℝ) < 1 / ε := (one_lt_div hε_pos).mpr hε_lt1
        have hceil_lt : (Nat.ceil (1 / ε) : ℝ) < 2 * (1 / ε) := by
          have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / ε)
          linarith
        have hS_lt_k : (S.card : ℝ) < (k : ℝ) := by
          have h1 : 8 * Real.logb 2 s * (Nat.ceil (1 / ε) : ℝ) <
              8 * Real.logb 2 s * (2 * (1 / ε)) :=
            mul_lt_mul_of_pos_left hceil_lt (by positivity)
          have h2 : 8 * Real.logb 2 s * (2 * (1 / ε)) = (k : ℝ) := by
            dsimp [ε]; field_simp; ring
          linarith
        have hSk : S.card < k := by exact_mod_cast hS_lt_k
        have hupper := spannedQueryCount_le_card_of_isKWiseIndependent hf D hD S hSk
        have hlower : spannedEdgeCount G S ≤ D.spannedQueryCount S :=
          D.spannedEdgeCount_toMultigraph_le (by omega : 0 < s) S
        omega
      have h1 : (m : ℝ) * (1 - ε) ≤ (s : ℝ) := by
        have hprod : (m : ℝ) * (1 - ε) ≤ (s : ℝ) * (1 + ε) * (1 - ε) :=
          mul_le_mul_of_nonneg_right hm_lt.le (by linarith)
        have hsq : (s : ℝ) * (1 + ε) * (1 - ε) ≤ (s : ℝ) := by
          have : (s : ℝ) * (1 + ε) * (1 - ε) = (s : ℝ) - (s : ℝ) * ε ^ 2 := by ring
          nlinarith [sq_nonneg ε]
        exact hprod.trans hsq
      have heq : (m : ℝ) * (1 - ε) = (m : ℝ) - 16 * (m : ℝ) * Real.logb 2 s / (k : ℝ) := by
        dsimp [ε]; ring
      linarith

/-- Corollary of the `t = 2` bound replacing `log₂(s)` on the left-hand side with
`log₂(max m 1)`. -/
theorem space_lower_bound_two_of_isKWiseIndependent' {k n m s : ℕ} (hk : 2 ≤ k)
    {f : (Fin n → F) → Fin m → F} (hf : Cslib.Probability.IsKWiseIndependentHash k f)
    (D : NonAdaptiveStaticDS F n m s 2) (hD : D.Solves f) :
    (m : ℝ) - 16 * (m : ℝ) * Real.logb 2 (max m 1 : ℕ) / (k : ℝ) ≤ (s : ℝ) := by
  by_cases hms : m ≤ s
  · have h1 : (1 : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right m 1
    have hlog_nn : 0 ≤ Real.logb 2 ((max m 1 : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) h1
    have hterm_nn : 0 ≤ 16 * (m : ℝ) * Real.logb 2 ((max m 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
    have hms_r : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hms
    linarith
  · push Not at hms
    have hbase := space_lower_bound_two_of_isKWiseIndependent hk hf D hD
    by_cases hs0 : s = 0
    · subst hs0
      have hcount := spannedQueryCount_le_card_of_isKWiseIndependent hf D hD Finset.univ
        (by simpa using (show 0 < k by omega))
      rw [D.spannedQueryCount_univ, Finset.card_univ, Fintype.card_fin] at hcount
      omega
    · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
      have hsm : (s : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by
        exact_mod_cast (le_of_lt hms).trans (le_max_left m 1)
      have hlog_le : Real.logb 2 (s : ℝ) ≤ Real.logb 2 ((max m 1 : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hs_pos hsm
      have hdiv_le : 16 * (m : ℝ) * Real.logb 2 s / (k : ℝ) ≤
          16 * (m : ℝ) * Real.logb 2 ((max m 1 : ℕ) : ℝ) / (k : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      linarith

/-- **Section 4, `t ≥ 3` quantitative bound (line 318)**: For any `(k + 1)`-wise independent
function `f`, `t ≥ 3`, and `2^(t + 2) * log₂(s) ≤ k ≤ s`, every `t`-probe non-adaptive data
structure solving `f` satisfies
`s ≥ (m / 3)^(1 / (t - 1)) * (k / (2^(t + 3) * log₂(s)))^((t - 2) / (t - 1))`. -/
theorem space_lower_bound_ge_three_of_isKWiseIndependent {k n m s t : ℕ} (ht : 3 ≤ t)
    {f : (Fin n → F) → Fin m → F} (hf : Cslib.Probability.IsKWiseIndependentHash (k + 1) f)
    (D : NonAdaptiveStaticDS F n m s t) (hD : D.Solves f)
    (hs : 2 ≤ s) (hk_lo : (2 : ℝ) ^ (t + 2) * Real.logb 2 s ≤ (k : ℝ)) (hk_hi : k ≤ s) :
    ((m : ℝ) / 3) ^ ((1 : ℝ) / ((t : ℝ) - 1)) *
        ((k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s)) ^ (((t : ℝ) - 2) / ((t : ℝ) - 1)) ≤
      (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]
    exact_mod_cast hs
  have hlog_pos : (0 : ℝ) < Real.logb 2 s := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ (t + 2) := by positivity
    nlinarith
  -- By Theorem 2 Part 2, `m` must be strictly below the threshold `3 * s * (...)^(t - 2)`.
  have hm_lt :
      (m : ℝ) <
        3 * (s : ℝ) * ((2 : ℝ) ^ (t + 3) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) := by
    by_contra hm_ge
    push Not at hm_ge
    let H := D.toMultiHypergraph
    have hV : H.verts.card = s := by simp [H]
    have hE : H.edges.card = m := by simp [H]
    obtain ⟨S, _, hS_le, hS_edges⟩ := thm_main_graph_part2 ht H
      D.isTHypergraph_toMultiHypergraph (by rw [hV]; exact hs)
      (by rw [hV]; exact hk_lo) (by rw [hV]; exact hk_hi) (by rw [hV, hE]; exact hm_ge)
    rw [hV, D.spannedHyperedgeCount_toMultiHypergraph] at hS_edges
    have hgap_ge2 : (2 : ℝ) ≤ (k : ℝ) / ((2 : ℝ) ^ (t + 1) * Real.logb 2 s) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow : (2 : ℝ) ^ (t + 2) = 2 * (2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
      rw [hpow] at hk_lo
      linarith
    have hgt : S.card + 1 ≤ D.spannedQueryCount S := by
      have h1 : (S.card : ℝ) + 1 < (D.spannedQueryCount S : ℝ) := by linarith
      have h2 : ((S.card + 1 : ℕ) : ℝ) < (D.spannedQueryCount S : ℝ) := by push_cast; linarith
      exact Nat.le_of_lt (Nat.cast_lt.mp h2)
    have hupper := spannedQueryCount_le_card_of_isKWiseIndependent hf D hD S (by omega)
    omega
  -- Rearrange `m < 3 * s^(t - 1) * (2^(t+3) * log₂(s) / k)^(t - 2)` and raise to `1 / (t - 1)`.
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have ht2_cast : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hpow_le :
      ((m : ℝ) / 3) * ((k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s)) ^ (t - 2) ≤
        (s : ℝ) ^ (t - 1) := by
    have hrewrite :
        3 * (s : ℝ) * ((2 : ℝ) ^ (t + 3) * (s : ℝ) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) =
          3 * (s : ℝ) ^ (t - 1) * ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) := by
      have hmul : (2 : ℝ) ^ (t + 3) * (s : ℝ) * Real.logb 2 s / (k : ℝ) =
          (s : ℝ) * ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) := by ring
      rw [hmul, mul_pow]
      have hs_pow : (s : ℝ) * (s : ℝ) ^ (t - 2) = (s : ℝ) ^ (t - 1) := by
        rw [← pow_succ', show t - 2 + 1 = t - 1 by omega]
      linarith [show 3 * (s : ℝ) * ((s : ℝ) ^ (t - 2) *
          ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) ^ (t - 2)) =
          3 * ((s : ℝ) * (s : ℝ) ^ (t - 2)) *
            ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) by ring,
        congrArg (fun x ↦ 3 * x * ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) ^ (t - 2)) hs_pow]
    rw [hrewrite] at hm_lt
    have hinv : ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) *
        ((k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s)) ^ (t - 2) = 1 := by
      rw [← mul_pow]
      have h1 : ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) *
          ((k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s)) = 1 := by field_simp
      rw [h1, one_pow]
    have hmul := mul_le_mul_of_nonneg_right hm_lt.le
      (by positivity : 0 ≤ ((k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s)) ^ (t - 2))
    have hcancel :
        3 * (s : ℝ) ^ (t - 1) * ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) *
            ((k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s)) ^ (t - 2) =
          3 * (s : ℝ) ^ (t - 1) := by
      calc 3 * (s : ℝ) ^ (t - 1) * ((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) *
              ((k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s)) ^ (t - 2)
          = 3 * (s : ℝ) ^ (t - 1) *
              (((2 : ℝ) ^ (t + 3) * Real.logb 2 s / (k : ℝ)) ^ (t - 2) *
                ((k : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 s)) ^ (t - 2)) := by ring
        _ = 3 * (s : ℝ) ^ (t - 1) := by rw [hinv, mul_one]
    rw [hcancel] at hmul
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le
    (by positivity : (0 : ℝ) ≤ 1 / ((t : ℝ) - 1))
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ((k : ℝ) / _), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (s : ℝ), ← Real.rpow_mul hs_pos.le,
    ht1_cast, ht2_cast, mul_one_div_cancel ht1_pos.ne', Real.rpow_one] at hrpow
  have hexp : ((t : ℝ) - 2) * (1 / ((t : ℝ) - 1)) = ((t : ℝ) - 2) / ((t : ℝ) - 1) := by ring
  rw [hexp] at hrpow
  exact hrpow

end GeneralKWiseLowerBounds

section MainTheoremOne

/-- Elementary inequality: `1 / 2 ≤ Real.log 2`. -/
private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
  have hexp_sq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp_lt : Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9
    linarith
  nlinarith [Real.exp_pos (1 / 2)]

/-- Elementary inequality: for every `x > 0`, `Real.logb 2 x ≤ 8 * x ^ (1 / 4 : ℝ)`. -/
private lemma logb_two_le_eight_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ 8 * x ^ ((1 : ℝ) / 4) := by
  set u : ℝ := x ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx _
  have hu4 : u ^ (4 : ℕ) = x := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hlog_x : Real.log x = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hlog_u : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hlog_le : Real.log x ≤ 4 * u := by linarith
  rw [Real.logb]
  have hlog2 := half_le_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

/-- Upper bound `explicitExtensionDegree F m ≤ log₂(m) + 1` for every finite field `F` and
every `m ≥ 1`. -/
private lemma explicitExtensionDegree_le_logb_add_one (F : Type*) [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    (explicitExtensionDegree F m : ℝ) ≤ Real.logb 2 m + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  unfold explicitExtensionDegree
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ?_
  have hclog_le2 : Nat.clog (Fintype.card F) m ≤ Nat.clog 2 m := by
    refine Nat.clog_le_of_le_pow ?_
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    exact (Nat.le_pow_clog (by norm_num : 1 < 2) m).trans (Nat.pow_le_pow_left hq2 _)
  have hclog2_le : (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · set c := Nat.clog 2 m
      have hc_pos : 1 ≤ c := by
        by_contra hc0
        have hc_eq : c = 0 := by omega
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m
        rw [show Nat.clog 2 m = 0 from hc_eq, pow_zero] at hle
        omega
      have hpow_lt : 2 ^ (c - 1) < m := by
        by_contra hge
        push Not at hge
        have hle : c ≤ c - 1 := Nat.clog_le_of_le_pow hge
        omega
      have hpow_lt_r : (2 : ℝ) ^ ((c - 1 : ℕ) : ℝ) < (m : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hpow_lt
      have hlt_log : ((c - 1 : ℕ) : ℝ) < Real.logb 2 m :=
        (Real.lt_logb_iff_rpow_lt (by norm_num) hm_pos).mpr hpow_lt_r
      rw [Nat.cast_sub hc_pos, Nat.cast_one] at hlt_log
      linarith
  have hle_r : (Nat.clog (Fintype.card F) m : ℝ) ≤ (Nat.clog 2 m : ℝ) := by exact_mod_cast hclog_le2
  linarith

/-- Quantitative parameter helper: for `C ≥ 1`, `d ≥ 1`, `A = log₂(C) + d + 1`, and
`n ≥ max (Nat.ceil C) (Nat.ceil ((256 * A^2)^4) + 2)`, any `m` with `1 ≤ m ≤ C * n^d` satisfies:
1. `explicitExtensionDegree F m ≤ A * log₂(n)`,
2. `k = n / explicitExtensionDegree F m ≥ n / (2 * A * log₂(n)) ≥ 4`,
3. `k - 1 ≥ n / (4 * A * log₂(n))`,
4. `log₂(m) ≤ A * log₂(n)`,
5. `n^(1/4) ≥ 256 * A^2` and `log₂(n) ≥ 40`. -/
private lemma explicit_k_bounds (F : Type*) [Field F] [Fintype F]
    {C : ℝ} (hC : 1 ≤ C) {d : ℕ} (hd : 1 ≤ d) :
    let A : ℝ := Real.logb 2 C + (d : ℝ) + 1
    let n₀ : ℕ := max (Nat.ceil C) (Nat.ceil ((256 * A ^ 2) ^ (4 : ℕ)) + 2)
    2 ≤ A ∧
    ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ C * (n : ℝ) ^ d →
      let k := n / explicitExtensionDegree F m
      (explicitExtensionDegree F m : ℝ) ≤ A * Real.logb 2 n ∧
      Real.logb 2 m ≤ A * Real.logb 2 n ∧
      (n : ℝ) / (2 * A * Real.logb 2 n) ≤ (k : ℝ) ∧
      4 ≤ k ∧
      (n : ℝ) / (4 * A * Real.logb 2 n) ≤ ((k - 1 : ℕ) : ℝ) ∧
      256 * A ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) ∧
      (40 : ℝ) ≤ Real.logb 2 n ∧
      C ≤ (n : ℝ) := by
  intro A n₀
  have hlogC_nn : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hA2 : 2 ≤ A := by dsimp [A]; linarith
  refine ⟨hA2, fun n hn m hm1 hm_le ↦ ?_⟩
  have hA_pos : 0 < A := by linarith
  have hC_le_n : C ≤ (n : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hn_ge_pow : (256 * A ^ 2) ^ (4 : ℕ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((256 * A ^ 2) ^ (4 : ℕ)) ≤ n :=
      (Nat.le_add_right _ 2).trans ((le_max_right _ _).trans hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hn_ge2 : 2 ≤ n := (Nat.le_add_left 2 _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hu_ge : 256 * A ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hn_ge_pow (by positivity : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have hn_ge_2_40 : (2 : ℝ) ^ (40 : ℝ) ≤ (n : ℝ) := by
    have h1024 : (2 : ℝ) ^ (10 : ℕ) ≤ 256 * A ^ 2 := by nlinarith
    have h40 : ((2 : ℝ) ^ (10 : ℕ)) ^ (4 : ℕ) ≤ (256 * A ^ 2) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1024 4
    have hpow_eq : ((2 : ℝ) ^ (10 : ℕ)) ^ (4 : ℕ) = (2 : ℝ) ^ (40 : ℝ) := by norm_num
    linarith
  have hlogn_ge40 : (40 : ℝ) ≤ Real.logb 2 n :=
    (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mpr hn_ge_2_40
  have hlogn_pos : 0 < Real.logb 2 n := by linarith
  have hlogm_le : Real.logb 2 m ≤ A * Real.logb 2 n := by
    have h1 : Real.logb 2 m ≤ Real.logb 2 (C * (n : ℝ) ^ d) :=
      Real.logb_le_logb_of_le (by norm_num) hm_pos hm_le
    rw [Real.logb_mul (by linarith) (by positivity), Real.logb_pow] at h1
    have h2 : Real.logb 2 C ≤ Real.logb 2 C * Real.logb 2 n :=
      le_mul_of_one_le_right hlogC_nn (by linarith)
    dsimp [A]
    linarith
  have hr_le : (explicitExtensionDegree F m : ℝ) ≤ A * Real.logb 2 n := by
    have h1 := explicitExtensionDegree_le_logb_add_one F hm1
    have h2 : Real.logb 2 m ≤ Real.logb 2 C + (d : ℝ) * Real.logb 2 n := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hm_pos hm_le
      rw [Real.logb_mul (by linarith) (by positivity), Real.logb_pow] at this
      exact this
    have h3 : Real.logb 2 C + 1 ≤ (Real.logb 2 C + 1) * Real.logb 2 n :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    dsimp [A]
    linarith
  -- Show `n / (A * log₂(n)) ≥ 8`, hence `k = n / r ≥ n / (2 * A * log₂(n)) ≥ 4`.
  have hratio_ge8 : (8 : ℝ) ≤ (n : ℝ) / (A * Real.logb 2 n) := by
    set u := (n : ℝ) ^ ((1 : ℝ) / 4)
    have hlog_u : Real.logb 2 n ≤ 8 * u := logb_two_le_eight_mul_rpow_quarter hn_pos
    have hu4 : u ^ (4 : ℕ) = (n : ℝ) := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [le_div_iff₀ (by positivity)]
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
    have h8A : 64 * A ≤ u ^ (3 : ℕ) := by
      have hu_ge1 : 1 ≤ u := by nlinarith
      have h1 : 64 * A ≤ u := by nlinarith
      nlinarith [sq_nonneg u]
    calc 8 * (A * Real.logb 2 n)
        ≤ 8 * (A * (8 * u)) := by nlinarith
      _ = (64 * A) * u := by ring
      _ ≤ u ^ (3 : ℕ) * u := by nlinarith
      _ = u ^ (4 : ℕ) := by ring
      _ = (n : ℝ) := hu4
  set r := explicitExtensionDegree F m
  have hr_pos : 0 < r := one_le_explicitExtensionDegree F m
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hdiv_ge : (n : ℝ) / (r : ℝ) - 1 < ((n / r : ℕ) : ℝ) := by
    have hlt : n < (n / r + 1) * r := by
      have := Nat.lt_div_mul_add hr_pos (a := n)
      linarith [Nat.add_mul (n / r) 1 r]
    have hlt_r : (n : ℝ) < (((n / r : ℕ) : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hlt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hr_pos_r]
    exact hlt_r
  have hnr_ge : (n : ℝ) / (A * Real.logb 2 n) ≤ (n : ℝ) / (r : ℝ) :=
    div_le_div_of_nonneg_left hn_pos.le hr_pos_r hr_le
  have hk_ge_half : (n : ℝ) / (2 * A * Real.logb 2 n) ≤ ((n / r : ℕ) : ℝ) := by
    have h1 : (n : ℝ) / (2 * A * Real.logb 2 n) =
        (1 / 2 : ℝ) * ((n : ℝ) / (A * Real.logb 2 n)) := by
      field_simp
    linarith
  have hk4_r : (4 : ℝ) ≤ ((n / r : ℕ) : ℝ) := by linarith
  have hk4 : 4 ≤ n / r := by exact_mod_cast hk4_r
  have hk1_ge : (n : ℝ) / (4 * A * Real.logb 2 n) ≤ (((n / r - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (n : ℝ) / (4 * A * Real.logb 2 n) =
        (1 / 2 : ℝ) * ((n : ℝ) / (2 * A * Real.logb 2 n)) := by
      field_simp; norm_num
    linarith
  exact ⟨hr_le, hlogm_le, hk_ge_half, hk4, hk1_ge, hu_ge, hlogn_ge40, hC_le_n⟩

/-- **Theorem 1, Item 1 (``)**: For every finite field `F` and polynomial
parameter `m ≤ C * n^d`, there exist `K > 0` and `n₀` such that for all `n ≥ n₀` and
`1 ≤ m ≤ C * n^d`, every non-adaptive static data structure solving `explicitKWiseProblem F n m`
with query time `t = 2` requires space `s ≥ m - K * (m * (log₂ n)^2 / n)` (i.e., `m - Õ(m / n)`).
-/
theorem thm_main_ds_part1 (F : Type*) [Field F] [Fintype F]
    {C : ℝ} (hC : 1 ≤ C) {d : ℕ} (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ C * (n : ℝ) ^ d →
      ∀ s : ℕ, ∀ D : NonAdaptiveStaticDS F n m s 2,
        D.Solves (explicitKWiseProblem F n m) →
        (m : ℝ) - K * ((m : ℝ) * (Real.logb 2 n) ^ 2 / (n : ℝ)) ≤ (s : ℝ) := by
  classical
  set A : ℝ := Real.logb 2 C + (d : ℝ) + 1
  set n₀ : ℕ := max (Nat.ceil C) (Nat.ceil ((256 * A ^ 2) ^ (4 : ℕ)) + 2)
  obtain ⟨hA2, hbounds⟩ := explicit_k_bounds F hC hd
  refine ⟨32 * A ^ 2, by positivity, n₀, fun n hn m hm1 hm_le s D hD ↦ ?_⟩
  obtain ⟨_, hlogm_le, hk_ge, hk4, _, _, hlogn40, _⟩ := hbounds n hn m hm1 hm_le
  set k := n / explicitExtensionDegree F m
  have hf := isKWiseIndependentHash_explicitKWiseProblem F n m
  have hbase := space_lower_bound_two_of_isKWiseIndependent' (by omega : 2 ≤ k) hf D hD
  have hmax : max m 1 = m := max_eq_left hm1
  rw [hmax] at hbase
  have hlogn_pos : 0 < Real.logb 2 n := by linarith
  have hn2 : 2 ≤ n := (Nat.le_add_left 2 _).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_le :
      16 * (m : ℝ) * Real.logb 2 m / (k : ℝ) ≤
        32 * A ^ 2 * ((m : ℝ) * (Real.logb 2 n) ^ 2 / (n : ℝ)) := by
    have hnum : 16 * (m : ℝ) * Real.logb 2 m ≤ 16 * (m : ℝ) * (A * Real.logb 2 n) :=
      mul_le_mul_of_nonneg_left hlogm_le (by positivity)
    have hden_pos : (0 : ℝ) < (n : ℝ) / (2 * A * Real.logb 2 n) := by positivity
    calc 16 * (m : ℝ) * Real.logb 2 m / (k : ℝ)
        ≤ 16 * (m : ℝ) * (A * Real.logb 2 n) / (k : ℝ) :=
          div_le_div_of_nonneg_right hnum hk_pos.le
      _ ≤ 16 * (m : ℝ) * (A * Real.logb 2 n) / ((n : ℝ) / (2 * A * Real.logb 2 n)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hk_ge
      _ = 32 * A ^ 2 * ((m : ℝ) * (Real.logb 2 n) ^ 2 / (n : ℝ)) := by field_simp; ring
  linarith

/-- **Theorem 1, Item 2 (``)**: For every finite field `F` and polynomial
parameter `n ≤ m ≤ C * n^d`, there exist `c > 0` and `n₀` (uniformly independent of `t ≥ 3`) such
that for every `t ≥ 3`, `n ≥ n₀`, and `n ≤ m ≤ C * n^d`, every non-adaptive static data structure
solving `explicitKWiseProblem F n m` with query time `t` requires space
`s ≥ c * n * (m / n)^(1 / (t - 1)) / (2^t * log₂(n) * log₂(m))`. -/
theorem thm_main_ds_part2 (F : Type*) [Field F] [Fintype F]
    {C : ℝ} (hC : 1 ≤ C) {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ t ≥ 3, ∀ n ≥ n₀, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ C * (n : ℝ) ^ d →
      ∀ s : ℕ, ∀ D : NonAdaptiveStaticDS F n m s t,
        D.Solves (explicitKWiseProblem F n m) →
        c * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) /
            ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m) ≤ (s : ℝ) := by
  classical
  set A : ℝ := Real.logb 2 C + (d : ℝ) + 1
  set n₀ : ℕ := max (Nat.ceil C) (Nat.ceil ((256 * A ^ 2) ^ (4 : ℕ)) + 2)
  obtain ⟨hA2, hbounds⟩ := explicit_k_bounds F hC hd
  set c : ℝ := min (1 / (96 * A)) (1 / (16 * A * (2 : ℝ) ^ (8 * d)))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, n₀, fun t ht n hn m hnm hm_le s D hD ↦ ?_⟩
  have hn2 : 2 ≤ n := (Nat.le_add_left 2 _).trans ((le_max_right _ _).trans hn)
  have hn_pos_nat : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := hn_pos_nat.trans hnm
  obtain ⟨_, hlogm_le, hk_ge, hk4, hk1_ge, hu_ge, hlogn40, hC_le_n⟩ := hbounds n hn m hm1 hm_le
  set k := n / explicitExtensionDegree F m
  set k' := k - 1
  have hf := isKWiseIndependentHash_explicitKWiseProblem F n m
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.logb 2 n := by linarith
  have hlogm_ge40 : (40 : ℝ) ≤ Real.logb 2 m :=
    hlogn40.trans (Real.logb_le_logb_of_le (by norm_num) hn_pos (by exact_mod_cast hnm))
  have hlogm_pos : 0 < Real.logb 2 m := by linarith
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have ht1_ge2 : (2 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  -- Always `k ≤ s` since `k ≤ n ≤ m` and `min m k ≤ s`.
  have hk_le_n : k ≤ n := Nat.div_le_self n _
  have hk_le_s : k ≤ s := by
    have hmin := min_le_space_of_isKWiseIndependent hf D hD
    rw [min_eq_right (hk_le_n.trans hnm)] at hmin
    exact hmin
  have hs_ge4 : 4 ≤ s := hk4.trans hk_le_s
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hlog_s_pos : 0 < Real.logb 2 s := by
    have : (1 : ℝ) ≤ Real.logb 2 s := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hs_pos, Real.rpow_one]
      exact_mod_cast (show 2 ≤ s by omega)
    linarith
  -- Split into the 3 exhaustive cases on `s`.
  by_cases hms : m ≤ s
  · -- Case 1: `m ≤ s`. Trivial since `(m / n)^(1 / (t - 1)) ≤ m / n` and denominator `≥ 1`.
    have hmn_ge1 : (1 : ℝ) ≤ (m : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr (by exact_mod_cast hnm)
    have hrpow_le : ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (m : ℝ) / (n : ℝ) := by
      calc ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))
          ≤ ((m : ℝ) / (n : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hmn_ge1 ((div_le_one ht1_pos).mpr (by linarith))
        _ = (m : ℝ) / (n : ℝ) := Real.rpow_one _
    have hnum_le : (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (m : ℝ) := by
      calc (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))
          ≤ (n : ℝ) * ((m : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hrpow_le hn_pos.le
        _ = (m : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    have hden_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m := by
      have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ t * Real.logb 2 n :=
        one_le_mul_of_one_le_of_one_le h2t (by linarith)
      exact one_le_mul_of_one_le_of_one_le h12 (by linarith)
    have hc_le1 : c ≤ 1 := (min_le_left _ _).trans (by
      rw [div_le_one (by positivity)]; linarith)
    calc c * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) /
            ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m)
        ≤ c * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) :=
          div_le_self (by positivity) hden_ge1
      _ = c * ((n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1))) := by ring
      _ ≤ 1 * (m : ℝ) := mul_le_mul hc_le1 hnum_le (by positivity) (by norm_num)
      _ = (m : ℝ) := one_mul _
      _ ≤ (s : ℝ) := by exact_mod_cast hms
  · push Not at hms
    have hlogs_le_logm : Real.logb 2 s ≤ Real.logb 2 m :=
      Real.logb_le_logb_of_le (by norm_num) hs_pos (by exact_mod_cast hms.le)
    by_cases hregime : (2 : ℝ) ^ (t + 2) * Real.logb 2 s ≤ (k' : ℝ)
    · -- Case 2: Main regime — apply Theorem 2 Part 2 via `space_lower_bound_ge_three`.
      have hfk' : Cslib.Probability.IsKWiseIndependentHash (k' + 1)
          (explicitKWiseProblem F n m) :=
        hf.mono (by omega)
      have hlb := space_lower_bound_ge_three_of_isKWiseIndependent ht hfk' D hD
        (by omega : 2 ≤ s) hregime (by omega : k' ≤ s)
      set α : ℝ := 1 / ((t : ℝ) - 1)
      set β : ℝ := ((t : ℝ) - 2) / ((t : ℝ) - 1)
      have hα_pos : 0 < α := by positivity
      have hα_le1 : α ≤ 1 := (div_le_one ht1_pos).mpr (by linarith)
      have hβ_pos : 0 < β := by
        have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        exact div_pos (by linarith) ht1_pos
      have hβ_le1 : β ≤ 1 := (div_le_one ht1_pos).mpr (by linarith)
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp; ring
      have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk'_le_n : (k' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k' ≤ n by omega)
      -- Step 2a: replace `log₂(s)` by `log₂(m)`.
      have hstep1 :
          ((m : ℝ) / 3) ^ α * ((k' : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 m)) ^ β ≤ (s : ℝ) := by
        refine le_trans ?_ hlb
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow (by positivity) ?_ hβ_pos.le
        exact div_le_div_of_nonneg_left hk'_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hlogs_le_logm (by positivity))
      -- Step 2b: bound each factor `(1/3)^α ≥ 1/3`, `n^α * k'^β ≥ k'`, `(2^(t+3) log₂ m)^β ≤ ...`.
      have hthird : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) ^ α := by
        calc (1 / 3 : ℝ) = (1 / 3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 3 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα_le1
      have hnk' : (k' : ℝ) ≤ (n : ℝ) ^ α * (k' : ℝ) ^ β := by
        calc (k' : ℝ) = (k' : ℝ) ^ (α + β) := by rw [hαβ, Real.rpow_one]
          _ = (k' : ℝ) ^ α * (k' : ℝ) ^ β := Real.rpow_add hk'_pos α β
          _ ≤ (n : ℝ) ^ α * (k' : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk'_pos.le hk'_le_n hα_pos.le)
              (by positivity)
      have hden_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 3) * Real.logb 2 m := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 3) := one_le_pow₀ (by norm_num)
        nlinarith
      have hden_rpow : ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) ^ β ≤
          (2 : ℝ) ^ (t + 3) * Real.logb 2 m := by
        calc ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) ^ β
            ≤ ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hden_ge1 hβ_le1
          _ = (2 : ℝ) ^ (t + 3) * Real.logb 2 m := Real.rpow_one _
      have hsplit :
          ((m : ℝ) / 3) ^ α * ((k' : ℝ) / ((2 : ℝ) ^ (t + 3) * Real.logb 2 m)) ^ β =
            (1 / 3 : ℝ) ^ α * ((m : ℝ) / (n : ℝ)) ^ α * ((n : ℝ) ^ α * (k' : ℝ) ^ β) /
              ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) ^ β := by
        have hm3 : (m : ℝ) / 3 = (1 / 3 : ℝ) * (((m : ℝ) / (n : ℝ)) * (n : ℝ)) := by
          field_simp
        rw [hm3, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.div_rpow hk'_pos.le (by positivity)]
        ring
      have hstep2 :
          (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α * (k' : ℝ) /
              ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) ≤ (s : ℝ) := by
        refine le_trans ?_ hstep1
        rw [hsplit]
        have hnum_le :
            (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α * (k' : ℝ) ≤
              (1 / 3 : ℝ) ^ α * ((m : ℝ) / (n : ℝ)) ^ α * ((n : ℝ) ^ α * (k' : ℝ) ^ β) := by
          have h1 : (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α ≤
              (1 / 3 : ℝ) ^ α * ((m : ℝ) / (n : ℝ)) ^ α :=
            mul_le_mul_of_nonneg_right hthird (by positivity)
          exact mul_le_mul h1 hnk' hk'_pos.le (by positivity)
        calc (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α * (k' : ℝ) /
                ((2 : ℝ) ^ (t + 3) * Real.logb 2 m)
            ≤ (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α * (k' : ℝ) /
                ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) ^ β :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_rpow
          _ ≤ (1 / 3 : ℝ) ^ α * ((m : ℝ) / (n : ℝ)) ^ α * ((n : ℝ) ^ α * (k' : ℝ) ^ β) /
                ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) ^ β :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
      -- Step 2c: substitute `k' ≥ n / (4 * A * log₂ n)` and `c ≤ 1 / (96 * A)`.
      have hpow8 : (2 : ℝ) ^ (t + 3) = 8 * (2 : ℝ) ^ t := by
        rw [pow_add]; norm_num; ring
      have hc_le : c ≤ 1 / (96 * A) := min_le_left _ _
      have hfinal :
          c * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α /
              ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m) ≤
            (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α * (k' : ℝ) /
              ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) := by
        have hstep_k :
            (1 / (96 * A)) * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α /
                ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m) =
              (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α * ((n : ℝ) / (4 * A * Real.logb 2 n)) /
                ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) := by
          rw [hpow8]; field_simp; ring
        calc c * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α /
                ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m)
            ≤ (1 / (96 * A)) * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α /
                ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc_le hn_pos.le) (by positivity)
          _ = (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α * ((n : ℝ) / (4 * A * Real.logb 2 n)) /
                ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) := hstep_k
          _ ≤ (1 / 3 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ α * (k' : ℝ) /
                ((2 : ℝ) ^ (t + 3) * Real.logb 2 m) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hk1_ge (by positivity)
      exact hfinal.trans hstep2
    · -- Case 3: Large-`t` regime (`k' < 2^(t + 2) * log₂ s`): target LHS is `≤ 1 ≤ s`.
      push Not at hregime
      have h2t_gt : (n : ℝ) / (4 * A * Real.logb 2 n) < (2 : ℝ) ^ (t + 2) * Real.logb 2 m := by
        have h1 : (2 : ℝ) ^ (t + 2) * Real.logb 2 s ≤ (2 : ℝ) ^ (t + 2) * Real.logb 2 m :=
          mul_le_mul_of_nonneg_left hlogs_le_logm (by positivity)
        linarith
      -- Bound `n / (2^t * log₂ n * log₂ m) ≤ 16 * A`.
      have hfrac_le : (n : ℝ) / ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m) ≤ 16 * A := by
        have hpow4 : (2 : ℝ) ^ (t + 2) = 4 * (2 : ℝ) ^ t := by rw [pow_add]; norm_num; ring
        rw [hpow4] at h2t_gt
        have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * A * Real.logb 2 n)).mp h2t_gt
        rw [div_le_iff₀ (by positivity)]
        linarith [show 4 * (2 : ℝ) ^ t * Real.logb 2 m * (4 * A * Real.logb 2 n) =
          16 * A * ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m) by ring]
      -- Show `2^(t + 2) ≥ n^(1/4)`, hence `t - 1 ≥ (1/8) * log₂ n`,
      -- and therefore `(m / n)^(1 / (t - 1)) ≤ 2^(8 * d)`.
      set u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
      have hu4 : u ^ (4 : ℕ) = (n : ℝ) := by
        dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have h2t2_ge_u : u ≤ (2 : ℝ) ^ (t + 2) := by
        have hlog_u : Real.logb 2 n ≤ 8 * u := logb_two_le_eight_mul_rpow_quarter hn_pos
        have hden_le : 4 * A * Real.logb 2 n * Real.logb 2 m ≤ 256 * A ^ 2 * u ^ (2 : ℕ) := by
          calc 4 * A * Real.logb 2 n * Real.logb 2 m
              ≤ 4 * A * Real.logb 2 n * (A * Real.logb 2 n) :=
                mul_le_mul_of_nonneg_left hlogm_le (by positivity)
            _ = 4 * A ^ 2 * (Real.logb 2 n) ^ (2 : ℕ) := by ring
            _ ≤ 4 * A ^ 2 * (8 * u) ^ (2 : ℕ) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact pow_le_pow_left₀ hlogn_pos.le hlog_u 2
            _ = 256 * A ^ 2 * u ^ (2 : ℕ) := by ring
        have hu_le_div : u ≤ (n : ℝ) / (4 * A * Real.logb 2 n * Real.logb 2 m) := by
          rw [le_div_iff₀ (by positivity)]
          calc u * (4 * A * Real.logb 2 n * Real.logb 2 m)
              ≤ u * (256 * A ^ 2 * u ^ (2 : ℕ)) :=
                mul_le_mul_of_nonneg_left hden_le hu_pos.le
            _ = (256 * A ^ 2) * u ^ (3 : ℕ) := by ring
            _ ≤ u * u ^ (3 : ℕ) := by
                exact mul_le_mul_of_nonneg_right hu_ge (by positivity)
            _ = u ^ (4 : ℕ) := by ring
            _ = (n : ℝ) := hu4
        have hdiv_lt : (n : ℝ) / (4 * A * Real.logb 2 n * Real.logb 2 m) < (2 : ℝ) ^ (t + 2) := by
          rw [div_lt_iff₀ (by positivity)]
          have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * A * Real.logb 2 n)).mp h2t_gt
          linarith [show (2 : ℝ) ^ (t + 2) * Real.logb 2 m * (4 * A * Real.logb 2 n) =
            (2 : ℝ) ^ (t + 2) * (4 * A * Real.logb 2 n * Real.logb 2 m) by ring]
        linarith
      have ht2_ge : Real.logb 2 n / 4 ≤ (t : ℝ) + 2 := by
        have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hu_pos h2t2_ge_u
        have hlog_u_eq : Real.logb 2 u = Real.logb 2 n / 4 := by
          dsimp [u]
          rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos]; ring
        have hlog_2_eq : Real.logb 2 ((2 : ℝ) ^ (t + 2)) = (t : ℝ) + 2 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          push_cast; ring
        rw [hlog_u_eq, hlog_2_eq] at hlog_le
        exact hlog_le
      have ht1_ge_log : Real.logb 2 n / 8 ≤ (t : ℝ) - 1 := by linarith
      have hmn_le_nd : (m : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ d := by
        rw [div_le_iff₀ hn_pos]
        calc (m : ℝ) ≤ C * (n : ℝ) ^ d := hm_le
          _ ≤ (n : ℝ) * (n : ℝ) ^ d := mul_le_mul_of_nonneg_right hC_le_n (by positivity)
          _ = (n : ℝ) ^ d * (n : ℝ) := by ring
      have hmn_rpow_le : ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤ (2 : ℝ) ^ (8 * d) := by
        have h1 : ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) ≤
            ((n : ℝ) ^ d) ^ ((1 : ℝ) / ((t : ℝ) - 1)) :=
          Real.rpow_le_rpow (by positivity) hmn_le_nd (by positivity)
        have hnd_eq : (n : ℝ) ^ d = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 n) := by
          rw [← Real.rpow_natCast]
          conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hn_pos]
          rw [← Real.rpow_mul (by norm_num)]
          ring_nf
        have h2 : ((n : ℝ) ^ d) ^ ((1 : ℝ) / ((t : ℝ) - 1)) =
            (2 : ℝ) ^ (((d : ℝ) * Real.logb 2 n) / ((t : ℝ) - 1)) := by
          rw [hnd_eq, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hexp_le : ((d : ℝ) * Real.logb 2 n) / ((t : ℝ) - 1) ≤ (8 * d : ℕ) := by
          rw [div_le_iff₀ ht1_pos]
          push_cast
          have : (d : ℝ) * Real.logb 2 n ≤ (d : ℝ) * (8 * ((t : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
          linarith
        have h3 : (2 : ℝ) ^ (((d : ℝ) * Real.logb 2 n) / ((t : ℝ) - 1)) ≤ (2 : ℝ) ^ (8 * d) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        exact h1.trans (h2.le.trans h3)
      have hc_le : c ≤ 1 / (16 * A * (2 : ℝ) ^ (8 * d)) := min_le_right _ _
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
      calc c * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) /
              ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m)
          = c * ((n : ℝ) / ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m)) *
              ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) := by ring
        _ ≤ (1 / (16 * A * (2 : ℝ) ^ (8 * d))) * (16 * A) * (2 : ℝ) ^ (8 * d) := by
            refine mul_le_mul ?_ hmn_rpow_le (by positivity) (by positivity)
            exact mul_le_mul hc_le hfrac_le (by positivity) (by positivity)
        _ = 1 := by
            have hA_ne : A ≠ 0 := by linarith
            field_simp [hA_ne]
        _ ≤ (s : ℝ) := hs1

/-- **Theorem 1 (``)** — combined statement for both query regimes (`t = 2`
and `t ≥ 3`) using the same explicit static data structure problem `explicitKWiseProblem F n m`.
-/
theorem thm_main_ds (F : Type*) [Field F] [Fintype F]
    {C : ℝ} (hC : 1 ≤ C) {d : ℕ} (hd : 1 ≤ d) :
    (∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ C * (n : ℝ) ^ d →
      ∀ s : ℕ, ∀ D : NonAdaptiveStaticDS F n m s 2,
        D.Solves (explicitKWiseProblem F n m) →
        (m : ℝ) - K * ((m : ℝ) * (Real.logb 2 n) ^ 2 / (n : ℝ)) ≤ (s : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ t ≥ 3, ∀ n ≥ n₀, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ C * (n : ℝ) ^ d →
      ∀ s : ℕ, ∀ D : NonAdaptiveStaticDS F n m s t,
        D.Solves (explicitKWiseProblem F n m) →
        c * (n : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / ((t : ℝ) - 1)) /
            ((2 : ℝ) ^ t * Real.logb 2 n * Real.logb 2 m) ≤ (s : ℝ)) :=
  ⟨thm_main_ds_part1 F hC hd, thm_main_ds_part2 F hC hd⟩

end MainTheoremOne

section NonVacuityWitnesses

/-- Joint non-vacuity witness for **Claim 4** (`claim_bfs_tadpole`), **Lemma 5**
(`lemma_S_plus_one_edges`), and **Theorem 2 Part 1** (`thm_main_graph_part1`) on the `4`-vertex
complete multigraph `K₄` (`s = 4`, `m = 6`, every vertex of degree `3`, `ε = 1 / 2`). -/
theorem witness_multigraph_theorems :
    ∃ G : Combinatorics.Multigraph (Fin 4) (Fin 6),
      2 ≤ Fintype.card (Fin 4) ∧
      (∀ u : Fin 4, 3 ≤ G.vertexDegree u) ∧
      (Fintype.card (Fin 4) : ℝ) * (1 + (1 / 2 : ℝ)) ≤ (Fintype.card (Fin 6) : ℝ) := by
  let G : Combinatorics.Multigraph (Fin 4) (Fin 6) :=
    { ends := ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)] }
  refine ⟨G, by decide, fun u ↦ ?_, by norm_num⟩
  rw [Combinatorics.Multigraph.vertexDegree_eq_card_nonloop_add_two_mul_card_loop]
  fin_cases u <;> decide

/-- Joint non-vacuity witness for **Lemma 6** (`lemma_gap`) on `s = 2`, `m = 6`, `g = 1`. -/
theorem witness_lemma_gap :
    ∃ G : Combinatorics.Multigraph (Fin 2) (Fin 6),
      (∀ e : Fin 6, G.ends e = s(0, 1)) ∧
      2 ≤ Fintype.card (Fin 2) ∧
      1 ≤ (1 : ℕ) ∧
      2 * Fintype.card (Fin 2) + 1 + 1 ≤ Fintype.card (Fin 6) :=
  ⟨{ ends := fun _ ↦ s(0, 1) }, fun _ ↦ rfl, by decide, le_rfl, by decide⟩

/-- Joint non-vacuity witness for **Theorem 2 Part 2** (`thm_main_graph_part2`) with `t = 3`,
`s = 256`, `k = 256`, `m = 393216`. -/
theorem witness_thm_main_graph_part2 :
    ∃ H : MultiHypergraph (Fin 256) (Fin 393216),
      IsTHypergraph 3 H ∧
      2 ≤ H.verts.card ∧
      (2 : ℝ) ^ (3 + 2) * Real.logb 2 H.verts.card ≤ (256 : ℕ) ∧
      256 ≤ H.verts.card ∧
      3 * (H.verts.card : ℝ) *
          ((2 : ℝ) ^ (3 + 3) * (H.verts.card : ℝ) * Real.logb 2 H.verts.card / (256 : ℕ)) ^
            (3 - 2) ≤ (H.edges.card : ℝ) := by
  let H : MultiHypergraph (Fin 256) (Fin 393216) :=
    { verts := Finset.univ
      edges := Finset.univ
      inc := fun _ ↦ {0, 1, 2}
      inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
      inc_eq_empty_of_notMem := fun _ h ↦ absurd (Finset.mem_univ _) h }
  have hlog : Real.logb 2 (256 : ℝ) = 8 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  refine ⟨H, isTHypergraph_iff.mpr fun _ _ ↦ by
    change ({0, 1, 2} : Finset (Fin 256)).card ≤ 3; decide, by simp [H], ?_, by simp [H], ?_⟩
  · simp only [H, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, hlog]
    norm_num
  · simp only [H, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, hlog]
    norm_num

/-- Joint non-vacuity witness for **Proposition 3** (`prop_random_hypergraph_tight`) showing a
concrete nontrivial `(s, m, t, k) = (1000, 300, 3, 3)` satisfying all hypotheses. -/
theorem witness_prop_random_hypergraph_tight :
    3 ≤ (3 : ℕ) ∧ (3 : ℕ) ≤ 1000 ∧ (3 : ℕ) ≤ 3 ∧
      Real.exp 3 * (3 : ℝ) * ((300 : ℝ) / (3 : ℝ)) ^ ((1 : ℝ) / ((3 : ℝ) - 1)) ≤ (1000 : ℝ) := by
  refine ⟨le_rfl, by norm_num, le_rfl, ?_⟩
  have h100 : ((300 : ℝ) / (3 : ℝ)) ^ ((1 : ℝ) / ((3 : ℝ) - 1)) = 10 := by
    have : (300 : ℝ) / 3 = (10 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hexp3 : Real.exp 3 < 27 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpos := (Real.exp_pos 1).le
    nlinarith [sq_nonneg (Real.exp 1)]
  rw [h100]
  linarith

/-- Joint non-vacuity witness for **Theorem 1** (`NonAdaptiveStaticDS`, `explicitKWiseProblem`,
and `IsKWiseIndependentHash`) over `ZMod 2` with `n = 4`, `m = 4`, solved by the lookup-table
data structure. -/
theorem witness_explicit_ds_zmod2 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ D : NonAdaptiveStaticDS (ZMod 2) 4 4 4 1,
      D.Solves (explicitKWiseProblem (ZMod 2) 4 4) ∧
      Cslib.Probability.IsKWiseIndependentHash 2 (explicitKWiseProblem (ZMod 2) 4 4) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨NonAdaptiveStaticDS.lookupTable (explicitKWiseProblem (ZMod 2) 4 4),
    NonAdaptiveStaticDS.lookupTable_solves _, ?_⟩
  have hf := isKWiseIndependentHash_explicitKWiseProblem (ZMod 2) 4 4
  have hdeg : explicitExtensionDegree (ZMod 2) 4 = 2 := by
    unfold explicitExtensionDegree
    rw [ZMod.card 2]
    decide
  rw [hdeg] at hf
  exact hf

end NonVacuityWitnesses

end Papers.arxiv_2108_05970
