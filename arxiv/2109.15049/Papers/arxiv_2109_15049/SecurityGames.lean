module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
public import Papers.arxiv_2109_15049.QIBE
public import Papers.arxiv_2109_15049.SyndromeRegularity
import CslibFrontier.Languages.Probabilistic.Simulation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Oracle Games `Game_0`–`Game_3` and Hops 1–3 for QIBE Security (Section 3.4)

This module sets up the two-channel random oracle model (`H` and `Extract`) using
`Cslib.OracleComp`, defines the two-phase classical QIBE adversary and the sequence of security
games (`Game_0`, `Game_1`, `Game_1_5`, `Game_2`, `Game_3`) from Section 3.4 (`main.tex:360–408`)
of Gao–Yang–Zhang–Liu (`arXiv:2109.15049`), and proves Hops 1–3:
- **Hop 1 (`game0_closeTo_game1`)**: replacing uniform `H(id)` by `A · R mod q` (`R ← D_{ℤ^m, σ}`)
  using Lemma 2 (`SyndromeRegularity`) and `Cslib.OracleComp.closeTo_run_interpret_simulation`.
- **Hop 2 (`game1_closeTo_game1_5` & `game1_5_eq_game2`)**: replacing `SampleD` extraction with
  exact coset Gaussians (`SampleD` closeness) and then proving exact equivalence with eager
  `(U, R)` pre-sampling at `H`-query time via `discreteGaussianVec_eq_syndrome_bind_coset`.
- **Hop 3 (`game2_closeTo_game3`)**: replacing `TrapGen` matrix `A` with a uniformly random matrix
  via `gpvKeyGen_map_fst_closeTo_uniform`.

## Main definitions

* `Papers.arxiv_2109_15049.QIBEQuery`, `Papers.arxiv_2109_15049.qibeOracleSpec`:
  two-channel ROM oracle (`hash` and `extract`) on identities `{0, 1}^n`.
* `Papers.arxiv_2109_15049.ChallengeData`, `Papers.arxiv_2109_15049.QIBEAdversary`,
  `Papers.arxiv_2109_15049.ChooseWellFormed`, `Papers.arxiv_2109_15049.QIBEAdversary.IsValid`:
  two-phase adaptive classical adversary submitting quantum challenge states `ψ₀, ψ₁` with query
  budgets `Q_H` and `Q_ID` and paper WLOG hygiene (`main.tex:372–373`).
* `Papers.arxiv_2109_15049.ROMEntry`, `Papers.arxiv_2109_15049.ROMState`:
  canonical ROM table making illegal `(hMap = none, rMap = some R)` states unrepresentable.
* `Papers.arxiv_2109_15049.game0`, `Papers.arxiv_2109_15049.game1`,
  `Papers.arxiv_2109_15049.game2`, `Papers.arxiv_2109_15049.game3`,
  `Papers.arxiv_2109_15049.qibeAdvantage`: security games `Game_0`–`Game_3` and QIBE advantage.

## Main results

* `Papers.arxiv_2109_15049.sampleMatrixSyndrome_closeTo_uniform`: `n`-column syndrome uniformity.
* `Papers.arxiv_2109_15049.sampleGaussianPair_eq_syndrome_bind_coset`: exact joint factorization
  of `(A · R, R)` into `sampleMatrixSyndrome` followed by `sampleCosetMatrix`.
* `Papers.arxiv_2109_15049.game0_closeTo_game1`: Hop 1 (`Game_0 → Game_1`).
* `Papers.arxiv_2109_15049.game1_closeTo_game2`: Hop 2 (`Game_1 → Game_2`).
* `Papers.arxiv_2109_15049.game2_closeTo_game3`: Hop 3 (`Game_2 → Game_3`).
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Crypto Cslib.OracleComp Cslib.Probability Cslib.Quantum Real
open scoped BigOperators ENNReal Matrix NNReal

/-! ### `PMF` Product and Coupling Helpers -/

/-- Monadic bind distributes coordinatewise over `pmfVec`. -/
theorem pmfVec_bind {α β : Type*} {k : ℕ} (p : Fin k → PMF α) (f : (i : Fin k) → α → PMF β) :
    pmfVec (fun i => (p i).bind (f i)) =
      (pmfVec p).bind fun v => pmfVec (fun i => f i (v i)) := by
  induction k with
  | zero =>
    simp only [pmfVec_zero, PMF.pure_bind]
  | succ k ih =>
    simp only [pmfVec_succ, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext x0
    rw [ih (fun i => p i.succ) (fun i => f i.succ)]
    simp only [PMF.map_bind]
    rw [PMF.bind_comm]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- Coordinatewise `PMF.map` distributes over `pmfVec`. -/
theorem pmfVec_map {α β : Type*} {k : ℕ} (p : Fin k → PMF α) (f : Fin k → α → β) :
    pmfVec (fun i => (p i).map (f i)) =
      (pmfVec p).map fun v i => f i (v i) := by
  induction k with
  | zero =>
    simp only [pmfVec_zero, PMF.pure_map]
    congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [pmfVec_succ, PMF.map_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext x0
    rw [ih (fun i => p i.succ) (fun i => f i.succ)]
    simp only [PMF.map_comp, Function.comp_def]
    congr 1; funext tail; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- `pmfVec` of pure distributions is pure. -/
theorem pmfVec_pure {α : Type*} {k : ℕ} (v : Fin k → α) :
    pmfVec (fun i => PMF.pure (v i)) = PMF.pure v := by
  induction k with
  | zero =>
    simp only [pmfVec_zero]
    congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [pmfVec_succ, PMF.pure_bind, ih (fun i => v i.succ), PMF.pure_map]
    congr 1
    exact Fin.cons_self_tail v

/-- Updating a single coordinate of `pmfVec` factors out the updated coordinate's distribution. -/
theorem pmfVec_update_bind {α : Type*} {k : ℕ} (p : Fin k → PMF α) (i₀ : Fin k) (q : PMF α) :
    pmfVec (Function.update p i₀ q) =
      q.bind fun a => (pmfVec p).map fun v => Function.update v i₀ a := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    refine Fin.cases ?_ (fun j₀ => ?_) i₀
    · have htail : (fun i : Fin k => Function.update p 0 q i.succ) = (fun i => p i.succ) := by
        funext i; simp [Function.update]
      rw [pmfVec_succ, pmfVec_succ]
      simp only [Function.update_self, htail]
      congr 1; funext a
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hupd : ∀ (x0 : α) (tail : Fin k → α),
          Function.update (Fin.cons (α := fun _ => α) x0 tail) 0 a =
            Fin.cons (α := fun _ => α) a tail := by
        intro x0 tail; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      simp only [hupd, PMF.bind_const]
    · have h0 : Function.update p j₀.succ q 0 = p 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j₀).symm _ _
      have htail : (fun i : Fin k => Function.update p j₀.succ q i.succ) =
          Function.update (fun i => p i.succ) j₀ q := by
        funext i
        by_cases hij : i = j₀
        · subst hij; simp
        · simp [hij]
      rw [pmfVec_succ, pmfVec_succ]
      simp only [h0, htail]
      simp_rw [ih (fun i => p i.succ) j₀]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_comm]
      congr 1; funext a
      congr 1; funext x0
      congr 1; funext tail; funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Function.update_of_ne (Fin.succ_ne_zero j₀).symm]
      · by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]

/-- Independent product distribution over a finite index type `ι` with arbitrary codomain `α`. -/
noncomputable def pmfFinFun {ι : Type*} [Fintype ι] {α : Type*} (f : ι → PMF α) : PMF (ι → α) :=
  (pmfVec fun i : Fin (Fintype.card ι) => f ((Fintype.equivFin ι).symm i)).map
    fun v x => v (Fintype.equivFin ι x)

/-- `pmfFinFun` of pure distributions is pure. -/
theorem pmfFinFun_pure {ι : Type*} [Fintype ι] {α : Type*} (g : ι → α) :
    pmfFinFun (fun x => PMF.pure (g x)) = PMF.pure g := by
  dsimp [pmfFinFun]
  rw [pmfVec_pure, PMF.pure_map]
  congr 1; funext x; simp

/-- Updating a single key `x₀` in `pmfFinFun` factors out `q` cleanly. -/
theorem pmfFinFun_update_bind {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    (f : ι → PMF α) (x₀ : ι) (q : PMF α) :
    pmfFinFun (Function.update f x₀ q) =
      q.bind fun a => (pmfFinFun f).map fun g => Function.update g x₀ a := by
  dsimp [pmfFinFun]
  let e := Fintype.equivFin ι
  have hfn : (fun i : Fin (Fintype.card ι) => Function.update f x₀ q (e.symm i)) =
      Function.update (fun i => f (e.symm i)) (e x₀) q := by
    funext i
    by_cases hi : i = e x₀
    · subst hi; simp [e]
    · have hne : e.symm i ≠ x₀ := fun h => hi (e.symm_apply_eq.mp h)
      simp [hi, hne]
  rw [hfn, pmfVec_update_bind, PMF.map_bind]
  congr 1; funext a
  simp only [PMF.map_comp, Function.comp_def]
  congr 1; funext v; funext x
  by_cases hx : x = x₀
  · subst hx; simp [e]
  · have hne : e x ≠ e x₀ := fun h => hx (e.injective h)
    change Function.update v (e x₀) a (e x) = Function.update (fun y => v (e y)) x₀ a x
    simp [hx, hne]

/-- Statistical closeness of `μ.bind f` vs `μ.bind g` when `f a` and `g a` are `ε`-close outside a
bad event `bad` of `μ`-mass at most `δ`. -/
theorem closeTo_bind_right_of_bad {α β : Type*} (μ : PMF α) {f g : α → PMF β}
    (bad : Set α) {δ ε : ℝ≥0∞}
    (hbad : μ.toOuterMeasure bad ≤ δ)
    (hgood : ∀ a ∈ μ.support, a ∉ bad → CloseTo (f a) (g a) ε) :
    CloseTo (μ.bind f) (μ.bind g) (δ + ε) := by
  classical
  intro E
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  have hpt : ∀ a : α, μ a * (f a).toOuterMeasure E ≤
      (if a ∈ bad then μ a else 0) + μ a * ((g a).toOuterMeasure E + ε) := by
    intro a
    by_cases ha : a ∈ μ.support
    · by_cases hba : a ∈ bad
      · simp only [hba, ↓reduceIte]
        calc μ a * (f a).toOuterMeasure E
            ≤ μ a * 1 := by gcongr; exact pmf_toOuterMeasure_le_one _ _
          _ = μ a := mul_one _
          _ ≤ μ a + μ a * ((g a).toOuterMeasure E + ε) := le_self_add
      · simp only [hba, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_left (hgood a ha hba E) zero_le
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  calc ∑' a, μ a * (f a).toOuterMeasure E
      ≤ ∑' a, ((if a ∈ bad then μ a else 0) + μ a * ((g a).toOuterMeasure E + ε)) :=
        tsum_le_tsum hpt
    _ = (∑' a, if a ∈ bad then μ a else 0) + ∑' a, μ a * ((g a).toOuterMeasure E + ε) :=
        tsum_add
    _ = μ.toOuterMeasure bad + ((∑' a, μ a * (g a).toOuterMeasure E) + ε) := by
        congr 1
        · rw [PMF.toOuterMeasure_apply]
          exact tsum_congr fun a => by simp [Set.indicator]
        · simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    _ ≤ δ + ((∑' a, μ a * (g a).toOuterMeasure E) + ε) := by gcongr
    _ = (∑' a, μ a * (g a).toOuterMeasure E) + (δ + ε) := by ring

/-! ### Matrix Gaussian, Syndrome, and Coset Samplers -/

/-- Sample an `m × n` integer matrix `R` with `n` i.i.d. columns from `D_{ℤ^m, σ}`. -/
noncomputable def sampleGaussianMatrix (P : GPVParams) : PMF (Matrix (Fin P.m) (Fin P.n) ℤ) :=
  (pmfVec fun _ : Fin P.n => discreteGaussianVec P.m P.hσ_pos).map
    fun cols => Matrix.of fun r c => cols c r

/-- Sample an `n × n` matrix `U = A * R mod q` by drawing `R ← sampleGaussianMatrix P`. -/
noncomputable def sampleMatrixSyndrome (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) : PMF (Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) :=
  (sampleGaussianMatrix P).map fun R => A * R.map (Int.cast : ℤ → ZMod P.q)

/-- Sample a pair `(A * R mod q, R)` with `R ← sampleGaussianMatrix P`. -/
noncomputable def sampleGaussianPair (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) :
    PMF (Matrix (Fin P.n) (Fin P.n) (ZMod P.q) × Matrix (Fin P.m) (Fin P.n) ℤ) :=
  (sampleGaussianMatrix P).map fun R => (A * R.map (Int.cast : ℤ → ZMod P.q), R)

/-- Sample an `m × n` integer matrix `R` whose `i`-th column is drawn independently from the
coset discrete Gaussian `D_{Λ_q^{u^i}(A), σ}` for `u^i = col_i(U)`. -/
noncomputable def sampleCosetMatrix (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty)
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) : PMF (Matrix (Fin P.m) (Fin P.n) ℤ) :=
  (pmfVec fun i : Fin P.n =>
    discreteGaussianCoset A (fun j => U j i) (hsurj (fun j => U j i)) P.hσ_pos).map
    fun cols => Matrix.of fun r c => cols c r

/-- Helper: uniform distribution on `Matrix (Fin n) (Fin n) (ZMod q)` equals `pmfVec` of `n`
independent uniform columns mapped via column-to-matrix packing. -/
theorem uniformMatrix_eq_pmfVec_cols (P : GPVParams) :
    PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) =
      (pmfVec fun _ : Fin P.n => PMF.uniformOfFintype (Fin P.n → ZMod P.q)).map
        fun cols => Matrix.of fun r c => cols c r := by
  let pack : (Fin P.n → Fin P.n → ZMod P.q) ≃ Matrix (Fin P.n) (Fin P.n) (ZMod P.q) :=
    { toFun := fun cols => Matrix.of fun r c => cols c r
      invFun := fun M c r => M r c
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext r c; rfl }
  have hvec_unif : ∀ k : ℕ,
      pmfVec (fun _ : Fin k => PMF.uniformOfFintype (Fin P.n → ZMod P.q)) =
        PMF.uniformOfFintype (Fin k → Fin P.n → ZMod P.q) := by
    intro k
    induction k with
    | zero =>
      ext v
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hv
      simp [pmfVec_zero, PMF.uniformOfFintype_apply]
    | succ k ih =>
      ext v
      rw [pmfVec_succ, ih, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_eq_single (v 0)]
      · rw [PMF.map_apply, tsum_eq_single (Fin.tail v)]
        · have heq : Fin.cons (α := fun _ => Fin P.n → ZMod P.q) (v 0) (Fin.tail v) = v :=
            Fin.cons_self_tail v
          rw [heq]
          simp only [↓reduceIte, PMF.uniformOfFintype_apply]
          have hcard : Fintype.card (Fin (k + 1) → Fin P.n → ZMod P.q) =
              Fintype.card (Fin P.n → ZMod P.q) * Fintype.card (Fin k → Fin P.n → ZMod P.q) := by
            simp [pow_succ']
          rw [hcard, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
        · intro tail hne
          have hne' : v ≠ Fin.cons (v 0) tail := by
            intro h
            apply hne
            funext i
            have := congrFun h i.succ
            simpa [Fin.tail] using this.symm
          simp [hne']
      · intro x0 hne
        rw [PMF.map_apply]
        convert mul_zero (PMF.uniformOfFintype (Fin P.n → ZMod P.q) x0) using 2
        refine (tsum_congr fun tail => ?_).trans tsum_zero
        have hne' : v ≠ Fin.cons (α := fun _ => Fin P.n → ZMod P.q) x0 tail := by
          intro h
          apply hne
          have := congrFun h 0
          simpa using this.symm
        simp [hne']
  rw [hvec_unif P.n]
  exact (PMF.uniformOfFintype_map_equiv pack).symm

/-- `sampleMatrixSyndrome P A` equals `pmfVec` of `n` independent `syndromeLaw A` columns packed
into an `n × n` matrix. -/
theorem sampleMatrixSyndrome_eq_pmfVec (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) :
    sampleMatrixSyndrome P A =
      (pmfVec fun _ : Fin P.n => syndromeLaw A P.hσ_pos).map
        fun cols => Matrix.of fun r c => cols c r := by
  dsimp [sampleMatrixSyndrome, sampleGaussianMatrix]
  rw [PMF.map_comp]
  have hsyn : (fun _ : Fin P.n => syndromeLaw A P.hσ_pos) =
      fun _ => (discreteGaussianVec P.m P.hσ_pos).map (syndromeModMap A) := by
    funext _; exact syndromeLaw_eq A P.hσ_pos
  rw [hsyn, pmfVec_map, PMF.map_comp]
  congr 1; funext cols; ext r c
  simp [syndromeModMap_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **Column-lifted Lemma 2**: whenever `syndromeLaw A P.hσ_pos` is `ε`-close to uniform on
`(ZMod q)^n`, `sampleMatrixSyndrome P A` is `(n * ε)`-close to uniform on `ZMod q^{n × n}`. -/
theorem sampleMatrixSyndrome_closeTo_uniform (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) {ε : ℝ≥0∞}
    (hgood : CloseTo (syndromeLaw A P.hσ_pos) (PMF.uniformOfFintype (Fin P.n → ZMod P.q)) ε) :
    CloseTo (sampleMatrixSyndrome P A)
      (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q)))
      ((P.n : ℝ≥0∞) * ε) := by
  rw [sampleMatrixSyndrome_eq_pmfVec, uniformMatrix_eq_pmfVec_cols]
  have hvec := pmfVec_closeTo (k := P.n)
    (p := fun _ => syndromeLaw A P.hσ_pos)
    (q := fun _ => PMF.uniformOfFintype (Fin P.n → ZMod P.q))
    (ε := fun _ => ε) (fun _ => hgood)
  simpa using hvec.map (fun cols => Matrix.of fun r c => cols c r)

/-- **Exact joint factorization of `(A · R, R)`**: for any surjective `A`, drawing
`R ← sampleGaussianMatrix P` and returning `(A · R mod q, R)` has the exact same distribution as
drawing `U ← sampleMatrixSyndrome P A` and then `R ← sampleCosetMatrix P A hsurj U`. -/
theorem sampleGaussianPair_eq_syndrome_bind_coset (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (hsurj : ∀ u : Fin P.n → ZMod P.q, (qArySyndromeCoset A u).Nonempty) :
    sampleGaussianPair P A =
      (sampleMatrixSyndrome P A).bind fun U =>
        (sampleCosetMatrix P A hsurj U).map fun R => (U, R) := by
  -- First prove the single-column factorization.
  have hcol : (discreteGaussianVec P.m P.hσ_pos).map (fun r => (syndromeModMap A r, r)) =
      (syndromeLaw A P.hσ_pos).bind fun u =>
        (discreteGaussianCoset A u (hsurj u) P.hσ_pos).map fun r => (u, r) := by
    conv_lhs => rw [discreteGaussianVec_eq_syndrome_bind_coset A hsurj P.hσ_pos]
    rw [PMF.map_bind]
    congr 1; funext u
    ext ⟨u', r⟩
    simp only [PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ (discreteGaussianCoset A u (hsurj u) P.hσ_pos).support
    · have hmem : x ∈ qArySyndromeCoset A u := by
        by_contra hnot
        have hzero := discreteGaussianCoset_apply_of_not_mem (hsurj u) P.hσ_pos hnot
        exact (PMF.mem_support_iff _ _).mp hx hzero
      have hsyn : syndromeModMap A x = u := by
        rw [syndromeModMap_eq]
        exact (mem_qArySyndromeCoset_iff).mp hmem
      simp [hsyn]
    · rw [PMF.mem_support_iff, not_not] at hx
      simp [hx]
  -- Lift to `n` columns via `pmfVec_bind` and `pmfVec_map`.
  have hlift : (pmfVec fun _ : Fin P.n => discreteGaussianVec P.m P.hσ_pos).map
        (fun cols => (fun i => syndromeModMap A (cols i), cols)) =
      (pmfVec fun _ : Fin P.n => syndromeLaw A P.hσ_pos).bind fun ucols =>
        (pmfVec fun i : Fin P.n =>
          discreteGaussianCoset A (ucols i) (hsurj (ucols i)) P.hσ_pos).map
          fun rcols => (ucols, rcols) := by
    have h1 : pmfVec (fun _ : Fin P.n =>
          (discreteGaussianVec P.m P.hσ_pos).map fun r => (syndromeModMap A r, r)) =
        (pmfVec fun _ : Fin P.n => syndromeLaw A P.hσ_pos).bind fun ucols =>
          pmfVec fun i : Fin P.n =>
            (discreteGaussianCoset A (ucols i) (hsurj (ucols i)) P.hσ_pos).map
              fun r => (ucols i, r) := by
      simp_rw [hcol]
      exact pmfVec_bind _ _
    have h2 := congrArg (PMF.map fun pairs : Fin P.n → (Fin P.n → ZMod P.q) × (Fin P.m → ℤ) =>
      (fun i => (pairs i).1, fun i => (pairs i).2)) h1
    rw [pmfVec_map, PMF.map_comp] at h2
    rw [PMF.map_bind] at h2
    refine (Eq.trans ?_ h2).trans ?_
    · congr 1
    · congr 1; funext ucols
      rw [pmfVec_map, PMF.map_comp]
      congr 1
  -- Pack column tuples into matrices `(U, R)`.
  let packPair : (Fin P.n → Fin P.n → ZMod P.q) × (Fin P.n → Fin P.m → ℤ) →
      Matrix (Fin P.n) (Fin P.n) (ZMod P.q) × Matrix (Fin P.m) (Fin P.n) ℤ :=
    fun p => (Matrix.of fun r c => p.1 c r, Matrix.of fun r c => p.2 c r)
  have hpack := congrArg (PMF.map packPair) hlift
  rw [PMF.map_comp] at hpack
  rw [PMF.map_bind] at hpack
  have hL : sampleGaussianPair P A =
      (pmfVec fun _ : Fin P.n => discreteGaussianVec P.m P.hσ_pos).map
        (packPair ∘ fun cols => (fun i => syndromeModMap A (cols i), cols)) := by
    dsimp [sampleGaussianPair, sampleGaussianMatrix]
    rw [PMF.map_comp]
    congr 1; funext cols
    refine Prod.ext ?_ rfl
    ext r c
    simp [packPair, syndromeModMap_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hR : (sampleMatrixSyndrome P A).bind (fun U =>
        (sampleCosetMatrix P A hsurj U).map fun R => (U, R)) =
      (pmfVec fun _ : Fin P.n => syndromeLaw A P.hσ_pos).bind fun ucols =>
        ((pmfVec fun i : Fin P.n =>
          discreteGaussianCoset A (ucols i) (hsurj (ucols i)) P.hσ_pos).map
          fun rcols => (ucols, rcols)).map packPair := by
    rw [sampleMatrixSyndrome_eq_pmfVec, PMF.bind_map]
    congr 1; funext ucols
    dsimp [sampleCosetMatrix]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
  rw [hL, hR]
  exact hpack

/-- Helper inequality: for `m ≥ 1`, `8 * m * exp (-π * (n + logb 2 m)) ≤ 8 * 2^(-n)`. -/
theorem eight_mul_m_exp_neg_pi_le (n m : ℕ) (hm : 1 ≤ m) :
    8 * (m : ℝ) * Real.exp (-π * ((n : ℝ) + Real.logb 2 m)) ≤ 8 * (2 : ℝ) ^ (-(n : ℝ)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_pi : Real.log 2 ≤ π := by
    have h1 : Real.log 2 < 2 := by
      have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
      linarith
    linarith [Real.pi_gt_three]
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg hmR
  have hexp_m : (m : ℝ) * Real.exp (-π * Real.logb 2 m) ≤ 1 := by
    have hlogb : -π * Real.logb 2 m ≤ -Real.log m := by
      rw [Real.logb]
      have hdiv : (1 : ℝ) ≤ π / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_lt_pi
      have hmul : Real.log m ≤ (π / Real.log 2) * Real.log m := by
        calc Real.log m = 1 * Real.log m := (one_mul _).symm
          _ ≤ (π / Real.log 2) * Real.log m := mul_le_mul_of_nonneg_right hdiv hlogm_nn
      calc -π * (Real.log m / Real.log 2) = -((π / Real.log 2) * Real.log m) := by ring
        _ ≤ -Real.log m := neg_le_neg hmul
    calc (m : ℝ) * Real.exp (-π * Real.logb 2 m)
        ≤ (m : ℝ) * Real.exp (-Real.log m) := by gcongr
      _ = (m : ℝ) * (Real.exp (Real.log m))⁻¹ := by rw [Real.exp_neg]
      _ = (m : ℝ) * (m : ℝ)⁻¹ := by rw [Real.exp_log hmpos]
      _ = 1 := mul_inv_cancel₀ hmpos.ne'
  have hexp_n : Real.exp (-π * (n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hlog2_lt_pi]
  have hsplit : Real.exp (-π * ((n : ℝ) + Real.logb 2 m)) =
      Real.exp (-π * (n : ℝ)) * Real.exp (-π * Real.logb 2 m) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  calc 8 * (m : ℝ) * (Real.exp (-π * (n : ℝ)) * Real.exp (-π * Real.logb 2 m))
      = 8 * Real.exp (-π * (n : ℝ)) * ((m : ℝ) * Real.exp (-π * Real.logb 2 m)) := by ring
    _ ≤ 8 * Real.exp (-π * (n : ℝ)) * 1 := by gcongr
    _ = 8 * Real.exp (-π * (n : ℝ)) := mul_one _
    _ ≤ 8 * (2 : ℝ) ^ (-(n : ℝ)) := by gcongr

/-- **Column-lifted `SampleD` closeness**: for any `(A, T) ∈ (gpvKeyGen P).support` and smoothing
condition `8 * √(n * ⌈log₂ q⌉) * √(n + log₂ m) ≤ σ`, `gpvExtract` is within statistical distance
`n * (8 * 2^{-n})` of `sampleCosetMatrix`. -/
theorem gpvExtract_closeTo_sampleCosetMatrix (P : GPVParams)
    (hσ_smooth : 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) *
      Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) ≤ P.σ)
    {p : Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.m) (Fin P.m) ℤ}
    (hp : p ∈ (gpvKeyGen P).support) (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) :
    CloseTo
      (gpvExtract P p.1 p.2 (gpvKeyGen_support_isLatticeBasis hp)
        (gpvKeyGen_support_surjective hp) U)
      (sampleCosetMatrix P p.1 (gpvKeyGen_support_surjective hp) U)
      (ENNReal.ofReal ((P.n : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ))))) := by
  let s : ℝ := Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m)
  have hm1 : (1 : ℝ) ≤ P.m := by exact_mod_cast P.hm_pos
  have hlogm_nn : 0 ≤ Real.logb 2 P.m := Real.logb_nonneg (by norm_num) hm1
  have hn1 : (1 : ℝ) ≤ P.n := by exact_mod_cast P.hn
  have hs_ge1 : 1 ≤ s := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) := Real.sqrt_le_sqrt (by linarith)
  have hs_nn : 0 ≤ s := by linarith
  have hgs : gramSchmidtNorm p.2 ≤ 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) :=
    gpvKeyGen_support_gramSchmidtNorm_le_bound hp
  have hmargin : gramSchmidtNorm p.2 * s ≤ P.σ :=
    (mul_le_mul_of_nonneg_right hgs hs_nn).trans hσ_smooth
  have hcol : ∀ i : Fin P.n,
      CloseTo
        (sampleD P.hq_pos p.1 p.2 (gpvKeyGen_support_isLatticeBasis hp) (fun j => U j i)
          (gpvKeyGen_support_surjective hp (fun j => U j i)) P.hσ_pos)
        (discreteGaussianCoset p.1 (fun j => U j i)
          (gpvKeyGen_support_surjective hp (fun j => U j i)) P.hσ_pos)
        (ENNReal.ofReal (8 * (2 : ℝ) ^ (-(P.n : ℝ)))) := by
    intro i
    have hsd := sampleD_closeTo_discreteGaussian P.hq_pos p.1 p.2
      (gpvKeyGen_support_isLatticeBasis hp) (fun j => U j i)
      (gpvKeyGen_support_surjective hp (fun j => U j i)) P.hσ_pos hs_ge1 hmargin
    refine hsd.mono (ENNReal.ofReal_le_ofReal ?_)
    have hs2 : s ^ 2 = (P.n : ℝ) + Real.logb 2 P.m := Real.sq_sqrt (by linarith)
    rw [hs2]
    exact eight_mul_m_exp_neg_pi_le P.n P.m P.hm_pos
  rw [gpvExtract_eq]
  dsimp [sampleCosetMatrix]
  have hvec := (pmfVec_closeTo hcol).map (fun cols => Matrix.of fun r c => cols c r)
  refine hvec.mono (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg P.n)]

/-! ### Two-Channel ROM Oracle, Adversary, and Security Games `Game_0`–`Game_3` -/

/-- Queries in the QIBE random oracle model (`Section 3.4`, `main.tex:374–377`):
`hash id` queries `H(id) ∈ ZMod q^{n × n}`; `extract id` queries `sk_id = R_id ∈ ℤ^{m × n}`. -/
inductive QIBEQuery (P : GPVParams) : Type
  | hash (id : Fin P.n → Bool)
  | extract (id : Fin P.n → Bool)
  deriving DecidableEq

/-- Oracle specification for the two-channel QIBE ROM (`H` and `Extract`). -/
abbrev qibeOracleSpec (P : GPVParams) : Cslib.OracleSpec (QIBEQuery P)
  | .hash _ => Matrix (Fin P.n) (Fin P.n) (ZMod P.q)
  | .extract _ => Matrix (Fin P.m) (Fin P.n) ℤ

/-- Unit cost for `H` queries and zero cost for `Extract` queries. -/
@[expose] def hashCost {P : GPVParams} : QIBEQuery P → ℕ
  | .hash _ => 1
  | .extract _ => 0

/-- `hashCost` evaluates to `1` on `.hash` queries. -/
@[simp] theorem hashCost_hash {P : GPVParams} (id : Fin P.n → Bool) :
    hashCost (P := P) (.hash id) = 1 := rfl

/-- `hashCost` evaluates to `0` on `.extract` queries. -/
@[simp] theorem hashCost_extract {P : GPVParams} (id : Fin P.n → Bool) :
    hashCost (P := P) (.extract id) = 0 := rfl

/-- Unit cost for `Extract` queries and zero cost for `H` queries. -/
@[expose] def extractCost {P : GPVParams} : QIBEQuery P → ℕ
  | .hash _ => 0
  | .extract _ => 1

/-- Output of the adversary's Phase 1 (`choose`): challenge identity `id*`, two unit `n`-qubit
quantum plaintexts `ψ₀, ψ₁`, and internal state `st`. -/
structure ChallengeData (P : GPVParams) (State : Type) : Type where
  /-- Challenge identity `id* ∈ {0, 1}^n`. -/
  idStar : Fin P.n → Bool
  /-- First challenge `n`-qubit quantum plaintext `ψ₀`. -/
  ψ0 : Qubits P.n
  /-- Second challenge `n`-qubit quantum plaintext `ψ₁`. -/
  ψ1 : Qubits P.n
  /-- Unit-norm condition `‖ψ₀‖ = 1`. -/
  hψ0 : ‖ψ0‖ = 1
  /-- Unit-norm condition `‖ψ₁‖ = 1`. -/
  hψ1 : ‖ψ1‖ = 1
  /-- Internal state passed from Phase 1 to Phase 2. -/
  st : State

/-- Two-phase adaptive classical adversary in the QIBE ROM security game
(`Section 3.4`, `main.tex:364, 372–379`). Given public matrix `A`, Phase 1 (`choose`) queries `H`
and `Extract` and outputs `(id*, ψ₀, ψ₁, st)`; Phase 2 (`guess`) receives the classical ciphertext
view `(c1, c0Meas)` (the computational-basis measurement of the challenge quantum ciphertext state)
and may make further adaptive `H`/`Extract` queries before outputting its bit guess `β'`. -/
structure QIBEAdversary (P : GPVParams) (State : Type) : Type where
  /-- Phase 1: given `A`, queries `H`/`Extract` and outputs challenge `(id*, ψ₀, ψ₁, st)`. -/
  choose : Matrix (Fin P.n) (Fin P.m) (ZMod P.q) →
    Cslib.OracleComp (qibeOracleSpec P) (ChallengeData P State)
  /-- Phase 2: given internal state `st` and classical measurement view `(c1, c0Meas)`, queries
  `H`/`Extract` and outputs guess `β'`. -/
  guess : State → (Fin P.m → ZMod P.q) → (Fin P.n → ZMod P.q) →
    Cslib.OracleComp (qibeOracleSpec P) Bool

/-- Oracle-independent syntactic WLOG hygiene for Phase 1 (`main.tex:372–373`):
1. Every `Extract(id)` query occurs only after `id` was queried to `H`.
2. When `choose` returns `cd`, `cd.idStar` was queried to `H` and never queried to `Extract`. -/
inductive ChooseWellFormed {P : GPVParams} {State : Type} :
    Finset (Fin P.n → Bool) → Finset (Fin P.n → Bool) →
    Cslib.OracleComp (qibeOracleSpec P) (ChallengeData P State) → Prop
  | pure (seenH seenExt : Finset (Fin P.n → Bool)) (cd : ChallengeData P State)
      (hH : cd.idStar ∈ seenH) (hExt : cd.idStar ∉ seenExt) :
      ChooseWellFormed seenH seenExt (Pure.pure cd)
  | hash (seenH seenExt : Finset (Fin P.n → Bool)) (id : Fin P.n → Bool)
      (cont : Matrix (Fin P.n) (Fin P.n) (ZMod P.q) →
        Cslib.OracleComp (qibeOracleSpec P) (ChallengeData P State))
      (hcont : ∀ U, ChooseWellFormed (insert id seenH) seenExt (cont U)) :
      ChooseWellFormed seenH seenExt (PFunctor.FreeM.liftBind (QIBEQuery.hash id) cont)
  | extract (seenH seenExt : Finset (Fin P.n → Bool)) (id : Fin P.n → Bool)
      (hseen : id ∈ seenH)
      (cont : Matrix (Fin P.m) (Fin P.n) ℤ →
        Cslib.OracleComp (qibeOracleSpec P) (ChallengeData P State))
      (hcont : ∀ R, ChooseWellFormed seenH (insert id seenExt) (cont R)) :
      ChooseWellFormed seenH seenExt (PFunctor.FreeM.liftBind (QIBEQuery.extract id) cont)

/-- Every return leaf `a` on every execution path of an `OracleComp` program satisfies `R a`. -/
inductive AllReturns {P : GPVParams} {α : Type} (R : α → Prop) :
    Cslib.OracleComp (qibeOracleSpec P) α → Prop
  | pure (a : α) (ha : R a) : AllReturns R (Pure.pure a)
  | liftBind (q : QIBEQuery P)
      (cont : qibeOracleSpec P q → Cslib.OracleComp (qibeOracleSpec P) α)
      (hcont : ∀ r, AllReturns R (cont r)) :
      AllReturns R (PFunctor.FreeM.liftBind q cont)

/-- Validity and query-budget specification (`Q_H` hash queries, `Q_ID` extract queries, and
paper WLOG hygiene) for a two-phase QIBE adversary (`Section 3.4`, `main.tex:364, 372–377`):
every return leaf `cd` of Phase 1 has queried `H(cd.idStar)`, never extracted `cd.idStar` in
Phase 1, and never extracts `cd.idStar` in Phase 2 (`Adv.guess cd.st c1 c0`). -/
@[expose] def QIBEAdversary.IsValid {P : GPVParams} {State : Type}
    (Q_H Q_ID : ℕ) (Adv : QIBEAdversary P State) : Prop :=
  ∃ qH1 qH2 qID1 qID2 : ℕ,
    qH1 + qH2 ≤ Q_H ∧
    qID1 + qID2 ≤ Q_ID ∧
    (∀ A, IsCostBounded hashCost (Adv.choose A) qH1) ∧
    (∀ A, IsCostBounded extractCost (Adv.choose A) qID1) ∧
    (∀ st c1 c0, IsCostBounded hashCost (Adv.guess st c1 c0) qH2) ∧
    (∀ st c1 c0, IsCostBounded extractCost (Adv.guess st c1 c0) qID2) ∧
    (∀ A, ChooseWellFormed ∅ ∅ (Adv.choose A)) ∧
    (∀ A, AllReturns
      (fun cd => ∀ c1 c0,
        QueriesSatisfy (fun q => q ≠ QIBEQuery.extract cd.idStar) (Adv.guess cd.st c1 c0))
      (Adv.choose A))

/-- State of a single identity `id` in the challenger's local ROM storage (`main.tex:375, 394`):
- `empty`: `id` has not yet been queried to `H`;
- `hashed U idx`: `(id, U, ⊥)` recorded at distinct query index `idx`;
- `extracted U idx R extFlag`: `(id, U, R)` recorded at index `idx`, with `extFlag` tracking whether
  `Extract(id)` was invoked. -/
inductive ROMEntry (P : GPVParams) : Type
  | empty
  | hashed (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (idx : ℕ)
  | extracted (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (idx : ℕ)
      (R : Matrix (Fin P.m) (Fin P.n) ℤ) (extFlag : Bool)

/-- Extract the stored hash matrix `U` from a `ROMEntry` (defaulting to `0` if empty). -/
@[expose] def ROMEntry.hashVal {P : GPVParams} :
    ROMEntry P → Matrix (Fin P.n) (Fin P.n) (ZMod P.q)
  | .empty => 0
  | .hashed U _ => U
  | .extracted U _ _ _ => U

/-- `hashVal` on `.empty` is `0`. -/
@[simp] theorem ROMEntry.hashVal_empty {P : GPVParams} :
    (ROMEntry.empty (P := P)).hashVal = 0 := rfl

/-- `hashVal` on `.hashed U idx` is `U`. -/
@[simp] theorem ROMEntry.hashVal_hashed {P : GPVParams}
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (idx : ℕ) :
    (ROMEntry.hashed U idx).hashVal = U := rfl

/-- `hashVal` on `.extracted U idx R ef` is `U`. -/
@[simp] theorem ROMEntry.hashVal_extracted {P : GPVParams}
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (idx : ℕ)
    (R : Matrix (Fin P.m) (Fin P.n) ℤ) (ef : Bool) :
    (ROMEntry.extracted U idx R ef).hashVal = U := rfl

/-- Extract the distinct `H`-query index `Option ℕ` from a `ROMEntry`. -/
@[expose] def ROMEntry.hashIdx {P : GPVParams} : ROMEntry P → Option ℕ
  | .empty => none
  | .hashed _ idx => some idx
  | .extracted _ idx _ _ => some idx

/-- `hashIdx` on `.empty` is `none`. -/
@[simp] theorem ROMEntry.hashIdx_empty {P : GPVParams} :
    (ROMEntry.empty (P := P)).hashIdx = none := rfl

/-- `hashIdx` on `.hashed U idx` is `some idx`. -/
@[simp] theorem ROMEntry.hashIdx_hashed {P : GPVParams}
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (idx : ℕ) :
    (ROMEntry.hashed U idx).hashIdx = some idx := rfl

/-- `hashIdx` on `.extracted U idx R ef` is `some idx`. -/
@[simp] theorem ROMEntry.hashIdx_extracted {P : GPVParams}
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (idx : ℕ)
    (R : Matrix (Fin P.m) (Fin P.n) ℤ) (ef : Bool) :
    (ROMEntry.extracted U idx R ef).hashIdx = some idx := rfl

/-- Whether `Extract(id)` has been queried on this entry. -/
@[expose] def ROMEntry.isExtracted {P : GPVParams} : ROMEntry P → Bool
  | .empty => false
  | .hashed _ _ => false
  | .extracted _ _ _ ef => ef

/-- `isExtracted` on `.empty` is `false`. -/
@[simp] theorem ROMEntry.isExtracted_empty {P : GPVParams} :
    (ROMEntry.empty (P := P)).isExtracted = false := rfl

/-- `isExtracted` on `.hashed U idx` is `false`. -/
@[simp] theorem ROMEntry.isExtracted_hashed {P : GPVParams}
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (idx : ℕ) :
    (ROMEntry.hashed U idx).isExtracted = false := rfl

/-- `isExtracted` on `.extracted U idx R ef` is `ef`. -/
@[simp] theorem ROMEntry.isExtracted_extracted {P : GPVParams}
    (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (idx : ℕ)
    (R : Matrix (Fin P.m) (Fin P.n) ℤ) (ef : Bool) :
    (ROMEntry.extracted U idx R ef).isExtracted = ef := rfl

/-- Challenger's ROM storage state across `Game_0`–`Game_5`. -/
@[ext]
structure ROMState (P : GPVParams) : Type where
  /-- Per-identity ROM entry `(U, idx, R | ⊥, extFlag)`. -/
  table : (Fin P.n → Bool) → ROMEntry P
  /-- Number of distinct `H` queries answered so far. -/
  hCount : ℕ
  /-- Abort flag (set only in `Game_4`/`Game_5` if `Extract` hits an unextracted `.hashed` row). -/
  aborted : Bool

/-- Initial empty ROM state. -/
@[expose] def ROMState.empty (P : GPVParams) : ROMState P :=
  ⟨fun _ => .empty, 0, false⟩

/-- Table lookup on `ROMState.empty P` returns `.empty`. -/
@[simp] theorem ROMState.empty_table (P : GPVParams) (id : Fin P.n → Bool) :
    (ROMState.empty P).table id = .empty := rfl

/-- Query counter on `ROMState.empty P` is `0`. -/
@[simp] theorem ROMState.empty_hCount (P : GPVParams) :
    (ROMState.empty P).hCount = 0 := rfl

/-- Abort flag on `ROMState.empty P` is `false`. -/
@[simp] theorem ROMState.empty_aborted (P : GPVParams) :
    (ROMState.empty P).aborted = false := rfl

/-- Helper: classical computational-basis measurement view `(c1, c0Meas)` of the challenge QIBE
ciphertext given `(c1, x)` and challenge bit `β` (`main.tex:377`). -/
noncomputable def measureChallenge (P : GPVParams) {State : Type}
    (cd : ChallengeData P State) (β : Bool) (c1 : Fin P.m → ZMod P.q)
    (x : Fin P.n → ZMod P.q) :
    PMF ((Fin P.m → ZMod P.q) × (Fin P.n → ZMod P.q)) :=
  let ψ : Qubits P.n := if β then cd.ψ1 else cd.ψ0
  have hψ : ‖ψ‖ = 1 := by
    dsimp [ψ]
    split_ifs
    · exact cd.hψ1
    · exact cd.hψ0
  (Cslib.Quantum.measure (qEncryptState P x ψ) (by rw [norm_qEncryptState, hψ])).map fun c0 =>
    (c1, c0)

/-- Sample real LWE challenge ciphertext measurement `(c1, c0Meas)` using public matrices
`(A, U)`. -/
noncomputable def realChallengeView (P : GPVParams) {State : Type}
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q))
    (cd : ChallengeData P State) (β : Bool) :
    PMF ((Fin P.m → ZMod P.q) × (Fin P.n → ZMod P.q)) :=
  (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
    (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
      (discreteGaussianVec P.m P.hσ_pos).bind fun e =>
        measureChallenge P cd β
          (fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q))
          (fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q))

/-- Generic two-phase ROM game execution returning `β' = β` at fixed matrix `A` and oracle `O`. -/
noncomputable def runTwoPhaseGame (P : GPVParams) {State : Type}
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (O : (q : QIBEQuery P) → StateT (ROMState P) PMF (qibeOracleSpec P q))
    (Adv : QIBEAdversary P State) : PMF Bool :=
  (PMF.uniformOfFintype Bool).bind fun β =>
    ((interpret O (Adv.choose A)).run (ROMState.empty P)).bind fun ⟨cd, s1⟩ =>
      (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
        ((interpret O (Adv.guess cd.st c1 c0)).run s1).map fun ⟨β', _⟩ =>
          decide (β' = β)

/-- Generic ROM oracle parameterized by a hash-matrix law `hLaw` and extraction law `extLaw`. -/
noncomputable def lazyROMOracle (P : GPVParams)
    (hLaw : PMF (Matrix (Fin P.n) (Fin P.n) (ZMod P.q)))
    (extLaw : Matrix (Fin P.n) (Fin P.n) (ZMod P.q) → PMF (Matrix (Fin P.m) (Fin P.n) ℤ)) :
    (q : QIBEQuery P) → StateT (ROMState P) PMF (qibeOracleSpec P q)
  | .hash id => fun s =>
      match s.table id with
      | .empty =>
          hLaw.map fun U =>
            (U, ⟨Function.update s.table id (.hashed U s.hCount), s.hCount + 1, s.aborted⟩)
      | .hashed U _ => PMF.pure (U, s)
      | .extracted U _ _ _ => PMF.pure (U, s)
  | .extract id => fun s =>
      match s.table id with
      | .empty => PMF.pure ((0 : Matrix (Fin P.m) (Fin P.n) ℤ), s)
      | .hashed U idx =>
          (extLaw U).map fun R =>
            (R, ⟨Function.update s.table id (.extracted U idx R true), s.hCount, s.aborted⟩)
      | .extracted U idx R _ =>
          PMF.pure (R, ⟨Function.update s.table id (.extracted U idx R true), s.hCount, s.aborted⟩)

/-- Eager ROM oracle (`Game_2` and `Game_3`, `main.tex:391–408`): on fresh `H(id)`, samples
`(U, R) ← sampleGaussianPair P A` and stores both `(U, R)`; on `Extract(id)`, returns stored `R`. -/
noncomputable def eagerROMOracle (P : GPVParams) (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) :
    (q : QIBEQuery P) → StateT (ROMState P) PMF (qibeOracleSpec P q)
  | .hash id => fun s =>
      match s.table id with
      | .empty =>
          (sampleGaussianPair P A).map fun ⟨U, R⟩ =>
            (U, ⟨Function.update s.table id (.extracted U s.hCount R false),
              s.hCount + 1, s.aborted⟩)
      | .hashed U _ => PMF.pure (U, s)
      | .extracted U _ _ _ => PMF.pure (U, s)
  | .extract id => fun s =>
      match s.table id with
      | .empty => PMF.pure ((0 : Matrix (Fin P.m) (Fin P.n) ℤ), s)
      | .hashed _ _ => PMF.pure ((0 : Matrix (Fin P.m) (Fin P.n) ℤ), ⟨s.table, s.hCount, true⟩)
      | .extracted U idx R _ =>
          PMF.pure (R, ⟨Function.update s.table id (.extracted U idx R true), s.hCount, s.aborted⟩)

/-- **Game 0 (`main.tex:374–384`)**: real QIBE security game.
`(A, T) ← TrapGen`, `H(id) ← Unif(ZMod q^{n×n})`, `Extract(id) ← SampleD(A, T, H(id), σ)`. -/
noncomputable def game0 (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) : PMF Bool :=
  (gpvKeyGen P).bind fun p =>
    @dite _ (p ∈ (gpvKeyGen P).support) (Classical.propDecidable _)
      (fun hp => runTwoPhaseGame P p.1
        (lazyROMOracle P (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q)))
          (gpvExtract P p.1 p.2 (gpvKeyGen_support_isLatticeBasis hp)
            (gpvKeyGen_support_surjective hp)))
        Adv)
      (fun _ => PMF.pure false)

/-- **Game 1 (`main.tex:385–390`)**: `H(id)` returns `A · R mod q` (`R ← D_{ℤ^m, σ}`) while
`Extract(id)` still uses `SampleD(A, T, H(id), σ)` independently of `R`. -/
noncomputable def game1 (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) : PMF Bool :=
  (gpvKeyGen P).bind fun p =>
    @dite _ (p ∈ (gpvKeyGen P).support) (Classical.propDecidable _)
      (fun hp => runTwoPhaseGame P p.1
        (lazyROMOracle P (sampleMatrixSyndrome P p.1)
          (gpvExtract P p.1 p.2 (gpvKeyGen_support_isLatticeBasis hp)
            (gpvKeyGen_support_surjective hp)))
        Adv)
      (fun _ => PMF.pure false)

/-- Intermediate **Game 1.5**: same as `Game 1` except `Extract(id)` samples from exact coset
Gaussians `sampleCosetMatrix P p.1 _ U` instead of `SampleD`. -/
noncomputable def game1Half (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) :
    PMF Bool :=
  (gpvKeyGen P).bind fun p =>
    @dite _ (p ∈ (gpvKeyGen P).support) (Classical.propDecidable _)
      (fun hp => runTwoPhaseGame P p.1
        (lazyROMOracle P (sampleMatrixSyndrome P p.1)
          (sampleCosetMatrix P p.1 (gpvKeyGen_support_surjective hp)))
        Adv)
      (fun _ => PMF.pure false)

/-- **Game 2 (`main.tex:391–401`)**: `H(id)` eagerly samples `(U, R) ← sampleGaussianPair P A` and
stores both; `Extract(id)` retrieves the stored `R` without using the trapdoor `T_A`. -/
noncomputable def game2 (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) : PMF Bool :=
  (gpvKeyGen P).bind fun p =>
    runTwoPhaseGame P p.1 (eagerROMOracle P p.1) Adv

/-- **Game 3 (`main.tex:402–408`)**: replaces `TrapGen` matrix `A` with uniformly random
`A ← Unif(ZMod q^{n × m})`. -/
noncomputable def game3 (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) : PMF Bool :=
  (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
    runTwoPhaseGame P A (eagerROMOracle P A) Adv

/-- QIBE distinguishing advantage `Adv_A^QIBE = |Pr[X_0] - 1 / 2|` (`main.tex:383`). -/
noncomputable def qibeAdvantage (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) : ℝ :=
  |((game0 P Adv).toOuterMeasure {true}).toReal - 1 / 2|

/-- Semantic expansion of `measureChallenge` under uniform `x`: independent of `β` and uniform in
its second coordinate (`qEncrypt_computational_measurement_uniform`). -/
theorem measureChallenge_bind_uniform_x (P : GPVParams) {State : Type}
    (cd : ChallengeData P State) (β : Bool) (c1 : Fin P.m → ZMod P.q) :
    (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind (fun x => measureChallenge P cd β c1 x) =
      (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).map (c1, ·) := by
  dsimp [measureChallenge]
  rw [← PMF.map_bind]
  congr 1
  exact qEncrypt_computational_measurement_uniform P (if β then cd.ψ1 else cd.ψ0)
    (by cases β <;> simp [cd.hψ0, cd.hψ1])

/-- Semantic expansion of `realChallengeView`. -/
theorem realChallengeView_eq (P : GPVParams) {State : Type}
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q))
    (cd : ChallengeData P State) (β : Bool) :
    realChallengeView P A U cd β =
      (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
        (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
          (discreteGaussianVec P.m P.hσ_pos).bind fun e =>
            measureChallenge P cd β
              (fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q))
              (fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q)) := by rfl

/-- Semantic expansion of `eagerROMOracle` on `.hash` queries. -/
theorem eagerROMOracle_hash (P : GPVParams) (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (id : Fin P.n → Bool) (s : ROMState P) :
    eagerROMOracle P A (.hash id) s =
      match s.table id with
      | .empty =>
          (sampleGaussianPair P A).map fun ⟨U, R⟩ =>
            (U, ⟨Function.update s.table id (.extracted U s.hCount R false),
              s.hCount + 1, s.aborted⟩)
      | .hashed U _ => PMF.pure (U, s)
      | .extracted U _ _ _ => PMF.pure (U, s) := by rfl

/-- Semantic expansion of `eagerROMOracle` on `.extract` queries. -/
theorem eagerROMOracle_extract (P : GPVParams) (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (id : Fin P.n → Bool) (s : ROMState P) :
    eagerROMOracle P A (.extract id) s =
      match s.table id with
      | .empty => PMF.pure ((0 : Matrix (Fin P.m) (Fin P.n) ℤ), s)
      | .hashed _ _ => PMF.pure ((0 : Matrix (Fin P.m) (Fin P.n) ℤ), ⟨s.table, s.hCount, true⟩)
      | .extracted U idx R _ =>
          PMF.pure (R, ⟨Function.update s.table id (.extracted U idx R true),
            s.hCount, s.aborted⟩) := by rfl

/-- Semantic expansion of `game3`. -/
theorem game3_eq (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) :
    game3 P Adv =
      (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
        (PMF.uniformOfFintype Bool).bind fun β =>
          ((interpret (eagerROMOracle P A) (Adv.choose A)).run (ROMState.empty P)).bind
            fun ⟨cd, s1⟩ =>
              (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
                ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).map
                  fun ⟨β', _⟩ => decide (β' = β) := by rfl

/-- Semantic expansion of `qibeAdvantage`. -/
theorem qibeAdvantage_eq (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) :
    qibeAdvantage P Adv = |((game0 P Adv).toOuterMeasure {true}).toReal - 1 / 2| := by rfl

/-- Marginal of `sampleGaussianPair P A` on its first component is `sampleMatrixSyndrome P A`. -/
theorem sampleGaussianPair_map_fst (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) :
    (sampleGaussianPair P A).map Prod.fst = sampleMatrixSyndrome P A := by
  dsimp [sampleGaussianPair, sampleMatrixSyndrome]
  rw [PMF.map_comp]
  rfl

/-! ### Hop 1 (`Game_0 → Game_1`), Hop 2 (`Game_1 → Game_2`), Hop 3 (`Game_2 → Game_3`) -/

/-- Helper: comparing two `lazyROMOracle`s that differ only in `hLaw` over a two-phase game. -/
private theorem closeTo_runTwoPhase_lazy_hLaw (P : GPVParams) {State : Type}
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (hLaw1 hLaw2 : PMF (Matrix (Fin P.n) (Fin P.n) (ZMod P.q)))
    (extLaw : Matrix (Fin P.n) (Fin P.n) (ZMod P.q) → PMF (Matrix (Fin P.m) (Fin P.n) ℤ))
    {ε : ℝ≥0∞} (hclose : CloseTo hLaw1 hLaw2 ε)
    {Q_H Q_ID : ℕ} (Adv : QIBEAdversary P State) (hval : Adv.IsValid Q_H Q_ID) :
    CloseTo
      (runTwoPhaseGame P A (lazyROMOracle P hLaw1 extLaw) Adv)
      (runTwoPhaseGame P A (lazyROMOracle P hLaw2 extLaw) Adv)
      ((Q_H : ℝ≥0∞) * ε) := by
  obtain ⟨qH1, qH2, _, _, hQH, _, hchH, _, hguH, _, _, _⟩ := hval
  let O1 := lazyROMOracle P hLaw1 extLaw
  let O2 := lazyROMOracle P hLaw2 extLaw
  have hstep : ∀ (q : QIBEQuery P) (s : ROMState P),
      CloseTo
        ((O1 q s).bind fun x => (PMF.pure x.2).map (x.1, ·))
        ((PMF.pure s).bind (O2 q))
        ((hashCost q : ℝ≥0∞) * ε) := by
    intro q s
    simp only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind]
    cases q with
    | hash id =>
      simp only [hashCost, Nat.cast_one, one_mul, O1, O2, lazyROMOracle]
      cases hst : s.table id with
      | empty => exact hclose.map _
      | hashed U idx => exact (CloseTo.refl _).mono zero_le
      | extracted U idx R ef => exact (CloseTo.refl _).mono zero_le
    | extract id =>
      simp only [hashCost, Nat.cast_zero, zero_mul, O1, O2, lazyROMOracle]
      exact CloseTo.refl _
  refine CloseTo.bind_right _ fun β _ => ?_
  have h1 : CloseTo
      ((interpret O1 (Adv.choose A)).run (ROMState.empty P))
      ((interpret O2 (Adv.choose A)).run (ROMState.empty P))
      ((qH1 : ℝ≥0∞) * ε) := by
    simpa only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] using
      closeTo_run_interpret_simulation hashCost O1 O2 PMF.pure ε hstep
        (Adv.choose A) (hchH A) (ROMState.empty P)
  have h2 : ∀ x : ChallengeData P State × ROMState P,
      x ∈ ((interpret O2 (Adv.choose A)).run (ROMState.empty P)).support →
      CloseTo
        ((realChallengeView P A (x.2.table x.1.idStar).hashVal x.1 β).bind fun ⟨c1, c0⟩ =>
          ((interpret O1 (Adv.guess x.1.st c1 c0)).run x.2).map fun ⟨β', _⟩ => decide (β' = β))
        ((realChallengeView P A (x.2.table x.1.idStar).hashVal x.1 β).bind fun ⟨c1, c0⟩ =>
          ((interpret O2 (Adv.guess x.1.st c1 c0)).run x.2).map fun ⟨β', _⟩ => decide (β' = β))
        ((qH2 : ℝ≥0∞) * ε) := by
    intro ⟨cd, s1⟩ _
    refine CloseTo.bind_right _ fun ⟨c1, c0⟩ _ => ?_
    have hg : CloseTo
        ((interpret O1 (Adv.guess cd.st c1 c0)).run s1)
        ((interpret O2 (Adv.guess cd.st c1 c0)).run s1)
        ((qH2 : ℝ≥0∞) * ε) := by
      simpa only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] using
        closeTo_run_interpret_simulation hashCost O1 O2 PMF.pure ε hstep
          (Adv.guess cd.st c1 c0) (hguH cd.st c1 c0) s1
    exact hg.map _
  refine (h1.bind h2).mono ?_
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQH) zero_le

/-- Helper: comparing two `lazyROMOracle`s that differ only in `extLaw` over a two-phase game. -/
private theorem closeTo_runTwoPhase_lazy_extLaw (P : GPVParams) {State : Type}
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (hLaw : PMF (Matrix (Fin P.n) (Fin P.n) (ZMod P.q)))
    (extLaw1 extLaw2 : Matrix (Fin P.n) (Fin P.n) (ZMod P.q) → PMF (Matrix (Fin P.m) (Fin P.n) ℤ))
    {ε : ℝ≥0∞} (hclose : ∀ U, CloseTo (extLaw1 U) (extLaw2 U) ε)
    {Q_H Q_ID : ℕ} (Adv : QIBEAdversary P State) (hval : Adv.IsValid Q_H Q_ID) :
    CloseTo
      (runTwoPhaseGame P A (lazyROMOracle P hLaw extLaw1) Adv)
      (runTwoPhaseGame P A (lazyROMOracle P hLaw extLaw2) Adv)
      ((Q_ID : ℝ≥0∞) * ε) := by
  obtain ⟨_, _, qID1, qID2, _, hQID, _, hchE, _, hguE, _, _⟩ := hval
  let O1 := lazyROMOracle P hLaw extLaw1
  let O2 := lazyROMOracle P hLaw extLaw2
  have hstep : ∀ (q : QIBEQuery P) (s : ROMState P),
      CloseTo
        ((O1 q s).bind fun x => (PMF.pure x.2).map (x.1, ·))
        ((PMF.pure s).bind (O2 q))
        ((extractCost q : ℝ≥0∞) * ε) := by
    intro q s
    simp only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind]
    cases q with
    | hash id =>
      simp only [extractCost, Nat.cast_zero, zero_mul, O1, O2, lazyROMOracle]
      exact CloseTo.refl _
    | extract id =>
      simp only [extractCost, Nat.cast_one, one_mul, O1, O2, lazyROMOracle]
      cases hst : s.table id with
      | empty => exact (CloseTo.refl _).mono zero_le
      | hashed U idx => exact (hclose U).map _
      | extracted U idx R ef => exact (CloseTo.refl _).mono zero_le
  refine CloseTo.bind_right _ fun β _ => ?_
  have h1 : CloseTo
      ((interpret O1 (Adv.choose A)).run (ROMState.empty P))
      ((interpret O2 (Adv.choose A)).run (ROMState.empty P))
      ((qID1 : ℝ≥0∞) * ε) := by
    simpa only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] using
      closeTo_run_interpret_simulation extractCost O1 O2 PMF.pure ε hstep
        (Adv.choose A) (hchE A) (ROMState.empty P)
  have h2 : ∀ x : ChallengeData P State × ROMState P,
      x ∈ ((interpret O2 (Adv.choose A)).run (ROMState.empty P)).support →
      CloseTo
        ((realChallengeView P A (x.2.table x.1.idStar).hashVal x.1 β).bind fun ⟨c1, c0⟩ =>
          ((interpret O1 (Adv.guess x.1.st c1 c0)).run x.2).map fun ⟨β', _⟩ => decide (β' = β))
        ((realChallengeView P A (x.2.table x.1.idStar).hashVal x.1 β).bind fun ⟨c1, c0⟩ =>
          ((interpret O2 (Adv.guess x.1.st c1 c0)).run x.2).map fun ⟨β', _⟩ => decide (β' = β))
        ((qID2 : ℝ≥0∞) * ε) := by
    intro ⟨cd, s1⟩ _
    refine CloseTo.bind_right _ fun ⟨c1, c0⟩ _ => ?_
    have hg : CloseTo
        ((interpret O1 (Adv.guess cd.st c1 c0)).run s1)
        ((interpret O2 (Adv.guess cd.st c1 c0)).run s1)
        ((qID2 : ℝ≥0∞) * ε) := by
      simpa only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] using
        closeTo_run_interpret_simulation extractCost O1 O2 PMF.pure ε hstep
          (Adv.guess cd.st c1 c0) (hguE cd.st c1 c0) s1
    exact hg.map _
  refine (h1.bind h2).mono ?_
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQID) zero_le

/-- Helper: `P.hm : 6 * n * gadgetWidth q ≤ m` implies `2 * n * log₂ q ≤ m` (Lemma 2 hypothesis). -/
theorem two_mul_n_logb_le_m (P : GPVParams) :
    2 * (P.n : ℝ) * Real.logb 2 P.q ≤ P.m := by
  have hq_pow : (P.q : ℝ) ≤ (2 : ℝ) ^ ((gadgetWidth P.q : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast le_two_pow_gadgetWidth P.q
  have hqpos : (0 : ℝ) < P.q := by exact_mod_cast P.hq_pos
  have hlog : Real.logb 2 P.q ≤ gadgetWidth P.q :=
    (Real.logb_le_iff_le_rpow (by norm_num) hqpos).mpr hq_pow
  have hm_ge : (6 * P.n * gadgetWidth P.q : ℝ) ≤ P.m := by exact_mod_cast P.hm
  have hn_nn : (0 : ℝ) ≤ P.n := Nat.cast_nonneg P.n
  have hk_nn : (0 : ℝ) ≤ gadgetWidth P.q := Nat.cast_nonneg _
  nlinarith

/-- Helper: `8 * √(n * gadgetWidth q) * √(n + log₂ m) ≤ σ` implies `√(n + log₂ m) ≤ σ`. -/
theorem sqrt_n_add_logb_le_sigma (P : GPVParams)
    (hσ_smooth : 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) *
      Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) ≤ P.σ) :
    Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) ≤ P.σ := by
  have hnk : (1 : ℝ) ≤ ((P.n * gadgetWidth P.q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos P.hn P.hk_pos
  have hsq : (1 : ℝ) ≤ Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) := Real.sqrt_le_sqrt hnk
  have hnn : 0 ≤ Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) := Real.sqrt_nonneg _
  nlinarith

/-- **Hop 1 (`Game_0 → Game_1`, `main.tex:385–390`)**:
replacing uniform random oracle responses by `A · R mod q` changes the game by at most
`(n * Q_H + 1) * (2 * 2^(-n / 12)) + 2^(-n)`. -/
theorem game0_closeTo_game1 (P : GPVParams)
    (hσ_smooth : 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) *
      Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) ≤ P.σ)
    {State : Type} {Q_H Q_ID : ℕ} (Adv : QIBEAdversary P State) (hval : Adv.IsValid Q_H Q_ID) :
    CloseTo (game0 P Adv) (game1 P Adv)
      (ENNReal.ofReal
        (((P.n * Q_H + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12)) +
          (2 : ℝ) ^ (-(P.n : ℝ)))) := by
  have _ : Fact (Nat.Prime P.q) := P.qPrime
  let εSym : ℝ := 2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12)
  let badMat : Set (Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) :=
    {A | ¬ CloseTo (syndromeLaw A P.hσ_pos) (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
      (ENNReal.ofReal εSym)}
  let badPair : Set (Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.m) (Fin P.m) ℤ) :=
    Prod.fst ⁻¹' badMat
  -- Bound `(gpvKeyGen P).toOuterMeasure badPair ≤ 2^(-n) + εSym` using `TrapGen` + Lemma 2.
  have hbad_unif : (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).toOuterMeasure
      badMat ≤ ENNReal.ofReal εSym := by
    have hlem := lemma2_syndrome_uniformity P.hn (two_mul_n_logb_le_m P) P.hσ_pos
      (sqrt_n_add_logb_le_sigma P hσ_smooth)
    have hne : (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).toOuterMeasure
        badMat ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal hlem
  have hbad_kg : (gpvKeyGen P).toOuterMeasure badPair ≤
      ENNReal.ofReal εSym + ENNReal.ofReal ((2 : ℝ) ^ (-(P.n : ℝ))) := by
    have htrap := gpvKeyGen_map_fst_closeTo_uniform P badMat
    rw [PMF.toOuterMeasure_map_apply] at htrap
    exact htrap.trans (add_le_add_left hbad_unif _)
  have hgood : ∀ p ∈ (gpvKeyGen P).support, p ∉ badPair →
      CloseTo
        (@dite _ (p ∈ (gpvKeyGen P).support) (Classical.propDecidable _)
          (fun hp => runTwoPhaseGame P p.1
            (lazyROMOracle P (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q)))
              (gpvExtract P p.1 p.2 (gpvKeyGen_support_isLatticeBasis hp)
                (gpvKeyGen_support_surjective hp))) Adv)
          (fun _ => PMF.pure false))
        (@dite _ (p ∈ (gpvKeyGen P).support) (Classical.propDecidable _)
          (fun hp => runTwoPhaseGame P p.1
            (lazyROMOracle P (sampleMatrixSyndrome P p.1)
              (gpvExtract P p.1 p.2 (gpvKeyGen_support_isLatticeBasis hp)
                (gpvKeyGen_support_surjective hp))) Adv)
          (fun _ => PMF.pure false))
        ((Q_H : ℝ≥0∞) * ((P.n : ℝ≥0∞) * ENNReal.ofReal εSym)) := by
    intro p hp hnotbad
    simp only [hp, ↓reduceDIte]
    have hA : CloseTo (syndromeLaw p.1 P.hσ_pos) (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
        (ENNReal.ofReal εSym) := by
      simpa [badPair, badMat] using hnotbad
    have hmat := (sampleMatrixSyndrome_closeTo_uniform P p.1 hA).symm
    exact closeTo_runTwoPhase_lazy_hLaw P p.1 _ _ _ hmat Adv hval
  have htot := closeTo_bind_right_of_bad (gpvKeyGen P) badPair hbad_kg hgood
  refine htot.mono (le_of_eq ?_)
  have hεSym_nn : 0 ≤ εSym := by positivity
  have h2n_nn : 0 ≤ (2 : ℝ) ^ (-(P.n : ℝ)) := by positivity
  rw [← ENNReal.ofReal_natCast P.n, ← ENNReal.ofReal_natCast Q_H,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg P.n),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg Q_H),
    ← ENNReal.ofReal_add hεSym_nn h2n_nn,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; push_cast; ring

/-- **Hop 2a (`Game_1 → Game_1.5`, `main.tex:396–400`)**:
replacing `SampleD` with exact coset Gaussians changes the game by at most
`n * Q_ID * (8 * 2^(-n))`. -/
theorem game1_closeTo_game1_5 (P : GPVParams)
    (hσ_smooth : 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) *
      Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) ≤ P.σ)
    {State : Type} {Q_H Q_ID : ℕ} (Adv : QIBEAdversary P State) (hval : Adv.IsValid Q_H Q_ID) :
    CloseTo (game1 P Adv) (game1Half P Adv)
      (ENNReal.ofReal (((P.n * Q_ID : ℕ) : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ))))) := by
  have htot : CloseTo (game1 P Adv) (game1Half P Adv)
      ((Q_ID : ℝ≥0∞) * ENNReal.ofReal ((P.n : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ))))) := by
    refine CloseTo.bind_right (gpvKeyGen P) fun p hp => ?_
    simp only [hp, ↓reduceDIte]
    exact closeTo_runTwoPhase_lazy_extLaw P p.1 (sampleMatrixSyndrome P p.1) _ _
      (fun U => gpvExtract_closeTo_sampleCosetMatrix P hσ_smooth hp U) Adv hval
  refine htot.mono (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast Q_ID, ← ENNReal.ofReal_mul (Nat.cast_nonneg Q_ID)]
  congr 1; push_cast; ring

/-- **Hop 2b (`Game_1.5 = Game_2`, exact)**:
lazy coset-Gaussian extraction is distributionally identical to eager `(U, R) ← sampleGaussianPair`
pre-sampling at `H`-query time (`main.tex:391–399`). -/
theorem game1_5_eq_game2 (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) :
    game1Half P Adv = game2 P Adv := by
  dsimp [game1Half, game2]
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ (gpvKeyGen P).support
  · simp only [hp, ↓reduceDIte]
    congr 1
    let A := p.1
    have hsurj := gpvKeyGen_support_surjective hp
    let O1 := lazyROMOracle P (sampleMatrixSyndrome P A) (sampleCosetMatrix P A hsurj)
    let O2 := eagerROMOracle P A
    let fillEntry : ROMEntry P → PMF (ROMEntry P)
      | .empty => PMF.pure .empty
      | .hashed U idx =>
          (sampleCosetMatrix P A hsurj U).map fun R => .extracted U idx R false
      | .extracted U idx R ef => PMF.pure (.extracted U idx R ef)
    let relate : ROMState P → PMF (ROMState P) := fun s =>
      (pmfFinFun fun id => fillEntry (s.table id)).map fun tbl => ⟨tbl, s.hCount, s.aborted⟩
    have hhashVal_fill : ∀ (e : ROMEntry P) (e' : ROMEntry P),
        e' ∈ (fillEntry e).support → e'.hashVal = e.hashVal := by
      intro e e' he'
      cases e with
      | empty =>
        simp only [fillEntry, PMF.support_pure, Set.mem_singleton_iff] at he'
        subst he'; rfl
      | hashed U idx =>
        dsimp [fillEntry] at he'
        obtain ⟨R, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he'
        rfl
      | extracted U idx R ef =>
        simp only [fillEntry, PMF.support_pure, Set.mem_singleton_iff] at he'
        subst he'; rfl
    -- Exact single-step commutation of `O1`, `O2`, and `relate`!
    have hstep_eq : ∀ (q : QIBEQuery P) (s : ROMState P),
        ((O1 q s).bind fun x => (relate x.2).map (x.1, ·)) = (relate s).bind (O2 q) := by
      intro q s
      cases q with
      | hash id =>
        dsimp only [O1, O2, lazyROMOracle, eagerROMOracle]
        cases hst : s.table id with
        | empty =>
          dsimp only []
          have hL : ((sampleMatrixSyndrome P A).map fun U =>
                (U, (⟨Function.update s.table id (.hashed U s.hCount),
                  s.hCount + 1, s.aborted⟩ : ROMState P))).bind
                (fun x => (relate x.2).map (x.1, ·)) =
              (pmfFinFun fun x => fillEntry (s.table x)).bind fun tbl =>
                (sampleGaussianPair P A).map fun p =>
                  (p.1, ⟨Function.update tbl id (.extracted p.1 s.hCount p.2 false),
                    s.hCount + 1, s.aborted⟩) := by
            rw [PMF.bind_map]
            dsimp only [relate, Function.comp_def]
            have hrewrite : ∀ U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q),
                ((pmfFinFun fun x =>
                    fillEntry (Function.update s.table id (.hashed U s.hCount) x)).map
                    fun tbl => (⟨tbl, s.hCount + 1, s.aborted⟩ : ROMState P)).map (U, ·) =
                (sampleCosetMatrix P A hsurj U).bind fun R =>
                  (pmfFinFun fun x => fillEntry (s.table x)).map fun tbl =>
                    (U, ⟨Function.update tbl id (.extracted U s.hCount R false),
                      s.hCount + 1, s.aborted⟩) := by
              intro U
              have hfn : (fun x => fillEntry (Function.update s.table id (.hashed U s.hCount) x)) =
                  Function.update (fun x => fillEntry (s.table x)) id
                    ((sampleCosetMatrix P A hsurj U).map fun R =>
                      .extracted U s.hCount R false) := by
                funext x
                by_cases hx : x = id
                · subst hx; simp [fillEntry]
                · simp [hx]
              rw [hfn, pmfFinFun_update_bind]
              simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
            simp_rw [hrewrite]
            rw [sampleGaussianPair_eq_syndrome_bind_coset P A hsurj]
            simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
            rw [PMF.bind_comm]
            congr 1; funext U
            simp only [PMF.map, Function.comp_def]
            exact PMF.bind_comm _ _ _
          have hR : (relate s).bind (fun s' =>
                match s'.table id with
                | .empty => (sampleGaussianPair P A).map fun p =>
                    (p.1, ⟨Function.update s'.table id (.extracted p.1 s'.hCount p.2 false),
                      s'.hCount + 1, s'.aborted⟩)
                | .hashed U _ => PMF.pure (U, s')
                | .extracted U _ _ _ => PMF.pure (U, s')) =
              (pmfFinFun fun x => fillEntry (s.table x)).bind fun tbl =>
                (sampleGaussianPair P A).map fun p =>
                  (p.1, ⟨Function.update tbl id (.extracted p.1 s.hCount p.2 false),
                    s.hCount + 1, s.aborted⟩) := by
            dsimp only [relate]
            rw [PMF.bind_map]
            have hfn : (fun x => fillEntry (s.table x)) =
                Function.update (fun x => fillEntry (s.table x)) id (PMF.pure .empty) := by
              funext x
              by_cases hx : x = id
              · subst hx; simp [hst, fillEntry]
              · simp [hx]
            rw [hfn, pmfFinFun_update_bind, PMF.pure_bind, PMF.bind_map, PMF.bind_map]
            congr 1; funext tbl
            dsimp only [Function.comp_def]
            simp only [Function.update_self, Function.update_idem]
          exact hL.trans hR.symm
        | hashed U idx =>
          dsimp only [relate]
          rw [PMF.pure_bind, PMF.bind_map]
          have hfn : (fun x => fillEntry (s.table x)) =
              Function.update (fun x => fillEntry (s.table x)) id
                ((sampleCosetMatrix P A hsurj U).map fun R => .extracted U idx R false) := by
            funext x
            by_cases hx : x = id
            · subst hx; simp [hst, fillEntry]
            · simp [hx]
          rw [hfn, pmfFinFun_update_bind]
          simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
          congr 1; funext R
          rw [PMF.map]
          congr 1; funext tbl
          simp [Function.update_self]
        | extracted U idx R ef =>
          dsimp only [relate]
          rw [PMF.pure_bind, PMF.bind_map]
          have hfn : (fun x => fillEntry (s.table x)) =
              Function.update (fun x => fillEntry (s.table x)) id
                (PMF.pure (.extracted U idx R ef)) := by
            funext x
            by_cases hx : x = id
            · subst hx; simp [hst, fillEntry]
            · simp [hx]
          rw [hfn, pmfFinFun_update_bind, PMF.pure_bind]
          simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
          rw [PMF.map]
          congr 1; funext tbl
          simp [Function.update_self]
      | extract id =>
        dsimp only [O1, O2, lazyROMOracle, eagerROMOracle]
        cases hst : s.table id with
        | empty =>
          dsimp only [relate]
          rw [PMF.pure_bind, PMF.bind_map]
          have hfn : (fun x => fillEntry (s.table x)) =
              Function.update (fun x => fillEntry (s.table x)) id (PMF.pure .empty) := by
            funext x
            by_cases hx : x = id
            · subst hx; simp [hst, fillEntry]
            · simp [hx]
          rw [hfn, pmfFinFun_update_bind, PMF.pure_bind]
          simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
          rw [PMF.map]
          congr 1; funext tbl
          simp [Function.update_self]
        | hashed U idx =>
          dsimp only [relate]
          have hL : ((sampleCosetMatrix P A hsurj U).map fun R =>
                (R, (⟨Function.update s.table id (.extracted U idx R true),
                  s.hCount, s.aborted⟩ : ROMState P))).bind
                (fun x => ((pmfFinFun fun id' => fillEntry (x.2.table id')).map
                  fun tbl => (⟨tbl, x.2.hCount, x.2.aborted⟩ : ROMState P)).map (x.1, ·)) =
              (sampleCosetMatrix P A hsurj U).bind fun R =>
                (pmfFinFun fun x => fillEntry (s.table x)).map fun tbl =>
                  (R, ⟨Function.update tbl id (.extracted U idx R true),
                    s.hCount, s.aborted⟩) := by
            rw [PMF.bind_map]
            congr 1; funext R
            have hfnL :
                (fun x => fillEntry (Function.update s.table id (.extracted U idx R true) x)) =
                Function.update (fun x => fillEntry (s.table x)) id
                  (PMF.pure (.extracted U idx R true)) := by
              funext x
              by_cases hx : x = id
              · subst hx; simp [fillEntry]
              · simp [hx]
            dsimp only [Function.comp_def]
            rw [hfnL, pmfFinFun_update_bind, PMF.pure_bind]
            simp only [PMF.map_comp, Function.comp_def]
          have hR : ((pmfFinFun fun x => fillEntry (s.table x)).map
                fun tbl => (⟨tbl, s.hCount, s.aborted⟩ : ROMState P)).bind
                (fun s' => match s'.table id with
                  | .empty => PMF.pure ((0 : Matrix (Fin P.m) (Fin P.n) ℤ), s')
                  | .hashed _ _ =>
                      PMF.pure ((0 : Matrix (Fin P.m) (Fin P.n) ℤ), ⟨s'.table, s'.hCount, true⟩)
                  | .extracted U idx R _ =>
                      PMF.pure (R, ⟨Function.update s'.table id (.extracted U idx R true),
                        s'.hCount, s'.aborted⟩)) =
              (sampleCosetMatrix P A hsurj U).bind fun R =>
                (pmfFinFun fun x => fillEntry (s.table x)).map fun tbl =>
                  (R, ⟨Function.update tbl id (.extracted U idx R true),
                    s.hCount, s.aborted⟩) := by
            rw [PMF.bind_map]
            have hfnR : (fun x => fillEntry (s.table x)) =
                Function.update (fun x => fillEntry (s.table x)) id
                  ((sampleCosetMatrix P A hsurj U).map fun R => .extracted U idx R false) := by
              funext x
              by_cases hx : x = id
              · subst hx; simp [hst, fillEntry]
              · simp [hx]
            conv_lhs => rw [hfnR, pmfFinFun_update_bind]
            simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
            congr 1; funext R
            rw [PMF.map]
            congr 1; funext tbl
            simp [Function.update_self, Function.update_idem]
          exact hL.trans hR.symm
        | extracted U idx R ef =>
          dsimp only [relate]
          rw [PMF.pure_bind, PMF.bind_map]
          have hfnR : (fun x => fillEntry (s.table x)) =
              Function.update (fun x => fillEntry (s.table x)) id
                (PMF.pure (.extracted U idx R ef)) := by
            funext x
            by_cases hx : x = id
            · subst hx; simp [hst, fillEntry]
            · simp [hx]
          have hfnL :
              (fun x => fillEntry (Function.update s.table id (.extracted U idx R true) x)) =
              Function.update (fun x => fillEntry (s.table x)) id
                (PMF.pure (.extracted U idx R true)) := by
            funext x
            by_cases hx : x = id
            · subst hx; simp [fillEntry]
            · simp [hx]
          rw [hfnR, hfnL, pmfFinFun_update_bind, pmfFinFun_update_bind, PMF.pure_bind,
            PMF.pure_bind]
          simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
          rw [PMF.map]
          congr 1; funext tbl
          simp [Function.update_self, Function.update_idem]
    -- Lift exact single-step commutation to any `OracleComp` via `run_interpret_simulation`.
    have hprog_eq : ∀ {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α) (s : ROMState P),
        (((interpret O1 prog).run s).bind fun x => (relate x.2).map (x.1, ·)) =
        (relate s).bind fun t => (interpret O2 prog).run t :=
      fun prog s => Cslib.OracleComp.run_interpret_simulation O1 O2 relate hstep_eq prog s
    have hrel_empty : relate (ROMState.empty P) = PMF.pure (ROMState.empty P) := by
      dsimp only [relate, ROMState.empty]
      have hfn : (fun _ : Fin P.n → Bool => fillEntry .empty) = fun _ => PMF.pure .empty := rfl
      rw [hfn, pmfFinFun_pure, PMF.pure_map]
    have hrun_eq : runTwoPhaseGame P A O1 Adv = runTwoPhaseGame P A O2 Adv := by
      dsimp only [runTwoPhaseGame]
      congr 1; funext β
      have h1 := hprog_eq (Adv.choose A) (ROMState.empty P)
      rw [hrel_empty, PMF.pure_bind] at h1
      rw [← h1, PMF.bind_bind]
      congr 1; funext x1
      rcases x1 with ⟨cd, s1⟩
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      have hhash : ∀ t ∈ (relate s1).support,
          (t.table cd.idStar).hashVal = (s1.table cd.idStar).hashVal := by
        intro t ht
        dsimp only [relate, pmfFinFun] at ht
        obtain ⟨tbl, htbl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htbl
        rw [mem_support_pmfVec_iff] at hv
        have hvi := hv (Fintype.equivFin (Fin P.n → Bool) cd.idStar)
        simp only [Equiv.symm_apply_apply] at hvi
        exact hhashVal_fill (s1.table cd.idStar) _ hvi
      have hswap : ((relate s1).bind fun t =>
            (realChallengeView P A (t.table cd.idStar).hashVal cd β).bind fun cc =>
              ((interpret O2 (Adv.guess cd.st cc.1 cc.2)).run t).map fun y =>
                decide (y.1 = β)) =
          ((realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun cc =>
            ((relate s1).bind fun t => (interpret O2 (Adv.guess cd.st cc.1 cc.2)).run t).map
              fun y => decide (y.1 = β)) := by
        have hcongr : ((relate s1).bind fun t =>
              (realChallengeView P A (t.table cd.idStar).hashVal cd β).bind fun cc =>
                ((interpret O2 (Adv.guess cd.st cc.1 cc.2)).run t).map fun y =>
                  decide (y.1 = β)) =
            ((relate s1).bind fun t =>
              (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun cc =>
                ((interpret O2 (Adv.guess cd.st cc.1 cc.2)).run t).map fun y =>
                  decide (y.1 = β)) := by
          ext b'
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun t => ?_
          by_cases ht : t ∈ (relate s1).support
          · rw [hhash t ht]
          · rw [PMF.mem_support_iff, not_not] at ht
            simp [ht]
        rw [hcongr, PMF.bind_comm]
        congr 1; funext cc
        rw [PMF.map_bind]
      rw [hswap]
      congr 1; funext cc
      rw [← hprog_eq (Adv.guess cd.st cc.1 cc.2) s1]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.map]
      congr 1; funext y
      rw [PMF.map]
      exact (PMF.bind_const (relate y.2) (PMF.pure (decide (y.1 = β)))).symm
    exact congrFun (congrArg DFunLike.coe hrun_eq) b
  · rw [PMF.mem_support_iff, not_not] at hp
    simp [hp]

/-- **Hop 2 (`Game_1 → Game_2`, `main.tex:391–401`)**: combined statistical distance
`n * Q_ID * (8 * 2^(-n))`. -/
theorem game1_closeTo_game2 (P : GPVParams)
    (hσ_smooth : 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) *
      Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) ≤ P.σ)
    {State : Type} {Q_H Q_ID : ℕ} (Adv : QIBEAdversary P State) (hval : Adv.IsValid Q_H Q_ID) :
    CloseTo (game1 P Adv) (game2 P Adv)
      (ENNReal.ofReal (((P.n * Q_ID : ℕ) : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ))))) := by
  rw [← game1_5_eq_game2 P Adv]
  exact game1_closeTo_game1_5 P hσ_smooth Adv hval

/-- **Hop 3 (`Game_2 → Game_3`, `main.tex:402–408`)**:
replacing `TrapGen` matrix `A` with uniformly random `A` changes the game by at most `2^(-n)`. -/
theorem game2_closeTo_game3 (P : GPVParams) {State : Type} (Adv : QIBEAdversary P State) :
    CloseTo (game2 P Adv) (game3 P Adv) (ENNReal.ofReal ((2 : ℝ) ^ (-(P.n : ℝ)))) := by
  have h2 : game2 P Adv = ((gpvKeyGen P).map Prod.fst).bind fun A =>
      runTwoPhaseGame P A (eagerROMOracle P A) Adv := by
    dsimp [game2]
    rw [PMF.bind_map]
    rfl
  rw [h2]
  exact (gpvKeyGen_map_fst_closeTo_uniform P).bind_left _

end Papers.arxiv_2109_15049
