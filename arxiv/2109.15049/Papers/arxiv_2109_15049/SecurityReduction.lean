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

public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import Papers.arxiv_2109_15049.SecurityGames
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hop 4, Game 5, and the Prime-Modulus LWE Reduction (Section 3.4)

This module formalizes the reduction half of Section 3.4 (`main.tex:409–434`) of
Gao–Yang–Zhang–Liu (`arXiv:2109.15049`):
1. The exact decomposition (`splitLWEMatrix`, `splitLWEMatrix_publicMatrixLaw`) of an
   `(m + n) × (n + 1)` prime-modulus LWE matrix (`Cslib.Crypto.LWE.publicMatrixLaw`) into
   `(A, U*, c1, x)`.
2. `Game_4`, `Game_5`, the explicit prime-modulus LWE distinguisher `qibeLWEDistinguisher`,
   and the exact identity `game4_game5_diff_eq_lweAdv`.
3. Exact Game 5 uniformity (`game5_coin_prob_eq_half`: `Pr[Game_5_coin = true] = 1 / 2`)
   via `qEncrypt_computational_measurement_uniform`.
4. Hop 4 (`game3Idx_closeTo_game4`): statistical indistinguishability between `game3Idx` and
   `game4` within `(n + 1) * (2 * 2^(-n / 12))`.

## Main definitions

* `Papers.arxiv_2109_15049.noiseModQ`: discrete Gaussian error distribution reduced modulo `q`.
* `Papers.arxiv_2109_15049.splitLWEMatrix`: bijection decomposing an `(m + n) × (n + 1)` prime
  LWE matrix into `(A, U, c1, x)`.
* `Papers.arxiv_2109_15049.coinOnNone`: fair-coin post-processing of `none` (abort) outcomes.
* `Papers.arxiv_2109_15049.oracle4`, `Papers.arxiv_2109_15049.game4`,
  `Papers.arxiv_2109_15049.game5`, `Papers.arxiv_2109_15049.game3Idx`: ROM Games 3 (indexed),
  4, and 5 (`main.tex:409–434`).
* `Papers.arxiv_2109_15049.qibeLWEDistinguisher`, `Papers.arxiv_2109_15049.primeLWEAdvantage`:
  explicit reduction algorithm `B` and its prime-modulus Decision-LWE advantage.

## Main results

* `Papers.arxiv_2109_15049.splitLWEMatrix_publicMatrixLaw`: exact decomposition of
  `Cslib.Crypto.LWE.publicMatrixLaw` into independent `(A, U, s, e0, e)`.
* `Papers.arxiv_2109_15049.game4_game5_diff_eq_lweAdv`: exact equality with `primeLWEAdvantage`.
* `Papers.arxiv_2109_15049.game5_coin_prob_eq_half`: exact `Pr[Game_5_coin = true] = 1 / 2`
  from `qEncrypt_computational_measurement_uniform` (`main.tex:433`).
* `Papers.arxiv_2109_15049.game3Idx_closeTo_game4`: Hop 4 (`Game_3 → Game_4`, `main.tex:413–421`).
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Crypto Cslib.OracleComp Cslib.Probability Cslib.Quantum Filter Real
open scoped BigOperators ENNReal Matrix NNReal

/-! ### Prime-Modulus LWE Matrix Decomposition and Distributions -/

/-- Discrete Gaussian error coordinate reduced modulo `q`, matching `Cslib.Crypto.PrimeLWE`. -/
noncomputable def noiseModQ (P : GPVParams) : PMF (ZMod P.q) :=
  (discreteGaussian1D P.hσ_pos 0).map (Int.cast : ℤ → ZMod P.q)

/-- Bijection splitting an `(m + n) × (n + 1)` prime-LWE public matrix `[b | B]` into
`(A, U, c1, x)` where the first `m` rows form `[c1 | Aᵀ]` and the last `n` rows form `[x | Uᵀ]`. -/
def splitLWEMatrix (P : GPVParams) :
    Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q) ≃
      (Matrix (Fin P.n) (Fin P.m) (ZMod P.q) ×
       Matrix (Fin P.n) (Fin P.n) (ZMod P.q) ×
       (Fin P.m → ZMod P.q) ×
       (Fin P.n → ZMod P.q)) where
  toFun M :=
    (Matrix.of fun i j => M (Fin.castAdd P.n j) i.succ,
     Matrix.of fun i' i => M (Fin.natAdd P.m i) i'.succ,
     fun j => M (Fin.castAdd P.n j) 0,
     fun i => M (Fin.natAdd P.m i) 0)
  invFun t :=
    let (A, U, c1, x) := t
    Matrix.of fun r =>
      Fin.addCases
        (fun j => Fin.cons (c1 j) (fun i => A i j))
        (fun i => Fin.cons (x i) (fun i' => U i' i))
        r
  left_inv M := by
    ext r c
    refine Fin.addCases (fun j => ?_) (fun i => ?_) r
    · refine Fin.cases ?_ (fun k => ?_) c <;> simp
    · refine Fin.cases ?_ (fun k => ?_) c <;> simp
  right_inv := fun ⟨A, U, c1, x⟩ => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext i j; simp
    · ext i' i; simp
    · funext j; simp
    · funext i; simp

/-- Helper: `PMF.pi` over `Fin k` agrees with `pmfVec`. -/
private theorem pmf_pi_eq_pmfVec {α : Type*} [Finite α] {k : ℕ} (p : Fin k → PMF α) :
    PMF.pi p = pmfVec p := by
  induction k with
  | zero =>
    ext v
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv
    simp [pmfVec_zero, PMF.pi_apply]
  | succ k ih =>
    ext v
    rw [pmfVec_succ, PMF.bind_apply, PMF.pi_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single (v 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail v)]
      · have heq : Fin.cons (α := fun _ => α) (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
        rw [heq, ← ih (fun i => p i.succ), PMF.pi_apply]
        simp only [↓reduceIte]
        rfl
      · intro tail hne
        have hne' : v ≠ Fin.cons (α := fun _ => α) (v 0) tail := by
          intro h
          apply hne
          funext i
          have := congrFun h i.succ
          simpa [Fin.tail] using this.symm
        simp [hne']
    · intro x0 hne
      rw [PMF.map_apply]
      convert mul_zero (p 0 x0) using 2
      refine (tsum_congr fun tail => ?_).trans tsum_zero
      have hne' : v ≠ Fin.cons (α := fun _ => α) x0 tail := by
        intro h
        apply hne
        have := congrFun h 0
        simpa using this.symm
      simp [hne']

/-- Helper: splitting `PMF.pi (fun _ : Fin (m + n) => ν)` into independent `Fin m` and `Fin n`
blocks via `Fin.addCases`. -/
private theorem pmf_pi_add_eq {α : Type*} [Finite α] (m n : ℕ) (ν : PMF α) :
    PMF.pi (fun _ : Fin (m + n) => ν) =
      (PMF.pi (fun _ : Fin m => ν)).bind fun e1 =>
        (PMF.pi (fun _ : Fin n => ν)).map fun e2 => Fin.addCases e1 e2 := by
  classical
  let splitEquiv : (Fin m → α) × (Fin n → α) ≃ (Fin (m + n) → α) :=
    { toFun := fun p => Fin.addCases p.1 p.2
      invFun := fun f => (fun j => f (Fin.castAdd n j), fun i => f (Fin.natAdd m i))
      left_inv := fun ⟨e1, e2⟩ => by
        refine Prod.ext (funext fun j => ?_) (funext fun i => ?_) <;> simp
      right_inv := fun f => by
        funext r
        refine Fin.addCases (fun j => ?_) (fun i => ?_) r <;> simp }
  ext f
  rw [PMF.bind_apply, tsum_eq_single (splitEquiv.symm f).1]
  · rw [PMF.map_apply, tsum_eq_single (splitEquiv.symm f).2]
    · have heq : Fin.addCases (splitEquiv.symm f).1 (splitEquiv.symm f).2 = f :=
        splitEquiv.apply_symm_apply f
      rw [heq]
      simp only [↓reduceIte, PMF.pi_apply]
      rw [Fin.prod_univ_add]
      rfl
    · intro e2 hne
      have hne' : f ≠ fun i => Fin.addCases (splitEquiv.symm f).1 e2 i := fun h => by
        apply hne
        have hsym : splitEquiv.symm f = splitEquiv.symm (splitEquiv ((splitEquiv.symm f).1, e2)) :=
          congrArg splitEquiv.symm h
        rw [splitEquiv.symm_apply_apply] at hsym
        exact (congrArg Prod.snd hsym).symm
      simp [hne']
  · intro e1 hne
    rw [PMF.map_apply]
    convert mul_zero _ using 2
    refine (tsum_congr fun e2 => ?_).trans tsum_zero
    have hne' : f ≠ fun i => Fin.addCases e1 e2 i := fun h => by
      apply hne
      have hsym : splitEquiv.symm f = splitEquiv.symm (splitEquiv (e1, e2)) :=
        congrArg splitEquiv.symm h
      rw [splitEquiv.symm_apply_apply] at hsym
      exact (congrArg Prod.fst hsym).symm
    simp [hne']

/-- **Exact LWE sample decomposition**: mapping `Cslib.Crypto.LWE.publicMatrixLaw P.n (P.m + P.n)
(noiseModQ P)` through `splitLWEMatrix P` yields independent uniform `A, U, s` and discrete
Gaussian `e0 ← D_{ℤ^n, σ}, e ← D_{ℤ^m, σ}` with `c1 = Aᵀ s + e` and `x = Uᵀ s + e0`. -/
theorem splitLWEMatrix_publicMatrixLaw (P : GPVParams) :
    (Cslib.Crypto.LWE.publicMatrixLaw P.n (P.m + P.n) (noiseModQ P)).map (splitLWEMatrix P) =
      (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
        (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q))).bind fun U =>
          (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
            (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
              (discreteGaussianVec P.m P.hσ_pos).map fun e =>
                (A, U, fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q),
                  fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q)) := by
  let matSplit : Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Matrix (Fin P.n) (Fin P.n) (ZMod P.q) ≃
      Matrix (Fin (P.m + P.n)) (Fin P.n) (ZMod P.q) :=
    { toFun := fun p => Matrix.of fun r =>
        Fin.addCases (fun j i => p.1 i j) (fun i i' => p.2 i' i) r
      invFun := fun B =>
        (Matrix.of fun i j => B (Fin.castAdd P.n j) i,
         Matrix.of fun i' i => B (Fin.natAdd P.m i) i')
      left_inv := fun ⟨A, U⟩ => by
        refine Prod.ext (by ext i j; simp) (by ext i' i; simp)
      right_inv := fun B => by
        ext r c
        refine Fin.addCases (fun j => ?_) (fun i => ?_) r <;> simp }
  have hmat_unif : PMF.uniformOfFintype (Matrix (Fin (P.m + P.n)) (Fin P.n) (ZMod P.q)) =
      (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
        (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q))).map fun U =>
          matSplit (A, U) := by
    rw [← PMF.uniformOfFintype_map_equiv matSplit, ← PMF.uniformOfFintype_prod]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hgauss_mod : ∀ k : ℕ,
      PMF.pi (fun _ : Fin k => noiseModQ P) =
        (discreteGaussianVec k P.hσ_pos).map fun v i => (v i : ZMod P.q) := by
    intro k
    rw [pmf_pi_eq_pmfVec, discreteGaussianVec_eq_pmfVec]
    exact pmfVec_map (fun _ : Fin k => discreteGaussian1D P.hσ_pos 0)
      (fun _ => (Int.cast : ℤ → ZMod P.q))
  dsimp [Cslib.Crypto.LWE.publicMatrixLaw]
  simp only [PMF.map_bind, PMF.pure_map]
  rw [hmat_unif, pmf_pi_add_eq P.m P.n (noiseModQ P), hgauss_mod P.m, hgauss_mod P.n]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  -- Reorder binds: `(s, A, U, e, e0)` → `(A, U, s, e0, e)`.
  rw [PMF.bind_comm]
  congr 1; funext A
  rw [PMF.bind_comm]
  congr 1; funext U
  congr 1; funext s
  rw [PMF.bind_comm]
  congr 1; funext e0
  congr 1; funext e
  -- Check `splitLWEMatrix P (publicMatrix (matSplit (A, U)) s (Fin.addCases e e0))`.
  have hsplit : splitLWEMatrix P
      (Cslib.Crypto.LWE.publicMatrix (matSplit (A, U)) s
        (Fin.addCases (fun j => (e j : ZMod P.q)) (fun i => (e0 i : ZMod P.q)))) =
      (A, U, fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q),
        fun i => (Uᵀ *ᵥ s) i + (e0 i : ZMod P.q)) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext i j
      simp [splitLWEMatrix, Cslib.Crypto.LWE.publicMatrix, matSplit]
    · ext i' i
      simp [splitLWEMatrix, Cslib.Crypto.LWE.publicMatrix, matSplit]
    · funext j
      simp [splitLWEMatrix, Cslib.Crypto.LWE.publicMatrix, matSplit, Matrix.mulVec, dotProduct]
    · funext i
      simp [splitLWEMatrix, Cslib.Crypto.LWE.publicMatrix, matSplit, Matrix.mulVec, dotProduct]
  rw [hsplit]
  rfl

/-! ### Games 4 & 5, Explicit LWE Distinguisher `B`, and Exact Game 5 Uniformity -/

/-- Randomize `none` (abort) with an independent uniform coin flip, preserving `some b`. -/
noncomputable def coinOnNone : Option Bool → PMF Bool
  | some b => PMF.pure b
  | none => PMF.uniformOfFintype Bool

/-- Evaluation of `coinOnNone` on `some b`. -/
theorem coinOnNone_some (b : Bool) : coinOnNone (some b) = PMF.pure b := by rfl

/-- Evaluation of `coinOnNone` on `none`. -/
theorem coinOnNone_none : coinOnNone none = PMF.uniformOfFintype Bool := by rfl

/-- `Game_4` / `Game_5` ROM oracle (`main.tex:409–410`): at the guessed distinct query index
`hCount = iStar`, embeds `Ustar` with no secret key (`.hashed Ustar iStar`); on all other fresh
`H` queries, samples `(U, R) ← sampleGaussianPair P A`. Extracting a `.hashed` row sets
`aborted := true`. -/
noncomputable def oracle4 (P : GPVParams) (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (Ustar : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (iStar : ℕ) :
    (q : QIBEQuery P) → StateT (ROMState P) PMF (qibeOracleSpec P q)
  | .hash id => fun s =>
      match s.table id with
      | .empty =>
          if s.hCount = iStar then
            PMF.pure (Ustar,
              ⟨Function.update s.table id (.hashed Ustar s.hCount), s.hCount + 1, s.aborted⟩)
          else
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
          PMF.pure (R, ⟨Function.update s.table id (.extracted U idx R true),
            s.hCount, s.aborted⟩)

/-- Core execution of `Game_4` / `Game_5` given `(A, Ustar, c1, x)`: outputs `some (β' = β)` if
`¬abort` (the challenge identity is the `i*`-th hash query and was never extracted), and `none`
on `abort` (`main.tex:409–426`). -/
noncomputable def runGame4Core (P : GPVParams) {State : Type}
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (Ustar : Matrix (Fin P.n) (Fin P.n) (ZMod P.q))
    (c1 : Fin P.m → ZMod P.q) (x : Fin P.n → ZMod P.q)
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) : PMF (Option Bool) :=
  let _ : NeZero Q_H := ⟨hQH.ne'⟩
  (PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
    (PMF.uniformOfFintype Bool).bind fun β =>
      ((interpret (oracle4 P A Ustar iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
        fun ⟨cd, s1⟩ =>
          if !s1.aborted && ((s1.table cd.idStar).hashIdx == some iStar.val) &&
              !(s1.table cd.idStar).isExtracted then
            (measureChallenge P cd β c1 x).bind fun ⟨c1', c0⟩ =>
              ((interpret (oracle4 P A Ustar iStar.val) (Adv.guess cd.st c1' c0)).run s1).map
                fun ⟨β', s2⟩ =>
                  if !s2.aborted && !(s2.table cd.idStar).isExtracted then
                    some (decide (β' = β))
                  else none
          else PMF.pure none

/-- **Game 4 (`main.tex:409–421`)**: runs `runGame4Core` on a real `(m + n)`-sample prime LWE
matrix `M ← publicMatrixLaw P.n (P.m + P.n) (noiseModQ P)`. -/
noncomputable def game4 (P : GPVParams) {State : Type}
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) : PMF (Option Bool) :=
  (Cslib.Crypto.LWE.publicMatrixLaw P.n (P.m + P.n) (noiseModQ P)).bind fun M =>
    let (A, Ustar, c1, x) := splitLWEMatrix P M
    runGame4Core P A Ustar c1 x Q_H hQH Adv

/-- **Game 5 (`main.tex:422–434`)**: runs `runGame4Core` on a uniformly random `(m + n) × (n + 1)`
matrix `M ← PMF.uniformOfFintype`. -/
noncomputable def game5 (P : GPVParams) {State : Type}
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) : PMF (Option Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q))).bind fun M =>
    let (A, Ustar, c1, x) := splitLWEMatrix P M
    runGame4Core P A Ustar c1 x Q_H hQH Adv

/-- **Explicit LWE distinguisher `B` (`Section 3.4`, `main.tex:364, 425–429`)**:
given an `(m + n) × (n + 1)` matrix `M`, splits `M` into `(A, Ustar, c1, x)`, simulates `Adv`
with `runGame4Core`, outputs `β' = β` on `¬abort`, and flips a fair coin on `abort`. -/
noncomputable def qibeLWEDistinguisher (P : GPVParams) {State : Type}
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State)
    (M : Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q)) : PMF Bool :=
  let (A, Ustar, c1, x) := splitLWEMatrix P M
  (runGame4Core P A Ustar c1 x Q_H hQH Adv).bind coinOnNone

/-- Distinguishing advantage of a randomized test `B` between the real `(m + n)`-sample prime LWE
law `Cslib.Crypto.LWE.publicMatrixLaw` and the uniform matrix law. -/
noncomputable def primeLWEAdvantage (P : GPVParams)
    (B : Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q) → PMF Bool) : ℝ :=
  |(((Cslib.Crypto.LWE.publicMatrixLaw P.n (P.m + P.n) (noiseModQ P)).bind B).toOuterMeasure
      {true}).toReal -
    (((PMF.uniformOfFintype (Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q))).bind
      B).toOuterMeasure {true}).toReal|

/-- Semantic expansion of `primeLWEAdvantage`. -/
theorem primeLWEAdvantage_eq (P : GPVParams)
    (B : Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q) → PMF Bool) :
    primeLWEAdvantage P B =
      |(((Cslib.Crypto.LWE.publicMatrixLaw P.n (P.m + P.n) (noiseModQ P)).bind B).toOuterMeasure
          {true}).toReal -
        (((PMF.uniformOfFintype (Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q))).bind
          B).toOuterMeasure {true}).toReal| := by rfl

/-- Exact identity: running `qibeLWEDistinguisher` on real LWE vs uniform equals `game4` vs
`game5` post-processed by `coinOnNone` (`main.tex:425–428`). -/
theorem game4_game5_diff_eq_lweAdv (P : GPVParams) {State : Type}
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) :
    |(((game4 P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal -
      (((game5 P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal| =
      primeLWEAdvantage P (qibeLWEDistinguisher P Q_H hQH Adv) := by
  rcases Adv with ⟨_, _⟩
  dsimp [game4, game5, primeLWEAdvantage]
  simp only [PMF.bind_bind]
  rfl

/-- **Exact Game 5 uniformity (`main.tex:430–434`)**: because `qEncryptState P x ψ_β` measured in
the computational basis under uniform `x` is exact uniform independent of `β`
(`qEncrypt_computational_measurement_uniform`), `Pr[Game_5_coin = true] = 1 / 2` identically! -/
theorem game5_coin_prob_eq_half (P : GPVParams) {State : Type}
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) :
    (((game5 P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal = 1 / 2 := by
  have _ : NeZero Q_H := ⟨hQH.ne'⟩
  have hgame5_eq : (game5 P Q_H hQH Adv).bind coinOnNone = PMF.uniformOfFintype Bool := by
    -- Push `splitLWEMatrix P` through uniform `M` to get 4 independent draws `(A, U, c1, x)`.
    have hsplit_unif :
        (PMF.uniformOfFintype (Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q))).map
          (splitLWEMatrix P) =
        (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
          (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q))).bind fun U =>
            (PMF.uniformOfFintype (Fin P.m → ZMod P.q)).bind fun c1 =>
              (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).map fun x => (A, U, c1, x) := by
      rw [PMF.uniformOfFintype_map_equiv (splitLWEMatrix P), ← PMF.uniformOfFintype_prod,
        ← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hrew : (game5 P Q_H hQH Adv).bind coinOnNone =
        ((PMF.uniformOfFintype (Matrix (Fin (P.m + P.n)) (Fin (P.n + 1)) (ZMod P.q))).map
          (splitLWEMatrix P)).bind fun t =>
            (runGame4Core P t.1 t.2.1 t.2.2.1 t.2.2.2 Q_H hQH Adv).bind coinOnNone := by
      dsimp [game5]
      rw [PMF.bind_map, PMF.bind_bind]
      rfl
    rw [hrew, hsplit_unif]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    -- Show that for every fixed `(A, U, c1)`, integrating over `x` and `β` yields `Unif(Bool)`.
    have hinner : ∀ (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
        (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (c1 : Fin P.m → ZMod P.q),
        ((PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun x =>
          (runGame4Core P A U c1 x Q_H hQH Adv).bind coinOnNone) =
        PMF.uniformOfFintype Bool := by
      intro A U c1
      dsimp only [runGame4Core]
      simp only [PMF.bind_bind]
      -- Swap `x` past `iStar`, `β`, and Phase 1 `(cd, s1)`!
      rw [PMF.bind_comm]
      have hi : ∀ iStar : Fin Q_H,
          ((PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun x =>
            (PMF.uniformOfFintype Bool).bind fun β =>
              ((interpret (oracle4 P A U iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
                fun p1 =>
                  (if !p1.2.aborted && ((p1.2.table p1.1.idStar).hashIdx == some iStar.val) &&
                      !(p1.2.table p1.1.idStar).isExtracted then
                    (measureChallenge P p1.1 β c1 x).bind fun cc =>
                      ((interpret (oracle4 P A U iStar.val)
                        (Adv.guess p1.1.st cc.1 cc.2)).run p1.2).map fun p2 =>
                          if !p2.2.aborted && !(p2.2.table p1.1.idStar).isExtracted then
                            some (decide (p2.1 = β))
                          else none
                  else PMF.pure none).bind coinOnNone) = PMF.uniformOfFintype Bool := by
        intro iStar
        rw [PMF.bind_comm]
        have hswap1 :
            ((PMF.uniformOfFintype Bool).bind fun β =>
              (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun x =>
                ((interpret (oracle4 P A U iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
                  fun p1 =>
                    (if !p1.2.aborted && ((p1.2.table p1.1.idStar).hashIdx == some iStar.val) &&
                        !(p1.2.table p1.1.idStar).isExtracted then
                      (measureChallenge P p1.1 β c1 x).bind fun cc =>
                        ((interpret (oracle4 P A U iStar.val)
                          (Adv.guess p1.1.st cc.1 cc.2)).run p1.2).map fun p2 =>
                            if !p2.2.aborted && !(p2.2.table p1.1.idStar).isExtracted then
                              some (decide (p2.1 = β))
                            else none
                    else PMF.pure none).bind coinOnNone) =
            ((interpret (oracle4 P A U iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
              fun p1 =>
                if !p1.2.aborted && ((p1.2.table p1.1.idStar).hashIdx == some iStar.val) &&
                    !(p1.2.table p1.1.idStar).isExtracted then
                  (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun c0 =>
                    ((interpret (oracle4 P A U iStar.val)
                      (Adv.guess p1.1.st c1 c0)).run p1.2).bind fun p2 =>
                        (PMF.uniformOfFintype Bool).bind fun β =>
                          coinOnNone (if !p2.2.aborted && !(p2.2.table p1.1.idStar).isExtracted then
                            some (decide (p2.1 = β))
                          else none)
                else PMF.uniformOfFintype Bool := by
          have hstep1 : ∀ β : Bool,
              ((PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun x =>
                ((interpret (oracle4 P A U iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
                  fun p1 =>
                    (if !p1.2.aborted && ((p1.2.table p1.1.idStar).hashIdx == some iStar.val) &&
                        !(p1.2.table p1.1.idStar).isExtracted then
                      (measureChallenge P p1.1 β c1 x).bind fun cc =>
                        ((interpret (oracle4 P A U iStar.val)
                          (Adv.guess p1.1.st cc.1 cc.2)).run p1.2).map fun p2 =>
                            if !p2.2.aborted && !(p2.2.table p1.1.idStar).isExtracted then
                              some (decide (p2.1 = β))
                            else none
                    else PMF.pure none).bind coinOnNone) =
              ((interpret (oracle4 P A U iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
                fun p1 =>
                  if !p1.2.aborted && ((p1.2.table p1.1.idStar).hashIdx == some iStar.val) &&
                      !(p1.2.table p1.1.idStar).isExtracted then
                    (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun c0 =>
                      ((interpret (oracle4 P A U iStar.val)
                        (Adv.guess p1.1.st c1 c0)).run p1.2).bind fun p2 =>
                          coinOnNone (if !p2.2.aborted && !(p2.2.table p1.1.idStar).isExtracted then
                            some (decide (p2.1 = β))
                          else none)
                  else PMF.uniformOfFintype Bool := by
            intro β
            rw [PMF.bind_comm]
            congr 1; funext ⟨cd, s1⟩
            by_cases hcond :
                (!s1.aborted && ((s1.table cd.idStar).hashIdx == some iStar.val) &&
                  !(s1.table cd.idStar).isExtracted) = true
            · simp only [hcond, ↓reduceIte, PMF.bind_bind]
              have hmeas := measureChallenge_bind_uniform_x P cd β c1
              have hpush := congrArg (fun μ => μ.bind fun cc =>
                (((interpret (oracle4 P A U iStar.val) (Adv.guess cd.st cc.1 cc.2)).run s1).map
                  fun p2 => if !p2.2.aborted && !(p2.2.table cd.idStar).isExtracted then
                    some (decide (p2.1 = β))
                  else none).bind coinOnNone) hmeas
              simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at hpush ⊢
              exact hpush
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, coinOnNone,
                PMF.bind_const]
          simp_rw [hstep1]
          rw [PMF.bind_comm]
          congr 1; funext ⟨cd, s1⟩
          by_cases hcond :
              (!s1.aborted && ((s1.table cd.idStar).hashIdx == some iStar.val) &&
                !(s1.table cd.idStar).isExtracted) = true
          · simp only [hcond, ↓reduceIte]
            rw [PMF.bind_comm]
            congr 1; funext c0
            rw [PMF.bind_comm]
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
        rw [hswap1]
        have hcoin_unif : ∀ (b' : Bool) (ok : Bool),
            ((PMF.uniformOfFintype Bool).bind fun β =>
              coinOnNone (if ok then some (decide (b' = β)) else none)) =
            PMF.uniformOfFintype Bool := by
          intro b' ok
          cases ok
          · simp [coinOnNone]
          · simp only [↓reduceIte, coinOnNone]
            let e : Bool ≃ Bool :=
              { toFun := fun β => decide (b' = β)
                invFun := fun b => if b then b' else !b'
                left_inv := fun β => by cases b' <;> cases β <;> rfl
                right_inv := fun b => by cases b' <;> cases b <;> rfl }
            simpa [PMF.map, Function.comp_def, e] using PMF.uniformOfFintype_map_equiv e
        have hconst : ∀ p1 : ChallengeData P State × ROMState P,
            (if !p1.2.aborted && ((p1.2.table p1.1.idStar).hashIdx == some iStar.val) &&
                !(p1.2.table p1.1.idStar).isExtracted then
              (PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun c0 =>
                ((interpret (oracle4 P A U iStar.val)
                  (Adv.guess p1.1.st c1 c0)).run p1.2).bind fun p2 =>
                    (PMF.uniformOfFintype Bool).bind fun β =>
                      coinOnNone (if !p2.2.aborted && !(p2.2.table p1.1.idStar).isExtracted then
                        some (decide (p2.1 = β))
                      else none)
            else PMF.uniformOfFintype Bool) = PMF.uniformOfFintype Bool := by
          intro p1
          split_ifs
          · simp_rw [hcoin_unif]
            simp only [PMF.bind_const]
          · rfl
        simp_rw [hconst, PMF.bind_const]
      simp_rw [hi, PMF.bind_const]
    simp_rw [hinner, PMF.bind_const]
  rw [hgame5_eq, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

/-! ### Hop 4 (`Game_3 → Game_4`) -/

/-- Intermediate `Game_4` with lazy uniform sampling of `Ustar` at the unique query
`hCount = iStar`, and `realChallengeView` reading `(s1.table cd.idStar).hashVal`. -/
noncomputable def oracle4Lazy (P : GPVParams) (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (iStar : ℕ) :
    (q : QIBEQuery P) → StateT (ROMState P) PMF (qibeOracleSpec P q)
  | .hash id => fun s =>
      match s.table id with
      | .empty =>
          if s.hCount = iStar then
            (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q))).map fun U =>
              (U, ⟨Function.update s.table id (.hashed U s.hCount), s.hCount + 1, s.aborted⟩)
          else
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
          PMF.pure (R, ⟨Function.update s.table id (.extracted U idx R true),
            s.hCount, s.aborted⟩)

/-- `Game_3` augmented with an independent random guess `iStar ← Unif(Fin Q_H)` outputting
`some (β' = β)` if `(s1.table cd.idStar).hashIdx = some iStar.val` and `cd.idStar` was never
extracted, else `none`. -/
noncomputable def game3Idx (P : GPVParams) {State : Type}
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) : PMF (Option Bool) :=
  let _ : NeZero Q_H := ⟨hQH.ne'⟩
  (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
    (PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
      (PMF.uniformOfFintype Bool).bind fun β =>
        ((interpret (eagerROMOracle P A) (Adv.choose A)).run (ROMState.empty P)).bind
          fun ⟨cd, s1⟩ =>
            if ((s1.table cd.idStar).hashIdx == some iStar.val) &&
                !(s1.table cd.idStar).isExtracted then
              (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
                ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).map
                  fun ⟨β', s2⟩ =>
                    if !(s2.table cd.idStar).isExtracted then some (decide (β' = β)) else none
            else PMF.pure none

/-- Semantic expansion of `game3Idx`. -/
theorem game3Idx_eq (P : GPVParams) {State : Type}
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) :
    let _ : NeZero Q_H := ⟨hQH.ne'⟩
    game3Idx P Q_H hQH Adv =
      (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
        (PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
          (PMF.uniformOfFintype Bool).bind fun β =>
            ((interpret (eagerROMOracle P A) (Adv.choose A)).run (ROMState.empty P)).bind
              fun ⟨cd, s1⟩ =>
                if ((s1.table cd.idStar).hashIdx == some iStar.val) &&
                    !(s1.table cd.idStar).isExtracted then
                  (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
                    ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).map
                      fun ⟨β', s2⟩ =>
                        if !(s2.table cd.idStar).isExtracted then some (decide (β' = β)) else none
                else PMF.pure none := by
  rfl

/-- Helper: invariant on `ROMState` preserved by `eagerROMOracle`, `oracle4`, and `oracle4Lazy`:
every stored `hashIdx` is `< hCount`, and distinct identities have distinct `hashIdx`. -/
private def ValidROMState {P : GPVParams} (s : ROMState P) : Prop :=
  (∀ id idx, (s.table id).hashIdx = some idx → idx < s.hCount) ∧
  (∀ id1 id2 idx, (s.table id1).hashIdx = some idx → (s.table id2).hashIdx = some idx → id1 = id2)

private theorem validROMState_empty (P : GPVParams) : ValidROMState (ROMState.empty P) := by
  refine ⟨fun id idx h => by simp at h, fun id1 id2 idx h => by simp at h⟩

/-- Helper: inserting a fresh entry with `hashIdx = some s.hCount` preserves `ValidROMState`. -/
private theorem validROMState_update_fresh {P : GPVParams} {s : ROMState P} (hv : ValidROMState s)
    (id : Fin P.n → Bool) (e : ROMEntry P) (he : e.hashIdx = some s.hCount) (ab : Bool) :
    ValidROMState (⟨Function.update s.table id e, s.hCount + 1, ab⟩ : ROMState P) := by
  refine ⟨fun id' idx hid' => ?_, fun id1 id2 idx h1 h2 => ?_⟩
  · dsimp only at hid' ⊢
    by_cases heq : id' = id
    · subst heq; simp only [Function.update_self, he, Option.some.injEq] at hid'; omega
    · simp only [Function.update_of_ne heq] at hid'
      have := hv.1 id' idx hid'; omega
  · dsimp only at h1 h2
    by_cases h1e : id1 = id <;> by_cases h2e : id2 = id
    · subst h1e; subst h2e; rfl
    · subst h1e
      simp only [Function.update_self, he, Option.some.injEq] at h1
      simp only [Function.update_of_ne h2e] at h2
      have := hv.1 id2 idx h2; omega
    · subst h2e
      simp only [Function.update_of_ne h1e] at h1
      simp only [Function.update_self, he, Option.some.injEq] at h2
      have := hv.1 id1 idx h1; omega
    · simp only [Function.update_of_ne h1e] at h1
      simp only [Function.update_of_ne h2e] at h2
      exact hv.2 id1 id2 idx h1 h2

/-- Helper: updating an entry without changing its `hashIdx` preserves `ValidROMState`. -/
private theorem validROMState_update_same_idx {P : GPVParams} {s : ROMState P}
    (hv : ValidROMState s) (id : Fin P.n → Bool) (e : ROMEntry P)
    (he : e.hashIdx = (s.table id).hashIdx) (ab : Bool) :
    ValidROMState (⟨Function.update s.table id e, s.hCount, ab⟩ : ROMState P) := by
  have hidx_eq : ∀ id', (Function.update s.table id e id').hashIdx = (s.table id').hashIdx := by
    intro id'
    by_cases heq : id' = id
    · subst heq; simp [he]
    · simp [heq]
  exact ⟨fun id' i' h => hv.1 id' i' (by rwa [← hidx_eq id']),
    fun i1 i2 i' h1 h2 => hv.2 i1 i2 i' (by rwa [← hidx_eq i1]) (by rwa [← hidx_eq i2])⟩

/-- Helper: any step of `oracle4` preserves `ValidROMState`, never decreases `hCount`, and keeps
every row with `hashIdx = some iStar` storing `Ustar` (once `s.hCount ≤ iStar` starts). -/
private theorem oracle4_step_props (P : GPVParams) (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (Ustar : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (iStar : ℕ)
    (q : QIBEQuery P) (s : ROMState P) {x : qibeOracleSpec P q × ROMState P}
    (hx : x ∈ (oracle4 P A Ustar iStar q s).support) :
    s.hCount ≤ x.2.hCount ∧
    (s.aborted = true → x.2.aborted = true) ∧
    (ValidROMState s → ValidROMState x.2) ∧
    ((∀ id, (s.table id).hashIdx = some iStar → (s.table id).hashVal = Ustar) →
      ValidROMState s →
      ∀ id, (x.2.table id).hashIdx = some iStar → (x.2.table id).hashVal = Ustar) := by
  cases q with
  | hash id =>
    dsimp [oracle4] at hx
    cases hst : s.table id with
    | empty =>
      rw [hst] at hx
      by_cases hc : s.hCount = iStar
      · simp only [hc, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        refine ⟨by dsimp only; omega, fun h => h,
          fun hv => by
            simpa only [hc] using validROMState_update_fresh hv id (.hashed Ustar s.hCount)
              rfl s.aborted,
          fun hU _ id' hid' => ?_⟩
        by_cases heq : id' = id
        · subst heq; simp
        · simp only [Function.update_of_ne heq] at hid' ⊢
          exact hU id' hid'
      · simp only [hc, ↓reduceIte] at hx
        obtain ⟨⟨U, R⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        refine ⟨by dsimp only; omega, fun h => h,
          fun hv => validROMState_update_fresh hv id _ rfl s.aborted,
          fun hU _ id' hid' => ?_⟩
        by_cases heq : id' = id
        · subst heq
          simp only [Function.update_self, ROMEntry.hashIdx_extracted, Option.some.injEq] at hid'
          exact absurd hid' hc
        · simp only [Function.update_of_ne heq] at hid' ⊢
          exact hU id' hid'
    | hashed U idx =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨le_rfl, fun h => h, fun h => h, fun hU _ => hU⟩
    | extracted U idx R ef =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨le_rfl, fun h => h, fun h => h, fun hU _ => hU⟩
  | extract id =>
    dsimp [oracle4] at hx
    cases hst : s.table id with
    | empty =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨le_rfl, fun h => h, fun h => h, fun hU _ => hU⟩
    | hashed U idx =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨le_rfl, fun _ => rfl, fun h => h, fun hU _ => hU⟩
    | extracted U idx R ef =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      refine ⟨le_rfl, fun h => h,
        fun hv => validROMState_update_same_idx hv id _ (by simp [hst]) s.aborted,
        fun hU _ id' hid' => ?_⟩
      by_cases heq : id' = id
      · subst heq
        simp only [Function.update_self, ROMEntry.hashIdx_extracted,
          ROMEntry.hashVal_extracted] at hid' ⊢
        simpa [hst] using hU id' (by simpa [hst] using hid')
      · simp only [Function.update_of_ne heq] at hid' ⊢
        exact hU id' hid'

/-- Lift `oracle4_step_props` across an entire `OracleComp` program. -/
private theorem oracle4_prog_props (P : GPVParams) (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (Ustar : Matrix (Fin P.n) (Fin P.n) (ZMod P.q)) (iStar : ℕ)
    {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α) (s : ROMState P)
    {res : α × ROMState P} (hres : res ∈ ((interpret (oracle4 P A Ustar iStar) prog).run s).support)
    (hv : ValidROMState s)
    (hU : ∀ id, (s.table id).hashIdx = some iStar → (s.table id).hashVal = Ustar) :
    ValidROMState res.2 ∧
    (∀ id, (res.2.table id).hashIdx = some iStar → (res.2.table id).hashVal = Ustar) :=
  run_interpret_invariant (oracle4 P A Ustar iStar)
    (fun t => ValidROMState t ∧
      ∀ id, (t.table id).hashIdx = some iStar → (t.table id).hashVal = Ustar)
    (fun q t ⟨hvt, hUt⟩ _ _ hx =>
      let hsp := oracle4_step_props P A Ustar iStar q t hx
      ⟨hsp.2.2.1 hvt, hsp.2.2.2 hUt hvt⟩)
    prog s ⟨hv, hU⟩ res.1 res.2 hres

/-- Part 1 of `oracle4` ↔ `oracle4Lazy`: once `iStar < s.hCount`, `oracle4` never uses `Ustar`
and coincides identically with `oracle4Lazy`. -/
private theorem oracle4_eq_oracle4Lazy_of_lt (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (Ustar : Matrix (Fin P.n) (Fin P.n) (ZMod P.q))
    (iStar : ℕ) {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α) (s : ROMState P)
    (hlt : iStar < s.hCount) :
    (interpret (oracle4 P A Ustar iStar) prog).run s =
      (interpret (oracle4Lazy P A iStar) prog).run s := by
  induction prog using Cslib.OracleComp.induction generalizing s with
  | pure a => rw [run_interpret_pure, run_interpret_pure]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, run_interpret_bind, run_interpret_query,
      Cslib.Probability.PMF.monad_bind_eq_bind]
    have hstep : oracle4 P A Ustar iStar q s = oracle4Lazy P A iStar q s := by
      cases q with
      | hash id =>
        dsimp [oracle4, oracle4Lazy]
        cases s.table id with
        | empty =>
          have hne : s.hCount ≠ iStar := by omega
          simp [hne]
        | hashed _ _ => rfl
        | extracted _ _ _ _ => rfl
      | extract id => rfl
    rw [hstep]
    apply Cslib.Probability.PMF.bind_congr_on_support
    rintro ⟨a, s'⟩ hx
    have hx4 : (a, s') ∈ (oracle4 P A Ustar iStar q s).support := by rwa [hstep]
    have hge := (oracle4_step_props P A Ustar iStar q s hx4).1
    exact ih a s' (lt_of_lt_of_le hlt hge)

/-- Part 2 of `oracle4` ↔ `oracle4Lazy`: when `s.hCount ≤ iStar`, averaging `oracle4` over
uniform `Ustar` equals `oracle4Lazy` identically. -/
private theorem oracle4_bind_unif_eq_oracle4Lazy (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (iStar : ℕ)
    {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α) (s : ROMState P)
    (hle : s.hCount ≤ iStar) :
    ((PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q))).bind fun Ustar =>
      (interpret (oracle4 P A Ustar iStar) prog).run s) =
      (interpret (oracle4Lazy P A iStar) prog).run s := by
  induction prog using Cslib.OracleComp.induction generalizing s with
  | pure a =>
    simp only [run_interpret_pure, Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_const]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, run_interpret_bind, run_interpret_query,
      Cslib.Probability.PMF.monad_bind_eq_bind]
    cases q with
    | hash id =>
      dsimp [oracle4, oracle4Lazy]
      cases hst : s.table id with
      | empty =>
        by_cases hc : s.hCount = iStar
        · simp only [hc, ↓reduceIte, PMF.pure_bind, PMF.bind_map, Function.comp_def]
          congr 1; funext Ustar
          exact oracle4_eq_oracle4Lazy_of_lt P A Ustar iStar (cont Ustar) _ (by dsimp; omega)
        · simp only [hc, ↓reduceIte, PMF.bind_map, Function.comp_def]
          rw [PMF.bind_comm]
          congr 1; funext ⟨U, R⟩
          exact ih U _ (by dsimp; omega)
      | hashed U idx =>
        simp only [PMF.pure_bind]
        exact ih U s hle
      | extracted U idx R ef =>
        simp only [PMF.pure_bind]
        exact ih U s hle
    | extract id =>
      dsimp [oracle4, oracle4Lazy]
      cases hst : s.table id with
      | empty =>
        simp only [PMF.pure_bind]
        exact ih _ s hle
      | hashed U idx =>
        simp only [PMF.pure_bind]
        exact ih _ _ hle
      | extracted U idx R ef =>
        simp only [PMF.pure_bind]
        exact ih R _ hle

/-- Exact equivalence of `game4` with its lazy-`Ustar` reformulation. -/
private theorem game4_eq_lazy (P : GPVParams) {State : Type}
    (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) :
    let _ : NeZero Q_H := ⟨hQH.ne'⟩
    game4 P Q_H hQH Adv =
      (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
        (PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
          (PMF.uniformOfFintype Bool).bind fun β =>
            ((interpret (oracle4Lazy P A iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
              fun ⟨cd, s1⟩ =>
                if !s1.aborted && ((s1.table cd.idStar).hashIdx == some iStar.val) &&
                    !(s1.table cd.idStar).isExtracted then
                  (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
                    ((interpret (oracle4Lazy P A iStar.val)
                      (Adv.guess cd.st c1 c0)).run s1).map fun ⟨β', s2⟩ =>
                        if !s2.aborted && !(s2.table cd.idStar).isExtracted then
                          some (decide (β' = β))
                        else none
                else PMF.pure none := by
  have _ : NeZero Q_H := ⟨hQH.ne'⟩
  have h1 : game4 P Q_H hQH Adv =
      ((Cslib.Crypto.LWE.publicMatrixLaw P.n (P.m + P.n) (noiseModQ P)).map
        (splitLWEMatrix P)).bind fun t =>
          runGame4Core P t.1 t.2.1 t.2.2.1 t.2.2.2 Q_H hQH Adv := by
    dsimp [game4]
    rw [PMF.bind_map]
    rfl
  rw [h1, splitLWEMatrix_publicMatrixLaw]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext A
  -- Push `(s, e0, e)` inside `runGame4Core` and rewrite `Ustar` via `oracle4_prog_props`.
  have hpush_U : ∀ Ustar : Matrix (Fin P.n) (Fin P.n) (ZMod P.q),
      ((PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
        (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
          (discreteGaussianVec P.m P.hσ_pos).bind fun e =>
            runGame4Core P A Ustar
              (fun j => (Aᵀ *ᵥ s) j + (e j : ZMod P.q))
              (fun i => (Ustarᵀ *ᵥ s) i + (e0 i : ZMod P.q)) Q_H hQH Adv) =
      (PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
        (PMF.uniformOfFintype Bool).bind fun β =>
          ((interpret (oracle4 P A Ustar iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
            fun ⟨cd, s1⟩ =>
              if !s1.aborted && ((s1.table cd.idStar).hashIdx == some iStar.val) &&
                  !(s1.table cd.idStar).isExtracted then
                (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
                  ((interpret (oracle4Lazy P A iStar.val)
                    (Adv.guess cd.st c1 c0)).run s1).map fun ⟨β', s2⟩ =>
                      if !s2.aborted && !(s2.table cd.idStar).isExtracted then
                        some (decide (β' = β))
                      else none
              else PMF.pure none := by
    intro Ustar
    -- Commute `(s, e0, e)` past `iStar`, `β`, and Phase 1!
    have hcomm3 : ∀ (f : (Fin P.n → ZMod P.q) → (Fin P.n → ℤ) → (Fin P.m → ℤ) →
        PMF (Option Bool)),
        ((PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
          (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
            (discreteGaussianVec P.m P.hσ_pos).bind fun e => f s e0 e) =
        ((PMF.uniformOfFintype (Fin P.n → ZMod P.q)).bind fun s =>
          (discreteGaussianVec P.n P.hσ_pos).bind fun e0 =>
            (discreteGaussianVec P.m P.hσ_pos).map fun e => (s, e0, e)).bind
          fun r => f r.1 r.2.1 r.2.2 := by
      intro f
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hcomm3]
    dsimp only [runGame4Core]
    rw [PMF.bind_comm]
    congr 1; funext iStar
    rw [PMF.bind_comm]
    congr 1; funext β
    rw [PMF.bind_comm]
    ext y
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun ⟨cd, s1⟩ => ?_
    by_cases hmem : (cd, s1) ∈ ((interpret (oracle4 P A Ustar iStar.val)
        (Adv.choose A)).run (ROMState.empty P)).support
    · congr 1
      have hprops := oracle4_prog_props P A Ustar iStar.val (Adv.choose A) (ROMState.empty P)
        hmem (validROMState_empty P) (fun id h => by simp at h)
      by_cases hcond :
          (!s1.aborted && ((s1.table cd.idStar).hashIdx == some iStar.val) &&
            !(s1.table cd.idStar).isExtracted) = true
      · simp only [hcond, ↓reduceIte]
        have hidx : (s1.table cd.idStar).hashIdx = some iStar.val := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact hcond.1.2
        have hvalU : (s1.table cd.idStar).hashVal = Ustar := hprops.2 cd.idStar hidx
        have hlt : iStar.val < s1.hCount := hprops.1.1 cd.idStar iStar.val hidx
        rw [hvalU, realChallengeView_eq]
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        simp_rw [oracle4_eq_oracle4Lazy_of_lt P A Ustar iStar.val _ s1 hlt]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]
  simp_rw [hpush_U]
  rw [PMF.bind_comm]
  congr 1; funext iStar
  rw [PMF.bind_comm]
  congr 1; funext β
  rw [← PMF.bind_bind, oracle4_bind_unif_eq_oracle4Lazy P A iStar.val (Adv.choose A)
    (ROMState.empty P) (Nat.zero_le _)]

/-- Helper: single-step invariants of `oracle4Lazy`: `aborted` is sticky and existing `some k`
`hashIdx` entries are never overwritten. -/
private theorem oracle4Lazy_step_props (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (iStar : ℕ)
    (q : QIBEQuery P) (s : ROMState P) {x : qibeOracleSpec P q × ROMState P}
    (hx : x ∈ (oracle4Lazy P A iStar q s).support) :
    (s.aborted = true → x.2.aborted = true) ∧
    (∀ id₀ k, (s.table id₀).hashIdx = some k → (x.2.table id₀).hashIdx = some k) := by
  cases q with
  | hash id =>
    dsimp [oracle4Lazy] at hx
    cases hst : s.table id with
    | empty =>
      rw [hst] at hx
      split_ifs at hx
      · obtain ⟨U, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        refine ⟨fun h => h, fun id₀ k hid => ?_⟩
        have hne : id₀ ≠ id := fun h => by subst h; simp [hst] at hid
        simpa [hne] using hid
      · obtain ⟨⟨U, R⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        refine ⟨fun h => h, fun id₀ k hid => ?_⟩
        have hne : id₀ ≠ id := fun h => by subst h; simp [hst] at hid
        simpa [hne] using hid
    | hashed _ _ =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun h => h, fun _ _ h => h⟩
    | extracted _ _ _ _ =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun h => h, fun _ _ h => h⟩
  | extract id =>
    dsimp [oracle4Lazy] at hx
    cases hst : s.table id with
    | empty =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun h => h, fun _ _ h => h⟩
    | hashed _ _ =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun _ => rfl, fun _ _ h => h⟩
    | extracted U idx R ef =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      refine ⟨fun h => h, fun id₀ k hid => ?_⟩
      by_cases heq : id₀ = id
      · subst heq; simpa [hst] using hid
      · simpa [heq] using hid

/-- Helper: single-step invariants of `eagerROMOracle`: preserves `ValidROMState`, existing
`some k` `hashIdx` entries, and the existence of an extracted `iStar` entry. -/
private theorem eagerROMOracle_step_props (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    (q : QIBEQuery P) (s : ROMState P) {x : qibeOracleSpec P q × ROMState P}
    (hx : x ∈ (eagerROMOracle P A q s).support) :
    (ValidROMState s → ValidROMState x.2) ∧
    (∀ id₀ k, (s.table id₀).hashIdx = some k → (x.2.table id₀).hashIdx = some k) ∧
    (∀ id₀, (s.table id₀).isExtracted = true → (x.2.table id₀).isExtracted = true) := by
  cases q with
  | hash id =>
    rw [eagerROMOracle_hash] at hx
    cases hst : s.table id with
    | empty =>
      rw [hst] at hx
      obtain ⟨⟨U, R⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      refine ⟨fun hv => validROMState_update_fresh hv id _ rfl s.aborted,
        fun id₀ k hid => ?_, fun id₀ hext => ?_⟩
      · have hne : id₀ ≠ id := fun h => by subst h; simp [hst] at hid
        simpa [hne] using hid
      · have hne : id₀ ≠ id := fun h => by subst h; simp [hst] at hext
        simpa [hne] using hext
    | hashed _ _ =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun h => h, fun _ _ h => h, fun _ h => h⟩
    | extracted _ _ _ _ =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun h => h, fun _ _ h => h, fun _ h => h⟩
  | extract id =>
    rw [eagerROMOracle_extract] at hx
    cases hst : s.table id with
    | empty =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun h => h, fun _ _ h => h, fun _ h => h⟩
    | hashed _ _ =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun h => h, fun _ _ h => h, fun _ h => h⟩
    | extracted U idx R ef =>
      rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      refine ⟨fun hv => validROMState_update_same_idx hv id _ (by simp [hst])
          s.aborted,
        fun id₀ k hid => ?_, fun id₀ hext => ?_⟩
      · by_cases heq : id₀ = id
        · subst heq; simpa [hst] using hid
        · simpa [heq] using hid
      · by_cases heq : id₀ = id
        · subst heq; simp
        · simpa [heq] using hext

/-- Helper: under `oracle4Lazy`, once `s.aborted = true`, any continuation returning `PMF.pure none`
on aborted states evaluates to `PMF.pure none`. -/
private theorem oracle4Lazy_aborted_eq_none (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (iStar : ℕ)
    {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α) (s : ROMState P)
    (hab : s.aborted = true) (f : α × ROMState P → PMF (Option Bool))
    (hf : ∀ a s', s'.aborted = true → f (a, s') = PMF.pure none) :
    ((interpret (oracle4Lazy P A iStar) prog).run s).bind f = PMF.pure none := by
  have hcongr : ((interpret (oracle4Lazy P A iStar) prog).run s).bind f =
      ((interpret (oracle4Lazy P A iStar) prog).run s).bind fun _ => PMF.pure none := by
    apply Cslib.Probability.PMF.bind_congr_on_support
    rintro ⟨a, s'⟩ hmem
    exact hf a s' (run_interpret_invariant (oracle4Lazy P A iStar) (fun t => t.aborted = true)
      (fun q t ht _ _ hx => (oracle4Lazy_step_props P A iStar q t hx).1 ht) prog s hab a s' hmem)
  rw [hcongr, PMF.bind_const]

/-- Helper: under `eagerROMOracle`, `ValidROMState` and an extracted `iStar` entry both persist, so
any continuation returning `PMF.pure none` on such valid states evaluates to `PMF.pure none`. -/
private theorem eagerROMOracle_extractedIStar_eq_none (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (iStar : ℕ)
    {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α) (s : ROMState P)
    (hval : ValidROMState s)
    (hext : ∃ id₀, (s.table id₀).hashIdx = some iStar ∧ (s.table id₀).isExtracted = true)
    (f : α × ROMState P → PMF (Option Bool))
    (hf : ∀ a s', ValidROMState s' →
      (∃ id₀, (s'.table id₀).hashIdx = some iStar ∧ (s'.table id₀).isExtracted = true) →
      f (a, s') = PMF.pure none) :
    ((interpret (eagerROMOracle P A) prog).run s).bind f = PMF.pure none := by
  have hcongr : ((interpret (eagerROMOracle P A) prog).run s).bind f =
      ((interpret (eagerROMOracle P A) prog).run s).bind fun _ => PMF.pure none := by
    apply Cslib.Probability.PMF.bind_congr_on_support
    rintro ⟨a, s'⟩ hmem
    have hinv := run_interpret_invariant (eagerROMOracle P A)
      (fun t => ValidROMState t ∧
        ∃ id₀, (t.table id₀).hashIdx = some iStar ∧ (t.table id₀).isExtracted = true)
      (fun q t ⟨hvt, id₀, hid₀, hext₀⟩ _ _ hx =>
        let hsp := eagerROMOracle_step_props P A q t hx
        ⟨hsp.1 hvt, ⟨id₀, hsp.2.1 id₀ iStar hid₀, hsp.2.2 id₀ hext₀⟩⟩)
      prog s ⟨hval, hext⟩ a s' hmem
    exact hf a s' hinv.1 hinv.2
  rw [hcongr, PMF.bind_const]

/-- Helper: `eagerROMOracle` never modifies an existing `some k` `hashIdx` entry. -/
private theorem eagerROMOracle_preserves_hashIdx_some (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (id₀ : Fin P.n → Bool) (k : ℕ)
    {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α) (s : ROMState P)
    (hid : (s.table id₀).hashIdx = some k) {res : α × ROMState P}
    (hres : res ∈ ((interpret (eagerROMOracle P A) prog).run s).support) :
    (res.2.table id₀).hashIdx = some k :=
  run_interpret_invariant (eagerROMOracle P A) (fun t => (t.table id₀).hashIdx = some k)
    (fun q t ht _ _ hx => (eagerROMOracle_step_props P A q t hx).2.1 id₀ k ht)
    prog s hid res.1 res.2 hres

/-- Helper: `oracle4Lazy` never modifies an existing `some k` `hashIdx` entry. -/
private theorem oracle4Lazy_preserves_hashIdx_some (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (iStar : ℕ) (id₀ : Fin P.n → Bool) (k : ℕ)
    {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α) (s : ROMState P)
    (hid : (s.table id₀).hashIdx = some k) {res : α × ROMState P}
    (hres : res ∈ ((interpret (oracle4Lazy P A iStar) prog).run s).support) :
    (res.2.table id₀).hashIdx = some k :=
  run_interpret_invariant (oracle4Lazy P A iStar) (fun t => (t.table id₀).hashIdx = some k)
    (fun q t ht _ _ hx => (oracle4Lazy_step_props P A iStar q t hx).2 id₀ k ht)
    prog s hid res.1 res.2 hres

/-- Coupling relation between `Game_3` (`eagerROMOracle`) and `Game_4_lazy` (`oracle4Lazy`) at
guessed index `iStar`. -/
private def StateRel {P : GPVParams} (iStar : ℕ) (s3 s4 : ROMState P) : Prop :=
  s3.hCount = s4.hCount ∧
  ValidROMState s3 ∧
  (∀ id U idx, s3.table id ≠ .hashed U idx) ∧
  (if s4.aborted then
    ∃ id₀, (s3.table id₀).hashIdx = some iStar ∧ (s3.table id₀).isExtracted = true
  else
    (∀ id, (s3.table id).hashIdx = some iStar →
      ∃ U R, s3.table id = .extracted U iStar R false ∧ s4.table id = .hashed U iStar) ∧
    (∀ id, (s3.table id).hashIdx ≠ some iStar → s3.table id = s4.table id))

/-- **Core single-query coupling (`Game_3` vs `Game_4_lazy`)**: across ANY `OracleComp` program,
since `hCount = iStar` occurs at most once, `eagerROMOracle` and `oracle4Lazy` are within `ε`
(when `s4.hCount ≤ iStar`) or `0` (when `iStar < s4.hCount`), where `ε` is the statistical distance
between `sampleMatrixSyndrome P A` and uniform. -/
private theorem closeTo_eager_vs_oracle4Lazy (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (iStar : ℕ) {ε : ℝ≥0∞}
    (hmat : CloseTo (sampleMatrixSyndrome P A)
      (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.n) (ZMod P.q))) ε)
    {α : Type} (prog : Cslib.OracleComp (qibeOracleSpec P) α)
    (f3 f4 : α × ROMState P → PMF (Option Bool))
    (hf3_abort : ∀ a s3, ValidROMState s3 →
      (∃ id₀, (s3.table id₀).hashIdx = some iStar ∧ (s3.table id₀).isExtracted = true) →
      f3 (a, s3) = PMF.pure none)
    (hf4_abort : ∀ a s4, s4.aborted = true → f4 (a, s4) = PMF.pure none)
    (hf_rel : ∀ a s3 s4, StateRel iStar s3 s4 → s4.aborted = false →
      CloseTo (f3 (a, s3)) (f4 (a, s4)) (if s4.hCount ≤ iStar then ε else 0)) :
    ∀ s3 s4, StateRel iStar s3 s4 →
      CloseTo
        (((interpret (eagerROMOracle P A) prog).run s3).bind f3)
        (((interpret (oracle4Lazy P A iStar) prog).run s4).bind f4)
        (if s4.hCount ≤ iStar then ε else 0) := by
  induction prog using Cslib.OracleComp.induction with
  | pure a =>
    intro s3 s4 hrel
    simp only [run_interpret_pure, Cslib.Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
    by_cases hab : s4.aborted = true
    · have hext := hrel.2.2.2
      simp only [hab, ↓reduceIte] at hext
      rw [hf3_abort a s3 hrel.2.1 hext, hf4_abort a s4 hab]
      exact (CloseTo.refl _).mono zero_le
    · have hab' : s4.aborted = false := Bool.eq_false_iff.mpr hab
      exact hf_rel a s3 s4 hrel hab'
  | query_bind q cont ih =>
    intro s3 s4 hrel
    by_cases hab : s4.aborted = true
    · have hext := hrel.2.2.2
      simp only [hab, ↓reduceIte] at hext
      rw [eagerROMOracle_extractedIStar_eq_none P A iStar _ s3 hrel.2.1 hext f3 hf3_abort,
        oracle4Lazy_aborted_eq_none P A iStar _ s4 hab f4 hf4_abort]
      exact (CloseTo.refl _).mono zero_le
    · have hab' : s4.aborted = false := Bool.eq_false_iff.mpr hab
      have hbody := hrel.2.2.2
      simp only [hab', Bool.false_eq_true, ↓reduceIte] at hbody
      have hcnt := hrel.1
      have hval3 := hrel.2.1
      have hnoH := hrel.2.2.1
      obtain ⟨hAtI, hNotI⟩ := hbody
      simp only [PFunctor.FreeM.bind_eq_bind, run_interpret_bind, run_interpret_query,
        Cslib.Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
      cases q with
      | hash id =>
        rw [eagerROMOracle_hash]
        dsimp [oracle4Lazy]
        by_cases hidx_id : (s3.table id).hashIdx = some iStar
        · obtain ⟨U, R, h3, h4⟩ := hAtI id hidx_id
          rw [h3, h4, PMF.pure_bind, PMF.pure_bind]
          exact ih U s3 s4 hrel
        · have hteq : s3.table id = s4.table id := hNotI id hidx_id
          rw [← hteq]
          cases hst : s3.table id with
          | empty =>
            by_cases hc : s4.hCount = iStar
            · simp only [hc, le_rfl, ↓reduceIte, PMF.bind_map, Function.comp_def]
              have hcnt3 : s3.hCount = iStar := hcnt.trans hc
              have hcont_eq : ∀ (U : Matrix (Fin P.n) (Fin P.n) (ZMod P.q))
                  (R : Matrix (Fin P.m) (Fin P.n) ℤ),
                  ((interpret (eagerROMOracle P A) (cont U)).run
                      ⟨Function.update s3.table id (.extracted U s3.hCount R false),
                        s3.hCount + 1, s3.aborted⟩).bind f3 =
                  ((interpret (oracle4Lazy P A iStar) (cont U)).run
                      ⟨Function.update s4.table id (.hashed U s4.hCount),
                        s4.hCount + 1, s4.aborted⟩).bind f4 := by
                intro U R
                have hrel' : StateRel iStar
                    ⟨Function.update s3.table id (.extracted U s3.hCount R false),
                      s3.hCount + 1, s3.aborted⟩
                    ⟨Function.update s4.table id (.hashed U s4.hCount),
                      s4.hCount + 1, s4.aborted⟩ := by
                  refine ⟨by dsimp; omega,
                    validROMState_update_fresh hval3 id _ rfl s3.aborted, ?_, ?_⟩
                  · intro id' U' idx'
                    by_cases heq : id' = id
                    · subst heq; simp
                    · simp only [Function.update_of_ne heq]; exact hnoH id' U' idx'
                  · simp only [hab', Bool.false_eq_true, ↓reduceIte]
                    refine ⟨fun id' hid' => ?_, fun id' hid' => ?_⟩
                    · by_cases heq : id' = id
                      · subst heq
                        exact ⟨U, R, by simp [hcnt3], by simp [hc]⟩
                      · simp only [Function.update_of_ne heq] at hid' ⊢
                        have hlt := hval3.1 id' iStar hid'
                        omega
                    · by_cases heq : id' = id
                      · subst heq
                        simp [hcnt3] at hid'
                      · simp only [Function.update_of_ne heq] at hid' ⊢
                        exact hNotI id' hid'
                have hzero := ih U _ _ hrel'
                have hgt : ¬ (s4.hCount + 1 ≤ iStar) := by omega
                simp only [hgt, ↓reduceIte] at hzero
                ext o
                have h1 := hzero {o}
                have h2 := hzero.symm {o}
                simp only [PMF.toOuterMeasure_apply_singleton, add_zero] at h1 h2
                exact le_antisymm h1 h2
              have hL : ((sampleGaussianPair P A).bind fun x =>
                    ((interpret (eagerROMOracle P A) (cont x.1)).run
                      ⟨Function.update s3.table id (.extracted x.1 s3.hCount x.2 false),
                        s3.hCount + 1, s3.aborted⟩).bind f3) =
                  (sampleMatrixSyndrome P A).bind fun U =>
                    ((interpret (oracle4Lazy P A iStar) (cont U)).run
                      ⟨Function.update s4.table id (.hashed U s4.hCount),
                        s4.hCount + 1, s4.aborted⟩).bind f4 := by
                rw [← sampleGaussianPair_map_fst P A, PMF.bind_map]
                congr 1; funext ⟨U, R⟩
                exact hcont_eq U R
              rw [hL]
              simpa only [hc] using hmat.bind_left _
            · simp only [hc, ↓reduceIte, PMF.bind_map, Function.comp_def]
              have hle_iff : (s4.hCount + 1 ≤ iStar) ↔ (s4.hCount ≤ iStar) := by omega
              refine CloseTo.bind_right (sampleGaussianPair P A) fun ⟨U, R⟩ _ => ?_
              have hrel' : StateRel iStar
                  ⟨Function.update s3.table id (.extracted U s3.hCount R false),
                    s3.hCount + 1, s3.aborted⟩
                  ⟨Function.update s4.table id (.extracted U s4.hCount R false),
                    s4.hCount + 1, s4.aborted⟩ := by
                refine ⟨by dsimp; omega,
                  validROMState_update_fresh hval3 id _ rfl s3.aborted, ?_, ?_⟩
                · intro id' U' idx'
                  by_cases heq : id' = id
                  · subst heq; simp
                  · simp only [Function.update_of_ne heq]; exact hnoH id' U' idx'
                · simp only [hab', Bool.false_eq_true, ↓reduceIte]
                  refine ⟨fun id' hid' => ?_, fun id' hid' => ?_⟩
                  · by_cases heq : id' = id
                    · subst heq
                      simp only [Function.update_self, ROMEntry.hashIdx_extracted,
                        Option.some.injEq] at hid'
                      omega
                    · simp only [Function.update_of_ne heq] at hid' ⊢
                      exact hAtI id' hid'
                  · by_cases heq : id' = id
                    · subst heq; simp [hcnt]
                    · simp only [Function.update_of_ne heq] at hid' ⊢
                      exact hNotI id' hid'
              have hres := ih U _ _ hrel'
              simpa only [hle_iff] using hres
          | hashed U idx => exact absurd hst (hnoH id U idx)
          | extracted U idx R ef =>
            simp only [PMF.pure_bind]
            exact ih U s3 s4 hrel
      | extract id =>
        rw [eagerROMOracle_extract]
        dsimp [oracle4Lazy]
        by_cases hidx_id : (s3.table id).hashIdx = some iStar
        · obtain ⟨U, R, h3, h4⟩ := hAtI id hidx_id
          rw [h3, h4, PMF.pure_bind, PMF.pure_bind]
          have hval3' : ValidROMState
              ⟨Function.update s3.table id (.extracted U iStar R true), s3.hCount, s3.aborted⟩ :=
            validROMState_update_same_idx hval3 id _ (by simp [h3]) s3.aborted
          have hext' : ∃ id₀,
              (Function.update s3.table id (.extracted U iStar R true) id₀).hashIdx = some iStar ∧
              (Function.update s3.table id (.extracted U iStar R true) id₀).isExtracted = true :=
            ⟨id, by simp, by simp⟩
          rw [eagerROMOracle_extractedIStar_eq_none P A iStar _ _ hval3' hext' f3 hf3_abort,
            oracle4Lazy_aborted_eq_none P A iStar _ _ rfl f4 hf4_abort]
          exact (CloseTo.refl _).mono zero_le
        · have hteq : s3.table id = s4.table id := hNotI id hidx_id
          rw [← hteq]
          cases hst : s3.table id with
          | empty =>
            simp only [PMF.pure_bind]
            exact ih _ s3 s4 hrel
          | hashed U idx => exact absurd hst (hnoH id U idx)
          | extracted U idx R ef =>
            simp only [PMF.pure_bind]
            have hrel' : StateRel iStar
                ⟨Function.update s3.table id (.extracted U idx R true), s3.hCount, s3.aborted⟩
                ⟨Function.update s4.table id (.extracted U idx R true), s4.hCount, s4.aborted⟩ := by
              have hidx_eq : ∀ id',
                  (Function.update s3.table id (.extracted U idx R true) id').hashIdx =
                    (s3.table id').hashIdx := by
                intro id'
                by_cases heq : id' = id
                · subst heq; simp [hst]
                · simp [heq]
              refine ⟨hcnt,
                validROMState_update_same_idx hval3 id _ (by simp [hst])
                  s3.aborted, ?_, ?_⟩
              · intro id' U' idx'
                by_cases heq : id' = id
                · subst heq; simp
                · simp only [Function.update_of_ne heq]; exact hnoH id' U' idx'
              · simp only [hab', Bool.false_eq_true, ↓reduceIte]
                refine ⟨fun id' hid' => ?_, fun id' hid' => ?_⟩
                · rw [hidx_eq] at hid'
                  have hne : id' ≠ id := fun h => by subst h; exact hidx_id hid'
                  simpa [hne] using hAtI id' hid'
                · rw [hidx_eq] at hid'
                  by_cases heq : id' = id
                  · subst heq; simp
                  · simp only [Function.update_of_ne heq]
                    exact hNotI id' hid'
            exact ih R _ _ hrel'

/-- **Hop 4 (`Game_3 → Game_4`, `main.tex:413–417`)**:
`game3Idx` and `game4` are within statistical distance `(n + 1) * (2 * 2^(-n / 12))`. -/
theorem game3Idx_closeTo_game4 (P : GPVParams)
    (hσ_smooth : 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) *
      Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) ≤ P.σ)
    {State : Type} (Q_H : ℕ) (hQH : 0 < Q_H) (Adv : QIBEAdversary P State) :
    CloseTo (game3Idx P Q_H hQH Adv) (game4 P Q_H hQH Adv)
      (ENNReal.ofReal (((P.n + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12)))) := by
  have _ : Fact (Nat.Prime P.q) := P.qPrime
  have _ : NeZero Q_H := ⟨hQH.ne'⟩
  let εSym : ℝ := 2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12)
  have hεSym_nonneg : 0 ≤ εSym := by positivity
  let badMat : Set (Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) :=
    {A | ¬ CloseTo (syndromeLaw A P.hσ_pos) (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
      (ENNReal.ofReal εSym)}
  have hbad : (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).toOuterMeasure
      badMat ≤ ENNReal.ofReal εSym := by
    have hlem := lemma2_syndrome_uniformity P.hn (two_mul_n_logb_le_m P) P.hσ_pos
      (sqrt_n_add_logb_le_sigma P hσ_smooth)
    have hne : (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).toOuterMeasure
        badMat ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal hlem
  rw [game4_eq_lazy P Q_H hQH Adv]
  dsimp only [game3Idx]
  have hgood : ∀ A ∈ (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).support,
      A ∉ badMat →
      CloseTo
        ((PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
          (PMF.uniformOfFintype Bool).bind fun β =>
            ((interpret (eagerROMOracle P A) (Adv.choose A)).run (ROMState.empty P)).bind
              fun ⟨cd, s1⟩ =>
                if ((s1.table cd.idStar).hashIdx == some iStar.val) &&
                    !(s1.table cd.idStar).isExtracted then
                  (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
                    ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).map
                      fun ⟨β', s2⟩ =>
                        if !(s2.table cd.idStar).isExtracted then some (decide (β' = β)) else none
                else PMF.pure none)
        ((PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
          (PMF.uniformOfFintype Bool).bind fun β =>
            ((interpret (oracle4Lazy P A iStar.val) (Adv.choose A)).run (ROMState.empty P)).bind
              fun ⟨cd, s1⟩ =>
                if !s1.aborted && ((s1.table cd.idStar).hashIdx == some iStar.val) &&
                    !(s1.table cd.idStar).isExtracted then
                  (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
                    ((interpret (oracle4Lazy P A iStar.val)
                      (Adv.guess cd.st c1 c0)).run s1).map fun ⟨β', s2⟩ =>
                        if !s2.aborted && !(s2.table cd.idStar).isExtracted then
                          some (decide (β' = β))
                        else none
                else PMF.pure none)
        ((P.n : ℝ≥0∞) * ENNReal.ofReal εSym) := by
    intro A _ hnotbad
    have hA : CloseTo (syndromeLaw A P.hσ_pos) (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
        (ENNReal.ofReal εSym) := by
      simpa [badMat] using hnotbad
    have hmat := sampleMatrixSyndrome_closeTo_uniform P A hA
    refine CloseTo.bind_right _ fun iStar _ => CloseTo.bind_right _ fun β _ => ?_
    let f3 : ChallengeData P State × ROMState P → PMF (Option Bool) := fun ⟨cd, s1⟩ =>
      if ((s1.table cd.idStar).hashIdx == some iStar.val) &&
          !(s1.table cd.idStar).isExtracted then
        (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
          ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).map fun ⟨β', s2⟩ =>
            if !(s2.table cd.idStar).isExtracted then some (decide (β' = β)) else none
      else PMF.pure none
    let f4 : ChallengeData P State × ROMState P → PMF (Option Bool) := fun ⟨cd, s1⟩ =>
      if !s1.aborted && ((s1.table cd.idStar).hashIdx == some iStar.val) &&
          !(s1.table cd.idStar).isExtracted then
        (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
          ((interpret (oracle4Lazy P A iStar.val) (Adv.guess cd.st c1 c0)).run s1).map
            fun ⟨β', s2⟩ =>
              if !s2.aborted && !(s2.table cd.idStar).isExtracted then
                some (decide (β' = β)) else none
      else PMF.pure none
    have hrel0 : StateRel iStar.val (ROMState.empty P) (ROMState.empty P) := by
      refine ⟨rfl, validROMState_empty P, fun _ _ _ h => by simp at h, ?_⟩
      simp only [ROMState.empty_aborted, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun id h => by simp at h, fun _ _ => trivial⟩
    have hf3_ab : ∀ cd s3, ValidROMState s3 →
        (∃ id₀, (s3.table id₀).hashIdx = some iStar.val ∧ (s3.table id₀).isExtracted = true) →
        f3 (cd, s3) = PMF.pure none := by
      intro cd s3 hval3 ⟨id₀, hid₀, hext₀⟩
      dsimp only [f3]
      by_cases hcond : ((s3.table cd.idStar).hashIdx == some iStar.val) = true
      · have heq_id : cd.idStar = id₀ := hval3.2 cd.idStar id₀ iStar.val (beq_iff_eq.mp hcond) hid₀
        subst heq_id
        simp [hext₀]
      · simp [hcond]
    have hphase2 : ∀ cd s3 s4, StateRel iStar.val s3 s4 → s4.aborted = false →
        CloseTo (f3 (cd, s3)) (f4 (cd, s4))
          (if s4.hCount ≤ iStar.val then (P.n : ℝ≥0∞) * ENNReal.ofReal εSym else 0) := by
      intro cd s3 s4 hrel hab4
      have hbody := hrel.2.2.2
      simp only [hab4, Bool.false_eq_true, ↓reduceIte] at hbody
      dsimp only [f3, f4]
      by_cases hidx : (s3.table cd.idStar).hashIdx = some iStar.val
      · obtain ⟨U, R, h3, h4⟩ := hbody.1 cd.idStar hidx
        have hlt : iStar.val < s4.hCount := by
          rw [← hrel.1]; exact hrel.2.1.1 cd.idStar iStar.val hidx
        have hnotle : ¬ (s4.hCount ≤ iStar.val) := by omega
        have hcond3 : (((s3.table cd.idStar).hashIdx == some iStar.val) &&
            !(s3.table cd.idStar).isExtracted) = true := by simp [h3]
        have hcond4 : (!s4.aborted && ((s4.table cd.idStar).hashIdx == some iStar.val) &&
            !(s4.table cd.idStar).isExtracted) = true := by simp [h4, hab4]
        have hval3 : (s3.table cd.idStar).hashVal = U := by simp [h3]
        have hval4 : (s4.table cd.idStar).hashVal = U := by simp [h4]
        simp only [hcond3, hcond4, hval3, hval4, hnotle, ↓reduceIte]
        refine CloseTo.bind_right _ fun ⟨c1, c0⟩ _ => ?_
        let g3 : Bool × ROMState P → PMF (Option Bool) := fun ⟨β', s2⟩ =>
          PMF.pure (if ((s2.table cd.idStar).hashIdx == some iStar.val) &&
              !(s2.table cd.idStar).isExtracted then some (decide (β' = β)) else none)
        let g4 : Bool × ROMState P → PMF (Option Bool) := fun ⟨β', s2⟩ =>
          PMF.pure (if !s2.aborted && ((s2.table cd.idStar).hashIdx == some iStar.val) &&
              !(s2.table cd.idStar).isExtracted then some (decide (β' = β)) else none)
        have hrew3 :
            (((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s3).map fun ⟨β', s2⟩ =>
              if !(s2.table cd.idStar).isExtracted then some (decide (β' = β)) else none) =
            ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s3).bind g3 := by
          rw [PMF.map]
          apply Cslib.Probability.PMF.bind_congr_on_support
          rintro ⟨β', s2⟩ hmem
          have hid2 := eagerROMOracle_preserves_hashIdx_some P A cd.idStar iStar.val
            (Adv.guess cd.st c1 c0) s3 hidx hmem
          simp only [g3, hid2, beq_self_eq_true, Bool.true_and, Function.comp_def]
        have hrew4 :
            (((interpret (oracle4Lazy P A iStar.val) (Adv.guess cd.st c1 c0)).run s4).map
              fun ⟨β', s2⟩ =>
                if !s2.aborted && !(s2.table cd.idStar).isExtracted then
                  some (decide (β' = β)) else none) =
            ((interpret (oracle4Lazy P A iStar.val) (Adv.guess cd.st c1 c0)).run s4).bind g4 := by
          rw [PMF.map]
          apply Cslib.Probability.PMF.bind_congr_on_support
          rintro ⟨β', s2⟩ hmem
          have hid4 : (s4.table cd.idStar).hashIdx = some iStar.val := by simp [h4]
          have hid2 := oracle4Lazy_preserves_hashIdx_some P A iStar.val cd.idStar iStar.val
            (Adv.guess cd.st c1 c0) s4 hid4 hmem
          simp only [g4, hid2, beq_self_eq_true, Bool.and_true, Function.comp_def]
        rw [hrew3, hrew4]
        have hstep2 := closeTo_eager_vs_oracle4Lazy P A iStar.val hmat (Adv.guess cd.st c1 c0)
          g3 g4
          (fun β' s2 hval2 ⟨id₀, hid₀, hext₀⟩ => by
            dsimp only [g3]
            by_cases hc2 : ((s2.table cd.idStar).hashIdx == some iStar.val) = true
            · have heq := hval2.2 cd.idStar id₀ iStar.val (beq_iff_eq.mp hc2) hid₀
              subst heq; simp [hext₀]
            · simp [hc2])
          (fun β' s2 hab2 => by simp [g4, hab2])
          (fun β' s2 s2' hrel2 hab2' => by
            have hb2 := hrel2.2.2.2
            simp only [hab2', Bool.false_eq_true, ↓reduceIte] at hb2
            have heq_g : g3 (β', s2) = g4 (β', s2') := by
              dsimp only [g3, g4]
              by_cases h2 : (s2.table cd.idStar).hashIdx = some iStar.val
              · obtain ⟨U2, R2, h2a, h2b⟩ := hb2.1 cd.idStar h2
                simp [h2a, h2b, hab2']
              · have hteq2 : s2.table cd.idStar = s2'.table cd.idStar := hb2.2 cd.idStar h2
                have hbeq2 : ((s2.table cd.idStar).hashIdx == some iStar.val) = false :=
                  beq_false_of_ne h2
                simp [← hteq2, hbeq2, hab2']
            rw [heq_g]
            exact (CloseTo.refl _).mono zero_le)
          s3 s4 hrel
        simpa only [hnotle, ↓reduceIte] using hstep2
      · have hteq : s3.table cd.idStar = s4.table cd.idStar := hbody.2 cd.idStar hidx
        have hbeq : ((s3.table cd.idStar).hashIdx == some iStar.val) = false :=
          beq_false_of_ne hidx
        simp only [← hteq, hbeq, hab4, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        exact (CloseTo.refl _).mono zero_le
    have hphase1 := closeTo_eager_vs_oracle4Lazy P A iStar.val hmat (Adv.choose A)
      f3 f4 hf3_ab (fun cd s4 hab4 => by simp [f4, hab4]) hphase2
      (ROMState.empty P) (ROMState.empty P) hrel0
    have hle0 : (ROMState.empty P).hCount ≤ iStar.val := Nat.zero_le _
    simpa only [hle0, ↓reduceIte] using hphase1
  have hcomb := closeTo_bind_right_of_bad
    (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q)))
    badMat hbad hgood
  have hbound_eq : ENNReal.ofReal εSym + (P.n : ℝ≥0∞) * ENNReal.ofReal εSym =
      ENNReal.ofReal (((P.n + 1 : ℕ) : ℝ) * εSym) := by
    rw [← ENNReal.ofReal_natCast P.n, ← ENNReal.ofReal_mul (Nat.cast_nonneg P.n),
      ← ENNReal.ofReal_add hεSym_nonneg (mul_nonneg (Nat.cast_nonneg P.n) hεSym_nonneg)]
    congr 1
    push_cast
    ring
  simpa only [hbound_eq] using hcomb

end Papers.arxiv_2109_15049
