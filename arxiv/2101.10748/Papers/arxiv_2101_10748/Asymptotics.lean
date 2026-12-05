module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Manzo, Matteo Quattropani,
   Elisabetta Scoppola, "A probabilistic proof of Cooper and Frieze's "First Visit Time Lemma"",
   arXiv:2101.10748v1, https://arxiv.org/abs/2101.10748. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10748.StrongStationary

/-!
# Mixing Submultiplicativity, Mean Hitting Time Asymptotics, and Mixing Approximation

This module formalizes Section 2 (`\label{sec:results}`) and the first part of Section 3
(`\label{sec:proof}`, no subsections; `SurvivalBounds.lean` covers the subsequent Section 3
results: Proposition 3.4, Lemma 3.5, Lemma 3.6, Corollary 3.7, Proposition 3.8, and Lemma 3.9) of
Manzo, Quattropani, and Scoppola (2021):

1. **Entrywise mixing distance & submultiplicativity (Eqs. (3.3)–(3.5))**: defines
   `maxEntryDiff P π t = max_{x, y} |P^t(x, y) - π(y)|` (Eq. (3.3)), proves antitonicity in `t`,
   the sharp submultiplicative bound
   `maxEntryDiff P π (t + s) ≤ |X| * maxEntryDiff P π t * maxEntryDiff P π s`
   (`maxEntryDiff_add_le`), geometric block decay
   `maxEntryDiff P π (k * T) ≤ (|X| * maxEntryDiff P π T) ^ k` (`maxEntryDiff_mul_le`), and the
   explicit 4-state counterexample (`counterexample_eq_3_4`)
   refuting the constant `2` in Eq. (3.4) (`fvtl_arxiv_26012021.tex:940`, `D(t+s) ≤ 2 D(t) D(s)`)
   and Eq. (3.5) (`fvtl_arxiv_26012021.tex:944`, `(2/n^c)^k`); see `README.md`.
2. **Standing sequence assumptions `(HP 1)`–`(HP 3)` (`FVTLSequence`, Section 2
   `\label{sec:results}`, Eq. (2.3))**: defines `expectedReturns P T x = ∑_{t ≤ T} P^t(x, x)`
   (Eq. (2.3)) and packages a sequence of finite irreducible Markov chains $(P^{(n)})_{n \ge 1}$
   on growing state spaces $|\mathcal{X}^{(n)}| \to \infty$ with $c > 2$ and $T(n) \to \infty$
   satisfying **(HP 1)** fast mixing $|\mathcal{X}^{(n)}|^c D^{(n)}(T(n)) \to 0$, **(HP 2)** small
   $\pi_{\max}$ ($T(n)\pi_{\max}^{(n)} \to 0$), and **(HP 3)** large $\pi_{\min}$
   ($|\mathcal{X}^{(n)}|^2 \pi_{\min}^{(n)} \to \infty$), proving eventual primitivity of
   $P^{(n)}$ and $[P^{(n)}]_{x_n}$ (`eventually_isPrimitive`,
   `eventually_isPrimitive_submatrixCompl`, Section 2 line 813), plus the non-vacuity witness
   `exists_fvtlSequence_nondegenerate`.
3. **Proposition 3.1 (`\label{pr:abd}`, Eqs. (3.1)–(3.5)) & Remark 3.2 (eigentime identity,
   Eqs. (3.6)–(3.7))**: proves that for every vertex sequence $x_n \in \mathcal{X}^{(n)}$,
   $\mathbb{E}_{\pi^{(n)}}[\tau_{x_n}] \sim R_{T(n)}(x_n) / \pi^{(n)}(x_n)$
   (`prop_3_1_meanHittingTime_stationary`, `prop_3_1_meanHittingTime_stationary_eq`), and deduces
   the eigentime identity / trace asymptotic $\sum_x \pi(x)\mathbb{E}_y[\tau_x] =
   \sum_x Z(x, x) \sim \sum_x R_T(x)$ (`remark_eigentime`, `remark_eigentime_trace`).
4. **Lemma 3.3 (`\label{le:approx}`, Eq. (3.8))**: proves uniform relative density convergence
   $\max_{x, y} |P^T(x, y) / \pi(y) - 1| \to 0$ (`tendsto_maxRelDiff`) and deduces
   $\mathbb{P}_{\mu_T^y}(\tau_x > t) \sim \mathbb{P}_\pi(\tau_x > t)$ uniformly in $x, y, t$
   (`lemma_3_2_approx` and `lemma_3_2_approx_uniform`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2101_10748

section MixingSubmultiplicativity

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Entrywise maximum distance to stationarity $D(t) := \max_{x, y \in \mathcal{X}}
|P^t(x, y) - \pi(y)|$ (Eq. (3.3)). -/
@[expose] noncomputable def maxEntryDiff (P : Matrix X X ℝ) (π : X → ℝ) (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : X × X ↦ |(P ^ t) p.1 p.2 - π p.2|)

/-- Maximum stationary weight $\pi_{\max} := \max_{x \in \mathcal{X}} \pi(x)$. -/
@[expose] noncomputable def piMax (π : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty π

/-- Minimum stationary weight $\pi_{\min} := \min_{x \in \mathcal{X}} \pi(x)$. -/
@[expose] noncomputable def piMin (π : X → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty π

/-- Expected number of visits to $x$ within time $T$ starting at $x$:
$R_T(x) := \sum_{t=0}^T P^t(x, x)$ (Eq. (2.3)). -/
@[expose] noncomputable def expectedReturns (P : Matrix X X ℝ) (T : ℕ) (x : X) : ℝ :=
  ∑ t ∈ Finset.Iic T, (P ^ t) x x

theorem maxEntryDiff_def (P : Matrix X X ℝ) (π : X → ℝ) (t : ℕ) :
    maxEntryDiff P π t =
      Finset.univ.sup' Finset.univ_nonempty (fun p : X × X ↦ |(P ^ t) p.1 p.2 - π p.2|) := rfl

omit [DecidableEq X] in
theorem piMax_def (π : X → ℝ) : piMax π = Finset.univ.sup' Finset.univ_nonempty π := rfl

omit [DecidableEq X] in
theorem piMin_def (π : X → ℝ) : piMin π = Finset.univ.inf' Finset.univ_nonempty π := rfl

omit [Nonempty X] in
theorem expectedReturns_def (P : Matrix X X ℝ) (T : ℕ) (x : X) :
    expectedReturns P T x = ∑ t ∈ Finset.Iic T, (P ^ t) x x := rfl

theorem maxEntryDiff_nonneg (P : Matrix X X ℝ) (π : X → ℝ) (t : ℕ) :
    0 ≤ maxEntryDiff P π t := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun p : X × X ↦ |(P ^ t) p.1 p.2 - π p.2|) (Finset.mem_univ (x₀, x₀)))

theorem maxEntryDiff_le_one {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {π : X → ℝ} (hπ : IsProbDist π) (t : ℕ) :
    maxEntryDiff P π t ≤ 1 := by
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  have hPt := pow_mem hP t
  have h1 : 0 ≤ (P ^ t) p.1 p.2 := hPt.1 p.1 p.2
  have hrow : ∑ j : X, (P ^ t) p.1 j = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hPt.2 p.1
  have h2 : (P ^ t) p.1 p.2 ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hPt.1 p.1 j) (Finset.mem_univ p.2)).trans_eq hrow
  have h3 : 0 ≤ π p.2 := hπ.nonneg p.2
  have h4 : π p.2 ≤ 1 := hπ.le_one p.2
  rw [abs_le]
  constructor <;> linarith

theorem apply_sub_stationary_le_maxEntryDiff (P : Matrix X X ℝ) (π : X → ℝ) (t : ℕ) (x y : X) :
    |(P ^ t) x y - π y| ≤ maxEntryDiff P π t :=
  Finset.le_sup' (fun p : X × X ↦ |(P ^ t) p.1 p.2 - π p.2|) (Finset.mem_univ (x, y))

omit [Nonempty X] in
theorem one_le_expectedReturns {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (T : ℕ) (x : X) :
    1 ≤ expectedReturns P T x := by
  have h0 : (0 : ℕ) ∈ Finset.Iic T := Finset.mem_Iic.mpr (Nat.zero_le T)
  have hle : (P ^ 0) x x ≤ expectedReturns P T x :=
    Finset.single_le_sum (fun t _ ↦ (pow_mem hP t).1 x x) h0
  simpa using hle

omit [DecidableEq X] in
theorem one_le_card_mul_piMax {π : X → ℝ} (hπ : IsProbDist π) :
    1 ≤ (Fintype.card X : ℝ) * piMax π := by
  calc (1 : ℝ) = ∑ x : X, π x := hπ.sum_eq_one.symm
    _ ≤ ∑ _ : X, piMax π :=
        Finset.sum_le_sum fun x _ ↦ Finset.le_sup' π (Finset.mem_univ x)
    _ = (Fintype.card X : ℝ) * piMax π := by simp

theorem piMin_pos_of_isIrreducible {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (hIrr : P.IsIrreducible) :
    0 < piMin (hIrr.isUnichain
      ((isStochasticMatrix_iff_mem_rowStochastic (M := P)).mpr hP)).stationary := by
  have hUni := hIrr.isUnichain ((isStochasticMatrix_iff_mem_rowStochastic (M := P)).mpr hP)
  have huniv : hUni.uniqueClosedClass = Set.univ := hIrr.uniqueClosedClass_eq_univ hUni
  rw [piMin, Finset.lt_inf'_iff]
  intro x _
  exact (hUni.stationary_pos_iff_mem_uniqueClosedClass x).mpr (huniv ▸ Set.mem_univ x)

omit [DecidableEq X] in
theorem piMin_le_piMax (π : X → ℝ) : piMin π ≤ piMax π := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (Finset.inf'_le π (Finset.mem_univ x₀)).trans (Finset.le_sup' π (Finset.mem_univ x₀))

/-- Antitonicity of entrywise mixing distance $D(t + 1) \le D(t)$. -/
theorem maxEntryDiff_antitone {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    (π : X → ℝ) :
    Antitone (maxEntryDiff P π) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  refine Finset.sup'_le _ _ fun ⟨x, y⟩ _ ↦ ?_
  have hrow : ∑ z : X, P x z = 1 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hP.2 x
  have hdecomp : (P ^ (t + 1)) x y - π y = ∑ z : X, P x z * ((P ^ t) z y - π y) := by
    have h1 : (P ^ (t + 1)) x y = ∑ z : X, P x z * (P ^ t) z y := by
      rw [pow_succ', Matrix.mul_apply]
    have h2 : π y = ∑ z : X, P x z * π y := by
      rw [← Finset.sum_mul, hrow, one_mul]
    conv_lhs => rw [h1, h2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hdecomp]
  calc |∑ z : X, P x z * ((P ^ t) z y - π y)|
      ≤ ∑ z : X, |P x z * ((P ^ t) z y - π y)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : X, P x z * |(P ^ t) z y - π y| := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hP.1 x z)]
    _ ≤ ∑ z : X, P x z * maxEntryDiff P π t :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (apply_sub_stationary_le_maxEntryDiff P π t z y) (hP.1 x z)
    _ = (∑ z : X, P x z) * maxEntryDiff P π t := (Finset.sum_mul _ _ _).symm
    _ = maxEntryDiff P π t := by
        rw [hrow, one_mul]

/-- Sharp submultiplicative bound $D(t + s) \le |\mathcal{X}| \, D(t) \, D(s)$ for the entrywise
distance to stationarity (repairing the constant factor $2$ in Eq. (3.4) at line 940 and
Eq. (3.5) at line 944 of the source). -/
theorem maxEntryDiff_add_le {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_stat : π ᵥ* P = π) (t s : ℕ) :
    maxEntryDiff P π (t + s) ≤
      (Fintype.card X : ℝ) * maxEntryDiff P π t * maxEntryDiff P π s := by
  refine Finset.sup'_le _ _ fun ⟨x, y⟩ _ ↦ ?_
  have hpow_stat : π ᵥ* P ^ s = π := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ_stat]
  have hdecomp : (P ^ (t + s)) x y - π y =
      ∑ z : X, ((P ^ t) x z - π z) * ((P ^ s) z y - π y) := by
    have hmul : (P ^ (t + s)) x y = ∑ z : X, (P ^ t) x z * (P ^ s) z y := by
      rw [pow_add, Matrix.mul_apply]
    have hrow : ∑ z : X, (P ^ t) x z = 1 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun (pow_mem hP t).2 x
    have hstat_s : ∑ z : X, π z * (P ^ s) z y = π y := by
      have := congrFun hpow_stat y
      simpa [Matrix.vecMul, dotProduct] using this
    have hexp : ∑ z : X, ((P ^ t) x z - π z) * ((P ^ s) z y - π y) =
        (∑ z : X, (P ^ t) x z * (P ^ s) z y) - (∑ z : X, (P ^ t) x z) * π y -
          (∑ z : X, π z * (P ^ s) z y) + (∑ z : X, π z) * π y := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hexp, hmul, hrow, hstat_s, hπ.sum_eq_one]
    ring
  rw [hdecomp]
  calc |∑ z : X, ((P ^ t) x z - π z) * ((P ^ s) z y - π y)|
      ≤ ∑ z : X, |((P ^ t) x z - π z) * ((P ^ s) z y - π y)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : X, |(P ^ t) x z - π z| * |(P ^ s) z y - π y| := by
        simp_rw [abs_mul]
    _ ≤ ∑ _ : X, maxEntryDiff P π t * maxEntryDiff P π s :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul
          (apply_sub_stationary_le_maxEntryDiff P π t x z)
          (apply_sub_stationary_le_maxEntryDiff P π s z y)
          (abs_nonneg _) (maxEntryDiff_nonneg P π t)
    _ = (Fintype.card X : ℝ) * maxEntryDiff P π t * maxEntryDiff P π s := by
        simp [mul_assoc]

/-- Iterated block decay $D(k T) \le (|\mathcal{X}| \, D(T))^k$ for all $k \ge 1$ (repairing the
constant factor $2$ in Eq. (3.5) at line 944 of the source). -/
theorem maxEntryDiff_mul_le {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_stat : π ᵥ* P = π) (T : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    maxEntryDiff P π (k * T) ≤ ((Fintype.card X : ℝ) * maxEntryDiff P π T) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [one_mul, pow_one]
    have hcard : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.mpr Fintype.card_pos
    exact le_mul_of_one_le_left (maxEntryDiff_nonneg P π T) hcard
  | succ k hk ih =>
    rw [Nat.succ_mul, pow_succ']
    calc maxEntryDiff P π (k * T + T)
        ≤ (Fintype.card X : ℝ) * maxEntryDiff P π (k * T) * maxEntryDiff P π T :=
          maxEntryDiff_add_le hP hπ hπ_stat (k * T) T
      _ ≤ (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) * maxEntryDiff P π T) ^ k *
            maxEntryDiff P π T :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))
            (maxEntryDiff_nonneg P π T)
      _ = (Fintype.card X : ℝ) * maxEntryDiff P π T *
            ((Fintype.card X : ℝ) * maxEntryDiff P π T) ^ k := by ring

/-- If $D(T) < \pi_{\min}$ and $T \ge 1$, then $P^T$ has strictly positive entries and hence $P$
is primitive (and aperiodic). -/
theorem isPrimitive_of_maxEntryDiff_lt {P : Matrix X X ℝ} (hP : P ∈ Matrix.rowStochastic ℝ X)
    {π : X → ℝ} {T : ℕ} (hT : 1 ≤ T) (hlt : maxEntryDiff P π T < piMin π) :
    P.IsPrimitive := by
  refine ⟨hP.1, T, hT, fun x y ↦ ?_⟩
  have h1 : |(P ^ T) x y - π y| ≤ maxEntryDiff P π T :=
    apply_sub_stationary_le_maxEntryDiff P π T x y
  have h2 : piMin π ≤ π y := Finset.inf'_le π (Finset.mem_univ y)
  have h3 := (abs_sub_le_iff.mp h1).2
  linarith

/-- Explicit counterexample to the constant $2$ in Eq. (3.4) (`fvtl_arxiv_26012021.tex:940`,
$D(t+s) \le 2 D(t) D(s)$) and Eq. (3.5) (`fvtl_arxiv_26012021.tex:944`, $(2/n^c)^k$) of
Manzo, Quattropani, and Scoppola (2021): on $\mathcal{X} = \mathrm{Fin}\,4$, the symmetric
primitive stochastic matrix with $1/8$ on the $2 \times 2$ diagonal blocks and $3/8$ on the
off-diagonal blocks has uniform stationary distribution $\pi(y) = 1/4$, entrywise distance
$D(1) = 1/8$, and $D(2) = 1/16 > 1/32 = 2 D(1)^2$ (matching the sharp bound
$D(2) \le |\mathcal{X}| D(1)^2 = 4 \cdot (1/8)^2 = 1/16$). -/
theorem counterexample_eq_3_4 :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (π : Fin 4 → ℝ),
      P ∈ Matrix.rowStochastic ℝ (Fin 4) ∧ P.IsPrimitive ∧
      IsProbDist π ∧ π ᵥ* P = π ∧
      2 * (maxEntryDiff P π 1) ^ 2 < maxEntryDiff P π 2 := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if (i.val < 2 ↔ j.val < 2) then (1 / 8 : ℝ) else (3 / 8 : ℝ)
  let π : Fin 4 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 4) := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, P, Fin.sum_univ_four] <;> norm_num
  have hPrim : P.IsPrimitive := by
    refine ⟨hP.1, 1, zero_lt_one, fun i j ↦ ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> norm_num [P]
  have hπ : IsProbDist π := ⟨fun _ ↦ by norm_num [π], by simp [π]⟩
  have hπ_stat : π ᵥ* P = π := by
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, P, π, Fin.sum_univ_four] <;> norm_num
  have hD1 : maxEntryDiff P π 1 = 1 / 8 := by
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp [P, π] <;> norm_num
    · have h00 : |(P ^ 1) 0 0 - π 0| ≤ maxEntryDiff P π 1 :=
        apply_sub_stationary_le_maxEntryDiff P π 1 0 0
      have hval : |(P ^ 1) 0 0 - π 0| = 1 / 8 := by simp [P, π]; norm_num
      linarith
  have hD2 : maxEntryDiff P π 2 = 1 / 16 := by
    have hpow2 : ∀ i j : Fin 4, (P ^ 2) i j =
        if (i.val < 2 ↔ j.val < 2) then (5 / 16 : ℝ) else (3 / 16 : ℝ) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, P, Fin.sum_univ_four] <;> norm_num
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_) ?_
    · rw [hpow2]
      fin_cases i <;> fin_cases j <;> simp [π] <;> norm_num
    · have h00 : |(P ^ 2) 0 0 - π 0| ≤ maxEntryDiff P π 2 :=
        apply_sub_stationary_le_maxEntryDiff P π 2 0 0
      rw [hpow2] at h00
      have hval : |(if ((0 : Fin 4).val < 2 ↔ (0 : Fin 4).val < 2) then (5 / 16 : ℝ) else 3 / 16) -
          π 0| = 1 / 16 := by simp [π]; norm_num
      linarith
  refine ⟨P, π, hP, hPrim, hπ, hπ_stat, ?_⟩
  rw [hD1, hD2]
  norm_num

end MixingSubmultiplicativity

section StandingAssumptionsAndProps

/-- Standing sequence hypotheses **(HP 1)**, **(HP 2)**, and **(HP 3)** of Manzo, Quattropani,
and Scoppola (2021), Section 2 (`\label{sec:results}`): a sequence of finite irreducible Markov
chains on growing state spaces $|\mathcal{X}^{(n)}| \to \infty$ with $c > 2$ and $T(n) \to \infty$
satisfying fast mixing, small $\pi_{\max}$, and large $\pi_{\min}$. -/
structure FVTLSequence (X : ℕ → Type*) [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Nonempty (X n)] where
  /-- Sequence of transition matrices $P^{(n)}$ on $\mathcal{X}^{(n)}$. -/
  P : ∀ n, Matrix (X n) (X n) ℝ
  hP : ∀ n, P n ∈ Matrix.rowStochastic ℝ (X n)
  hIrr : ∀ n, (P n).IsIrreducible
  hCard : Tendsto (fun n ↦ (Fintype.card (X n) : ℝ)) atTop atTop
  /-- Polynomial mixing exponent $c > 2$ in **(HP 1)**. -/
  c : ℝ
  hc : 2 < c
  /-- Mixing time scale $T(n) \to \infty$ in **(HP 1)** and **(HP 2)**. -/
  T : ℕ → ℕ
  hT : Tendsto T atTop atTop
  /-- **(HP 1)** Fast mixing: $\max_{x, y} |P^T(x, y) - \pi(y)| = o(n^{-c})$. -/
  hp1 : Tendsto (fun n ↦ (Fintype.card (X n) : ℝ) ^ c *
    maxEntryDiff (P n)
      ((hIrr n).isUnichain
        ((isStochasticMatrix_iff_mem_rowStochastic (M := P n)).mpr (hP n))).stationary
      (T n)) atTop (𝓝 0)
  /-- **(HP 2)** Small $\pi_{\max}$: $T \max_x \pi(x) = o(1)$. -/
  hp2 : Tendsto (fun n ↦ (T n : ℝ) * piMax
    ((hIrr n).isUnichain
      ((isStochasticMatrix_iff_mem_rowStochastic (M := P n)).mpr (hP n))).stationary)
    atTop (𝓝 0)
  /-- **(HP 3)** Large $\pi_{\min}$: $\min_x \pi(x) = \omega(n^{-2})$. -/
  hp3 : Tendsto (fun n ↦ (Fintype.card (X n) : ℝ) ^ 2 * piMin
    ((hIrr n).isUnichain
      ((isStochasticMatrix_iff_mem_rowStochastic (M := P n)).mpr (hP n))).stationary)
    atTop atTop

namespace FVTLSequence

variable {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
variable (seq : FVTLSequence X)

/-- Unichain witness for the $n$-th irreducible chain. -/
theorem isUnichain (n : ℕ) : (seq.P n).IsUnichain :=
  (seq.hIrr n).isUnichain
    ((isStochasticMatrix_iff_mem_rowStochastic (M := seq.P n)).mpr (seq.hP n))

/-- Stationary distribution $\pi^{(n)}$ of the $n$-th chain. -/
@[expose] noncomputable def pi (n : ℕ) : X n → ℝ :=
  (seq.isUnichain n).stationary

theorem pi_def (n : ℕ) : seq.pi n = (seq.isUnichain n).stationary := rfl

theorem isProbDist_pi (n : ℕ) : IsProbDist (seq.pi n) :=
  (seq.isUnichain n).isProbDist_stationary

theorem pi_vecMul (n : ℕ) : seq.pi n ᵥ* seq.P n = seq.pi n :=
  (seq.isUnichain n).isStationaryMeasure_stationary

theorem pi_pos (n : ℕ) (x : X n) : 0 < seq.pi n x := by
  have hUni := seq.isUnichain n
  have huniv : hUni.uniqueClosedClass = Set.univ := (seq.hIrr n).uniqueClosedClass_eq_univ hUni
  exact (hUni.stationary_pos_iff_mem_uniqueClosedClass x).mpr (huniv ▸ Set.mem_univ x)

theorem tendsto_card_mul_maxEntryDiff :
    Tendsto (fun n ↦ (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n))
      atTop (𝓝 0) := by
  have hcard_inv : Tendsto (fun n ↦ ((Fintype.card (X n) : ℝ) ^ (seq.c - 1))⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact (tendsto_rpow_atTop (by linarith [seq.hc])).comp seq.hCard
  have hprod := seq.hp1.mul hcard_inv
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [seq.hCard.eventually_gt_atTop 0] with n hn
  have hrpow : (Fintype.card (X n) : ℝ) ^ seq.c *
      ((Fintype.card (X n) : ℝ) ^ (seq.c - 1))⁻¹ = (Fintype.card (X n) : ℝ) := by
    rw [Real.rpow_sub hn, inv_div, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hn seq.c).ne']
  dsimp [pi]
  calc (Fintype.card (X n) : ℝ) ^ seq.c *
        maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n) *
        ((Fintype.card (X n) : ℝ) ^ (seq.c - 1))⁻¹
      = ((Fintype.card (X n) : ℝ) ^ seq.c *
          ((Fintype.card (X n) : ℝ) ^ (seq.c - 1))⁻¹) *
          maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n) := by ring
    _ = (Fintype.card (X n) : ℝ) *
          maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n) := by rw [hrpow]

theorem tendsto_T_mul_card_mul_maxEntryDiff :
    Tendsto (fun n ↦ (seq.T n : ℝ) * (Fintype.card (X n) : ℝ) *
      maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) atTop (𝓝 0) := by
  have hcard_inv : Tendsto (fun n ↦ ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact (tendsto_rpow_atTop (by linarith [seq.hc])).comp seq.hCard
  have hprod := (seq.hp1.mul seq.hp2).mul hcard_inv
  rw [zero_mul, zero_mul] at hprod
  refine squeeze_zero' ?_ ?_ hprod
  · filter_upwards with n
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (maxEntryDiff_nonneg _ _ _)
  · filter_upwards [seq.hCard.eventually_gt_atTop 0] with n hn
    have hcard_pi := one_le_card_mul_piMax (seq.isProbDist_pi n)
    have hrpow : (Fintype.card (X n) : ℝ) ^ seq.c *
        ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹ = (Fintype.card (X n) : ℝ) ^ 2 := by
      rw [Real.rpow_sub hn, inv_div, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hn seq.c).ne']
    dsimp [pi]
    calc (seq.T n : ℝ) * (Fintype.card (X n) : ℝ) *
          maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n)
        = (Fintype.card (X n) : ℝ) ^ 2 *
            maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n) *
            ((seq.T n : ℝ) * ((Fintype.card (X n) : ℝ))⁻¹) := by
            field_simp [hn.ne']
      _ ≤ (Fintype.card (X n) : ℝ) ^ 2 *
            maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n) *
            ((seq.T n : ℝ) * piMax ((seq.isUnichain n).stationary)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
              (mul_nonneg (sq_nonneg _) (maxEntryDiff_nonneg _ _ _))
            rw [inv_le_iff_one_le_mul₀ hn, mul_comm]
            exact hcard_pi
      _ = (Fintype.card (X n) : ℝ) ^ seq.c *
            maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n) *
            ((seq.T n : ℝ) * piMax ((seq.isUnichain n).stationary)) *
            ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹ := by
            calc (Fintype.card (X n) : ℝ) ^ 2 *
                  maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n) *
                  ((seq.T n : ℝ) * piMax ((seq.isUnichain n).stationary))
                = ((Fintype.card (X n) : ℝ) ^ seq.c *
                    ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹) *
                    maxEntryDiff (seq.P n) ((seq.isUnichain n).stationary) (seq.T n) *
                    ((seq.T n : ℝ) * piMax ((seq.isUnichain n).stationary)) := by rw [hrpow]
              _ = _ := by ring

/-- Uniform relative entrywise error bound (Section 3, proof of Lemma 3.3 `\label{le:approx}`):
$\max_{x, y \in \mathcal{X}} \bigl|\frac{P^T(x, y)}{\pi(y)} - 1\bigr| \to 0$. -/
theorem tendsto_maxRelDiff :
    Tendsto (fun n ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)) atTop (𝓝 0) := by
  have hcard_inv : Tendsto (fun n ↦ ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact (tendsto_rpow_atTop (by linarith [seq.hc])).comp seq.hCard
  have hpi3_inv : Tendsto (fun n ↦ ((Fintype.card (X n) : ℝ) ^ 2 * piMin (seq.pi n))⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp seq.hp3
  have hlim : Tendsto (fun n ↦
      ((Fintype.card (X n) : ℝ) ^ seq.c * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) *
        ((Fintype.card (X n) : ℝ) ^ 2 * piMin (seq.pi n))⁻¹ *
        ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹) atTop (𝓝 0) := by
    have hprod := (seq.hp1.mul hpi3_inv).mul hcard_inv
    rw [zero_mul, zero_mul] at hprod
    exact hprod
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with n
    obtain ⟨x₀⟩ := ‹∀ n, Nonempty (X n)› n
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)
        (Finset.mem_univ (x₀, x₀)))
  · filter_upwards [seq.hCard.eventually_gt_atTop 0] with n hn
    refine Finset.sup'_le _ _ fun ⟨x, y⟩ _ ↦ ?_
    have hπy : 0 < seq.pi n y := seq.pi_pos n y
    have hpmin : 0 < piMin (seq.pi n) := piMin_pos_of_isIrreducible (seq.hP n) (seq.hIrr n)
    have hdiv : |(seq.P n ^ seq.T n) x y / seq.pi n y - 1| =
        |(seq.P n ^ seq.T n) x y - seq.pi n y| / seq.pi n y := by
      rw [div_sub_one hπy.ne', abs_div, abs_of_pos hπy]
    rw [hdiv]
    have hle1 : |(seq.P n ^ seq.T n) x y - seq.pi n y| / seq.pi n y ≤
        maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) / piMin (seq.pi n) :=
      div_le_div₀ (maxEntryDiff_nonneg _ _ _)
        (apply_sub_stationary_le_maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) x y)
        hpmin (Finset.inf'_le (seq.pi n) (Finset.mem_univ y))
    refine hle1.trans_eq ?_
    have hrpow : (Fintype.card (X n) : ℝ) ^ seq.c *
        ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹ = (Fintype.card (X n) : ℝ) ^ 2 := by
      rw [Real.rpow_sub hn, inv_div, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hn seq.c).ne']
    have hcard2_ne : (Fintype.card (X n) : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
    calc maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) / piMin (seq.pi n)
        = ((Fintype.card (X n) : ℝ) ^ 2 * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) *
            ((Fintype.card (X n) : ℝ) ^ 2 * piMin (seq.pi n))⁻¹ := by
            field_simp [hcard2_ne, hpmin.ne']
      _ = ((Fintype.card (X n) : ℝ) ^ seq.c * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) *
            ((Fintype.card (X n) : ℝ) ^ 2 * piMin (seq.pi n))⁻¹ *
            ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹ := by
            calc ((Fintype.card (X n) : ℝ) ^ 2 * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) *
                  ((Fintype.card (X n) : ℝ) ^ 2 * piMin (seq.pi n))⁻¹
                = ((Fintype.card (X n) : ℝ) ^ seq.c *
                    ((Fintype.card (X n) : ℝ) ^ (seq.c - 2))⁻¹) *
                    maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) *
                    ((Fintype.card (X n) : ℝ) ^ 2 * piMin (seq.pi n))⁻¹ := by rw [hrpow]
              _ = _ := by ring

theorem eventually_isPrimitive :
    ∀ᶠ n in atTop, (seq.P n).IsPrimitive := by
  have hrel := seq.tendsto_maxRelDiff
  filter_upwards [seq.hT.eventually_ge_atTop 1,
    hrel.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hT1 hball
  rw [Real.dist_eq, sub_zero] at hball
  refine ⟨(seq.hP n).1, seq.T n, by omega, fun u v ↦ ?_⟩
  have huv : |(seq.P n ^ seq.T n) u v / seq.pi n v - 1| < 1 :=
    lt_of_le_of_lt (Finset.le_sup'
      (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)
      (Finset.mem_univ (u, v))) (lt_of_abs_lt hball)
  have hπv := seq.pi_pos n v
  rw [div_sub_one hπv.ne', abs_div, abs_of_pos hπv, div_lt_one hπv, abs_sub_lt_iff] at huv
  linarith [huv.2]

/-- Uniform relative error bound between the diagonal of the deviation matrix $Z(x, x)$ and the
short-time expected returns $R_T(x)$ for every $x \in \mathcal{X}^{(n)}$ (Section 3, proof of
Proposition 3.1 `\label{pr:abd}`). -/
theorem deviationMatrix_diag_rel_bound {n : ℕ} (hPrim : (seq.P n).IsPrimitive)
    (hT1 : 1 ≤ seq.T n)
    (hq1 : (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) < 1)
    (x : X n) :
    |(seq.isUnichain n).deviationMatrix x x / expectedReturns (seq.P n) (seq.T n) x - 1| ≤
      ((seq.T n : ℝ) + 1) * piMax (seq.pi n) +
        (seq.T n : ℝ) * ((Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) /
          (1 - (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) := by
  have hUni := seq.isUnichain n
  have hAper : (seq.P n).IsAperiodic :=
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (seq.P n)).mp hPrim).2
  have hseries := hUni.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
    (fun i _ ↦ (Matrix.isAperiodic_iff (seq.P n)).mp hAper i)
  set q := (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)
  have hq0 : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) (maxEntryDiff_nonneg _ _ _)
  have hD_hasSum : HasSum (fun t : ℕ ↦ (seq.P n ^ t) x x - seq.pi n x)
      (hUni.deviationMatrix x x) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have h1 : Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range N,
          (seq.P n ^ t - hUni.stationaryMatrix)) x x) atTop
          (𝓝 (hUni.deviationMatrix x x)) :=
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hseries x) x)
      simpa [Matrix.sum_apply, Matrix.sub_apply, Matrix.IsUnichain.stationaryMatrix_apply, pi]
        using h1
    · rw [← summable_nat_add_iff (seq.T n)]
      by_cases hq_zero : q = 0
      · have hD0 : maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) = 0 := by
          have hcard_ne : (Fintype.card (X n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          exact (mul_eq_zero.mp hq_zero).resolve_left hcard_ne
        refine (summable_zero (α := ℝ)).congr fun t ↦ ?_
        have hle : |(seq.P n ^ (t + seq.T n)) x x - seq.pi n x| ≤ 0 :=
          (apply_sub_stationary_le_maxEntryDiff _ _ _ _ _).trans
            ((maxEntryDiff_antitone (seq.hP n) (seq.pi n)
              (Nat.le_add_left _ _)).trans_eq hD0)
        simp [abs_nonpos_iff.mp hle]
      · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
        have h1T_pos : (0 : ℝ) < 1 / (seq.T n : ℝ) :=
          div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
          ((summable_geometric_of_lt_one (Real.rpow_nonneg hq0 _)
            (Real.rpow_lt_one hq0 hq1 h1T_pos)).mul_left
            (q⁻¹ * (q ^ (1 / (seq.T n : ℝ))) ^ seq.T n))
        rw [Real.norm_eq_abs]
        have hgeT : seq.T n ≤ t + seq.T n := Nat.le_add_left _ _
        have hk1 : 1 ≤ (t + seq.T n) / seq.T n := Nat.div_pos hgeT (by omega)
        have hle_blk : |(seq.P n ^ (t + seq.T n)) x x - seq.pi n x| ≤
            q ^ ((t + seq.T n) / seq.T n) :=
          (apply_sub_stationary_le_maxEntryDiff _ _ _ _ _).trans
            ((maxEntryDiff_antitone (seq.hP n) (seq.pi n)
              (Nat.div_mul_le_self (t + seq.T n) (seq.T n))).trans
              (maxEntryDiff_mul_le (seq.hP n) (seq.isProbDist_pi n) (seq.pi_vecMul n)
                (seq.T n) hk1))
        have hdiv_le : ((t + seq.T n : ℕ) : ℝ) / (seq.T n : ℝ) - 1 ≤
            (((t + seq.T n) / seq.T n : ℕ) : ℝ) := by
          have hmul : ((t + seq.T n : ℕ) : ℝ) <
              (seq.T n : ℝ) * ((((t + seq.T n) / seq.T n : ℕ) : ℝ) + 1) := by
            exact_mod_cast Nat.lt_mul_div_succ (t + seq.T n) (by omega : 0 < seq.T n)
          rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          linarith
        have h1 : q ^ ((t + seq.T n) / seq.T n) ≤
            q ^ (((t + seq.T n : ℕ) : ℝ) / (seq.T n : ℝ) - 1) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq1.le hdiv_le
        have h2 : q ^ (((t + seq.T n : ℕ) : ℝ) / (seq.T n : ℝ) - 1) =
            q⁻¹ * (q ^ (1 / (seq.T n : ℝ))) ^ seq.T n * (q ^ (1 / (seq.T n : ℝ))) ^ t := by
          have hT_ne : (seq.T n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hexp_eq : ((t + seq.T n : ℕ) : ℝ) / (seq.T n : ℝ) - 1 =
              -1 + (1 / (seq.T n : ℝ)) * (seq.T n : ℝ) + (1 / (seq.T n : ℝ)) * (t : ℝ) := by
            rw [one_div_mul_cancel hT_ne]; push_cast; field_simp [hT_ne]; ring
          rw [hexp_eq, Real.rpow_add hq_pos, Real.rpow_add hq_pos, Real.rpow_neg hq0,
            Real.rpow_one, Real.rpow_mul hq0, Real.rpow_mul hq0,
            Real.rpow_natCast, Real.rpow_natCast]
        exact hle_blk.trans (h1.trans_eq h2)
  have hsplit_sum := hD_hasSum.summable.sum_add_tsum_compl (s := Finset.Iic (seq.T n))
  rw [hD_hasSum.tsum_eq] at hsplit_sum
  have hhead : ∑ t ∈ Finset.Iic (seq.T n), ((seq.P n ^ t) x x - seq.pi n x) =
      expectedReturns (seq.P n) (seq.T n) x - ((seq.T n : ℝ) + 1) * seq.pi n x := by
    simp [expectedReturns, Finset.sum_sub_distrib, Nat.card_Iic]
  have htail_bd : |∑' u : ↑(((Finset.Iic (seq.T n) : Finset ℕ) : Set ℕ)ᶜ),
      ((seq.P n ^ (u : ℕ)) x x - seq.pi n x)| ≤
      (seq.T n : ℝ) * q / (1 - q) := by
    let e : ℕ × Fin (seq.T n) ≃ ↑(((Finset.Iic (seq.T n) : Finset ℕ) : Set ℕ)ᶜ) :=
      { toFun := fun ⟨k, r⟩ ↦ ⟨(seq.T n + 1) + k * seq.T n + r.1, by
          simp only [Finset.coe_Iic, mem_compl_iff, mem_Iic, not_le]; omega⟩
        invFun := fun u ↦ ⟨(u.1 - (seq.T n + 1)) / seq.T n,
            ⟨(u.1 - (seq.T n + 1)) % seq.T n, Nat.mod_lt _ (by omega)⟩⟩
        left_inv := fun ⟨k, r⟩ ↦ by
          have hsub : (seq.T n + 1) + k * seq.T n + r.1 - (seq.T n + 1) = k * seq.T n + r.1 := by
            omega
          ext <;> dsimp <;> rw [hsub, mul_comm k]
          · rw [Nat.mul_add_div (by omega : 0 < seq.T n), Nat.div_eq_of_lt r.2, add_zero]
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        right_inv := fun u ↦ by
          have hu : seq.T n < u.1 := by
            simpa only [Finset.coe_Iic, mem_compl_iff, mem_Iic, not_le] using u.2
          have hdm := Nat.div_add_mod (u.1 - (seq.T n + 1)) (seq.T n)
          ext; dsimp; rw [mul_comm]; omega }
    have hsumm_sub : Summable (fun u : ↑(((Finset.Iic (seq.T n) : Finset ℕ) : Set ℕ)ᶜ) ↦
        ((seq.P n ^ (u : ℕ)) x x - seq.pi n x)) := hD_hasSum.summable.subtype _
    rw [← e.tsum_eq]
    have hprod_eq : ∑' c : ℕ × Fin (seq.T n), ((seq.P n ^ (e c : ℕ)) x x - seq.pi n x) =
        ∑' k : ℕ, ∑' r : Fin (seq.T n),
          ((seq.P n ^ ((seq.T n + 1) + k * seq.T n + r.1)) x x - seq.pi n x) :=
      Summable.tsum_prod' (e.summable_iff.mpr hsumm_sub) (fun _ ↦ Summable.of_finite)
    rw [hprod_eq]
    have hblock_summ : Summable (fun k : ℕ ↦ (seq.T n : ℝ) * q ^ (k + 1)) :=
      ((summable_geometric_of_lt_one hq0 hq1).mul_left ((seq.T n : ℝ) * q)).congr fun k ↦ by ring
    have hblock_bd (k : ℕ) :
        |∑ r : Fin (seq.T n),
          ((seq.P n ^ ((seq.T n + 1) + k * seq.T n + r.1)) x x - seq.pi n x)| ≤
          (seq.T n : ℝ) * q ^ (k + 1) := by
      have hge_blk (r : Fin (seq.T n)) :
          (k + 1) * seq.T n ≤ (seq.T n + 1) + k * seq.T n + r.1 := by nlinarith
      calc |∑ r : Fin (seq.T n),
            ((seq.P n ^ ((seq.T n + 1) + k * seq.T n + r.1)) x x - seq.pi n x)|
          ≤ ∑ r : Fin (seq.T n),
              |(seq.P n ^ ((seq.T n + 1) + k * seq.T n + r.1)) x x - seq.pi n x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin (seq.T n), q ^ (k + 1) := Finset.sum_le_sum fun r _ ↦
            (apply_sub_stationary_le_maxEntryDiff _ _ _ _ _).trans
              ((maxEntryDiff_antitone (seq.hP n) (seq.pi n) (hge_blk r)).trans
                (maxEntryDiff_mul_le (seq.hP n) (seq.isProbDist_pi n)
                  (seq.pi_vecMul n) (seq.T n) (by omega)))
        _ = (seq.T n : ℝ) * q ^ (k + 1) := by simp
    calc |∑' k : ℕ, ∑' r : Fin (seq.T n),
          ((seq.P n ^ ((seq.T n + 1) + k * seq.T n + r.1)) x x - seq.pi n x)|
        ≤ ∑' k : ℕ, |∑ r : Fin (seq.T n),
            ((seq.P n ^ ((seq.T n + 1) + k * seq.T n + r.1)) x x - seq.pi n x)| := by
          simp_rw [tsum_fintype, ← Real.norm_eq_abs]
          exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun k ↦ (Real.norm_eq_abs _).le.trans (hblock_bd k)) hblock_summ)
      _ ≤ ∑' k : ℕ, (seq.T n : ℝ) * q ^ (k + 1) :=
          Summable.tsum_le_tsum hblock_bd
            (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hblock_bd hblock_summ) hblock_summ
      _ = (seq.T n : ℝ) * q / (1 - q) := by
          rw [show (fun k : ℕ ↦ (seq.T n : ℝ) * q ^ (k + 1)) =
              fun k ↦ ((seq.T n : ℝ) * q) * q ^ k by ext k; ring,
            tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  have hR_ge : (1 : ℝ) ≤ expectedReturns (seq.P n) (seq.T n) x :=
    one_le_expectedReturns (seq.hP n) (seq.T n) x
  have hR_pos : 0 < expectedReturns (seq.P n) (seq.T n) x := zero_lt_one.trans_le hR_ge
  rw [div_sub_one hR_pos.ne', abs_div, abs_of_pos hR_pos]
  have hdiff_eq : hUni.deviationMatrix x x - expectedReturns (seq.P n) (seq.T n) x =
      -((seq.T n : ℝ) + 1) * seq.pi n x +
        ∑' u : ↑(((Finset.Iic (seq.T n) : Finset ℕ) : Set ℕ)ᶜ),
          ((seq.P n ^ (u : ℕ)) x x - seq.pi n x) := by linarith [hsplit_sum, hhead]
  rw [hdiff_eq]
  refine (div_le_div₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_add_le _ _) zero_lt_one hR_ge).trans ?_
  rw [div_one]
  refine add_le_add ?_ htail_bd
  have hnn : 0 ≤ ((seq.T n : ℝ) + 1) * seq.pi n x := mul_nonneg (by positivity) (seq.pi_pos n x).le
  rw [show -((seq.T n : ℝ) + 1) * seq.pi n x = -(((seq.T n : ℝ) + 1) * seq.pi n x) by ring,
    abs_neg, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left (Finset.le_sup' (seq.pi n) (Finset.mem_univ x)) (by positivity)

private theorem tendsto_rel_bound_zero :
    Tendsto (fun n ↦
      ((seq.T n : ℝ) + 1) * piMax (seq.pi n) +
        (seq.T n : ℝ) * ((Fintype.card (X n) : ℝ) *
          maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) /
        (1 - (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ ((seq.T n : ℝ) + 1) * piMax (seq.pi n)) atTop (𝓝 0) := by
    have hsplit : (fun n ↦ ((seq.T n : ℝ) + 1) * piMax (seq.pi n)) =
        fun n ↦ (seq.T n : ℝ) * piMax (seq.pi n) + piMax (seq.pi n) := by ext n; ring
    rw [hsplit, ← add_zero (0 : ℝ)]
    refine seq.hp2.add (squeeze_zero' ?_ ?_ seq.hp2)
    · filter_upwards with n
      obtain ⟨x₀⟩ := ‹∀ n, Nonempty (X n)› n
      exact (seq.pi_pos n x₀).le.trans (Finset.le_sup' (seq.pi n) (Finset.mem_univ x₀))
    · filter_upwards [seq.hT.eventually_ge_atTop 1] with n hT1
      obtain ⟨x₀⟩ := ‹∀ n, Nonempty (X n)› n
      exact le_mul_of_one_le_left
        ((seq.pi_pos n x₀).le.trans (Finset.le_sup' (seq.pi n) (Finset.mem_univ x₀)))
        (Nat.one_le_cast.mpr hT1)
  have h2 : Tendsto (fun n ↦ (seq.T n : ℝ) * ((Fintype.card (X n) : ℝ) *
      maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) /
      (1 - (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun n ↦ (seq.T n : ℝ) * ((Fintype.card (X n) : ℝ) *
        maxEntryDiff (seq.P n) (seq.pi n) (seq.T n))) atTop (𝓝 0) := by
      simpa [mul_assoc] using seq.tendsto_T_mul_card_mul_maxEntryDiff
    have hden : Tendsto (fun n ↦ 1 - (Fintype.card (X n) : ℝ) *
        maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub seq.tendsto_card_mul_maxEntryDiff
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum

private lemma tendsto_div_of_rel_bound (f : ℕ → ℝ)
    (hf : ∀ n, (seq.P n).IsPrimitive → 1 ≤ seq.T n →
      (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) < 1 / 2 →
      |f n - 1| ≤ ((seq.T n : ℝ) + 1) * piMax (seq.pi n) +
        (seq.T n : ℝ) * ((Fintype.card (X n) : ℝ) *
          maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) /
        (1 - (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n))) :
    Tendsto f atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' ?_ ?_ seq.tendsto_rel_bound_zero
  · filter_upwards with n; exact norm_nonneg _
  · filter_upwards [seq.eventually_isPrimitive, seq.hT.eventually_ge_atTop 1,
      seq.tendsto_card_mul_maxEntryDiff.eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hPrim hT1 hsmall
    rw [Real.norm_eq_abs]
    exact hf n hPrim hT1 hsmall

private lemma deviationMatrix_trace_rel_bound {n : ℕ} (hPrim : (seq.P n).IsPrimitive)
    (hT1 : 1 ≤ seq.T n)
    (hq1 : (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) < 1) :
    |(∑ x : X n, (seq.isUnichain n).deviationMatrix x x) /
        (∑ x : X n, expectedReturns (seq.P n) (seq.T n) x) - 1| ≤
      ((seq.T n : ℝ) + 1) * piMax (seq.pi n) +
        (seq.T n : ℝ) * ((Fintype.card (X n) : ℝ) *
          maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) /
        (1 - (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n)) := by
  have hR_pos : 0 < ∑ x : X n, expectedReturns (seq.P n) (seq.T n) x :=
    Finset.sum_pos
      (fun x _ ↦ zero_lt_one.trans_le (one_le_expectedReturns (seq.hP n) (seq.T n) x))
      Finset.univ_nonempty
  rw [div_sub_one hR_pos.ne', abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  have hRx_pos : 0 < expectedReturns (seq.P n) (seq.T n) x :=
    zero_lt_one.trans_le (one_le_expectedReturns (seq.hP n) (seq.T n) x)
  have hbd := seq.deviationMatrix_diag_rel_bound hPrim hT1 hq1 x
  rw [div_sub_one hRx_pos.ne', abs_div, abs_of_pos hRx_pos, div_le_iff₀ hRx_pos] at hbd
  exact hbd

/-- **Proposition 3.1 (`\label{pr:abd}`, Eqs. (3.1)–(3.5))**: for every sequence of states
$x_n \in \mathcal{X}^{(n)}$,
$\mathbb{E}_{\pi^{(n)}}[\tau_{x_n}] \sim R_{T(n)}(x_n) / \pi^{(n)}(x_n)$. -/
theorem prop_3_1_meanHittingTime_stationary (x : ∀ n, X n) :
    Tendsto (fun n ↦
      (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) /
        (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n))) atTop (𝓝 1) := by
  have heq_dev : ∀ᶠ n in atTop,
      (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) /
        (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n)) =
      (seq.isUnichain n).deviationMatrix (x n) (x n) /
        expectedReturns (seq.P n) (seq.T n) (x n) := by
    filter_upwards with n
    have hst := tsum_survivalProb_stationary_eq_deviationMatrix_div (seq.hP n) (seq.hIrr n) (x n)
    dsimp [pi, isUnichain] at hst ⊢
    rw [hst]
    have hπx : (seq.isUnichain n).stationary (x n) ≠ 0 := (seq.pi_pos n (x n)).ne'
    field_simp [hπx]
  rw [tendsto_congr' heq_dev]
  exact seq.tendsto_div_of_rel_bound _ fun n hPrim hT1 hsmall ↦
    seq.deviationMatrix_diag_rel_bound hPrim hT1 (by linarith) (x n)

/-- **Proposition 3.1 (`\label{pr:abd}`, Eqs. (3.1)–(3.5)), hitting-time expectation form**:
for every sequence of states $x_n \in \mathcal{X}^{(n)}$,
$\mathbb{E}_{\pi^{(n)}}[\tau_{x_n}] = \sum_y \pi^{(n)}(y)\,\mathbb{E}_y[\tau_{x_n}] \sim
R_{T(n)}(x_n) / \pi^{(n)}(x_n)$. -/
theorem prop_3_1_meanHittingTime_stationary_eq [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] (x : ∀ n, X n) :
    Tendsto (fun n ↦
      (∑ y : X n, seq.pi n y * ((mcKernel (seq.hP n)).meanHittingTime y (x n)).toReal) /
        (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n))) atTop (𝓝 1) := by
  have heq : (fun n ↦
      (∑ y : X n, seq.pi n y * ((mcKernel (seq.hP n)).meanHittingTime y (x n)).toReal) /
        (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n))) =
      fun n ↦ (∑' t : ℕ, survivalProb (seq.P n) (x n) (seq.pi n) t) /
        (expectedReturns (seq.P n) (seq.T n) (x n) / seq.pi n (x n)) := by
    ext n
    rw [← tsum_survivalProb_eq_sum_meanHittingTime (seq.hP n) (seq.hIrr n) (seq.isProbDist_pi n)
      (x n)]
  rw [heq]
  exact seq.prop_3_1_meanHittingTime_stationary x

/-- **Remark 3.2 (Eigentime Identity, Section 3, Eqs. (3.6)–(3.7))**: the trace of the
fundamental matrix / Kemeny's constant $\sum_{x \in \mathcal{X}} \pi(x) \mathbb{E}_y[\tau_x] =
\sum_{x \in \mathcal{X}} Z(x, x)$ is asymptotically equivalent to the total expected short-time
returns $\sum_{x \in \mathcal{X}} R_T(x)$. -/
theorem remark_eigentime [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)] (y : ∀ n, X n) :
    Tendsto (fun n ↦
      (∑ x : X n, seq.pi n x * ((mcKernel (seq.hP n)).meanHittingTime (y n) x).toReal) /
        (∑ x : X n, expectedReturns (seq.P n) (seq.T n) x)) atTop (𝓝 1) := by
  refine seq.tendsto_div_of_rel_bound _ fun n hPrim hT1 hsmall ↦ ?_
  have hUni := seq.isUnichain n
  have huniv : hUni.uniqueClosedClass = Set.univ := (seq.hIrr n).uniqueClosedClass_eq_univ hUni
  have hkemeny : ∑ x : X n, seq.pi n x * ((mcKernel (seq.hP n)).meanHittingTime (y n) x).toReal =
      ∑ x : X n, hUni.deviationMatrix x x := by
    have hsum := hUni.sum_toReal_meanHittingTime_mul_stationary_of_mem_uniqueClosedClass
      (i := y n) (huniv ▸ Set.mem_univ (y n))
    dsimp only at hsum
    have hmean_eq : ∀ x : X n,
        ((Matrix.rowStochastic.toKernel
          (IsStochasticMatrix.toRowStochastic hUni.isStochasticMatrix)).meanHittingTime (y n) x) =
        (mcKernel (seq.hP n)).meanHittingTime (y n) x := by
      intro x
      congr 1
    simp_rw [hmean_eq] at hsum
    have hlhs : ∑ x : X n, seq.pi n x * ((mcKernel (seq.hP n)).meanHittingTime (y n) x).toReal =
        ∑ x : X n, ((mcKernel (seq.hP n)).meanHittingTime (y n) x).toReal * hUni.stationary x :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hlhs, hsum, huniv]
    simp
  rw [hkemeny]
  exact seq.deviationMatrix_trace_rel_bound hPrim hT1 (by linarith)

/-- **Remark 3.2 (Eigentime Trace Asymptotic, Section 3, Eq. (3.7))**:
$\sum_{x \in \mathcal{X}^{(n)}} Z^{(n)}(x, x) \sim \sum_{x \in \mathcal{X}^{(n)}} R_{T(n)}(x)$. -/
theorem remark_eigentime_trace :
    Tendsto (fun n ↦
      (∑ x : X n, (seq.isUnichain n).deviationMatrix x x) /
        (∑ x : X n, expectedReturns (seq.P n) (seq.T n) x)) atTop (𝓝 1) :=
  seq.tendsto_div_of_rel_bound _ fun _ hPrim hT1 hsmall ↦
    seq.deviationMatrix_trace_rel_bound hPrim hT1 (by linarith)

/-- Eventually $|\mathcal{X}^{(n)}| \ge 2$, so $\mathcal{X}^{(n)} \setminus \{x\}$ is nonempty. -/
theorem eventually_nonempty_compl_of_tendsto_card {Y : ℕ → Type*} [∀ n, Fintype (Y n)]
    (hCard : Tendsto (fun n ↦ (Fintype.card (Y n) : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ x : Y n, Nonempty {y : Y n // y ≠ x} := by
  filter_upwards [hCard.eventually_gt_atTop 1] with n hcard x
  have hgt : 1 < Fintype.card (Y n) := by
    have : (1 : ℝ) < (Fintype.card (Y n) : ℝ) := hcard
    exact_mod_cast this
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hgt x
  exact ⟨⟨y, hy⟩⟩

private lemma survivalProbVec_succ_of_ne {Y : Type*} [Fintype Y] [DecidableEq Y]
    (P : Matrix Y Y ℝ) {x z : Y} (hz : z ≠ x) (t : ℕ) :
    survivalProbVec P x (t + 1) z =
      ∑ w : {w : Y // w ≠ x}, P z w.1 * survivalProbVec P x t w.1 := by
  rw [survivalProbVec_of_ne P hz]
  calc ∑ y : {w : Y // w ≠ x}, ((submatrixCompl P x) ^ (t + 1)) ⟨z, hz⟩ y
      = ∑ y : {w : Y // w ≠ x}, ∑ w : {w : Y // w ≠ x},
          (submatrixCompl P x) ⟨z, hz⟩ w * ((submatrixCompl P x) ^ t) w y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [pow_succ', Matrix.mul_apply]
    _ = ∑ w : {w : Y // w ≠ x},
          P z w.1 * ∑ y : {w : Y // w ≠ x}, ((submatrixCompl P x) ^ t) w y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [submatrixCompl_apply, Finset.mul_sum]
    _ = ∑ w : {w : Y // w ≠ x}, P z w.1 * survivalProbVec P x t w.1 := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [survivalProbVec_of_ne P w.2]

/-- For irreducible $[P]_x$ and $z \ne x$, $\mathbb{P}_z(\tau_x > t) > 0$ for all $t \ge 0$. -/
theorem survivalProbVec_pos_of_isIrreducible {Y : Type*} [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : P ∈ Matrix.rowStochastic ℝ Y) {x : Y}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {z : Y} (hz : z ≠ x) (t : ℕ) :
    0 < survivalProbVec P x t z := by
  induction t generalizing z with
  | zero =>
    rw [survivalProbVec_zero_of_ne P hz]
    exact zero_lt_one
  | succ t ih =>
    have hex_step : ∃ u : {w : Y // w ≠ x}, 0 < (submatrixCompl P x) ⟨z, hz⟩ u := by
      obtain ⟨m, hm_pos, hm_entry⟩ := hIrrSub.hasAccess ⟨z, hz⟩ ⟨z, hz⟩
      cases m with
      | zero => omega
      | succ m' =>
        rw [pow_succ', Matrix.mul_apply] at hm_entry
        by_contra hall
        push Not at hall
        have hzero : ∑ u : {w : Y // w ≠ x},
            (submatrixCompl P x) ⟨z, hz⟩ u * ((submatrixCompl P x) ^ m') u ⟨z, hz⟩ = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          have heq0 : (submatrixCompl P x) ⟨z, hz⟩ u = 0 :=
            le_antisymm (hall u) (show 0 ≤ P z u.1 from hP.1 z u.1)
          rw [heq0, zero_mul]
        linarith
    obtain ⟨u, hu_pos⟩ := hex_step
    rw [survivalProbVec_succ_of_ne P hz t]
    refine Finset.sum_pos' (fun w _ ↦
      mul_nonneg (hP.1 z w.1) (survivalProbVec_nonneg hP x t w.1)) ?_
    exact ⟨u, Finset.mem_univ u, mul_pos (by simpa [submatrixCompl_apply] using hu_pos) (ih u.2)⟩

private lemma survivalProb_div_sub_one_abs_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : P ∈ Matrix.rowStochastic ℝ Y) {x : Y}
    (hIrrSub : (submatrixCompl P x).IsIrreducible) {y₀ : Y} (hy₀ : y₀ ≠ x)
    {π α : Y → ℝ} (hπ_pos : ∀ z, 0 < π z) {d : ℝ}
    (hrel : ∀ z : Y, (1 - d) * π z ≤ α z ∧ α z ≤ (1 + d) * π z) (t : ℕ) :
    |survivalProb P x α t / survivalProb P x π t - 1| ≤ d := by
  have hsurv_pos : 0 < survivalProb P x π t :=
    Finset.sum_pos' (fun z _ ↦ mul_nonneg (hπ_pos z).le (survivalProbVec_nonneg hP x t z))
      ⟨y₀, Finset.mem_univ y₀,
        mul_pos (hπ_pos y₀) (survivalProbVec_pos_of_isIrreducible hP hIrrSub hy₀ t)⟩
  have hlow : (1 - d) * survivalProb P x π t ≤ survivalProb P x α t := by
    simp only [survivalProb_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have := mul_le_mul_of_nonneg_right (hrel z).1 (survivalProbVec_nonneg hP x t z)
    linarith
  have hhigh : survivalProb P x α t ≤ (1 + d) * survivalProb P x π t := by
    simp only [survivalProb_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have := mul_le_mul_of_nonneg_right (hrel z).2 (survivalProbVec_nonneg hP x t z)
    linarith
  rw [div_sub_one hsurv_pos.ne', abs_div, abs_of_pos hsurv_pos, div_le_iff₀ hsurv_pos, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Density-ratio comparison lemma for survival probabilities: if $\alpha_n$ approximates
$\pi^{(n)}$ multiplicatively with uniform relative error $\delta_n \to 0$, then
$\mathbb{P}_{\alpha_n}(\tau_{x_n} > t_n) \sim \mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t_n)$. -/
theorem tendsto_survivalProb_div_of_relBound (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible)
    (α : ∀ n, X n → ℝ) (δ : ℕ → ℝ) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hrel : ∀ᶠ n in atTop, ∀ z : X n,
      (1 - δ n) * seq.pi n z ≤ α n z ∧ α n z ≤ (1 + δ n) * seq.pi n z)
    (t : ℕ → ℕ) :
    Tendsto (fun n ↦
      survivalProb (seq.P n) (x n) (α n) (t n) /
        survivalProb (seq.P n) (x n) (seq.pi n) (t n)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' ?_ ?_ hδ_lim
  · filter_upwards with n; exact norm_nonneg _
  · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard, hrel] with n hne hpt
    obtain ⟨y₀⟩ := hne (x n)
    rw [Real.norm_eq_abs]
    exact survivalProb_div_sub_one_abs_le (seq.hP n) (hIrrSub n) y₀.2 (seq.pi_pos n) hpt (t n)

private lemma pow_T_rel_bounds_of_sup (n : ℕ) (y z : X n) :
    (1 - Finset.univ.sup' Finset.univ_nonempty
      (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)) *
        seq.pi n z ≤ (seq.P n ^ seq.T n) y z ∧
      (seq.P n ^ seq.T n) y z ≤
        (1 + Finset.univ.sup' Finset.univ_nonempty
          (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)) *
          seq.pi n z := by
  have h1 : |(seq.P n ^ seq.T n) y z / seq.pi n z - 1| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|) :=
    Finset.le_sup' (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|)
      (Finset.mem_univ (y, z))
  have hπz := seq.pi_pos n z
  rw [abs_sub_le_iff] at h1
  exact ⟨(le_div_iff₀ hπz).mp (by linarith [h1.2]),
    (div_le_iff₀ hπz).mp (by linarith [h1.1])⟩

/-- **Lemma 3.3 (`\label{le:approx}`, Eq. (3.8))**: for all sequences
$x_n, y_n \in \mathcal{X}^{(n)}$ and $t_n \ge 0$,
$\mathbb{P}_{\mu_T^y}(\tau_x > t) \sim \mathbb{P}_\pi(\tau_x > t)$. -/
theorem lemma_3_2_approx (x y : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) (t : ℕ → ℕ) :
    Tendsto (fun n ↦
      survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) (y n) z) (t n) /
        survivalProb (seq.P n) (x n) (seq.pi n) (t n)) atTop (𝓝 1) :=
  seq.tendsto_survivalProb_div_of_relBound x hIrrSub
    (fun n z ↦ (seq.P n ^ seq.T n) (y n) z)
    (fun n ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun p : X n × X n ↦ |(seq.P n ^ seq.T n) p.1 p.2 / seq.pi n p.2 - 1|))
    seq.tendsto_maxRelDiff (Eventually.of_forall fun n z ↦ seq.pow_T_rel_bounds_of_sup n (y n) z)
    t

/-- **Lemma 3.3 (`\label{le:approx}`, Eq. (3.8)), uniform version**: for every sequence
$x_n \in \mathcal{X}^{(n)}$, $\mathbb{P}_{\mu_T^y}(\tau_{x_n} > t) \sim
\mathbb{P}_{\pi^{(n)}}(\tau_{x_n} > t)$ uniformly over all $y \in \mathcal{X}^{(n)}$ and
$t \ge 0$. -/
theorem lemma_3_2_approx_uniform (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    Tendsto (fun n ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun y : X n ↦ ⨆ t : ℕ,
        |survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) t /
          survivalProb (seq.P n) (x n) (seq.pi n) t - 1|)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ seq.tendsto_maxRelDiff
  · filter_upwards with n
    obtain ⟨y₀⟩ := ‹∀ n, Nonempty (X n)› n
    exact (Real.iSup_nonneg fun _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun y : X n ↦ ⨆ t : ℕ,
        |survivalProb (seq.P n) (x n) (fun z ↦ (seq.P n ^ seq.T n) y z) t /
          survivalProb (seq.P n) (x n) (seq.pi n) t - 1|) (Finset.mem_univ y₀))
  · filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard] with n hne
    obtain ⟨w₀⟩ := hne (x n)
    refine Finset.sup'_le _ _ fun y _ ↦ ciSup_le fun t ↦ ?_
    exact survivalProb_div_sub_one_abs_le (seq.hP n) (hIrrSub n) w₀.2 (seq.pi_pos n)
      (fun z ↦ seq.pow_T_rel_bounds_of_sup n y z) t

private lemma sum_subtype_ne_add_self {Y : Type*} [Fintype Y] [DecidableEq Y]
    (x : Y) (f : Y → ℝ) :
    (∑ z : {u : Y // u ≠ x}, f z.1) + f x = ∑ z : Y, f z := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun w : Y ↦ w ≠ x)) (fun w ↦ by simp) f]
  have huniv : Finset.univ.erase x = Finset.univ.filter (fun w : Y ↦ w ≠ x) := by ext w; simp
  rw [← huniv, Finset.sum_erase_add _ _ (Finset.mem_univ x)]

private lemma submatrixCompl_pow_le_pow_aux {Y : Type*} [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : P ∈ Matrix.rowStochastic ℝ Y) (x : Y) (t : ℕ)
    {z y : Y} (hz : z ≠ x) (hy : y ≠ x) :
    ((submatrixCompl P x) ^ t) ⟨z, hz⟩ ⟨y, hy⟩ ≤ (P ^ t) z y := by
  induction t generalizing z y with
  | zero => simp [Matrix.one_apply, Subtype.ext_iff]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
    calc ∑ w : {u : Y // u ≠ x},
          ((submatrixCompl P x) ^ t) ⟨z, hz⟩ w * submatrixCompl P x w ⟨y, hy⟩
        ≤ ∑ w : {u : Y // u ≠ x}, (P ^ t) z w.1 * P w.1 y :=
          Finset.sum_le_sum fun w _ ↦ by
            rw [submatrixCompl_apply]
            exact mul_le_mul_of_nonneg_right (ih hz w.2) (hP.1 w.1 y)
      _ ≤ ∑ w : Y, (P ^ t) z w * P w y := by
          have hnn := mul_nonneg ((pow_mem hP t).1 z x) (hP.1 x y)
          linarith [sum_subtype_ne_add_self x (fun w : Y ↦ (P ^ t) z w * P w y)]

private lemma one_sub_survivalProb_stationary_le_aux {Y : Type*} [Fintype Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : P ∈ Matrix.rowStochastic ℝ Y) {π : Y → ℝ}
    (hπ : IsProbDist π) (hπ_stat : π ᵥ* P = π) (x : Y) (s : ℕ) :
    1 - survivalProb P x π s ≤ ((s : ℝ) + 1) * π x := by
  induction s with
  | zero =>
    have h0 : survivalProb P x π 0 = 1 - π x := by
      rw [survivalProb_def]
      have hsub := sum_subtype_ne_add_self x (fun z : Y ↦ π z * survivalProbVec P x 0 z)
      have hne : ∑ z : {u : Y // u ≠ x}, π z.1 * survivalProbVec P x 0 z.1 =
          ∑ z : {u : Y // u ≠ x}, π z.1 :=
        Finset.sum_congr rfl fun z _ ↦ by rw [survivalProbVec_zero_of_ne P z.2, mul_one]
      simp only [survivalProbVec_self, mul_zero, add_zero, hne] at hsub
      linarith [sum_subtype_ne_add_self x π, hπ.sum_eq_one]
    simp [h0]
  | succ s ih =>
    have hstep : survivalProb P x π s - survivalProb P x π (s + 1) ≤ π x := by
      have hsucc : survivalProb P x π (s + 1) =
          ∑ w : {u : Y // u ≠ x}, π w.1 * ∑ u : Y, P w.1 u * survivalProbVec P x s u := by
        rw [survivalProb_def]
        have h1 := sum_subtype_ne_add_self x (fun w : Y ↦ π w * survivalProbVec P x (s + 1) w)
        simp only [survivalProbVec_self, mul_zero, add_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [survivalProbVec_succ_of_ne P w.2 s]
        have h2 := sum_subtype_ne_add_self x (fun u : Y ↦ P w.1 u * survivalProbVec P x s u)
        simp only [survivalProbVec_self, mul_zero, add_zero] at h2
        rw [h2]
      have hprev : survivalProb P x π s =
          ∑ w : Y, π w * ∑ u : Y, P w u * survivalProbVec P x s u := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← mul_assoc, ← Finset.sum_mul, survivalProb_def]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hst : ∑ w : Y, π w * P w u = π u := by
          simpa [Matrix.vecMul, dotProduct] using congrFun hπ_stat u
        rw [hst]
      have hdiff : survivalProb P x π s - survivalProb P x π (s + 1) =
          π x * ∑ u : Y, P x u * survivalProbVec P x s u := by
        linarith [hsucc, hprev, sum_subtype_ne_add_self x
          (fun w : Y ↦ π w * ∑ u : Y, P w u * survivalProbVec P x s u)]
      have hle1 : ∑ u : Y, P x u * survivalProbVec P x s u ≤ 1 := by
        calc ∑ u : Y, P x u * survivalProbVec P x s u
            ≤ ∑ u : Y, P x u * 1 := Finset.sum_le_sum fun u _ ↦
              mul_le_mul_of_nonneg_left (survivalProbVec_le_one hP x s u) (hP.1 x u)
          _ = 1 := by simp only [mul_one]; simpa [Matrix.mulVec, dotProduct] using congrFun hP.2 x
      nlinarith [hπ.nonneg x]
    push_cast
    linarith

private lemma cyclic_class_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (y₀ u v : ι) {t : ℕ}
    (ht : 0 < (A ^ t) u v) :
    Matrix.firstPassageTime A y₀ v % Matrix.matrixPeriod A =
      (Matrix.firstPassageTime A y₀ u % Matrix.matrixPeriod A + t) %
        Matrix.matrixPeriod A := by
  have hpos : 0 < (A ^ (Matrix.firstPassageTime A y₀ u + t)) y₀ v :=
    Matrix.pow_apply_add_pos_of_pos hA.nonneg
      (Matrix.pow_firstPassageTime_pos (hA.hasAccess y₀ u)) ht
  have hmod : ((Matrix.firstPassageTime A y₀ u + t : ℕ) : ℤ) ≡
      (Matrix.firstPassageTime A y₀ v : ℤ) [ZMOD (Matrix.matrixPeriod A : ℤ)] :=
    (Matrix.exists_pow_cyclic_pos_iff_modEq hA y₀ v _).mp ⟨0, by simpa using hpos⟩
  exact (Int.natCast_modEq_iff.mp hmod).symm.trans (Nat.mod_add_mod _ _ _).symm

/-- **Eventual primitivity of $[P^{(n)}]_{x_n}$ (Section 2, line 813)**: under **(HP 1)**,
**(HP 2)**, and **(HP 3)**, if each killed submatrix $[P^{(n)}]_{x_n}$ is irreducible, then
$[P^{(n)}]_{x_n}$ is eventually primitive. -/
theorem eventually_isPrimitive_submatrixCompl (x : ∀ n, X n)
    (hIrrSub : ∀ n, (submatrixCompl (seq.P n) (x n)).IsIrreducible) :
    ∀ᶠ n in atTop, (submatrixCompl (seq.P n) (x n)).IsPrimitive := by
  filter_upwards [eventually_nonempty_compl_of_tendsto_card seq.hCard,
    seq.hT.eventually_ge_atTop 1,
    seq.tendsto_card_mul_maxEntryDiff.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    seq.hp2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))]
    with n hne_all hT1 hD_small hp2_small
  have hne : Nonempty {y : X n // y ≠ x n} := hne_all (x n)
  have hIrrA : (submatrixCompl (seq.P n) (x n)).IsIrreducible := hIrrSub n
  set A := submatrixCompl (seq.P n) (x n)
  set d := Matrix.matrixPeriod A
  have hd1 : 1 ≤ d := Matrix.one_le_matrixPeriod_of_isIrreducible hIrrA
  rw [Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one]
  refine ⟨hIrrA, ?_⟩
  by_contra hd_ne
  have hd2 : 2 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  obtain ⟨y₀⟩ := hne
  let cls : {y : X n // y ≠ x n} → ℕ := fun u ↦ Matrix.firstPassageTime A y₀ u % d
  have hcls_lt (u : {y : X n // y ≠ x n}) : cls u < d := Nat.mod_lt _ hd_pos
  let piC : ℕ → ℝ := fun s ↦ ∑ u : {y : X n // y ≠ x n}, if cls u = s then seq.pi n u.1 else 0
  have hpiC_nn (s : ℕ) : 0 ≤ piC s :=
    Finset.sum_nonneg fun u _ ↦ by split_ifs <;> [exact (seq.pi_pos n u.1).le; exact le_rfl]
  have hpiC_sum : ∑ s ∈ Finset.range d, piC s = 1 - seq.pi n (x n) := by
    dsimp [piC]
    rw [Finset.sum_comm]
    have hinner (u : {y : X n // y ≠ x n}) :
        ∑ s ∈ Finset.range d, (if cls u = s then seq.pi n u.1 else 0) = seq.pi n u.1 := by
      simp [Finset.mem_range, hcls_lt u]
    simp_rw [hinner]
    linarith [sum_subtype_ne_add_self (x n) (seq.pi n), (seq.isProbDist_pi n).sum_eq_one]
  have hpiC_pair_le {r₁ r₂ : ℕ} (hr₁ : r₁ < d) (hr₂ : r₂ < d) (hne_r : r₁ ≠ r₂) :
      piC r₁ + piC r₂ ≤ 1 := by
    have hsub : ({r₁, r₂} : Finset ℕ) ⊆ Finset.range d := by
      intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact Finset.mem_range.mpr hr₁
      · rw [Finset.mem_singleton] at hs'; exact Finset.mem_range.mpr (hs' ▸ hr₂)
    have hsum_le : piC r₁ + piC r₂ ≤ ∑ s ∈ Finset.range d, piC s := by
      rw [← Finset.sum_pair hne_r]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ hpiC_nn s
    linarith [hpiC_sum, (seq.pi_pos n (x n)).le]
  have hpiC_shift {s : ℕ} : piC s - seq.pi n (x n) ≤ piC ((s + 1) % d) := by
    have hA_zero {u v : {y : X n // y ≠ x n}} (hu : cls u = s) (hv : cls v ≠ (s + 1) % d) :
        seq.P n u.1 v.1 = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos ↦ hv ?_) ((seq.hP n).1 u.1 v.1)
      have hA1 : 0 < (A ^ 1) u v := by simpa [A, submatrixCompl_apply] using hpos
      have h1 := cyclic_class_add hIrrA y₀ u v hA1
      dsimp [cls, d] at hu ⊢; rw [h1, hu]
    have hrow_u {u : {y : X n // y ≠ x n}} (hu : cls u = s) :
        seq.P n u.1 (x n) + ∑ v : {y : X n // y ≠ x n},
          (if cls v = (s + 1) % d then seq.P n u.1 v.1 else 0) = 1 := by
      have hsum_v : ∑ v : {y : X n // y ≠ x n},
          (if cls v = (s + 1) % d then seq.P n u.1 v.1 else 0) =
          ∑ v : {y : X n // y ≠ x n}, seq.P n u.1 v.1 :=
        Finset.sum_congr rfl fun v _ ↦ by
          by_cases hv : cls v = (s + 1) % d <;> simp [hv, hA_zero hu]
      have hrow1 : ∑ w : X n, seq.P n u.1 w = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun (seq.hP n).2 u.1
      rw [hsum_v]; linarith [sum_subtype_ne_add_self (x n) (seq.P n u.1), hrow1]
    have hdecomp : piC s =
        (∑ u : {y : X n // y ≠ x n}, if cls u = s then seq.pi n u.1 * seq.P n u.1 (x n) else 0) +
        ∑ u : {y : X n // y ≠ x n}, if cls u = s then seq.pi n u.1 *
          ∑ v : {y : X n // y ≠ x n}, if cls v =
            (s + 1) % d then seq.P n u.1 v.1 else 0 else 0 := by
      dsimp [piC]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : cls u = s
      · simp only [hu, ↓reduceIte, ← mul_add, hrow_u hu, mul_one]
      · simp [hu]
    have hpart1 : (∑ u : {y : X n // y ≠ x n},
        if cls u = s then seq.pi n u.1 * seq.P n u.1 (x n) else 0) ≤ seq.pi n (x n) := by
      have h1 : (∑ u : {y : X n // y ≠ x n},
          if cls u = s then seq.pi n u.1 * seq.P n u.1 (x n) else 0) ≤
          ∑ u : {y : X n // y ≠ x n}, seq.pi n u.1 * seq.P n u.1 (x n) :=
        Finset.sum_le_sum fun u _ ↦ by
          split_ifs <;> [exact le_rfl; exact mul_nonneg (seq.pi_pos n u.1).le ((seq.hP n).1 u.1 _)]
      have hnn := mul_nonneg (seq.pi_pos n (x n)).le ((seq.hP n).1 (x n) (x n))
      have hst : ∑ w : X n, seq.pi n w * seq.P n w (x n) = seq.pi n (x n) := by
        simpa [Matrix.vecMul, dotProduct] using congrFun (seq.pi_vecMul n) (x n)
      linarith [sum_subtype_ne_add_self (x n) (fun w : X n ↦ seq.pi n w * seq.P n w (x n))]
    have hpart2 : (∑ u : {y : X n // y ≠ x n}, if cls u = s then seq.pi n u.1 *
        ∑ v : {y : X n // y ≠ x n}, if cls v = (s + 1) % d then seq.P n u.1 v.1 else 0
        else 0) ≤ piC ((s + 1) % d) := by
      calc (∑ u : {y : X n // y ≠ x n}, if cls u = s then seq.pi n u.1 *
            ∑ v : {y : X n // y ≠ x n}, if cls v = (s + 1) % d then seq.P n u.1 v.1 else 0 else 0)
          ≤ ∑ u : {y : X n // y ≠ x n}, seq.pi n u.1 * ∑ v : {y : X n // y ≠ x n},
              if cls v = (s + 1) % d then seq.P n u.1 v.1 else 0 :=
            Finset.sum_le_sum fun u _ ↦ by
              split_ifs <;> [exact le_rfl; exact mul_nonneg (seq.pi_pos n u.1).le
                (Finset.sum_nonneg fun v _ ↦ by split_ifs <;> [exact (seq.hP n).1 u.1 v.1; rfl])]
        _ = ∑ v : {y : X n // y ≠ x n}, if cls v = (s + 1) % d then
              ∑ u : {y : X n // y ≠ x n}, seq.pi n u.1 * seq.P n u.1 v.1 else 0 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : cls v = (s + 1) % d <;> simp [hv]
        _ ≤ piC ((s + 1) % d) := Finset.sum_le_sum fun v _ ↦ by
            split_ifs
            · have hnn := mul_nonneg (seq.pi_pos n (x n)).le ((seq.hP n).1 (x n) v.1)
              have hst : ∑ w : X n, seq.pi n w * seq.P n w v.1 = seq.pi n v.1 := by
                simpa [Matrix.vecMul, dotProduct] using congrFun (seq.pi_vecMul n) v.1
              linarith [sum_subtype_ne_add_self (x n) (fun w : X n ↦ seq.pi n w * seq.P n w v.1)]
            · exact le_rfl
    linarith
  have hpi_x_lt16 : ((seq.T n : ℝ) + 1) * seq.pi n (x n) < 1 / 16 := by
    have hT_ge : (1 : ℝ) ≤ (seq.T n : ℝ) := Nat.one_le_cast.mpr hT1
    have hπ_le : seq.pi n (x n) ≤ piMax (seq.pi n) :=
      Finset.le_sup' (seq.pi n) (Finset.mem_univ (x n))
    have hp2' : (seq.T n : ℝ) * piMax (seq.pi n) < 1 / 32 := by rw [pi_def]; exact hp2_small
    nlinarith [(seq.pi_pos n (x n)).le]
  have hpi_x_lt : seq.pi n (x n) < 1 / 16 := by
    have hT_ge : (1 : ℝ) ≤ (seq.T n : ℝ) := Nat.one_le_cast.mpr hT1
    nlinarith [(seq.pi_pos n (x n)).le]
  let G : Finset {y : X n // y ≠ x n} :=
    Finset.univ.filter fun u ↦ (3 / 4 : ℝ) ≤ survivalProbVec (seq.P n) (x n) (seq.T n) u.1
  have hout_lt :
      ∑ u ∈ Finset.univ.filter (fun u : {y : X n // y ≠ x n} ↦ u ∉ G), seq.pi n u.1 < 1 / 4 := by
    have hsurv_bd : 1 - survivalProb (seq.P n) (x n) (seq.pi n) (seq.T n) < 1 / 16 :=
      (one_sub_survivalProb_stationary_le_aux (seq.hP n) (seq.isProbDist_pi n)
        (seq.pi_vecMul n) (x n) (seq.T n)).trans_lt hpi_x_lt16
    have hsum_compl :
        ∑ u : {y : X n // y ≠ x n},
          seq.pi n u.1 * (1 - survivalProbVec (seq.P n) (x n) (seq.T n) u.1) ≤
          1 - survivalProb (seq.P n) (x n) (seq.pi n) (seq.T n) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      have h1 : ∑ u : {y : X n // y ≠ x n}, seq.pi n u.1 ≤ 1 := by
        linarith [sum_subtype_ne_add_self (x n) (seq.pi n), (seq.isProbDist_pi n).sum_eq_one,
          (seq.pi_pos n (x n)).le]
      have h2 := sum_subtype_ne_add_self (x n)
        (fun w : X n ↦ seq.pi n w * survivalProbVec (seq.P n) (x n) (seq.T n) w)
      simp only [survivalProbVec_self, mul_zero, add_zero, ← survivalProb_def] at h2
      linarith
    have hlow : (1 / 4 : ℝ) *
        ∑ u ∈ Finset.univ.filter (fun u : {y : X n // y ≠ x n} ↦ u ∉ G), seq.pi n u.1 ≤
        ∑ u : {y : X n // y ≠ x n},
          seq.pi n u.1 * (1 - survivalProbVec (seq.P n) (x n) (seq.T n) u.1) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hu : u ∈ G
      · simp only [hu, not_true_eq_false, ↓reduceIte]
        exact mul_nonneg (seq.pi_pos n u.1).le
          (sub_nonneg.mpr (survivalProbVec_le_one (seq.hP n) (x n) (seq.T n) u.1))
      · have hlt : survivalProbVec (seq.P n) (x n) (seq.T n) u.1 < 3 / 4 := by simpa [G] using hu
        simp only [hu, not_false_eq_true, ↓reduceIte]
        nlinarith [(seq.pi_pos n u.1).le]
    linarith
  have hG_ne : G.Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hfilt : Finset.univ.filter (fun u : {y : X n // y ≠ x n} ↦ u ∉ G) = Finset.univ := by
      ext u; simp [hEmp]
    rw [hfilt] at hout_lt
    linarith [sum_subtype_ne_add_self (x n) (seq.pi n), (seq.isProbDist_pi n).sum_eq_one]
  have hG_mass {u : {y : X n // y ≠ x n}} (hu : u ∈ G) :
      1 / 2 < piC ((cls u + seq.T n) % d) := by
    have hu_surv : (3 / 4 : ℝ) ≤ survivalProbVec (seq.P n) (x n) (seq.T n) u.1 :=
      (Finset.mem_filter.mp hu).2
    let r := (cls u + seq.T n) % d
    have hpow_zero {v : {y : X n // y ≠ x n}} (hv : cls v ≠ r) : (A ^ seq.T n) u v = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos ↦ hv ?_)
        (Matrix.pow_apply_nonneg hIrrA.nonneg _ u v)
      exact cyclic_class_add hIrrA y₀ u v hpos
    have hsurv_r : survivalProbVec (seq.P n) (x n) (seq.T n) u.1 =
        ∑ v : {y : X n // y ≠ x n}, if cls v = r then (A ^ seq.T n) u v else 0 := by
      rw [survivalProbVec_of_ne (seq.P n) u.2]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : cls v = r
      · simp [hv, A]
      · simp [hv, A, hpow_zero hv]
    have hle_P : (∑ v : {y : X n // y ≠ x n}, if cls v = r then (A ^ seq.T n) u v else 0) ≤
        ∑ v : {y : X n // y ≠ x n}, if cls v = r then (seq.P n ^ seq.T n) u.1 v.1 else 0 :=
      Finset.sum_le_sum fun v _ ↦ by
        split_ifs
        · exact submatrixCompl_pow_le_pow_aux (seq.hP n) (x n) (seq.T n) u.2 v.2
        · exact le_rfl
    have hterm (v : {y : X n // y ≠ x n}) :
        (if cls v = r then (seq.P n ^ seq.T n) u.1 v.1 else 0) ≤
        (if cls v = r then seq.pi n v.1 else 0) + maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) := by
      split_ifs
      · have h1 := (abs_sub_le_iff.mp
          (apply_sub_stationary_le_maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) u.1 v.1)).1
        linarith
      · simp [maxEntryDiff_nonneg]
    have hsum :
        (∑ v : {y : X n // y ≠ x n}, if cls v = r then (seq.P n ^ seq.T n) u.1 v.1 else 0) ≤
        (∑ v : {y : X n // y ≠ x n}, if cls v = r then seq.pi n v.1 else 0) +
          ∑ _ : {y : X n // y ≠ x n}, maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) :=
      (Finset.sum_le_sum fun v _ ↦ hterm v).trans_eq Finset.sum_add_distrib
    have hsum_max : ∑ _ : {y : X n // y ≠ x n}, maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) ≤
        (Fintype.card (X n) : ℝ) * maxEntryDiff (seq.P n) (seq.pi n) (seq.T n) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _))
        (maxEntryDiff_nonneg _ _ _)
    dsimp [piC] at hsum ⊢; linarith
  obtain ⟨u₀, hu₀⟩ := hG_ne
  let s₀ := cls u₀
  have hG_cls {u : {y : X n // y ≠ x n}} (hu : u ∈ G) : cls u = s₀ := by
    have hr1 := hG_mass hu
    have hr0 := hG_mass hu₀
    have hreq : (cls u + seq.T n) % d = (s₀ + seq.T n) % d := by
      by_contra hne_r; linarith [hpiC_pair_le (Nat.mod_lt _ hd_pos) (Nat.mod_lt _ hd_pos) hne_r]
    have hmod_int : ((cls u : ℤ) + (seq.T n : ℤ)) ≡ ((s₀ : ℤ) + (seq.T n : ℤ)) [ZMOD (d : ℤ)] :=
      by exact_mod_cast (Int.natCast_modEq_iff.mpr hreq :
        ((cls u + seq.T n : ℕ) : ℤ) ≡ ((s₀ + seq.T n : ℕ) : ℤ) [ZMOD (d : ℤ)])
    exact (Int.natCast_modEq_iff.mp (hmod_int.add_right_cancel' (seq.T n : ℤ))).eq_of_lt_of_lt
      (hcls_lt u) (hcls_lt u₀)
  have hnon_s0_lt :
      ∑ u : {y : X n // y ≠ x n}, (if cls u ≠ s₀ then seq.pi n u.1 else 0) < 1 / 4 := by
    have hle_out :
        (∑ u : {y : X n // y ≠ x n}, if cls u ≠ s₀ then seq.pi n u.1 else 0) ≤
        ∑ u ∈ Finset.univ.filter (fun u : {y : X n // y ≠ x n} ↦ u ∉ G), seq.pi n u.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hu : u ∈ G
      · simp [hu, hG_cls hu]
      · simp only [hu, not_false_eq_true, ↓reduceIte]
        split_ifs <;> [exact le_rfl; exact (seq.pi_pos n u.1).le]
    exact hle_out.trans_lt hout_lt
  have hsplit_s0 :
      piC s₀ + ∑ u : {y : X n // y ≠ x n}, (if cls u ≠ s₀ then seq.pi n u.1 else 0) =
      1 - seq.pi n (x n) := by
    dsimp [piC]; rw [← Finset.sum_add_distrib]
    have hterm (u : {y : X n // y ≠ x n}) :
        (if cls u = s₀ then seq.pi n u.1 else 0) + (if cls u ≠ s₀ then seq.pi n u.1 else 0) =
        seq.pi n u.1 := by by_cases h : cls u = s₀ <;> simp [h]
    simp_rw [hterm]
    linarith [sum_subtype_ne_add_self (x n) (seq.pi n), (seq.isProbDist_pi n).sum_eq_one]
  have hs0_gt : 11 / 16 < piC s₀ := by linarith
  have hs1_gt : 10 / 16 < piC ((s₀ + 1) % d) := by linarith [hpiC_shift (s := s₀)]
  have hne_succ : s₀ ≠ (s₀ + 1) % d := by
    have hs₀_lt : s₀ < d := hcls_lt u₀
    by_cases h1 : s₀ + 1 < d
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have : s₀ + 1 = d := by omega
      rw [this, Nat.mod_self]; omega
  linarith [hpiC_pair_le (hcls_lt u₀) (Nat.mod_lt _ hd_pos) hne_succ]

end FVTLSequence

/-- Non-vacuity witness: the uniform random walk on `Fin (n + 3)` with mixing window
$T(n) = \lfloor\sqrt{n}\rfloor + 1$ and exponent $c = 3$ satisfies all standing assumptions
**(HP 1)**–**(HP 3)** of `FVTLSequence` as well as primitivity of $[P^{(n)}]_{x_n}$ for every
choice of target states $x_n$. -/
theorem exists_fvtlSequence_nondegenerate :
    ∃ (X : ℕ → Type) (_ : ∀ n, Fintype (X n)) (_ : ∀ n, DecidableEq (X n))
      (_ : ∀ n, Nonempty (X n)) (seq : FVTLSequence X),
      ∀ (x : ∀ n, X n) (n : ℕ), (submatrixCompl (seq.P n) (x n)).IsPrimitive := by
  let X : ℕ → Type := fun n ↦ Fin (n + 3)
  let P : ∀ n, Matrix (X n) (X n) ℝ := fun n ↦ Matrix.of fun _ _ ↦ (1 : ℝ) / ((n + 3 : ℕ) : ℝ)
  let π : ∀ n, X n → ℝ := fun n _ ↦ (1 : ℝ) / ((n + 3 : ℕ) : ℝ)
  have h1 (n : ℕ) : ((n : ℝ) + 3) * (((n : ℝ) + 3)⁻¹ * ((n : ℝ) + 3)⁻¹) = ((n : ℝ) + 3)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hP : ∀ n, P n ∈ Matrix.rowStochastic ℝ (X n) := fun n ↦
    ⟨fun _ _ ↦ by dsimp [P]; positivity, by
      ext i; simpa [X, P, Matrix.mulVec,
        dotProduct] using mul_inv_cancel₀ (by positivity : (n : ℝ) + 3 ≠ 0)⟩
  have hPrimP : ∀ n, (P n).IsPrimitive := fun n ↦
    ⟨(hP n).1, 1, zero_lt_one, fun _ _ ↦ by rw [pow_one]; dsimp [P]; positivity⟩
  have hIrr : ∀ n, (P n).IsIrreducible := fun n ↦
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (P n)).mp (hPrimP n)).1
  let hUni : ∀ n, (P n).IsUnichain := fun n ↦
    (hIrr n).isUnichain ((isStochasticMatrix_iff_mem_rowStochastic (M := P n)).mpr (hP n))
  have hπ_prob : ∀ n, IsProbDist (π n) := fun n ↦
    ⟨fun _ ↦ by dsimp [π]; positivity, by
      simpa [X, π] using mul_inv_cancel₀ (by positivity : (n : ℝ) + 3 ≠ 0)⟩
  have hπ_stat : ∀ n, IsStationaryMeasure (P n) (π n) := fun n ↦ by
    ext j; simpa [X, Matrix.vecMul, dotProduct, P, π] using h1 n
  have hstat_eq : ∀ n, (hUni n).stationary = π n := fun n ↦
    ((hUni n).eq_stationary (hπ_prob n) (hπ_stat n)).symm
  have hP_pow : ∀ (n k : ℕ) (i j : X n), (P n ^ (k + 1)) i j = (1 : ℝ) / ((n + 3 : ℕ) : ℝ) := by
    intro n k
    induction k with
    | zero => intro i j; simp [P]
    | succ k ih => intro i j; rw [pow_succ, Matrix.mul_apply]; simp_rw [ih]; simpa [X, P] using h1 n
  have hmaxDiff : ∀ n, maxEntryDiff (P n) ((hUni n).stationary) (Nat.sqrt n + 1) = 0 := fun n ↦ by
    rw [hstat_eq n, maxEntryDiff]
    simp_rw [show ∀ p : X n × X n, |(P n ^ (Nat.sqrt n + 1)) p.1 p.2 - π n p.2| = 0 from
      fun p ↦ by rw [hP_pow n (Nat.sqrt n) p.1 p.2]; simp [π]]
    exact Finset.sup'_const Finset.univ_nonempty 0
  have hpiMax : ∀ n, piMax ((hUni n).stationary) = (1 : ℝ) / ((n + 3 : ℕ) : ℝ) := fun n ↦ by
    rw [hstat_eq n, piMax]; exact Finset.sup'_const Finset.univ_nonempty _
  have hpiMin : ∀ n, piMin ((hUni n).stationary) = (1 : ℝ) / ((n + 3 : ℕ) : ℝ) := fun n ↦ by
    rw [hstat_eq n, piMin]; exact Finset.inf'_const Finset.univ_nonempty _
  let seq : FVTLSequence X :=
    { P := P, hP := hP, hIrr := hIrr
      hCard := by
        rw [show (fun n ↦ (Fintype.card (X n) : ℝ)) = fun n : ℕ ↦ (n : ℝ) + 3 by ext n; simp [X]]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      c := 3, hc := by norm_num, T := fun n ↦ Nat.sqrt n + 1
      hT := tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b,
        fun a ha ↦ (Nat.le_sqrt.mpr ha).trans (Nat.le_succ _)⟩
      hp1 := by
        rw [show (fun n ↦ (Fintype.card (X n) : ℝ) ^ (3 : ℝ) *
            maxEntryDiff (P n) ((hUni n).stationary) (Nat.sqrt n + 1)) = fun _ ↦ 0 by
          ext n; rw [hmaxDiff n, mul_zero]]
        exact tendsto_const_nhds
      hp2 := by
        have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
          tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun a ha ↦ Nat.le_sqrt.mpr ha⟩
        have hbound_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((Nat.sqrt n : ℝ))⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
            (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hsqrt_top))
        refine squeeze_zero'
          (Eventually.of_forall fun n ↦ by rw [hpiMax n]; positivity) ?_ hbound_top
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [hpiMax n]
        have hs_pos_nat : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
        have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := Nat.cast_pos.mpr hs_pos_nat
        have hnum : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
          exact_mod_cast (by omega : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n)
        have hden : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sqrt_le n).trans (by omega : n ≤ n + 3)
        calc ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((n + 3 : ℕ) : ℝ))
            = ((Nat.sqrt n + 1 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) := by rw [mul_one_div]
          _ ≤ (2 * (Nat.sqrt n : ℝ)) / ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) :=
              div_le_div₀ (by positivity) hnum (mul_pos hs_pos hs_pos) hden
          _ = (2 : ℝ) * ((Nat.sqrt n : ℝ))⁻¹ := by field_simp [hs_pos.ne']
      hp3 := by
        have hrew : (fun n ↦ (Fintype.card (X n) : ℝ) ^ 2 * piMin ((hUni n).stationary)) =
            fun n : ℕ ↦ (n : ℝ) + 3 := by
          ext n
          have hn_ne : ((n + 3 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n + 3)).ne'
          rw [hpiMin n]; simp only [X, Fintype.card_fin]; push_cast; field_simp [hn_ne]
        rw [hrew]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds }
  refine ⟨X, inferInstance, inferInstance, inferInstance, seq, fun x n ↦
    ⟨fun i j ↦ ?_, 1, zero_lt_one, fun i j ↦ ?_⟩⟩
  · rw [submatrixCompl_apply]; dsimp [seq, P]; positivity
  · rw [pow_one, submatrixCompl_apply]; dsimp [seq, P]; positivity

end StandingAssumptionsAndProps

end Papers.arxiv_2101_10748
