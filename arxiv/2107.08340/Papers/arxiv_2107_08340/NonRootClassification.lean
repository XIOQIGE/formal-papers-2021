module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2107_08340.TruncatedPolySolutions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification in the Non-Root-of-Unity Regime

Formalizes Section 6 (`arXiv:2107.08340v1`, lines 2141–2258) on $q$-cycle coalgebras on
$C = (K[y]/\langle y^n\rangle)^*$ when $\mathfrak{p}_{10}^1 \ne 1$ (and symmetrically when
$\mathfrak{d}_{10}^1 \ne 1$): the vanishing and recurrence theorem for non-roots of unity,
the diagonal-type existence and sharp repaired uniqueness theorem, the explicit $n = 3$
cube-root-of-unity counterexample to the literal uniqueness bound $k < n$, the positive-composition
expansion of the recurrence, and the $(\mathfrak{p}, \mathfrak{d})$-symmetry results.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 6, lines 2141–2258):
  * `` (Theorem 6.1):
    `structCoeff_eq_zero_of_not_root_of_unity`, `structCoeff_zero_one_recurrence`,
    `structCoeff_zero_one_eq_div_of_not_root`
  * `` (Corollary 6.2):
    `diagCompCoeff`, `diagStructCoeff`, `diagCoalgHom`, `nonRootDSeq`,
    `isQCycleCoalgebra_diag_nonRoot` (existence under $0 < k < n$),
    `existsUnique_qCycleCoalgebra_of_not_root` (repaired sharp uniqueness under $0 < k < 2n - 2$),
    `cubeRootCounterexampleP`, `isCycleCoalgebra_cubeRootCounterexample`,
    `corollary_nonRoot_literal_uniqueness_false`,
    `corollary_nonRoot_literal_uniqueness_false_complex` (counterexample to literal $k < n$)
  * Remark 6.3 (`main.tex:2238-2250`):
    `posCompTuples`, `structCoeff_zero_eq_sum_prod_posCompTuples`,
    `structCoeff_zero_one_recurrence_posComp`
  * `` (Remark 6.4):
    `isQCycleCoalgebra_swap`, `structCoeff_eq_zero_of_right_not_root_of_unity`,
    `existsUnique_qCycleCoalgebra_of_right_not_root`

## Formalization Notes

* Corollary 6.2 (`main.tex:2201-2236`, `arXiv:2107.08340v1`): the hypothesis
  $\lambda_1^k \ne 1$ for $0 < k < n$ suffices for existence, but uniqueness and the global
  vanishing $\mathfrak{p}_{ij}^k = \mathfrak{d}_{ij}^k = 0$ ($j > 0$) require
  $\lambda_1^k \ne 1$ for all $0 < k < 2n - 2$. At $n = 3$ with a primitive cube root of unity
  $\omega$, `cubeRootCounterexampleP ω` gives a second distinct involutive $q$-cycle coalgebra
  with $\mathfrak{p}_{22}^1 = 1 \ne 0$. Both the counterexample and the sharp repaired theorem
  are proved below under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_08340

open scoped TensorProduct Coalgebra

/-! ### 1. Positive Compositions and Diagonal-Type Coalgebra Homomorphisms -/

section DiagonalCoalgHom

variable {K : Type*} [Field K]

/-- The finset of positive $k$-compositions $(r_1, \dots, r_k)$ of $i$ ($r_s > 0$). -/
def posCompTuples (i k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 i).filter fun u ↦ ∑ s : Fin k, u s = i

theorem posCompTuples_def (i k : ℕ) :
    posCompTuples i k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 i).filter fun u ↦ ∑ s : Fin k, u s = i := by
  rfl

@[simp] theorem mem_posCompTuples {i k : ℕ} {u : Fin k → ℕ} :
    u ∈ posCompTuples i k ↔ (∑ s : Fin k, u s = i) ∧ ∀ s : Fin k, 0 < u s := by
  simp only [posCompTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun s ↦ (h1 s).1⟩
  · rintro ⟨hsum, hpos⟩
    refine ⟨fun s ↦ ⟨hpos s, ?_⟩, hsum⟩
    exact hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)

/-- Expansion of $\mathfrak{p}_{i0}^k$ as a sum over positive $k$-compositions of $i$. -/
theorem structCoeff_zero_eq_sum_prod_posCompTuples {n : ℕ}
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 1 ≤ n) {i : ℕ} (hi : i < n) (k : ℕ) :
    structCoeff p.toLinearMap i 0 k =
      ∑ u ∈ posCompTuples i k, ∏ s : Fin k, structCoeff p.toLinearMap (u s) 0 1 := by
  rw [structCoeff_eq_sum_prod p k hi (by omega : 0 < n)]
  symm
  refine Finset.sum_bij (fun u _ ↦ (u, fun _ ↦ 0)) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hsum, hpos⟩ := mem_posCompTuples.mp hu
    exact mem_posBidegTuples.mpr ⟨hsum, by simp, fun s ↦ by dsimp; have := hpos s; omega⟩
  · intro u₁ _ u₂ _ h; exact congrArg Prod.fst h
  · intro uv huv
    obtain ⟨h1, h2, hpos⟩ := mem_posBidegTuples.mp huv
    have hv0 : ∀ s : Fin k, uv.2 s = 0 := fun s ↦
      Nat.eq_zero_of_le_zero
        (h2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s))
    refine ⟨uv.1, mem_posCompTuples.mpr ⟨h1, fun s ↦ ?_⟩,
      Prod.ext rfl (funext fun s ↦ (hv0 s).symm)⟩
    have := hpos s; rw [hv0 s] at this; omega
  · intro _ _; rfl

/-- Recursive degree-$k$ composition coefficients built from a degree-$1$ sequence $a$. -/
def diagCompCoeff (a : ℕ → K) : ℕ → ℕ → K
  | i, 0 => if i = 0 then 1 else 0
  | i, k + 1 =>
    ∑ ab ∈ Finset.antidiagonal i, (if ab.1 = 0 then 0 else a ab.1) * diagCompCoeff a ab.2 k

@[simp] theorem diagCompCoeff_zero (a : ℕ → K) (i : ℕ) :
    diagCompCoeff a i 0 = if i = 0 then 1 else 0 := by rfl

theorem diagCompCoeff_succ (a : ℕ → K) (i k : ℕ) :
    diagCompCoeff a i (k + 1) =
      ∑ ab ∈ Finset.antidiagonal i, (if ab.1 = 0 then 0 else a ab.1) * diagCompCoeff a ab.2 k := by
  rfl

@[simp] theorem diagCompCoeff_one (a : ℕ → K) (i : ℕ) :
    diagCompCoeff a i 1 = if i = 0 then 0 else a i := by
  rw [diagCompCoeff_succ, Finset.sum_eq_single (i, 0)]
  · simp
  · intro ab hab hne
    have hab' := Finset.mem_antidiagonal.mp hab
    have h2 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
    simp [h2]
  · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (add_zero i)) hm

theorem diagCompCoeff_eq_zero_of_lt (a : ℕ → K) :
    ∀ {i k : ℕ}, i < k → diagCompCoeff a i k = 0
  | _, 0, h => by omega
  | i, k + 1, h => by
    rw [diagCompCoeff_succ]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 = 0
    · simp [h1]
    · rw [diagCompCoeff_eq_zero_of_lt a (by omega : ab.2 < k), mul_zero]

theorem diagCompCoeff_diag (a : ℕ → K) : ∀ i : ℕ, diagCompCoeff a i i = a 1 ^ i
  | 0 => by simp
  | i + 1 => by
    rw [diagCompCoeff_succ, Finset.sum_eq_single (1, i)]
    · simp [diagCompCoeff_diag a i, pow_succ']
    · intro ab hab hne
      have hab' := Finset.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 = 0
      · simp [h1]
      · have hne1 : ab.1 ≠ 1 := fun h ↦ hne (Prod.ext h (by omega))
        rw [diagCompCoeff_eq_zero_of_lt a (by omega : ab.2 < i), mul_zero]
    · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm

theorem diagCompCoeff_add (a : ℕ → K) (l : ℕ) :
    ∀ (i h : ℕ), diagCompCoeff a i (l + h) =
      ∑ ab ∈ Finset.antidiagonal i, diagCompCoeff a ab.1 l * diagCompCoeff a ab.2 h := by
  induction l with
  | zero =>
    intro i h
    rw [zero_add, Finset.sum_eq_single (0, i)]
    · simp
    · intro ab hab hne
      have hab' := Finset.mem_antidiagonal.mp hab
      have h1 : ab.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [h1]
    · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (zero_add i)) hm
  | succ l ih =>
    intro i h
    rw [show l + 1 + h = (l + h) + 1 by omega, diagCompCoeff_succ]
    simp_rw [ih _ h, Finset.mul_sum]
    have hsplit : ∀ r, diagCompCoeff a r (l + 1) * diagCompCoeff a (i - r) h =
        ∑ uv ∈ Finset.antidiagonal r,
          (if uv.1 = 0 then 0 else a uv.1) * diagCompCoeff a uv.2 l *
            diagCompCoeff a (i - r) h := fun r ↦ by
      rw [diagCompCoeff_succ, Finset.sum_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v ↦ diagCompCoeff a u (l + 1) * diagCompCoeff a v h)]
    simp_rw [hsplit]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.1.1 + x.2.1, (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_range] at hx ⊢
      exact ⟨by omega, trivial⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨_, h1, h2⟩
      exact Sigma.ext (Prod.ext h1 (by omega)) (heq_of_eq (Prod.ext h2 (by omega)))
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hy
      refine ⟨⟨(y.2.1, i - y.2.1), (y.2.2, i - y.1)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
        exact ⟨by omega, by omega⟩
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      rw [show i - (x.1.1 + x.2.1) = x.2.2 by omega, mul_assoc]

private lemma diagCompCoeff_congr_of_le {a b : ℕ → K} :
    ∀ {k i m : ℕ}, 1 ≤ k → i + 1 ≤ k + m → (∀ r, 1 ≤ r → r ≤ m → a r = b r) →
      diagCompCoeff a i k = diagCompCoeff b i k
  | 0, _, _, hk, _, _ => by omega
  | 1, i, m, _, hm, hab => by
    simp only [diagCompCoeff_one]
    split_ifs with h0
    · rfl
    · exact hab i (by omega) (by omega)
  | k + 2, i, m, _, hm, hab => by
    rw [diagCompCoeff_succ, diagCompCoeff_succ]
    refine Finset.sum_congr rfl fun ab hmem ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hmem
    by_cases h1 : ab.1 = 0
    · simp [h1]
    · by_cases h2 : ab.2 < k + 1
      · rw [diagCompCoeff_eq_zero_of_lt a h2, diagCompCoeff_eq_zero_of_lt b h2, mul_zero, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        rw [hab ab.1 (by omega) (by omega)]
        congr 1
        exact diagCompCoeff_congr_of_le (by omega : 1 ≤ k + 1) (by omega) hab

theorem diagCompCoeff_congr_of_ge_two {a b : ℕ → K} {i k : ℕ} (hk : 2 ≤ k)
    (hab : ∀ r, 1 ≤ r → r < i → a r = b r) :
    diagCompCoeff a i k = diagCompCoeff b i k := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [diagCompCoeff_eq_zero_of_lt a (by omega), diagCompCoeff_eq_zero_of_lt b (by omega)]
  · exact diagCompCoeff_congr_of_le (by omega) (by omega : i + 1 ≤ k + (i - 1))
      fun r hr1 hr2 ↦ hab r hr1 (by omega)

/-- Structure-constant table of a diagonal-type map ($\mathfrak{p}_{ij}^k = 0$ for $j > 0$). -/
def diagStructCoeff (a : ℕ → K) (i j k : ℕ) : K :=
  if j = 0 then diagCompCoeff a i k else 0

theorem diagStructCoeff_def (a : ℕ → K) (i j k : ℕ) :
    diagStructCoeff a i j k = if j = 0 then diagCompCoeff a i k else 0 := by rfl

@[simp] theorem diagStructCoeff_zero_right (a : ℕ → K) (i k : ℕ) :
    diagStructCoeff a i 0 k = diagCompCoeff a i k := by simp [diagStructCoeff]

theorem diagStructCoeff_of_pos_right (a : ℕ → K) {i j k : ℕ} (hj : 0 < j) :
    diagStructCoeff a i j k = 0 := by simp [diagStructCoeff, Nat.ne_of_gt hj]

/-- Diagonal-type coalgebra homomorphism on `TruncPolyDual K n` determined by $a_i = p_{i0}^1$. -/
noncomputable def diagCoalgHom (n : ℕ) (a : ℕ → K) :
    TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n :=
  coalgHomOfStructCoeff n (diagStructCoeff a)
    (fun i _ j _ ↦ by
      simp only [diagStructCoeff, diagCompCoeff_zero]
      split_ifs <;> first | rfl | omega)
    (fun i hi j _ l _ h _ ↦ by
      by_cases hj0 : j = 0
      · subst hj0
        simp only [diagStructCoeff_zero_right, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        rw [← diagCompCoeff_add a l i h]
        split_ifs with hlh
        · rfl
        · exact (diagCompCoeff_eq_zero_of_lt a (by omega)).symm
      · rw [diagStructCoeff_of_pos_right a (by omega : 0 < j), ite_self]
        symm
        refine Finset.sum_eq_zero fun ab _ ↦ Finset.sum_eq_zero fun cd hcd ↦ ?_
        have hcd' := Finset.mem_antidiagonal.mp hcd
        by_cases hc : cd.1 = 0
        · rw [diagStructCoeff_of_pos_right a (by omega : 0 < cd.2), mul_zero]
        · rw [diagStructCoeff_of_pos_right a (by omega : 0 < cd.1), zero_mul])

theorem structCoeff_diagCoalgHom (n : ℕ) (a : ℕ → K) {i j k : ℕ}
    (hi : i < n) (hj : j < n) (hk : k < n) :
    structCoeff (diagCoalgHom n a).toLinearMap i j k = diagStructCoeff a i j k :=
  structCoeff_coalgHomOfStructCoeff n (diagStructCoeff a) _ _ hi hj hk

theorem structCoeff_diagCoalgHom_zero (n : ℕ) (a : ℕ → K) (hn : 1 ≤ n) {i k : ℕ}
    (hi : i < n) (hk : k < n) :
    structCoeff (diagCoalgHom n a).toLinearMap i 0 k = diagCompCoeff a i k := by
  rw [structCoeff_diagCoalgHom n a hi (by omega) hk, diagStructCoeff_zero_right]

theorem structCoeff_diagCoalgHom_pos (n : ℕ) (a : ℕ → K) {i j k : ℕ} (hj : 0 < j) :
    structCoeff (diagCoalgHom n a).toLinearMap i j k = 0 := by
  by_cases hi : i < n
  · by_cases hjn : j < n
    · by_cases hk : k < n
      · rw [structCoeff_diagCoalgHom n a hi hjn hk, diagStructCoeff_of_pos_right a hj]
      · exact structCoeff_of_ge _ (by omega)
    · exact structCoeff_of_right_ge _ (by omega)
  · exact structCoeff_of_left_ge _ (by omega)

/-- Any coalgebra hom on `TruncPolyDual K n` with $p_{00}^1 = 0$ satisfies
$p_{i0}^k = \mathrm{diagCompCoeff}(p_{\cdot, 0}^1, i, k)$ for all $i < n$. -/
theorem structCoeff_zero_eq_diagCompCoeff {n : ℕ}
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 1 ≤ n) (h00 : structCoeff p.toLinearMap 0 0 1 = 0) :
    ∀ k {i : ℕ}, i < n →
      structCoeff p.toLinearMap i 0 k = diagCompCoeff (fun r ↦ structCoeff p.toLinearMap r 0 1) i k
  | 0, i, hi => by rw [structCoeff_zero_eq p hi (by omega), diagCompCoeff_zero, add_zero]
  | k + 1, i, hi => by
    rw [show k + 1 = 1 + k by omega, structCoeff_add_eq p hi (by omega : 0 < n) 1 k]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rw [show 1 + k = k + 1 by omega, diagCompCoeff_succ]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    rw [structCoeff_zero_eq_diagCompCoeff p hn h00 k (by omega : ab.2 < n)]
    by_cases h1 : ab.1 = 0
    · rw [h1, h00]; simp
    · simp [h1]

/-- Recursive degree-$1$ coefficients $\mathfrak{d}_{i0}^1$ determined by $\lambda$ and $\mu$. -/
def nonRootDSeq (lam : ℕ → K) (μ : K) : ℕ → K
  | 0 => 0
  | 1 => μ
  | i + 2 =>
    let dPrev : ℕ → K := fun r ↦ if _ : r < i + 2 then nonRootDSeq lam μ r else 0
    ((∑ h ∈ Finset.Ico 1 (i + 2), diagCompCoeff lam (i + 2) h * dPrev h) -
      (∑ h ∈ Finset.Icc 2 (i + 2), diagCompCoeff dPrev (i + 2) h * lam h)) /
      (lam 1 - lam 1 ^ (i + 2))

@[simp] theorem nonRootDSeq_zero (lam : ℕ → K) (μ : K) : nonRootDSeq lam μ 0 = 0 := by
  rw [nonRootDSeq]

@[simp] theorem nonRootDSeq_one (lam : ℕ → K) (μ : K) : nonRootDSeq lam μ 1 = μ := by
  rw [nonRootDSeq]

theorem nonRootDSeq_succ_succ (lam : ℕ → K) (μ : K) (i : ℕ) :
    nonRootDSeq lam μ (i + 2) =
      ((∑ h ∈ Finset.Ico 1 (i + 2), diagCompCoeff lam (i + 2) h * nonRootDSeq lam μ h) -
        (∑ h ∈ Finset.Icc 2 (i + 2),
          diagCompCoeff (nonRootDSeq lam μ) (i + 2) h * lam h)) /
        (lam 1 - lam 1 ^ (i + 2)) := by
  rw [nonRootDSeq]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hlt : h < i + 2 := (Finset.mem_Ico.mp hh).2
    simp [hlt]
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hge : 2 ≤ h := (Finset.mem_Icc.mp hh).1
    refine congrArg (· * lam h)
      (diagCompCoeff_congr_of_ge_two hge fun r _ hr ↦ by simp [hr])

private lemma sub_pow_ne_zero {a : K} {i : ℕ} (ha : a ≠ 0) (hi : 2 ≤ i)
    (hpow : a ^ (i - 1) ≠ 1) : a - a ^ i ≠ 0 := by
  have hfac : a - a ^ i = a * (1 - a ^ (i - 1)) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
  rw [hfac]
  exact mul_ne_zero ha (sub_ne_zero.mpr hpow.symm)

theorem nonRootDSeq_mul_sub (lam : ℕ → K) (μ : K) {i : ℕ} (hi : 2 ≤ i)
    (hlam1 : lam 1 ≠ 0) (hpow : lam 1 ^ (i - 1) ≠ 1) :
    nonRootDSeq lam μ i * (lam 1 - lam 1 ^ i) =
      (∑ h ∈ Finset.Ico 1 i, diagCompCoeff lam i h * nonRootDSeq lam μ h) -
        (∑ h ∈ Finset.Icc 2 i, diagCompCoeff (nonRootDSeq lam μ) i h * lam h) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [nonRootDSeq_succ_succ, div_mul_cancel₀ _ (sub_pow_ne_zero hlam1 (by omega) hpow)]

end DiagonalCoalgHom

/-! ### 2. Vanishing and Recurrence in the Non-Root-of-Unity Regime -/

section NonRootTheorem

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

private lemma structCoeff_eq_zero_of_ne_one_of_ih
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n) (hm : structCoeff m.toLinearMap 1 0 1 ≠ 0)
    {r i j : ℕ} (hij : i + j = r) (hi0 : 0 < i) (hj0 : 0 < j)
    (hi : i < n) (hj : j < n)
    (ih : ∀ a b, 0 < a → 0 < b → a + b < r → ∀ k, structCoeff m.toLinearMap a b k = 0)
    {k : ℕ} (hk : k ≠ 1) : structCoeff m.toLinearMap i j k = 0 := by
  cases k with
  | zero =>
    rw [structCoeff_zero_eq_of_pos m (by omega), ite_eq_right_iff.mpr fun h ↦ by omega]
  | succ k' =>
    have hk' : 1 ≤ k' := by omega
    rw [show k' + 1 = 1 + k' by omega, structCoeff_add_eq m hi hj 1 k']
    refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd hcd ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    have hcd' := Finset.mem_antidiagonal.mp hcd
    by_cases ha1 : ab.1 < 1
    · rw [structCoeff_eq_zero_of_lt m hn hm ha1, zero_mul]
    · by_cases ha2 : ab.2 < k'
      · rw [structCoeff_eq_zero_of_lt m hn hm ha2, mul_zero]
      · by_cases hc1 : 0 < cd.1
        · rw [ih ab.1 cd.1 (by omega) hc1 (by omega) 1, zero_mul]
        · rw [ih ab.2 cd.2 (by omega) (by omega) (by omega) k', mul_zero]

private lemma Ico_succ_right_eq_Icc (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x; simp

private lemma structCoeff_left_eq_zero_of_not_root
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {s : ℕ}
    (hroot : ∀ r, 0 < r → r < s → structCoeff p.toLinearMap 1 0 1 ^ r ≠ 1) :
    ∀ r ≤ s, ∀ i j, i + j = r → 0 < i → 0 < j → ∀ k, structCoeff p.toLinearMap i j k = 0 := by
  have hreg := (isQCycleCoalgebra_iff p d).mp hq |>.1
  have hp1 : structCoeff p.toLinearMap 1 0 1 ≠ 0 :=
    ((isRegularQMagmaCoalgebra_iff_structCoeff p d hn).mp hreg).1
  have h1 := ((isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq).1
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrs i j hij hi0 hj0
    by_cases hin : i < n
    · by_cases hjn : j < n
      · have hne1 : ∀ k, k ≠ 1 → structCoeff p.toLinearMap i j k = 0 := fun k hk ↦
          structCoeff_eq_zero_of_ne_one_of_ih p hn hp1 hij hi0 hj0 hin hjn
            (fun a b ha hb hab ↦ ih (a + b) hab (by omega) a b rfl ha hb) hk
        have hkey : structCoeff p.toLinearMap i j 1 * structCoeff p.toLinearMap 1 0 1 =
            structCoeff p.toLinearMap i 0 i * structCoeff p.toLinearMap j 0 j *
              structCoeff p.toLinearMap i j 1 := by
          have heq := h1 i hin j hjn 0 (by omega)
          rw [ternarySumLHS_def, ternarySumRHS_def] at heq
          have hlhs : (∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.range (i + 1),
              ∑ l ∈ Finset.range (0 + 1),
                structCoeff p.toLinearMap i ab.1 h * structCoeff d.toLinearMap 0 ab.2 l *
                  structCoeff p.toLinearMap h l 1) =
              structCoeff p.toLinearMap i j 1 * structCoeff p.toLinearMap 1 0 1 := by
            rw [Finset.sum_eq_single (j, 0)]
            · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
                structCoeff_zero_eq_of_pos d (by omega), add_zero, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single 1]
              · intro h _ hh1; rw [hne1 h hh1, zero_mul]
              · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
            · intro ab hab hne
              have hab' := Finset.mem_antidiagonal.mp hab
              have hb : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
              refine Finset.sum_eq_zero fun h _ ↦ ?_
              rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
                structCoeff_zero_eq d (by omega) (by omega),
                ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, zero_mul]
            · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (add_zero j)) hm
          have hrhs : (∑ cd ∈ Finset.antidiagonal 0, ∑ h ∈ Finset.range (i + 1),
              ∑ l ∈ Finset.range (j + 1),
                structCoeff p.toLinearMap i cd.1 h * structCoeff p.toLinearMap j cd.2 l *
                  structCoeff p.toLinearMap h l 1) =
              structCoeff p.toLinearMap i 0 i * structCoeff p.toLinearMap j 0 j *
                structCoeff p.toLinearMap i j 1 := by
            simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · intro l hl hlj
                have hlt : l < j := by simp only [Finset.mem_range] at hl; omega
                by_cases hl0 : l = 0
                · subst hl0
                  rw [structCoeff_zero_eq_of_pos p (by omega),
                    ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, zero_mul]
                · rw [ih (i + l) (by omega) (by omega) i l rfl hi0 (by omega) 1, mul_zero]
              · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hm
            · intro h hh hhi
              have hlt : h < i := by simp only [Finset.mem_range] at hh; omega
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              have hle : l ≤ j := by simp only [Finset.mem_range] at hl; omega
              by_cases hh0 : h = 0
              · subst hh0
                rw [structCoeff_zero_eq_of_pos p (by omega),
                  ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul, zero_mul]
              · by_cases hl0 : l = 0
                · subst hl0
                  rw [structCoeff_zero_eq_of_pos p (by omega),
                    ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, zero_mul]
                · rw [ih (h + l) (by omega) (by omega) h l rfl (by omega) (by omega) 1, mul_zero]
            · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hm
          rw [hlhs, hrhs] at heq; exact heq
        have h10 : structCoeff p.toLinearMap i j 1 = 0 := by
          rw [structCoeff_diag_zero p hin, structCoeff_diag_zero p hjn, ← pow_add] at hkey
          have hfac : structCoeff p.toLinearMap i j 1 *
              (structCoeff p.toLinearMap 1 0 1 -
                structCoeff p.toLinearMap 1 0 1 ^ (i + j)) = 0 := by
            linear_combination hkey
          have hnz : structCoeff p.toLinearMap 1 0 1 -
              structCoeff p.toLinearMap 1 0 1 ^ (i + j) ≠ 0 :=
            sub_pow_ne_zero hp1 (by omega) (hroot (i + j - 1) (by omega) (by omega))
          exact (mul_eq_zero.mp hfac).resolve_right hnz
        intro k
        by_cases hk : k = 1
        · subst hk; exact h10
        · exact hne1 k hk
      · intro k; exact structCoeff_of_right_ge _ (by omega)
    · intro k; exact structCoeff_of_left_ge _ (by omega)

private lemma structCoeff_right_eq_zero_of_not_root
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {s : ℕ}
    (hroot : ∀ r, 0 < r → r < s → structCoeff p.toLinearMap 1 0 1 ^ r ≠ 1) :
    ∀ r ≤ s, ∀ i j, i + j = r → 0 < i → 0 < j → ∀ k, structCoeff d.toLinearMap i j k = 0 := by
  have hreg := (isQCycleCoalgebra_iff p d).mp hq |>.1
  obtain ⟨hp1, hd1⟩ := (isRegularQMagmaCoalgebra_iff_structCoeff p d hn).mp hreg
  have h2 := ((isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq).2.1
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrs i k hik hi0 hk0
    by_cases hin : i < n
    · by_cases hkn : k < n
      · have hne1 : ∀ l, l ≠ 1 → structCoeff d.toLinearMap i k l = 0 := fun l hl ↦
          structCoeff_eq_zero_of_ne_one_of_ih d hn hd1 hik hi0 hk0 hin hkn
            (fun a b ha hb hab ↦ ih (a + b) hab (by omega) a b rfl ha hb) hl
        have hkey : structCoeff p.toLinearMap i 0 i * structCoeff p.toLinearMap k 0 k *
              structCoeff d.toLinearMap i k 1 =
            structCoeff d.toLinearMap i k 1 * structCoeff p.toLinearMap 1 0 1 := by
          have heq := h2 i hin 0 (by omega) k hkn
          rw [ternarySumLHS_def, ternarySumRHS_def] at heq
          have hlhs : (∑ ab ∈ Finset.antidiagonal 0, ∑ h ∈ Finset.range (i + 1),
              ∑ l ∈ Finset.range (k + 1),
                structCoeff p.toLinearMap i ab.1 h * structCoeff p.toLinearMap k ab.2 l *
                  structCoeff d.toLinearMap h l 1) =
              structCoeff p.toLinearMap i 0 i * structCoeff p.toLinearMap k 0 k *
                structCoeff d.toLinearMap i k 1 := by
            simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single k]
              · intro l hl hlk
                have hlt : l < k := by simp only [Finset.mem_range] at hl; omega
                by_cases hl0 : l = 0
                · subst hl0
                  rw [structCoeff_zero_eq_of_pos p (by omega),
                    ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, zero_mul]
                · rw [ih (i + l) (by omega) (by omega) i l rfl hi0 (by omega) 1, mul_zero]
              · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hm
            · intro h hh hhi
              have hlt : h < i := by simp only [Finset.mem_range] at hh; omega
              refine Finset.sum_eq_zero fun l hl ↦ ?_
              have hle : l ≤ k := by simp only [Finset.mem_range] at hl; omega
              by_cases hh0 : h = 0
              · subst hh0
                rw [structCoeff_zero_eq_of_pos p (by omega),
                  ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul, zero_mul]
              · by_cases hl0 : l = 0
                · subst hl0
                  rw [structCoeff_zero_eq_of_pos p (by omega),
                    ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, zero_mul]
                · rw [ih (h + l) (by omega) (by omega) h l rfl (by omega) (by omega) 1, mul_zero]
            · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hm
          have hrhs : (∑ cd ∈ Finset.antidiagonal k, ∑ h ∈ Finset.range (i + 1),
              ∑ l ∈ Finset.range (0 + 1),
                structCoeff d.toLinearMap i cd.1 h * structCoeff d.toLinearMap 0 cd.2 l *
                  structCoeff p.toLinearMap h l 1) =
              structCoeff d.toLinearMap i k 1 * structCoeff p.toLinearMap 1 0 1 := by
            rw [Finset.sum_eq_single (k, 0)]
            · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
                structCoeff_zero_eq_of_pos d (by omega), add_zero, ↓reduceIte, mul_one]
              rw [Finset.sum_eq_single 1]
              · intro h _ hh1; rw [hne1 h hh1, zero_mul]
              · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
            · intro cd hcd hne
              have hcd' := Finset.mem_antidiagonal.mp hcd
              have hd0 : cd.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
              refine Finset.sum_eq_zero fun h _ ↦ ?_
              rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
                structCoeff_zero_eq d (by omega) (by omega),
                ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, zero_mul]
            · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hm
          rw [hlhs, hrhs] at heq; exact heq
        have h10 : structCoeff d.toLinearMap i k 1 = 0 := by
          rw [structCoeff_diag_zero p hin, structCoeff_diag_zero p hkn, ← pow_add] at hkey
          have hfac : structCoeff d.toLinearMap i k 1 *
              (structCoeff p.toLinearMap 1 0 1 -
                structCoeff p.toLinearMap 1 0 1 ^ (i + k)) = 0 := by
            linear_combination -hkey
          have hnz : structCoeff p.toLinearMap 1 0 1 -
              structCoeff p.toLinearMap 1 0 1 ^ (i + k) ≠ 0 :=
            sub_pow_ne_zero hp1 (by omega) (hroot (i + k - 1) (by omega) (by omega))
          exact (mul_eq_zero.mp hfac).resolve_right hnz
        intro l
        by_cases hl : l = 1
        · subst hl; exact h10
        · exact hne1 l hl
      · intro l; exact structCoeff_of_right_ge _ (by omega)
    · intro l; exact structCoeff_of_left_ge _ (by omega)

/-- Vanishing of off-diagonal structure constants $\mathfrak{p}_{ij}^k = \mathfrak{d}_{ij}^k = 0$
for $i, j > 0$ with $i + j \le s$ whenever $(\mathfrak{p}_{10}^1)^r \ne 1$ for $0 < r < s$. -/
theorem structCoeff_eq_zero_of_not_root_of_unity
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {s : ℕ}
    (hroot : ∀ r, 0 < r → r < s → structCoeff p.toLinearMap 1 0 1 ^ r ≠ 1)
    {i j : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hij : i + j ≤ s) (k : ℕ) :
    structCoeff p.toLinearMap i j k = 0 ∧ structCoeff d.toLinearMap i j k = 0 :=
  ⟨structCoeff_left_eq_zero_of_not_root hn hq hroot (i + j) hij i j rfl hi0 hj0 k,
   structCoeff_right_eq_zero_of_not_root hn hq hroot (i + j) hij i j rfl hi0 hj0 k⟩

/-- Sum identity $\sum_{h=1}^i \mathfrak{p}_{i0}^h \mathfrak{d}_{h0}^1 =
\sum_{h=1}^i \mathfrak{d}_{i0}^h \mathfrak{p}_{h0}^1$ for any $q$-cycle coalgebra and $i < n$. -/
theorem sum_structCoeff_zero_mul_eq
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {i : ℕ} (hi : i < n) :
    ∑ h ∈ Finset.Icc 1 i, structCoeff p.toLinearMap i 0 h * structCoeff d.toLinearMap h 0 1 =
      ∑ h ∈ Finset.Icc 1 i, structCoeff d.toLinearMap i 0 h * structCoeff p.toLinearMap h 0 1 := by
  have hreg := (isQCycleCoalgebra_iff p d).mp hq |>.1
  have h2 := ((isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq).2.1
    i hi 0 (by omega) 0 (by omega)
  rw [ternarySumLHS_def, ternarySumRHS_def] at h2
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.zero_add, Finset.range_one,
    structCoeff_zero_eq_of_pos p (by omega), structCoeff_zero_eq_of_pos d (by omega),
    ↓reduceIte, mul_one] at h2
  have hrange : ∀ (f : ℕ → K), f 0 = 0 →
      ∑ h ∈ Finset.range (i + 1), f h = ∑ h ∈ Finset.Icc 1 i, f h := fun f hf0 ↦ by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive f (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le i)),
      Ico_succ_right_eq_Icc 1 i]
    simp [hf0]
  rw [hrange _ (by rw [structCoeff_eq_zero_of_lt_right hn hreg Nat.zero_lt_one, mul_zero]),
    hrange _ (by rw [structCoeff_eq_zero_of_lt_left hn hreg Nat.zero_lt_one, mul_zero])] at h2
  exact h2

/-- Recurrence identity for $\mathfrak{d}_{i0}^1(\mathfrak{p}_{10}^1 - \mathfrak{p}_{i0}^i)$
for $1 < i < n$. -/
theorem structCoeff_zero_one_recurrence
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {i : ℕ} (hi1 : 1 < i) (hin : i < n) :
    structCoeff d.toLinearMap i 0 1 *
        (structCoeff p.toLinearMap 1 0 1 - structCoeff p.toLinearMap i 0 i) =
      (∑ h ∈ Finset.Ico 1 i, structCoeff p.toLinearMap i 0 h * structCoeff d.toLinearMap h 0 1) -
      (∑ h ∈ Finset.Icc 2 i,
        structCoeff d.toLinearMap i 0 h * structCoeff p.toLinearMap h 0 1) := by
  have hsum := sum_structCoeff_zero_mul_eq hn hq hin
  have hl : ∑ h ∈ Finset.Icc 1 i,
        structCoeff p.toLinearMap i 0 h * structCoeff d.toLinearMap h 0 1 =
      (∑ h ∈ Finset.Ico 1 i, structCoeff p.toLinearMap i 0 h * structCoeff d.toLinearMap h 0 1) +
        structCoeff p.toLinearMap i 0 i * structCoeff d.toLinearMap i 0 1 := by
    rw [← Ico_succ_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ i)]
  have hr : ∑ h ∈ Finset.Icc 1 i,
        structCoeff d.toLinearMap i 0 h * structCoeff p.toLinearMap h 0 1 =
      structCoeff d.toLinearMap i 0 1 * structCoeff p.toLinearMap 1 0 1 +
        ∑ h ∈ Finset.Icc 2 i,
          structCoeff d.toLinearMap i 0 h * structCoeff p.toLinearMap h 0 1 := by
    rw [← Ico_succ_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < i + 1),
      Ico_succ_right_eq_Icc]
  rw [hl, hr] at hsum
  linear_combination -hsum

/-- Explicit recursive formula for $\mathfrak{d}_{i0}^1$ when $(\mathfrak{p}_{10}^1)^r \ne 1$ for
all $0 < r < s$ and $1 < i \le s$, $i < n$. -/
theorem structCoeff_zero_one_eq_div_of_not_root
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {s : ℕ}
    (hroot : ∀ r, 0 < r → r < s → structCoeff p.toLinearMap 1 0 1 ^ r ≠ 1)
    {i : ℕ} (hi1 : 1 < i) (his : i ≤ s) (hin : i < n) :
    structCoeff p.toLinearMap 1 0 1 - structCoeff p.toLinearMap i 0 i ≠ 0 ∧
      structCoeff d.toLinearMap i 0 1 =
        ((∑ h ∈ Finset.Ico 1 i,
            structCoeff p.toLinearMap i 0 h * structCoeff d.toLinearMap h 0 1) -
          (∑ h ∈ Finset.Icc 2 i,
            structCoeff d.toLinearMap i 0 h * structCoeff p.toLinearMap h 0 1)) /
          (structCoeff p.toLinearMap 1 0 1 - structCoeff p.toLinearMap i 0 i) := by
  have hp1 : structCoeff p.toLinearMap 1 0 1 ≠ 0 :=
    ((isRegularQMagmaCoalgebra_iff_structCoeff p d hn).mp ((isQCycleCoalgebra_iff p d).mp hq).1).1
  have hnz : structCoeff p.toLinearMap 1 0 1 - structCoeff p.toLinearMap i 0 i ≠ 0 := by
    rw [structCoeff_diag_zero p hin]
    exact sub_pow_ne_zero hp1 (by omega) (hroot (i - 1) (by omega) (by omega))
  exact ⟨hnz, eq_div_iff hnz |>.mpr (structCoeff_zero_one_recurrence hn hq hi1 hin)⟩

/-- Positive-composition form of the recurrence for
$\mathfrak{d}_{r0}^1(\mathfrak{p}_{10}^1 - \mathfrak{p}_{r0}^r)$. -/
theorem structCoeff_zero_one_recurrence_posComp
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {r : ℕ} (hr1 : 1 < r) (hrn : r < n) :
    structCoeff d.toLinearMap r 0 1 *
        (structCoeff p.toLinearMap 1 0 1 - structCoeff p.toLinearMap r 0 r) =
      (∑ l ∈ Finset.Ico 1 r,
        (∑ u ∈ posCompTuples r l, ∏ s : Fin l, structCoeff p.toLinearMap (u s) 0 1) *
          structCoeff d.toLinearMap l 0 1) -
      (∑ l ∈ Finset.Icc 2 r,
        (∑ u ∈ posCompTuples r l, ∏ s : Fin l, structCoeff d.toLinearMap (u s) 0 1) *
          structCoeff p.toLinearMap l 0 1) := by
  rw [structCoeff_zero_one_recurrence hn hq hr1 hrn]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [structCoeff_zero_eq_sum_prod_posCompTuples p (by omega) hrn l]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [structCoeff_zero_eq_sum_prod_posCompTuples d (by omega) hrn l]

end NonRootTheorem

/-! ### 3. Diagonal-Type Existence, Repaired Uniqueness, and Counterexample -/

section NonRootCorollary

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private lemma ternarySumLHS_diag_eq {a b c : ℕ → K} {i j k : ℕ} (hi : i < n) (hj : j < n)
    (hk : k < n) (hn : 2 ≤ n) :
    ternarySumLHS (structCoeff (diagCoalgHom n a).toLinearMap)
        (structCoeff (diagCoalgHom n b).toLinearMap)
        (structCoeff (diagCoalgHom n c).toLinearMap) i j k 1 =
      if j = 0 ∧ k = 0 then
        ∑ h ∈ Finset.Icc 1 i, diagCompCoeff a i h * c h
      else 0 := by
  rw [ternarySumLHS_def]
  split_ifs with hjk
  · rcases hjk with ⟨rfl, rfl⟩
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.zero_add, Finset.range_one]
    rw [structCoeff_diagCoalgHom_zero n b (by omega) (by omega) (by omega), diagCompCoeff_zero]
    simp only [↓reduceIte, mul_one]
    have h0 : structCoeff (diagCoalgHom n a).toLinearMap i 0 0 *
        structCoeff (diagCoalgHom n c).toLinearMap 0 0 1 = 0 := by
      rw [structCoeff_diagCoalgHom_zero n c (by omega) (by omega) (by omega), diagCompCoeff_one]
      simp
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le i)),
      Ico_succ_right_eq_Icc 1 i]
    simp only [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, h0, zero_add]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hh' := Finset.mem_Icc.mp hh
    rw [structCoeff_diagCoalgHom_zero n a (by omega) hi (by omega),
      structCoeff_diagCoalgHom_zero n c (by omega) (by omega) (by omega), diagCompCoeff_one]
    simp [Nat.ne_of_gt hh'.1]
  · refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun h _ ↦
      Finset.sum_eq_zero fun l _ ↦ ?_
    have hab' := Finset.mem_antidiagonal.mp hab
    by_cases ha : 0 < ab.1
    · rw [structCoeff_diagCoalgHom_pos n a ha, zero_mul, zero_mul]
    · by_cases hb : 0 < ab.2
      · rw [structCoeff_diagCoalgHom_pos n b hb, mul_zero, zero_mul]
      · by_cases hl : 0 < l
        · rw [structCoeff_diagCoalgHom_pos n c hl, mul_zero]
        · have hl0 : l = 0 := by omega
          have hb0 : ab.2 = 0 := by omega
          have hk0 : k ≠ 0 := fun h0 ↦ hjk ⟨by omega, h0⟩
          subst hl0
          rw [hb0, structCoeff_diagCoalgHom_zero n b (by omega) hk (by omega), diagCompCoeff_zero,
            ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk0, mul_zero, zero_mul]

/-- Existence of the diagonal-type $q$-cycle coalgebra under $\lambda_1^k \ne 1$ for $0 < k < n$,
together with its explicit structure-constant formulas and the involutivity criterion
$\mathfrak{d} = \mathfrak{p} \iff \lambda_1 = \mu$. -/
theorem isQCycleCoalgebra_diag_nonRoot (hn : 2 ≤ n) (lam : ℕ → K) (μ : K)
    (hlam1 : lam 1 ≠ 0) (hμ : μ ≠ 0) (hroot : ∀ k, 0 < k → k < n → lam 1 ^ k ≠ 1) :
    let p := diagCoalgHom n lam
    let d := diagCoalgHom n (nonRootDSeq lam μ)
    IsQCycleCoalgebra p d ∧
    (∀ i, 1 ≤ i → i < n → structCoeff p.toLinearMap i 0 1 = lam i) ∧
    structCoeff d.toLinearMap 1 0 1 = μ ∧
    (∀ i j k, 0 < j → structCoeff p.toLinearMap i j k = 0 ∧ structCoeff d.toLinearMap i j k = 0) ∧
    (∀ i < n, ∀ k, structCoeff p.toLinearMap i 0 k =
      ∑ u ∈ posCompTuples i k, ∏ s : Fin k, structCoeff p.toLinearMap (u s) 0 1) ∧
    (∀ i, 1 < i → i < n →
      structCoeff d.toLinearMap i 0 1 *
          (structCoeff p.toLinearMap 1 0 1 - structCoeff p.toLinearMap i 0 i) =
        (∑ h ∈ Finset.Ico 1 i, structCoeff p.toLinearMap i 0 h * structCoeff d.toLinearMap h 0 1) -
        (∑ h ∈ Finset.Icc 2 i, structCoeff d.toLinearMap i 0 h * structCoeff p.toLinearMap h 0 1)) ∧
    (∀ i < n, ∀ k, structCoeff d.toLinearMap i 0 k =
      ∑ u ∈ posCompTuples i k, ∏ s : Fin k, structCoeff d.toLinearMap (u s) 0 1) ∧
    (d = p ↔ lam 1 = μ) := by
  intro p d
  have hp_i0 : ∀ i, 1 ≤ i → i < n → structCoeff p.toLinearMap i 0 1 = lam i := fun i hi1 hin ↦ by
    rw [structCoeff_diagCoalgHom_zero n lam (by omega) hin (by omega), diagCompCoeff_one]
    simp [Nat.ne_of_gt hi1]
  have hd_10 : structCoeff d.toLinearMap 1 0 1 = μ := by
    rw [structCoeff_diagCoalgHom_zero n (nonRootDSeq lam μ) (by omega) (by omega) (by omega),
      diagCompCoeff_one]
    simp
  have hreg : IsRegularQMagmaCoalgebra p d :=
    (isRegularQMagmaCoalgebra_iff_structCoeff p d hn).mpr
      ⟨by rw [hp_i0 1 le_rfl (by omega)]; exact hlam1, by rw [hd_10]; exact hμ⟩
  have hq : IsQCycleCoalgebra p d := by
    rw [isQCycleCoalgebra_iff_structCoeff_one hn hreg]
    refine ⟨fun i hi j hj k hk ↦ ?_, fun i hi j hj k hk ↦ ?_, fun i hi j hj k hk ↦ ?_⟩
    · rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_diag_eq hi hj hk hn,
        ternarySumLHS_diag_eq hi hk hj hn]
      split_ifs <;> tauto
    · rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_diag_eq hi hj hk hn,
        ternarySumLHS_diag_eq hi hk hj hn]
      by_cases hjk : j = 0 ∧ k = 0
      · rcases hjk with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · by_cases hi1 : i = 1
          · subst hi1; simp [mul_comm]
          · have hrec := nonRootDSeq_mul_sub lam μ (by omega : 2 ≤ i) hlam1
              (hroot (i - 1) (by omega) (by omega))
            have h1' : ∑ h ∈ Finset.Icc 1 i, diagCompCoeff lam i h * nonRootDSeq lam μ h =
                (∑ h ∈ Finset.Ico 1 i, diagCompCoeff lam i h * nonRootDSeq lam μ h) +
                  lam 1 ^ i * nonRootDSeq lam μ i := by
              rw [← Ico_succ_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ i),
                diagCompCoeff_diag]
            have h2' : ∑ h ∈ Finset.Icc 1 i, diagCompCoeff (nonRootDSeq lam μ) i h * lam h =
                nonRootDSeq lam μ i * lam 1 +
                  ∑ h ∈ Finset.Icc 2 i, diagCompCoeff (nonRootDSeq lam μ) i h * lam h := by
              rw [← Ico_succ_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < i + 1),
                Ico_succ_right_eq_Icc, diagCompCoeff_one]
              simp [hi0]
            rw [h1', h2']; linear_combination -hrec
      · have hkj : ¬(k = 0 ∧ j = 0) := fun h ↦ hjk ⟨h.2, h.1⟩
        simp [hjk, hkj]
    · rw [ternarySumRHS_eq_ternarySumLHS, ternarySumLHS_diag_eq hi hj hk hn,
        ternarySumLHS_diag_eq hi hk hj hn]
      split_ifs <;> tauto
  refine ⟨hq, hp_i0, hd_10,
    fun i j k hj ↦ ⟨structCoeff_diagCoalgHom_pos n lam hj,
      structCoeff_diagCoalgHom_pos n (nonRootDSeq lam μ) hj⟩,
    fun i hi k ↦ structCoeff_zero_eq_sum_prod_posCompTuples p (by omega) hi k,
    fun i hi1 hin ↦ structCoeff_zero_one_recurrence hn hq hi1 hin,
    fun i hi k ↦ structCoeff_zero_eq_sum_prod_posCompTuples d (by omega) hi k, ?_⟩
  constructor
  · intro hdp
    have := congrArg (fun m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n ↦
      structCoeff m.toLinearMap 1 0 1) hdp
    rw [hd_10, hp_i0 1 le_rfl (by omega)] at this
    exact this.symm
  · intro heq
    have hseq : ∀ i < n, 1 ≤ i → nonRootDSeq lam μ i = lam i := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hin hi1
        by_cases h1 : i = 1
        · subst h1; simpa using heq.symm
        · have hrec := nonRootDSeq_mul_sub lam μ (by omega : 2 ≤ i) hlam1
            (hroot (i - 1) (by omega) (by omega))
          have hcongr1 : ∑ h ∈ Finset.Ico 1 i, diagCompCoeff lam i h * nonRootDSeq lam μ h =
              ∑ h ∈ Finset.Ico 1 i, diagCompCoeff lam i h * lam h :=
            Finset.sum_congr rfl fun h hh ↦ by
              have hh' := Finset.mem_Ico.mp hh
              rw [ih h hh'.2 (by omega) hh'.1]
          have hcongr2 : ∑ h ∈ Finset.Icc 2 i, diagCompCoeff (nonRootDSeq lam μ) i h * lam h =
              ∑ h ∈ Finset.Icc 2 i, diagCompCoeff lam i h * lam h :=
            Finset.sum_congr rfl fun h hh ↦ by
              have hh' := Finset.mem_Icc.mp hh
              rw [diagCompCoeff_congr_of_ge_two hh'.1 fun r hr1 hri ↦ ih r hri (by omega) hr1]
          rw [hcongr1, hcongr2] at hrec
          have h1' : ∑ h ∈ Finset.Ico 1 i, diagCompCoeff lam i h * lam h =
              lam i * lam 1 + ∑ h ∈ Finset.Ico 2 i, diagCompCoeff lam i h * lam h := by
            rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < i), diagCompCoeff_one]
            simp [Nat.ne_of_gt hi1]
          have h2' : ∑ h ∈ Finset.Icc 2 i, diagCompCoeff lam i h * lam h =
              (∑ h ∈ Finset.Ico 2 i, diagCompCoeff lam i h * lam h) + lam 1 ^ i * lam i := by
            rw [← Ico_succ_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 2 ≤ i),
              diagCompCoeff_diag]
          rw [h1', h2'] at hrec
          have hmul : (nonRootDSeq lam μ i - lam i) * (lam 1 - lam 1 ^ i) = 0 := by
            linear_combination hrec
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
            (sub_pow_ne_zero hlam1 (by omega) (hroot (i - 1) (by omega) (by omega))))
    refine coalgHom_ext_structCoeff fun i hi j hj k hk ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0
      rw [structCoeff_diagCoalgHom_zero n (nonRootDSeq lam μ) (by omega) hi hk,
        structCoeff_diagCoalgHom_zero n lam (by omega) hi hk]
      cases k with
      | zero => simp
      | succ k' =>
        exact diagCompCoeff_congr_of_le (Nat.succ_pos k') (by omega : i + 1 ≤ k' + 1 + i)
          fun r hr1 hri ↦ hseq r (by omega) hr1
    · rw [structCoeff_diagCoalgHom_pos n (nonRootDSeq lam μ) (by omega),
        structCoeff_diagCoalgHom_pos n lam (by omega)]

/-- Sharp repaired classification theorem: under $\lambda_1^k \ne 1$ for all $0 < k < 2n - 2$,
there exists a unique $q$-cycle coalgebra $(p, d)$ on `TruncPolyDual K n` with
$p_{i0}^1 = \lambda_i$ ($1 \le i < n$) and $d_{10}^1 = \mu$, given explicitly by the diagonal
formulas, and $d = p \iff \lambda_1 = \mu$. -/
theorem existsUnique_qCycleCoalgebra_of_not_root (hn : 2 ≤ n) (lam : ℕ → K) (μ : K)
    (hlam1 : lam 1 ≠ 0) (hμ : μ ≠ 0)
    (hroot : ∀ k, 0 < k → k < 2 * n - 2 → lam 1 ^ k ≠ 1) :
    (∃! pd : (TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) ×
        (TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n),
      IsQCycleCoalgebra pd.1 pd.2 ∧
      (∀ i, 1 ≤ i → i < n → structCoeff pd.1.toLinearMap i 0 1 = lam i) ∧
      structCoeff pd.2.toLinearMap 1 0 1 = μ) ∧
    ∀ p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n,
      IsQCycleCoalgebra p d →
      (∀ i, 1 ≤ i → i < n → structCoeff p.toLinearMap i 0 1 = lam i) →
      structCoeff d.toLinearMap 1 0 1 = μ →
      p = diagCoalgHom n lam ∧ d = diagCoalgHom n (nonRootDSeq lam μ) ∧
      (∀ i j k, 0 < j →
        structCoeff p.toLinearMap i j k = 0 ∧ structCoeff d.toLinearMap i j k = 0) ∧
      (∀ i < n, ∀ k, structCoeff p.toLinearMap i 0 k =
        ∑ u ∈ posCompTuples i k, ∏ s : Fin k, structCoeff p.toLinearMap (u s) 0 1) ∧
      (∀ i, 1 < i → i < n →
        structCoeff d.toLinearMap i 0 1 *
            (structCoeff p.toLinearMap 1 0 1 - structCoeff p.toLinearMap i 0 i) =
          (∑ h ∈ Finset.Ico 1 i,
            structCoeff p.toLinearMap i 0 h * structCoeff d.toLinearMap h 0 1) -
          (∑ h ∈ Finset.Icc 2 i,
            structCoeff d.toLinearMap i 0 h * structCoeff p.toLinearMap h 0 1)) ∧
      (∀ i < n, ∀ k, structCoeff d.toLinearMap i 0 k =
        ∑ u ∈ posCompTuples i k, ∏ s : Fin k, structCoeff d.toLinearMap (u s) 0 1) ∧
      (d = p ↔ lam 1 = μ) := by
  have hroot_n : ∀ k, 0 < k → k < n → lam 1 ^ k ≠ 1 := fun k hk1 hkn ↦
    hroot k hk1 (by omega)
  have hex := isQCycleCoalgebra_diag_nonRoot hn lam μ hlam1 hμ hroot_n
  have huniq : ∀ p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n,
      IsQCycleCoalgebra p d →
      (∀ i, 1 ≤ i → i < n → structCoeff p.toLinearMap i 0 1 = lam i) →
      structCoeff d.toLinearMap 1 0 1 = μ →
      p = diagCoalgHom n lam ∧ d = diagCoalgHom n (nonRootDSeq lam μ) := by
    intro p d hq hp_i0 hd_10
    have hreg := (isQCycleCoalgebra_iff p d).mp hq |>.1
    have hp1_eq : structCoeff p.toLinearMap 1 0 1 = lam 1 := hp_i0 1 le_rfl (by omega)
    have hroot_p : ∀ r, 0 < r → r < 2 * n - 2 → structCoeff p.toLinearMap 1 0 1 ^ r ≠ 1 := by
      simpa only [hp1_eq] using hroot
    have hvan : ∀ i < n, ∀ j < n, 0 < j → ∀ k,
        structCoeff p.toLinearMap i j k = 0 ∧ structCoeff d.toLinearMap i j k = 0 := by
      intro i hi j hj hj0 k
      by_cases hi0 : i = 0
      · subst hi0
        cases k with
        | zero =>
          rw [structCoeff_zero_eq p (by omega) hj, structCoeff_zero_eq d (by omega) hj]
          simp [Nat.ne_of_gt hj0]
        | succ k' =>
          exact ⟨structCoeff_eq_zero_of_lt_left hn hreg (Nat.succ_pos k'),
            structCoeff_eq_zero_of_lt_right hn hreg (Nat.succ_pos k')⟩
      · exact structCoeff_eq_zero_of_not_root_of_unity hn hq hroot_p (by omega) hj0 (by omega) k
    have hp00 : structCoeff p.toLinearMap 0 0 1 = 0 :=
      structCoeff_eq_zero_of_lt_left hn hreg Nat.zero_lt_one
    have hd00 : structCoeff d.toLinearMap 0 0 1 = 0 :=
      structCoeff_eq_zero_of_lt_right hn hreg Nat.zero_lt_one
    have hp_eq : p = diagCoalgHom n lam := by
      refine coalgHom_ext_structCoeff fun i hi j hj k hk ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0
        rw [structCoeff_zero_eq_diagCompCoeff p (by omega) hp00 k hi,
          structCoeff_diagCoalgHom_zero n lam (by omega) hi hk]
        cases k with
        | zero => simp
        | succ k' =>
          exact diagCompCoeff_congr_of_le (Nat.succ_pos k') (by omega : i + 1 ≤ k' + 1 + i)
            fun r hr1 hri ↦ hp_i0 r hr1 (by omega)
      · rw [(hvan i hi j hj (by omega) k).1, structCoeff_diagCoalgHom_pos n lam (by omega)]
    have hd_seq : ∀ i < n, 1 ≤ i → structCoeff d.toLinearMap i 0 1 = nonRootDSeq lam μ i := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi hi1
        by_cases h1 : i = 1
        · subst h1; simpa using hd_10
        · have hrec := structCoeff_zero_one_recurrence hn hq (by omega : 1 < i) hi
          have hrec' := nonRootDSeq_mul_sub lam μ (by omega : 2 ≤ i) hlam1
            (hroot (i - 1) (by omega) (by omega))
          have hdiag_p : structCoeff p.toLinearMap 1 0 1 - structCoeff p.toLinearMap i 0 i =
              lam 1 - lam 1 ^ i := by
            rw [structCoeff_diag_zero p hi, hp1_eq]
          have hsum1 : ∑ h ∈ Finset.Ico 1 i,
                structCoeff p.toLinearMap i 0 h * structCoeff d.toLinearMap h 0 1 =
              ∑ h ∈ Finset.Ico 1 i, diagCompCoeff lam i h * nonRootDSeq lam μ h :=
            Finset.sum_congr rfl fun h hh ↦ by
              have hh' := Finset.mem_Ico.mp hh
              rw [hp_eq, structCoeff_diagCoalgHom_zero n lam (by omega) hi (by omega),
                ih h hh'.2 (by omega) hh'.1]
          have hsum2 : ∑ h ∈ Finset.Icc 2 i,
                structCoeff d.toLinearMap i 0 h * structCoeff p.toLinearMap h 0 1 =
              ∑ h ∈ Finset.Icc 2 i, diagCompCoeff (nonRootDSeq lam μ) i h * lam h :=
            Finset.sum_congr rfl fun h hh ↦ by
              have hh' := Finset.mem_Icc.mp hh
              rw [structCoeff_zero_eq_diagCompCoeff d (by omega) hd00 h hi,
                diagCompCoeff_congr_of_ge_two hh'.1 fun r hr1 hri ↦ ih r hri (by omega) hr1,
                hp_i0 h (by omega) (by omega)]
          rw [hdiag_p, hsum1, hsum2] at hrec
          have hmul : (structCoeff d.toLinearMap i 0 1 - nonRootDSeq lam μ i) *
              (lam 1 - lam 1 ^ i) = 0 := by linear_combination hrec - hrec'
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
            (sub_pow_ne_zero hlam1 (by omega) (hroot (i - 1) (by omega) (by omega))))
    have hd_eq : d = diagCoalgHom n (nonRootDSeq lam μ) := by
      refine coalgHom_ext_structCoeff fun i hi j hj k hk ↦ ?_
      by_cases hj0 : j = 0
      · subst hj0
        rw [structCoeff_zero_eq_diagCompCoeff d (by omega) hd00 k hi,
          structCoeff_diagCoalgHom_zero n (nonRootDSeq lam μ) (by omega) hi hk]
        cases k with
        | zero => simp
        | succ k' =>
          exact diagCompCoeff_congr_of_le (Nat.succ_pos k') (by omega : i + 1 ≤ k' + 1 + i)
            fun r hr1 hri ↦ hd_seq r (by omega) hr1
      · rw [(hvan i hi j hj (by omega) k).2,
          structCoeff_diagCoalgHom_pos n (nonRootDSeq lam μ) (by omega)]
    exact ⟨hp_eq, hd_eq⟩
  refine ⟨⟨(diagCoalgHom n lam, diagCoalgHom n (nonRootDSeq lam μ)),
    ⟨hex.1, hex.2.1, hex.2.2.1⟩, fun pd hpd ↦ ?_⟩, fun p d hq hp_i0 hd_10 ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := huniq pd.1 pd.2 hpd.1 hpd.2.1 hpd.2.2
    exact Prod.ext h1 h2
  · obtain ⟨hp_eq, hd_eq⟩ := huniq p d hq hp_i0 hd_10
    subst hp_eq; subst hd_eq
    exact ⟨rfl, rfl, hex.2.2.2.1, hex.2.2.2.2.1, hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1,
      hex.2.2.2.2.2.2.2⟩

/-! ### 4. Cube-Root-of-Unity Counterexample at `n = 3` -/

private def cubeRootCoeff (ω : K) (i j k : ℕ) : K :=
  match k with
  | 0 => if i + j = 0 then 1 else 0
  | 1 => if i = 1 ∧ j = 0 then ω else if i = 2 ∧ j = 2 then 1 else 0
  | 2 => if i = 2 ∧ j = 0 then ω ^ 2 else 0
  | _ => 0

/-- Involutive $q$-cycle coalgebra on `TruncPolyDual K 3` for a primitive cube root of unity
$\omega$ ($\omega^2 + \omega + 1 = 0$), with $\mathfrak{p}_{10}^1 = \omega$,
$\mathfrak{p}_{20}^1 = 0$, and $\mathfrak{p}_{22}^1 = 1 \ne 0$. -/
noncomputable def cubeRootCounterexampleP (ω : K) :
    TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3 :=
  coalgHomOfStructCoeff 3 (cubeRootCoeff ω)
    (fun i _ j _ ↦ show cubeRootCoeff ω i j 0 = if i + j = 0 then 1 else 0 from rfl)
    (fun i hi j hj l hl h hh ↦ by
      interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases h <;>
        simp [cubeRootCoeff, Finset.Nat.sum_antidiagonal_succ, sq])

omit [CharZero K] in
theorem structCoeff_cubeRootCounterexampleP (ω : K) {i j k : ℕ}
    (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    structCoeff (cubeRootCounterexampleP ω).toLinearMap i j k =
      match k with
      | 0 => if i + j = 0 then 1 else 0
      | 1 => if i = 1 ∧ j = 0 then ω else if i = 2 ∧ j = 2 then 1 else 0
      | 2 => if i = 2 ∧ j = 0 then ω ^ 2 else 0
      | _ => 0 := by
  unfold cubeRootCounterexampleP
  rw [structCoeff_coalgHomOfStructCoeff 3 (cubeRootCoeff ω) _ _ hi hj hk]
  interval_cases k <;> rfl

/-- `cubeRootCounterexampleP ω` is an involutive $q$-cycle coalgebra whenever
$\omega^2 + \omega + 1 = 0$. -/
theorem isCycleCoalgebra_cubeRootCounterexample {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    IsCycleCoalgebra (cubeRootCounterexampleP ω) ∧
    structCoeff (cubeRootCounterexampleP ω).toLinearMap 1 0 1 = ω ∧
    structCoeff (cubeRootCounterexampleP ω).toLinearMap 2 0 1 = 0 ∧
    structCoeff (cubeRootCounterexampleP ω).toLinearMap 2 2 1 = 1 := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω; norm_num at hω
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω4 : ω ^ 2 * ω ^ 2 = ω := by linear_combination ω * hω3
  have h10 : structCoeff (cubeRootCounterexampleP ω).toLinearMap 1 0 1 = ω := by
    rw [structCoeff_cubeRootCounterexampleP ω (by omega) (by omega) (by omega)]; simp
  have h20 : structCoeff (cubeRootCounterexampleP ω).toLinearMap 2 0 1 = 0 := by
    rw [structCoeff_cubeRootCounterexampleP ω (by omega) (by omega) (by omega)]; simp
  have h22 : structCoeff (cubeRootCounterexampleP ω).toLinearMap 2 2 1 = 1 := by
    rw [structCoeff_cubeRootCounterexampleP ω (by omega) (by omega) (by omega)]; simp
  refine ⟨?_, h10, h20, h22⟩
  rw [isCycleCoalgebra_iff_structCoeff_one (by omega : 2 ≤ 3) (by rw [h10]; exact hω0)]
  intro i hi j hj k hk
  have hsc : ∀ a b c,
      structCoeff (cubeRootCounterexampleP ω).toLinearMap a b c = cubeRootCoeff ω a b c := by
    intro a b c
    by_cases ha : a < 3
    · by_cases hb : b < 3
      · by_cases hc : c < 3
        · unfold cubeRootCounterexampleP
          exact structCoeff_coalgHomOfStructCoeff 3 (cubeRootCoeff ω) _ _ ha hb hc
        · rw [structCoeff_of_ge _ (Nat.le_of_not_lt hc)]
          match c with
          | 0 | 1 | 2 => omega
          | _ + 3 => rfl
      · rw [structCoeff_of_right_ge _ (Nat.le_of_not_lt hb)]
        match c with
        | 0 => simp [cubeRootCoeff]; omega
        | 1 => simp only [cubeRootCoeff]; split_ifs <;> first | rfl | omega
        | 2 => simp only [cubeRootCoeff]; split_ifs <;> first | rfl | omega
        | _ + 3 => rfl
    · rw [structCoeff_of_left_ge _ (Nat.le_of_not_lt ha)]
      match c with
      | 0 => simp [cubeRootCoeff]; omega
      | 1 => simp only [cubeRootCoeff]; split_ifs <;> first | rfl | omega
      | 2 => simp only [cubeRootCoeff]; split_ifs <;> first | rfl | omega
      | _ + 3 => rfl
  rw [ternarySumLHS_def, ternarySumRHS_def]
  simp_rw [hsc]
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp [Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ, cubeRootCoeff, hω4]

/-- Refutation of literal uniqueness and global off-diagonal vanishing under the bound $0 < k < n$
for any characteristic-zero field containing a primitive cube root of unity. -/
theorem corollary_nonRoot_literal_uniqueness_false {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ (lam : ℕ → K) (μ : K),
      lam 1 ≠ 0 ∧ μ ≠ 0 ∧ (∀ k, 0 < k → k < 3 → lam 1 ^ k ≠ 1) ∧
      ∃ p₁ d₁ p₂ d₂ : TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3,
        IsQCycleCoalgebra p₁ d₁ ∧ IsQCycleCoalgebra p₂ d₂ ∧
        (∀ i, 1 ≤ i → i < 3 → structCoeff p₁.toLinearMap i 0 1 = lam i) ∧
        structCoeff d₁.toLinearMap 1 0 1 = μ ∧
        (∀ i, 1 ≤ i → i < 3 → structCoeff p₂.toLinearMap i 0 1 = lam i) ∧
        structCoeff d₂.toLinearMap 1 0 1 = μ ∧
        (p₁, d₁) ≠ (p₂, d₂) ∧ structCoeff p₂.toLinearMap 2 2 1 ≠ 0 := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω; norm_num at hω
  have hω1 : ω ≠ 1 := by intro h1; rw [h1] at hω; norm_num at hω
  have hω2 : ω ^ 2 ≠ 1 := by
    intro h2
    have hlin : ω = -2 := by linear_combination hω - h2
    rw [hlin] at hω; norm_num at hω
  let lam : ℕ → K := fun i ↦ if i = 1 then ω else 0
  have hroot : ∀ k, 0 < k → k < 3 → lam 1 ^ k ≠ 1 := fun k hk1 hk3 ↦ by
    interval_cases k
    · simpa [lam] using hω1
    · simpa [lam] using hω2
  have hex := isQCycleCoalgebra_diag_nonRoot (n := 3) (by omega) lam ω (by simpa [lam] using hω0)
    hω0 hroot
  obtain ⟨hcyc, h10, h20, h22⟩ := isCycleCoalgebra_cubeRootCounterexample hω
  refine ⟨lam, ω, by simpa [lam] using hω0, hω0, hroot,
    diagCoalgHom 3 lam, diagCoalgHom 3 (nonRootDSeq lam ω),
    cubeRootCounterexampleP ω, cubeRootCounterexampleP ω,
    hex.1, (isCycleCoalgebra_iff_isQCycleCoalgebra _).mp hcyc,
    hex.2.1, hex.2.2.1, ?_, h10, ?_, by rw [h22]; exact one_ne_zero⟩
  · intro i hi1 hi3
    interval_cases i
    · simpa [lam] using h10
    · simpa [lam] using h20
  · intro heq
    have hp := congrArg
      (fun x : (TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3) ×
          (TruncPolyDual K 3 ⊗[K] TruncPolyDual K 3 →ₗc[K] TruncPolyDual K 3) ↦
        structCoeff x.1.toLinearMap 2 2 1) heq
    rw [structCoeff_diagCoalgHom_pos 3 lam (by omega), h22] at hp
    exact zero_ne_one hp

/-- Concrete instantiation over $\mathbb{C}$ refuting literal uniqueness and global off-diagonal
vanishing under $0 < k < n$ at $n = 3$. -/
theorem corollary_nonRoot_literal_uniqueness_false_complex :
    ∃ (lam : ℕ → ℂ) (μ : ℂ),
      lam 1 ≠ 0 ∧ μ ≠ 0 ∧ (∀ k, 0 < k → k < 3 → lam 1 ^ k ≠ 1) ∧
      ∃ p₁ d₁ p₂ d₂ : TruncPolyDual ℂ 3 ⊗[ℂ] TruncPolyDual ℂ 3 →ₗc[ℂ] TruncPolyDual ℂ 3,
        IsQCycleCoalgebra p₁ d₁ ∧ IsQCycleCoalgebra p₂ d₂ ∧
        (∀ i, 1 ≤ i → i < 3 → structCoeff p₁.toLinearMap i 0 1 = lam i) ∧
        structCoeff d₁.toLinearMap 1 0 1 = μ ∧
        (∀ i, 1 ≤ i → i < 3 → structCoeff p₂.toLinearMap i 0 1 = lam i) ∧
        structCoeff d₂.toLinearMap 1 0 1 = μ ∧
        (p₁, d₁) ≠ (p₂, d₂) ∧ structCoeff p₂.toLinearMap 2 2 1 ≠ 0 := by
  let ω : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hω : ω ^ 2 + ω + 1 = 0 := by
    dsimp [ω]
    linear_combination (1 / 4 : ℂ) * ((Real.sqrt 3 : ℂ) ^ 2 * Complex.I_sq - hsq)
  exact corollary_nonRoot_literal_uniqueness_false hω

end NonRootCorollary

/-! ### 5. Symmetry in $(\mathfrak{p}, \mathfrak{d})$ -/

section Symmetry

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Symmetry of the $q$-cycle coalgebra equations on `TruncPolyDual K n`:
$(C, \mathfrak{p}, \mathfrak{d})$ is a $q$-cycle coalgebra iff
$(C, \mathfrak{d}, \mathfrak{p})$ is. -/
theorem isQCycleCoalgebra_swap (hn : 2 ≤ n)
    (p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    IsQCycleCoalgebra p d ↔ IsQCycleCoalgebra d p := by
  have hreg_iff : IsRegularQMagmaCoalgebra p d ↔ IsRegularQMagmaCoalgebra d p := by
    rw [isRegularQMagmaCoalgebra_iff_structCoeff p d hn,
      isRegularQMagmaCoalgebra_iff_structCoeff d p hn, and_comm]
  constructor
  · intro hq
    have hreg : IsRegularQMagmaCoalgebra p d := ((isQCycleCoalgebra_iff p d).mp hq).1
    have hreg' : IsRegularQMagmaCoalgebra d p := hreg_iff.mp hreg
    obtain ⟨h1, h2, h3⟩ := (isQCycleCoalgebra_iff_structCoeff_one hn hreg).mp hq
    rw [isQCycleCoalgebra_iff_structCoeff_one hn hreg']
    refine ⟨h3, fun i hi j hj k hk ↦ ?_, h1⟩
    simpa only [ternarySumRHS_eq_ternarySumLHS] using (h2 i hi k hk j hj).symm
  · intro hq
    have hreg' : IsRegularQMagmaCoalgebra d p := ((isQCycleCoalgebra_iff d p).mp hq).1
    have hreg : IsRegularQMagmaCoalgebra p d := hreg_iff.mpr hreg'
    obtain ⟨h1, h2, h3⟩ := (isQCycleCoalgebra_iff_structCoeff_one hn hreg').mp hq
    rw [isQCycleCoalgebra_iff_structCoeff_one hn hreg]
    refine ⟨h3, fun i hi j hj k hk ↦ ?_, h1⟩
    simpa only [ternarySumRHS_eq_ternarySumLHS] using (h2 i hi k hk j hj).symm

/-- Symmetric non-root-of-unity vanishing when $(\mathfrak{d}_{10}^1)^r \ne 1$ for $0 < r < s$. -/
theorem structCoeff_eq_zero_of_right_not_root_of_unity
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hq : IsQCycleCoalgebra p d) {s : ℕ}
    (hroot : ∀ r, 0 < r → r < s → structCoeff d.toLinearMap 1 0 1 ^ r ≠ 1)
    {i j : ℕ} (hi0 : 0 < i) (hj0 : 0 < j) (hij : i + j ≤ s) (k : ℕ) :
    structCoeff d.toLinearMap i j k = 0 ∧ structCoeff p.toLinearMap i j k = 0 :=
  structCoeff_eq_zero_of_not_root_of_unity hn ((isQCycleCoalgebra_swap hn p d).mp hq) hroot
    hi0 hj0 hij k

/-- Symmetric sharp classification when $(\mathfrak{d}_{10}^1)^k \ne 1$ for $0 < k < 2n - 2$. -/
theorem existsUnique_qCycleCoalgebra_of_right_not_root (hn : 2 ≤ n) (lam : ℕ → K) (μ : K)
    (hlam1 : lam 1 ≠ 0) (hμ : μ ≠ 0)
    (hroot : ∀ k, 0 < k → k < 2 * n - 2 → lam 1 ^ k ≠ 1) :
    ∃! pd : (TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) ×
        (TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n),
      IsQCycleCoalgebra pd.1 pd.2 ∧
      (∀ i, 1 ≤ i → i < n → structCoeff pd.2.toLinearMap i 0 1 = lam i) ∧
      structCoeff pd.1.toLinearMap 1 0 1 = μ := by
  obtain ⟨⟨d₀, p₀⟩, ⟨hq, hd, hp⟩, huniq⟩ :=
    (existsUnique_qCycleCoalgebra_of_not_root hn lam μ hlam1 hμ hroot).1
  refine ⟨(p₀, d₀), ⟨(isQCycleCoalgebra_swap hn p₀ d₀).mpr hq, hd, hp⟩,
    fun ⟨p, d⟩ ⟨hq', hd', hp'⟩ ↦ ?_⟩
  have hpair := huniq (d, p) ⟨(isQCycleCoalgebra_swap hn p d).mp hq', hd', hp'⟩
  exact Prod.ext (congrArg Prod.snd hpair) (congrArg Prod.fst hpair)

end Symmetry

end Papers.arxiv_2107_08340
