module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Influence
   of a Set of Variables on a Boolean Function", arXiv:2107.08676,
   https://arxiv.org/abs/2107.08676. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08676.SetInfluence

/-!
# Total $t$-Influence, Poincaré Inequality, Extremality, Monotonicity, and Concentration

Combinatorial set-intersection counts $N_{n,t,k}$, the Walsh–Fourier probability distribution
`Papers.arxiv_2107_08676.zmodWalshPMF` on `Finset ι`, spectral and expectation formulas for
$t$-influence (Theorem `\label{thm-inf-total}`), the generalized Poincaré inequality and full-cube
variance identity (Corollary `\label{cor-iso}`), characterizations of maximal $1$ and minimal $0$
$t$-influence via resiliency and constancy (Theorem `\label{thm-max-t-inf}`), monotonicity of
$t$-influence in $t$ (Theorem `\label{thm-mi}`), Fourier tail concentration bounds
(Theorem `\label{thm-conc}`), and non-vacuity witnesses on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$.

## Main declarations

- `Papers.arxiv_2107_08676.combIntersectCount`, `Papers.arxiv_2107_08676.combIntersectCount_def`,
  `Papers.arxiv_2107_08676.combIntersectCount_zero_right`,
  `Papers.arxiv_2107_08676.combIntersectCount_zero_mid`,
  `Papers.arxiv_2107_08676.combIntersectCount_one`,
  `Papers.arxiv_2107_08676.combIntersectCount_eq_choose`,
  `Papers.arxiv_2107_08676.combIntersectCount_eq_sum`,
  `Papers.arxiv_2107_08676.card_filter_powersetCard_not_disjoint`: combinatorial count $N_{n,t,k}$
  of $t$-element subsets meeting a fixed $k$-element subset, boundary values, Vandermonde expansion,
  and `Finset.powersetCard` counting identity.
- `Papers.arxiv_2107_08676.zmodWalshPMF`, `Papers.arxiv_2107_08676.zmodWalshPMF_def`,
  `Papers.arxiv_2107_08676.zmodWalshPMF_apply`, `Papers.arxiv_2107_08676.intersectSubsetCount`,
  `Papers.arxiv_2107_08676.intersectSubsetCount_def`,
  `Papers.arxiv_2107_08676.tInf_eq_sum_zmodFourierLevelWeight`,
  `Papers.arxiv_2107_08676.tInf_eq_expect_intersectSubsetCount`,
  `Papers.arxiv_2107_08676.tInf_eq_one_sub_sum_zmodFourierLevelWeight`: Walsh–Fourier
  `PMF (Finset ι)`, intersecting $t$-subset count, spectral level-weight formula, expectation
  formula, and complementary tail-sum formula for `Papers.arxiv_2107_08676.tInf`.
- `Papers.arxiv_2107_08676.poincare_tInf`, `Papers.arxiv_2107_08676.tInf_card_eq_four_mul_zmodVar`:
  generalized Poincaré inequality $\frac{4t}{|\iota|}\,\mathrm{Var}(f) \le t\text{-}\mathrm{inf}(f)$
  and equality at $t = |\iota|$.
- `Papers.arxiv_2107_08676.tInf_eq_one_iff_isResilient`,
  `Papers.arxiv_2107_08676.tInf_eq_zero_iff_const`: extremal characterizations
  $t\text{-}\mathrm{inf}(f) = 1 \iff (|\iota| - t)\text{-resilient}$ and
  $t\text{-}\mathrm{inf}(f) = 0 \iff \text{constant}$.
- `Papers.arxiv_2107_08676.tInf_le_tInf_succ`, `Papers.arxiv_2107_08676.tInf_mono`: monotonicity of
  `Papers.arxiv_2107_08676.tInf` in $t$.
- `Papers.arxiv_2107_08676.zmodFourierTailWeight`,
  `Papers.arxiv_2107_08676.zmodFourierTailWeight_def`,
  `Papers.arxiv_2107_08676.IsFourierSpectrumConcentrated`,
  `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_def`,
  `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_iff`,
  `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_of_bound`,
  `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_natFind`,
  `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_one`: Fourier spectral tail weight,
  $\varepsilon$-concentration predicate, general $t$-influence concentration theorem, least
  positive integer (`Nat.find`) formulation, and $t = 1$ specialization.
- `Papers.arxiv_2107_08676.tInf_xorTwoZMod_one`, `Papers.arxiv_2107_08676.tInf_andTwoZMod_one`,
  `Papers.arxiv_2107_08676.tInf_andTwoZMod_two`,
  `Papers.arxiv_2107_08676.poincare_tInf_andTwoZMod_strict`,
  `Papers.arxiv_2107_08676.tInf_andTwoZMod_one_lt_two`,
  `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_andTwoZMod_witness`,
  `Papers.arxiv_2107_08676.tInf_const_zero_one`: concrete non-vacuity and separation witnesses on
  $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$.

## Source correspondence

- `output.tex`: Section `\label{sec-inf-set}`:
  - `\eqref{eqn-N}` and line 447: `Papers.arxiv_2107_08676.combIntersectCount`,
    `Papers.arxiv_2107_08676.combIntersectCount_zero_right`,
    `Papers.arxiv_2107_08676.combIntersectCount_one`,
    `Papers.arxiv_2107_08676.combIntersectCount_eq_choose`,
    `Papers.arxiv_2107_08676.combIntersectCount_eq_sum`,
    `Papers.arxiv_2107_08676.card_filter_powersetCard_not_disjoint`.
  - Theorem `\label{thm-inf-total}` (`\eqref{eqn-t-inf-exp}`):
    `Papers.arxiv_2107_08676.tInf_eq_sum_zmodFourierLevelWeight`,
    `Papers.arxiv_2107_08676.zmodWalshPMF`, `Papers.arxiv_2107_08676.intersectSubsetCount`,
    `Papers.arxiv_2107_08676.tInf_eq_expect_intersectSubsetCount`.
  - `\eqref{eqn-inf-fourier-t}`:
    `Papers.arxiv_2107_08676.tInf_eq_one_sub_sum_zmodFourierLevelWeight`.
  - Corollary `\label{cor-iso}` (`\eqref{eqn-iso}`): `Papers.arxiv_2107_08676.poincare_tInf`,
    `Papers.arxiv_2107_08676.tInf_card_eq_four_mul_zmodVar`.
  - Theorem `\label{thm-max-t-inf}`: `Papers.arxiv_2107_08676.tInf_eq_one_iff_isResilient`,
    `Papers.arxiv_2107_08676.tInf_eq_zero_iff_const`.
  - Theorem `\label{thm-mi}`: `Papers.arxiv_2107_08676.tInf_le_tInf_succ`,
    `Papers.arxiv_2107_08676.tInf_mono`.
  - Theorem `\label{thm-conc}` (`\eqref{eqn-k-conc}`):
    `Papers.arxiv_2107_08676.zmodFourierTailWeight`,
    `Papers.arxiv_2107_08676.IsFourierSpectrumConcentrated`,
    `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_of_bound`,
    `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_natFind`,
    `Papers.arxiv_2107_08676.isFourierSpectrumConcentrated_one`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2107_08676

open BooleanFunction
open scoped BigOperators Papers.arxiv_2107_08676

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Scoped decidability for `Disjoint T S` on `Finset ι` without requiring `[DecidableEq ι]`. -/
scoped instance (priority := 900) instDecidableDisjointFinset
    {ι : Type*} (T S : Finset ι) : Decidable (Disjoint T S) := by
  classical exact inferInstance

/-! ### Combinatorial Subset Intersection Counting $N_{n,t,k}$ -/

section CombIntersectCount

/-- Number $N_{n,t,k} = \binom{n}{t} - \binom{n - k}{t}$ of $t$-element subsets of an
$n$-element set that intersect a fixed $k$-element subset. -/
def combIntersectCount (n t k : ℕ) : ℕ :=
  Nat.choose n t - Nat.choose (n - k) t

/-- Definitional unfolding of `BooleanFunction.combIntersectCount`. -/
lemma combIntersectCount_def (n t k : ℕ) :
    combIntersectCount n t k = Nat.choose n t - Nat.choose (n - k) t := rfl

/-- For $k = 0$, $N_{n,t,0} = 0$. -/
@[simp] lemma combIntersectCount_zero_right (n t : ℕ) :
    combIntersectCount n t 0 = 0 := by
  rw [combIntersectCount_def, Nat.sub_zero, Nat.sub_self]

/-- For $t = 0$, $N_{n,0,k} = 0$. -/
@[simp] lemma combIntersectCount_zero_mid (n k : ℕ) :
    combIntersectCount n 0 k = 0 := by
  rw [combIntersectCount_def, Nat.choose_zero_right, Nat.choose_zero_right, Nat.sub_self]

/-- For $t = 1$ and $k \le n$, $N_{n,1,k} = k$. -/
lemma combIntersectCount_one {n k : ℕ} (hk : k ≤ n) :
    combIntersectCount n 1 k = k := by
  rw [combIntersectCount_def, Nat.choose_one_right, Nat.choose_one_right]
  omega

/-- Whenever $n - k < t$, every $t$-element subset meets any $k$-element subset, so
$N_{n,t,k} = \binom{n}{t}$. -/
lemma combIntersectCount_eq_choose_of_sub_lt {n t k : ℕ} (h : n - k < t) :
    combIntersectCount n t k = Nat.choose n t := by
  rw [combIntersectCount_def, Nat.choose_eq_zero_of_lt h, Nat.sub_zero]

/-- For $1 \le t$ and $n - t + 1 \le k$, $N_{n,t,k} = \binom{n}{t}$. -/
lemma combIntersectCount_eq_choose {n t k : ℕ} (ht : 1 ≤ t) (hk : n - t + 1 ≤ k) :
    combIntersectCount n t k = Nat.choose n t :=
  combIntersectCount_eq_choose_of_sub_lt (by omega)

/-- $N_{n,t,k}$ is at most $\binom{n}{t}$. -/
lemma combIntersectCount_le_choose (n t k : ℕ) :
    combIntersectCount n t k ≤ Nat.choose n t :=
  Nat.sub_le _ _

/-- Complementarity identity $N_{n,t,k} + \binom{n - k}{t} = \binom{n}{t}$. -/
lemma combIntersectCount_add_choose (n t k : ℕ) :
    combIntersectCount n t k + Nat.choose (n - k) t = Nat.choose n t :=
  Nat.sub_add_cancel (Nat.choose_le_choose t (Nat.sub_le n k))

/-- Monotonicity of $N_{n,t,k}$ in $k$: if $k_1 \le k_2$, then
$N_{n,t,k_1} \le N_{n,t,k_2}$. -/
lemma combIntersectCount_mono {n t : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    combIntersectCount n t k₁ ≤ combIntersectCount n t k₂ :=
  Nat.sub_le_sub_left (Nat.choose_le_choose t (Nat.sub_le_sub_left hk n)) (Nat.choose n t)

private lemma combIntersectCount_pos {n t k : ℕ} (hk : 1 ≤ k) (ht₁ : 1 ≤ t) (ht₂ : t ≤ n) :
    0 < combIntersectCount n t k := by
  have h1 : Nat.choose (n - k) t ≤ Nat.choose (n - 1) t :=
    Nat.choose_le_choose t (Nat.sub_le_sub_left hk n)
  have h2 : Nat.choose (n - 1) t < Nat.choose n t := by
    have hn : 1 ≤ n := ht₁.trans ht₂
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht₁
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ, lt_add_iff_pos_left]
    exact Nat.choose_pos (by omega)
  rw [combIntersectCount_def]
  omega

/-- Vandermonde expansion of $N_{n,t,k}$ for $k \le n$:
$N_{n,t,k} = \sum_{i = 1}^{\min(k, t)} \binom{k}{i} \binom{n - k}{t - i}$. -/
theorem combIntersectCount_eq_sum {n t k : ℕ} (hk : k ≤ n) :
    combIntersectCount n t k =
      ∑ i ∈ Finset.Icc 1 (min k t), Nat.choose k i * Nat.choose (n - k) (t - i) := by
  have hvand : Nat.choose n t =
      ∑ i ∈ Finset.range (t + 1), Nat.choose k i * Nat.choose (n - k) (t - i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ Nat.choose k a * Nat.choose (n - k) b)]
  have hsplit :
      (∑ i ∈ Finset.range (t + 1), Nat.choose k i * Nat.choose (n - k) (t - i)) =
        Nat.choose (n - k) t +
          ∑ i ∈ Finset.Icc 1 t, Nat.choose k i * Nat.choose (n - k) (t - i) := by
    have hmem : (0 : ℕ) ∉ Finset.Icc 1 t := by simp
    have hset : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hmem, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  have hsub :
      (∑ i ∈ Finset.Icc 1 t, Nat.choose k i * Nat.choose (n - k) (t - i)) =
        ∑ i ∈ Finset.Icc 1 (min k t), Nat.choose k i * Nat.choose (n - k) (t - i) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right k t)) fun i hi hni ↦ ?_
    rw [Finset.mem_Icc] at hi hni
    have hik : k < i := by omega
    rw [Nat.choose_eq_zero_of_lt hik, zero_mul]
  rw [combIntersectCount_def, hvand, hsplit, hsub, Nat.add_sub_cancel_left]

/-- Combinatorial counting identity: the number of $t$-element subsets $T \subseteq \iota$ with
$\neg \mathrm{Disjoint}(T, S)$ equals $N_{|\iota|, t, |S|}$. -/
theorem card_filter_powersetCard_not_disjoint {ι : Type*} [Fintype ι] (t : ℕ) (S : Finset ι)
    [hdec : DecidablePred (fun T : Finset ι ↦ ¬ Disjoint T S)] :
    ((Finset.univ : Finset ι).powersetCard t |>.filter (fun T ↦ ¬ Disjoint T S)).card =
      combIntersectCount (Fintype.card ι) t S.card := by
  have hsplit := @Finset.card_filter_add_card_filter_not (Finset ι)
    ((Finset.univ : Finset ι).powersetCard t) (fun T ↦ ¬ Disjoint T S) hdec
    (fun T ↦ @instDecidableNot _ (hdec T))
  have hcompl :
      @Finset.filter (Finset ι) (fun T ↦ ¬ ¬ Disjoint T S)
          (fun T ↦ @instDecidableNot _ (hdec T)) ((Finset.univ : Finset ι).powersetCard t) =
        (complFinset S).powersetCard t := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      not_not, subset_complFinset_iff_disjoint]
    exact and_comm
  have hdisj_card :
      (@Finset.filter (Finset ι) (fun T ↦ ¬ ¬ Disjoint T S)
          (fun T ↦ @instDecidableNot _ (hdec T)) ((Finset.univ : Finset ι).powersetCard t)).card =
        Nat.choose (Fintype.card ι - S.card) t := by
    rw [hcompl, Finset.card_powersetCard, card_complFinset]
  have hP_card :
      ((Finset.univ : Finset ι).powersetCard t).card = Nat.choose (Fintype.card ι) t := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  rw [hdisj_card, hP_card] at hsplit
  rw [combIntersectCount_def]
  exact Nat.eq_sub_of_add_eq hsplit

end CombIntersectCount

/-! ### Walsh–Fourier Probability Distribution and Spectral Total $t$-Influence -/

section TotalInfluenceSpectral

/-- Number of $t$-element subsets $T \subseteq \iota$ having nonempty intersection with $S$. -/
def intersectSubsetCount (ι : Type*) [Fintype ι] (t : ℕ) (S : Finset ι) : ℕ := by
  classical
  exact ((Finset.univ : Finset ι).powersetCard t |>.filter (fun T ↦ ¬ Disjoint T S)).card

/-- Definitional unfolding of `BooleanFunction.intersectSubsetCount`. -/
lemma intersectSubsetCount_def (ι : Type*) [Fintype ι] (t : ℕ) (S : Finset ι) :
    intersectSubsetCount ι t S = by
      classical
      exact ((Finset.univ : Finset ι).powersetCard t |>.filter (fun T ↦ ¬ Disjoint T S)).card :=
  rfl

variable {ι : Type*} [Fintype ι]

private def chiVecEquiv : Finset ι ≃ (ι → ZMod 2) where
  toFun := chiVec
  invFun := zmodVecSupport
  left_inv := zmodVecSupport_chiVec
  right_inv := chiVec_zmodVecSupport

private lemma sum_chiVec_zmodWalshTransform_sq (f : (ι → ZMod 2) → ZMod 2) :
    ∑ S : Finset ι, zmodWalshTransform f (chiVec S) ^ 2 = 1 := by
  rw [Fintype.sum_equiv (chiVecEquiv (ι := ι))
    (fun S ↦ zmodWalshTransform f (chiVec S) ^ 2)
    (fun u ↦ zmodWalshTransform f u ^ 2)
    (fun _ ↦ rfl)]
  exact sum_zmodWalshTransform_sq f

/-- Walsh–Fourier probability mass function on `Finset ι` assigning squared spectral weight
$W_f(\chi_S)^2$ to each coordinate subset $S \subseteq \iota$. -/
def zmodWalshPMF (f : (ι → ZMod 2) → ZMod 2) : PMF (Finset ι) :=
  PMF.ofFintype (fun S ↦ ENNReal.ofReal (zmodWalshTransform f (chiVec S) ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ sq_nonneg _,
      sum_chiVec_zmodWalshTransform_sq f, ENNReal.ofReal_one])

/-- Definitional unfolding of `BooleanFunction.zmodWalshPMF`. -/
lemma zmodWalshPMF_def (f : (ι → ZMod 2) → ZMod 2) :
    zmodWalshPMF f =
      PMF.ofFintype (fun S ↦ ENNReal.ofReal (zmodWalshTransform f (chiVec S) ^ 2)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun S _ ↦ sq_nonneg _,
          sum_chiVec_zmodWalshTransform_sq f, ENNReal.ofReal_one]) := rfl

/-- Pointwise mass evaluation of `BooleanFunction.zmodWalshPMF`. -/
@[simp, grind =] lemma zmodWalshPMF_apply (f : (ι → ZMod 2) → ZMod 2) (S : Finset ι) :
    zmodWalshPMF f S = ENNReal.ofReal (zmodWalshTransform f (chiVec S) ^ 2) := rfl

/-- Real-valued probability mass of `BooleanFunction.zmodWalshPMF` at $S$. -/
lemma toReal_zmodWalshPMF_apply (f : (ι → ZMod 2) → ZMod 2) (S : Finset ι) :
    (zmodWalshPMF f S).toReal = zmodWalshTransform f (chiVec S) ^ 2 :=
  ENNReal.toReal_ofReal (sq_nonneg _)

/-- Evaluation of `BooleanFunction.intersectSubsetCount` via
`BooleanFunction.combIntersectCount`. -/
lemma intersectSubsetCount_eq_combIntersectCount (t : ℕ) (S : Finset ι) :
    intersectSubsetCount ι t S = combIntersectCount (Fintype.card ι) t S.card := by
  classical
  rw [intersectSubsetCount_def]
  exact card_filter_powersetCard_not_disjoint t S

private lemma sum_powersetCard_setInf_eq_sum_level (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    ∑ T ∈ (Finset.univ : Finset ι).powersetCard t, setInf f T =
      ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        (combIntersectCount (Fintype.card ι) t k : ℝ) * zmodFourierLevelWeight f k := by
  classical
  let P := (Finset.univ : Finset ι).powersetCard t
  have h1 :
      ∑ T ∈ P, setInf f T =
        ∑ T ∈ P, ∑ u : ι → ZMod 2,
          if ¬ Disjoint (zmodVecSupport u) T then zmodWalshTransform f u ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [setInf_eq_sum_not_disjoint_walshTransform_sq, Finset.sum_filter]
  have h2 :
      (∑ T ∈ P, ∑ u : ι → ZMod 2,
          if ¬ Disjoint (zmodVecSupport u) T then zmodWalshTransform f u ^ 2 else 0) =
        ∑ u : ι → ZMod 2,
          (combIntersectCount (Fintype.card ι) t (hammingNorm u) : ℝ) *
            zmodWalshTransform f u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdisj_comm :
        (∑ T ∈ P, if ¬ Disjoint (zmodVecSupport u) T then zmodWalshTransform f u ^ 2 else 0) =
          ∑ T ∈ P, if ¬ Disjoint T (zmodVecSupport u) then zmodWalshTransform f u ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [disjoint_comm]
    rw [hdisj_comm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_powersetCard_not_disjoint, card_zmodVecSupport_eq_hammingNorm]
  have hmaps : ∀ u ∈ (Finset.univ : Finset (ι → ZMod 2)),
      hammingNorm u ∈ Finset.range (Fintype.card ι + 1) := fun u _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hammingDist_zero_eq_hammingNorm]
    exact hammingDist_le_card_fintype
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun u ↦ (combIntersectCount (Fintype.card ι) t (hammingNorm u) : ℝ) *
      zmodWalshTransform f u ^ 2)
  have h3 :
      (∑ k ∈ Finset.range (Fintype.card ι + 1),
          ∑ u ∈ Finset.univ.filter (fun u : ι → ZMod 2 ↦ hammingNorm u = k),
            (combIntersectCount (Fintype.card ι) t (hammingNorm u) : ℝ) *
              zmodWalshTransform f u ^ 2) =
        ∑ k ∈ Finset.range (Fintype.card ι + 1),
          (combIntersectCount (Fintype.card ι) t k : ℝ) * zmodFourierLevelWeight f k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zmodFourierLevelWeight_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [(Finset.mem_filter.mp hu).2]
  have hsplit : Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [h1, h2, ← hfib, h3, hsplit, Finset.sum_insert (by simp), combIntersectCount_zero_right,
    Nat.cast_zero, zero_mul, zero_add]

/-- Spectral level-weight formula for $t$-influence:
$t\text{-}\mathrm{inf}(f) = \binom{|\iota|}{t}^{-1} \sum_{k = 1}^{|\iota|}
N_{|\iota|, t, k}\,\widehat{p}_f(k)$. -/
theorem tInf_eq_sum_zmodFourierLevelWeight (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tInf f t =
      (∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        (combIntersectCount (Fintype.card ι) t k : ℝ) * zmodFourierLevelWeight f k) /
        (Nat.choose (Fintype.card ι) t : ℝ) := by
  rw [tInf_def, sum_powersetCard_setInf_eq_sum_level]

/-- Probabilistic expectation formula for $t$-influence with respect to
`BooleanFunction.zmodWalshPMF`:
$t\text{-}\mathrm{inf}(f) = \binom{|\iota|}{t}^{-1}\,\mathbb{E}_{S \sim W_f^2}[Z_t(S)]$. -/
theorem tInf_eq_expect_intersectSubsetCount (f : (ι → ZMod 2) → ZMod 2) (t : ℕ) :
    tInf f t =
      (∑ S : Finset ι, (zmodWalshPMF f S).toReal * (intersectSubsetCount ι t S : ℝ)) /
        (Nat.choose (Fintype.card ι) t : ℝ) := by
  classical
  rw [tInf_eq_sum_zmodFourierLevelWeight]
  congr 1
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset ι)),
      S.card ∈ Finset.range (Fintype.card ι + 1) := fun S _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.card_le_univ S
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun S : Finset ι ↦ (zmodWalshPMF f S).toReal * (intersectSubsetCount ι t S : ℝ))
  have hgroup :
      (∑ k ∈ Finset.range (Fintype.card ι + 1),
          ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card = k),
            (zmodWalshPMF f S).toReal * (intersectSubsetCount ι t S : ℝ)) =
        ∑ k ∈ Finset.range (Fintype.card ι + 1),
          (combIntersectCount (Fintype.card ι) t k : ℝ) * zmodFourierLevelWeight f k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zmodFourierLevelWeight_eq_sum_powersetCard, Finset.mul_sum]
    have hfilt : Finset.univ.filter (fun S : Finset ι ↦ S.card = k) =
        (Finset.univ : Finset ι).powersetCard k := by
      ext S
      simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [toReal_zmodWalshPMF_apply, intersectSubsetCount_eq_combIntersectCount,
      (Finset.mem_powersetCard.mp hS).2, mul_comm]
  have hsplit : Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [← hfib, hgroup, hsplit, Finset.sum_insert (by simp), combIntersectCount_zero_right,
    Nat.cast_zero, zero_mul, zero_add]

/-- Complementary spectral-tail formula for $t$-influence when $t \le |\iota|$:
$t\text{-}\mathrm{inf}(f) = 1 - \binom{|\iota|}{t}^{-1} \sum_{k = 0}^{|\iota| - t}
\binom{|\iota| - k}{t}\,\widehat{p}_f(k)$. -/
theorem tInf_eq_one_sub_sum_zmodFourierLevelWeight (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    tInf f t =
      1 -
        (∑ k ∈ Finset.range (Fintype.card ι - t + 1),
          (Nat.choose (Fintype.card ι - k) t : ℝ) * zmodFourierLevelWeight f k) /
          (Nat.choose (Fintype.card ι) t : ℝ) := by
  let n := Fintype.card ι
  have hpos : (0 : ℝ) < (Nat.choose n t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hcomb_cast : ∀ k : ℕ,
      (combIntersectCount n t k : ℝ) = (Nat.choose n t : ℝ) - (Nat.choose (n - k) t : ℝ) := by
    intro k
    have hle : Nat.choose (n - k) t ≤ Nat.choose n t := Nat.choose_le_choose t (Nat.sub_le n k)
    rw [combIntersectCount_def, Nat.cast_sub hle]
  have hnum :
      (∑ k ∈ Finset.Icc 1 n, (combIntersectCount n t k : ℝ) * zmodFourierLevelWeight f k) =
        (Nat.choose n t : ℝ) -
          ∑ k ∈ Finset.range (n - t + 1),
            (Nat.choose (n - k) t : ℝ) * zmodFourierLevelWeight f k := by
    have h0 :
        (∑ k ∈ Finset.Icc 1 n, (combIntersectCount n t k : ℝ) * zmodFourierLevelWeight f k) =
          ∑ k ∈ Finset.range (n + 1),
            (combIntersectCount n t k : ℝ) * zmodFourierLevelWeight f k := by
      rw [hsplit, Finset.sum_insert (by simp), combIntersectCount_zero_right, Nat.cast_zero,
        zero_mul, zero_add]
    have htot : ∑ k ∈ Finset.range (n + 1), zmodFourierLevelWeight f k = 1 :=
      sum_zmodFourierLevelWeight_eq_one f
    rw [h0]
    simp_rw [hcomb_cast, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, htot, mul_one]
    congr 1
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnk ↦ ?_
    rw [Finset.mem_range] at hk hnk
    by_cases ht0 : t = 0
    · omega
    · have hlt : n - k < t := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [tInf_eq_sum_zmodFourierLevelWeight, hnum, sub_div, div_self hpos.ne']

end TotalInfluenceSpectral

/-! ### Generalized Poincaré Inequality, Extremality, and Monotonicity -/

section PoincareExtremalAndMonotonicity

variable {ι : Type*} [Fintype ι]

private lemma sub_mul_choose_eq_mul_choose_sub_one (n t : ℕ) (ht : t ≤ n) (hn : 1 ≤ n) :
    (n - t) * Nat.choose n t = n * Nat.choose (n - 1) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  cases t with
  | zero => simp
  | succ t =>
    have h1 : Nat.choose m (t + 1) * (t + 1) = Nat.choose m t * (m - t) :=
      Nat.choose_succ_right_eq m t
    have h2 : Nat.choose (m + 1) (t + 1) = Nat.choose m t + Nat.choose m (t + 1) :=
      Nat.choose_succ_succ m t
    have hle : t ≤ m := by omega
    have hsub : m + 1 - (t + 1) = m - t := by omega
    rw [hsub, h2]
    nlinarith [show t + 1 + (m - t) = m + 1 by omega]

/-- Generalized discrete Poincaré inequality for $t$-influence:
for $t \le |\iota|$, $\frac{4t}{|\iota|}\,\mathrm{Var}(f) \le t\text{-}\mathrm{inf}(f)$. -/
theorem poincare_tInf (f : (ι → ZMod 2) → ZMod 2) {t : ℕ} (ht : t ≤ Fintype.card ι) :
    4 * (t : ℝ) / (Fintype.card ι : ℝ) * zmodVar f ≤ tInf f t := by
  let n := Fintype.card ι
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp [tInf_zero]
  · have hn_pos : 0 < n := lt_of_lt_of_le ht_pos ht
    have hchoose_pos : (0 : ℝ) < (Nat.choose n t : ℝ) := by exact_mod_cast Nat.choose_pos ht
    have hn_cast : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hnat : ∀ k : ℕ, 1 ≤ k → t * Nat.choose n t ≤ n * combIntersectCount n t k := by
      intro k hk
      have hle1 : Nat.choose (n - k) t ≤ Nat.choose (n - 1) t :=
        Nat.choose_le_choose t (Nat.sub_le_sub_left hk n)
      have hle2 : n * Nat.choose (n - k) t ≤ (n - t) * Nat.choose n t := by
        calc n * Nat.choose (n - k) t
            ≤ n * Nat.choose (n - 1) t := Nat.mul_le_mul_left n hle1
          _ = (n - t) * Nat.choose n t := (sub_mul_choose_eq_mul_choose_sub_one n t ht hn_pos).symm
      rw [combIntersectCount_def, Nat.mul_sub_left_distrib]
      have hsub : n * Nat.choose n t - (n - t) * Nat.choose n t = t * Nat.choose n t := by
        rw [← Nat.mul_sub_right_distrib]
        congr 1
        omega
      omega
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        (t : ℝ) / (n : ℝ) * zmodFourierLevelWeight f k ≤
          ((combIntersectCount n t k : ℝ) * zmodFourierLevelWeight f k) /
            (Nat.choose n t : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hreal : (t : ℝ) * (Nat.choose n t : ℝ) ≤ (combIntersectCount n t k : ℝ) * (n : ℝ) := by
        rw [mul_comm (combIntersectCount n t k : ℝ)]
        exact_mod_cast hnat k hk1
      have hdiv : (t : ℝ) / (n : ℝ) ≤ (combIntersectCount n t k : ℝ) / (Nat.choose n t : ℝ) :=
        (div_le_div_iff₀ hn_cast hchoose_pos).mpr hreal
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hdiv (zmodFourierLevelWeight_nonneg f k)
    have hsum_level :
        ∑ k ∈ Finset.Icc 1 n, zmodFourierLevelWeight f k = 4 * zmodVar f := by
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have htot := sum_zmodFourierLevelWeight_eq_one f
      change ∑ k ∈ Finset.range (n + 1), zmodFourierLevelWeight f k = 1 at htot
      rw [hsplit, Finset.sum_insert (by simp)] at htot
      rw [← one_sub_zmodFourierLevelWeight_zero]
      linarith
    calc 4 * (t : ℝ) / (n : ℝ) * zmodVar f
        = (t : ℝ) / (n : ℝ) * (4 * zmodVar f) := by ring
      _ = (t : ℝ) / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, zmodFourierLevelWeight f k := by
          rw [hsum_level]
      _ = ∑ k ∈ Finset.Icc 1 n, (t : ℝ) / (n : ℝ) * zmodFourierLevelWeight f k := Finset.mul_sum ..
      _ ≤ ∑ k ∈ Finset.Icc 1 n,
            ((combIntersectCount n t k : ℝ) * zmodFourierLevelWeight f k) /
              (Nat.choose n t : ℝ) := Finset.sum_le_sum hterm
      _ = tInf f t := by rw [tInf_eq_sum_zmodFourierLevelWeight, Finset.sum_div]

/-- Full-order $|\iota|$-influence equals four times the uniform variance:
$|\iota|\text{-}\mathrm{inf}(f) = 4\,\mathrm{Var}(f)$. -/
theorem tInf_card_eq_four_mul_zmodVar (f : (ι → ZMod 2) → ZMod 2) :
    tInf f (Fintype.card ι) = 4 * zmodVar f := by
  rw [tInf_eq_one_sub_sum_zmodFourierLevelWeight f le_rfl, Nat.sub_self, zero_add,
    Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.choose_self, Nat.cast_one,
    one_mul, div_one, one_sub_zmodFourierLevelWeight_zero]

/-- Characterization of maximal $t$-influence: for $t \le |\iota|$,
$t\text{-}\mathrm{inf}(f) = 1$ if and only if $f$ is $(|\iota| - t)$-resilient. -/
theorem tInf_eq_one_iff_isResilient (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    tInf f t = 1 ↔ IsResilient (Fintype.card ι - t) f := by
  let n := Fintype.card ι
  have hchoose_pos : (0 : ℝ) < (Nat.choose n t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  rw [tInf_eq_one_sub_sum_zmodFourierLevelWeight f ht, sub_eq_self, div_eq_zero_iff,
    or_iff_left hchoose_pos.ne', Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (zmodFourierLevelWeight_nonneg f k),
    isResilient_iff_forall_zmodFourierLevelWeight_eq_zero]
  constructor
  · intro h k hk
    have hk_mem : k ∈ Finset.range (n - t + 1) := Finset.mem_range.mpr (by omega)
    have hmul := h k hk_mem
    have hpos_coeff : (0 : ℝ) < (Nat.choose (n - k) t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ n - k)
    exact (mul_eq_zero.mp hmul).resolve_left hpos_coeff.ne'
  · intro h k hk
    rw [Finset.mem_range] at hk
    rw [h k (by omega), mul_zero]

/-- Characterization of minimal $t$-influence: for $1 \le t \le |\iota|$,
$t\text{-}\mathrm{inf}(f) = 0$ if and only if $f$ is constant. -/
theorem tInf_eq_zero_iff_const (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ Fintype.card ι) :
    tInf f t = 0 ↔ ∃ c : ZMod 2, ∀ x : ι → ZMod 2, f x = c := by
  let n := Fintype.card ι
  have hchoose_pos : (0 : ℝ) < (Nat.choose n t : ℝ) := by exact_mod_cast Nat.choose_pos ht₂
  rw [tInf_eq_sum_zmodFourierLevelWeight, div_eq_zero_iff, or_iff_left hchoose_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (zmodFourierLevelWeight_nonneg f k),
    ← zmodFourierLevelWeight_zero_eq_one_iff_const]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have htot := sum_zmodFourierLevelWeight_eq_one f
  change ∑ k ∈ Finset.range (n + 1), zmodFourierLevelWeight f k = 1 at htot
  rw [hsplit, Finset.sum_insert (by simp)] at htot
  constructor
  · intro h
    have hzero : ∀ k ∈ Finset.Icc 1 n, zmodFourierLevelWeight f k = 0 := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpos : (0 : ℝ) < (combIntersectCount n t k : ℝ) := by
        exact_mod_cast combIntersectCount_pos hk1 ht₁ ht₂
      exact (mul_eq_zero.mp (h k hk)).resolve_left hpos.ne'
    have hsum0 : ∑ k ∈ Finset.Icc 1 n, zmodFourierLevelWeight f k = 0 :=
      Finset.sum_eq_zero hzero
    linarith
  · intro hw0 k hk
    have hsum0 : ∑ i ∈ Finset.Icc 1 n, zmodFourierLevelWeight f i = 0 := by linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      zmodFourierLevelWeight_nonneg f i).mp hsum0 k hk
    rw [hi0, mul_zero]

private lemma choose_succ_mul_choose_le (n t k : ℕ) :
    Nat.choose (n - k) (t + 1) * Nat.choose n t ≤
      Nat.choose (n - k) t * Nat.choose n (t + 1) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos t)
  have h1 : Nat.choose (n - k) (t + 1) * Nat.choose n t * (t + 1) =
      Nat.choose (n - k) t * (n - k - t) * Nat.choose n t := by
    rw [mul_right_comm, Nat.choose_succ_right_eq (n - k) t]
  have h2 : Nat.choose (n - k) t * Nat.choose n (t + 1) * (t + 1) =
      Nat.choose (n - k) t * (n - t) * Nat.choose n t := by
    rw [mul_assoc, Nat.choose_succ_right_eq n t]
    ring
  rw [h1, h2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.sub_le n k) t))

/-- Step monotonicity of $t$-influence: for $t < |\iota|$,
$t\text{-}\mathrm{inf}(f) \le (t + 1)\text{-}\mathrm{inf}(f)$. -/
theorem tInf_le_tInf_succ (f : (ι → ZMod 2) → ZMod 2) {t : ℕ} (ht : t < Fintype.card ι) :
    tInf f t ≤ tInf f (t + 1) := by
  have ht_le : t ≤ Fintype.card ι := ht.le
  have hts_le : t + 1 ≤ Fintype.card ι := ht
  have hc1 : (0 : ℝ) < (Nat.choose (Fintype.card ι) t : ℝ) := by
    exact_mod_cast Nat.choose_pos ht_le
  have hc2 : (0 : ℝ) < (Nat.choose (Fintype.card ι) (t + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hts_le
  rw [tInf_eq_one_sub_sum_zmodFourierLevelWeight f ht_le,
    tInf_eq_one_sub_sum_zmodFourierLevelWeight f hts_le, sub_le_sub_iff_left,
    Finset.sum_div, Finset.sum_div]
  have hrange : Fintype.card ι - t + 1 = (Fintype.card ι - (t + 1) + 1) + 1 := by omega
  conv_rhs => rw [hrange, Finset.sum_range_succ]
  have hlast : 0 ≤ ((Nat.choose (Fintype.card ι - (Fintype.card ι - (t + 1) + 1)) t : ℝ) *
      zmodFourierLevelWeight f (Fintype.card ι - (t + 1) + 1)) /
      (Nat.choose (Fintype.card ι) t : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (zmodFourierLevelWeight_nonneg f _)) hc1.le
  have hsum :
      (∑ k ∈ Finset.range (Fintype.card ι - (t + 1) + 1),
          ((Nat.choose (Fintype.card ι - k) (t + 1) : ℝ) * zmodFourierLevelWeight f k) /
            (Nat.choose (Fintype.card ι) (t + 1) : ℝ)) ≤
        ∑ k ∈ Finset.range (Fintype.card ι - (t + 1) + 1),
          ((Nat.choose (Fintype.card ι - k) t : ℝ) * zmodFourierLevelWeight f k) /
            (Nat.choose (Fintype.card ι) t : ℝ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hnat :
        (Nat.choose (Fintype.card ι - k) (t + 1) : ℝ) * (Nat.choose (Fintype.card ι) t : ℝ) ≤
          (Nat.choose (Fintype.card ι - k) t : ℝ) * (Nat.choose (Fintype.card ι) (t + 1) : ℝ) := by
      exact_mod_cast choose_succ_mul_choose_le (Fintype.card ι) t k
    have hdiv :
        (Nat.choose (Fintype.card ι - k) (t + 1) : ℝ) /
            (Nat.choose (Fintype.card ι) (t + 1) : ℝ) ≤
          (Nat.choose (Fintype.card ι - k) t : ℝ) / (Nat.choose (Fintype.card ι) t : ℝ) :=
      (div_le_div_iff₀ hc2 hc1).mpr hnat
    rw [mul_div_right_comm, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hdiv (zmodFourierLevelWeight_nonneg f k)
  linarith

/-- Monotonicity of $t$-influence: for $t_1 \le t_2 \le |\iota|$,
$t_1\text{-}\mathrm{inf}(f) \le t_2\text{-}\mathrm{inf}(f)$. -/
theorem tInf_mono (f : (ι → ZMod 2) → ZMod 2) {t₁ t₂ : ℕ} (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ Fintype.card ι) :
    tInf f t₁ ≤ tInf f t₂ := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.eq_zero_of_le_zero ht₁₂
    exact le_rfl
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le ht₁₂ with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le ht₂)).trans
        (tInf_le_tInf_succ f ht₂)

end PoincareExtremalAndMonotonicity

/-! ### Fourier Spectral Tail Weight and Concentration Bounds -/

section Concentration

variable {ι : Type*} [Fintype ι]

/-- Fourier spectral tail weight $\sum_{i = k}^{|\iota|} \widehat{p}_f(i)$ of a Boolean function
$f : (\iota \to \mathrm{ZMod}\,2) \to \mathrm{ZMod}\,2$. -/
def zmodFourierTailWeight (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc k (Fintype.card ι), zmodFourierLevelWeight f i

/-- Definitional unfolding of `BooleanFunction.zmodFourierTailWeight`. -/
lemma zmodFourierTailWeight_def (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) :
    zmodFourierTailWeight f k =
      ∑ i ∈ Finset.Icc k (Fintype.card ι), zmodFourierLevelWeight f i := rfl

/-- Nonnegativity of `BooleanFunction.zmodFourierTailWeight`. -/
lemma zmodFourierTailWeight_nonneg (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) :
    0 ≤ zmodFourierTailWeight f k :=
  Finset.sum_nonneg fun i _ ↦ zmodFourierLevelWeight_nonneg f i

/-- Total Fourier tail weight is at most $1$. -/
lemma zmodFourierTailWeight_le_one (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) :
    zmodFourierTailWeight f k ≤ 1 := by
  rw [zmodFourierTailWeight_def, ← sum_zmodFourierLevelWeight_eq_one f]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ zmodFourierLevelWeight_nonneg f i
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2)

/-- At $k = 0$, the Fourier tail weight equals $1$. -/
@[simp] lemma zmodFourierTailWeight_zero (f : (ι → ZMod 2) → ZMod 2) :
    zmodFourierTailWeight f 0 = 1 := by
  rw [zmodFourierTailWeight_def, ← sum_zmodFourierLevelWeight_eq_one f]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and, Nat.lt_succ_iff]

/-- Above $|\iota|$, the Fourier tail weight vanishes. -/
lemma zmodFourierTailWeight_of_card_lt (f : (ι → ZMod 2) → ZMod 2) {k : ℕ}
    (hk : Fintype.card ι < k) :
    zmodFourierTailWeight f k = 0 := by
  rw [zmodFourierTailWeight_def, Finset.Icc_eq_empty_of_lt hk, Finset.sum_empty]

/-- Antitonicity of `BooleanFunction.zmodFourierTailWeight` in the cutoff $k$. -/
lemma zmodFourierTailWeight_anti (f : (ι → ZMod 2) → ZMod 2) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    zmodFourierTailWeight f k₂ ≤ zmodFourierTailWeight f k₁ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hk)
    fun i _ _ ↦ zmodFourierLevelWeight_nonneg f i

/-- Predicate asserting that the Walsh–Fourier spectrum of $f$ is $\varepsilon$-concentrated on
coefficients of weights below $k$,
i.e., $\sum_{i = k}^{|\iota|} \widehat{p}_f(i) \le \varepsilon$. -/
def IsFourierSpectrumConcentrated (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) (ε : ℝ) : Prop :=
  zmodFourierTailWeight f k ≤ ε

/-- Definitional unfolding of `BooleanFunction.IsFourierSpectrumConcentrated`. -/
lemma isFourierSpectrumConcentrated_def (f : (ι → ZMod 2) → ZMod 2) (k : ℕ) (ε : ℝ) :
    IsFourierSpectrumConcentrated f k ε = (zmodFourierTailWeight f k ≤ ε) := rfl

/-- Characterization of `BooleanFunction.IsFourierSpectrumConcentrated` via
`BooleanFunction.zmodFourierTailWeight`. -/
@[simp, grind =]
lemma isFourierSpectrumConcentrated_iff {f : (ι → ZMod 2) → ZMod 2} {k : ℕ} {ε : ℝ} :
    IsFourierSpectrumConcentrated f k ε ↔ zmodFourierTailWeight f k ≤ ε := Iff.rfl

private lemma choose_mul_factorial_le_pow (m t : ℕ) :
    Nat.choose m t * Nat.factorial t ≤ m ^ t := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow m t

private lemma pow_sub_add_one_le_choose_mul_factorial {n t : ℕ} (ht : t ≤ n) :
    (n - t + 1) ^ t ≤ Nat.choose n t * Nat.factorial t := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  rw [show (n - t + 1) ^ t = ∏ _i ∈ Finset.range t, (n - t + 1) by simp]
  refine Finset.prod_le_prod fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  omega

/-- General spectral concentration theorem from $t$-influence: for $1 \le t \le |\iota|$,
$t\text{-}\mathrm{inf}(f) \le \varepsilon$, and any integer $k \ge 1$ satisfying
$k \ge t - 1 + (|\iota| - t + 1)\bigl(1 - (1 - t\text{-}\mathrm{inf}(f)/\varepsilon)^{1/t}\bigr)$,
the Fourier spectrum of $f$ satisfies $\sum_{i = k}^{|\iota|} \widehat{p}_f(i) \le \varepsilon$. -/
theorem isFourierSpectrumConcentrated_of_bound (f : (ι → ZMod 2) → ZMod 2)
    {t k : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ Fintype.card ι)
    {ε : ℝ} (hε : tInf f t ≤ ε) (hk₁ : 1 ≤ k)
    (hk_bound : (t : ℝ) - 1 + ((Fintype.card ι : ℝ) - t + 1) *
      (1 - (1 - tInf f t / ε) ^ ((t : ℝ)⁻¹)) ≤ (k : ℝ)) :
    IsFourierSpectrumConcentrated f k ε := by
  let n := Fintype.card ι
  rw [isFourierSpectrumConcentrated_iff]
  rcases (tInf_nonneg f t).eq_or_lt with h0 | hpos
  · have hconst := (tInf_eq_zero_iff_const f ht₁ ht₂).mp h0.symm
    have hw0 : zmodFourierLevelWeight f 0 = 1 :=
      (zmodFourierLevelWeight_zero_eq_one_iff_const f).mpr hconst
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have htot := sum_zmodFourierLevelWeight_eq_one f
    change ∑ i ∈ Finset.range (n + 1), zmodFourierLevelWeight f i = 1 at htot
    rw [hsplit, Finset.sum_insert (by simp), hw0] at htot
    have htail1 : zmodFourierTailWeight f 1 = 0 := by
      rw [zmodFourierTailWeight_def]
      linarith
    have htailk : zmodFourierTailWeight f k ≤ 0 :=
      (zmodFourierTailWeight_anti f hk₁).trans_eq htail1
    have hε_nn : 0 ≤ ε := h0.trans_le hε
    exact htailk.trans hε_nn
  · have hε_pos : 0 < ε := hpos.trans_le hε
    rcases lt_or_ge n k with hlt | hle
    · rw [zmodFourierTailWeight_of_card_lt f hlt]
      exact hε_pos.le
    · let x : ℝ := tInf f t / ε
      have hx_le : x ≤ 1 := (div_le_one hε_pos).mpr hε
      have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
      have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      have hsub_le : (n : ℝ) - (k : ℝ) ≤ ((n : ℝ) - t + 1) * (1 - x) ^ ((t : ℝ)⁻¹) := by
        have hk' : (n : ℝ) - ((n : ℝ) - t + 1) * (1 - x) ^ ((t : ℝ)⁻¹) ≤ (k : ℝ) := by
          linarith [hk_bound]
        linarith
      have hcast_nk : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hle]
      have hcast_nt1 : (n : ℝ) - (t : ℝ) + 1 = ((n - t + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub ht₂, Nat.cast_one]
      rw [hcast_nk, hcast_nt1] at hsub_le
      have hpow_le : ((n - k : ℕ) : ℝ) ^ t ≤ ((n - t + 1 : ℕ) : ℝ) ^ t * (1 - x) := by
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hsub_le t
        have hrpow : (((1 - x) ^ ((t : ℝ)⁻¹)) ^ t) = 1 - x := by
          rw [← Real.rpow_natCast ((1 - x) ^ ((t : ℝ)⁻¹)) t, ← Real.rpow_mul h1x_nn,
            inv_mul_cancel₀ ht_ne, Real.rpow_one]
        rwa [mul_pow, hrpow] at hpow
      have hch1 : (Nat.choose (n - k) t : ℝ) * (Nat.factorial t : ℝ) ≤ ((n - k : ℕ) : ℝ) ^ t := by
        exact_mod_cast choose_mul_factorial_le_pow (n - k) t
      have hch2 : ((n - t + 1 : ℕ) : ℝ) ^ t ≤ (Nat.choose n t : ℝ) * (Nat.factorial t : ℝ) := by
        exact_mod_cast pow_sub_add_one_le_choose_mul_factorial ht₂
      have hfac_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := by
        exact_mod_cast Nat.factorial_pos t
      have hchoose_nk_le : (Nat.choose (n - k) t : ℝ) ≤ (Nat.choose n t : ℝ) * (1 - x) := by
        have hmul_le : (Nat.choose (n - k) t : ℝ) * (Nat.factorial t : ℝ) ≤
            (Nat.choose n t : ℝ) * (1 - x) * (Nat.factorial t : ℝ) := by
          calc (Nat.choose (n - k) t : ℝ) * (Nat.factorial t : ℝ)
              ≤ ((n - k : ℕ) : ℝ) ^ t := hch1
            _ ≤ ((n - t + 1 : ℕ) : ℝ) ^ t * (1 - x) := hpow_le
            _ ≤ ((Nat.choose n t : ℝ) * (Nat.factorial t : ℝ)) * (1 - x) :=
                mul_le_mul_of_nonneg_right hch2 h1x_nn
            _ = (Nat.choose n t : ℝ) * (1 - x) * (Nat.factorial t : ℝ) := by ring
        exact le_of_mul_le_mul_right hmul_le hfac_pos
      have hcomb_ge : (Nat.choose n t : ℝ) * x ≤ (combIntersectCount n t k : ℝ) := by
        have hsub : Nat.choose (n - k) t ≤ Nat.choose n t :=
          Nat.choose_le_choose t (Nat.sub_le n k)
        rw [combIntersectCount_def, Nat.cast_sub hsub]
        linarith
      have hchoose_pos : (0 : ℝ) < (Nat.choose n t : ℝ) := by
        exact_mod_cast Nat.choose_pos ht₂
      have htinf_mul : (Nat.choose n t : ℝ) * tInf f t =
          ∑ i ∈ Finset.Icc 1 n, (combIntersectCount n t i : ℝ) * zmodFourierLevelWeight f i := by
        rw [tInf_eq_sum_zmodFourierLevelWeight, mul_div_cancel₀ _ hchoose_pos.ne']
      have htail_bound :
          (Nat.choose n t : ℝ) * x * zmodFourierTailWeight f k ≤
            (Nat.choose n t : ℝ) * tInf f t := by
        calc (Nat.choose n t : ℝ) * x * zmodFourierTailWeight f k
            ≤ (combIntersectCount n t k : ℝ) * zmodFourierTailWeight f k :=
              mul_le_mul_of_nonneg_right hcomb_ge (zmodFourierTailWeight_nonneg f k)
          _ = ∑ i ∈ Finset.Icc k n,
                (combIntersectCount n t k : ℝ) * zmodFourierLevelWeight f i := by
              rw [zmodFourierTailWeight_def, Finset.mul_sum]
          _ ≤ ∑ i ∈ Finset.Icc k n,
                (combIntersectCount n t i : ℝ) * zmodFourierLevelWeight f i := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hki : k ≤ i := (Finset.mem_Icc.mp hi).1
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast combIntersectCount_mono hki)
                (zmodFourierLevelWeight_nonneg f i)
          _ ≤ ∑ i ∈ Finset.Icc 1 n,
                (combIntersectCount n t i : ℝ) * zmodFourierLevelWeight f i := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hk₁)
                fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (zmodFourierLevelWeight_nonneg f i)
          _ = (Nat.choose n t : ℝ) * tInf f t := htinf_mul.symm
      have hpos_prod : 0 < (Nat.choose n t : ℝ) * tInf f t := mul_pos hchoose_pos hpos
      have hdiv_le : (Nat.choose n t : ℝ) * tInf f t * (zmodFourierTailWeight f k / ε) ≤
          (Nat.choose n t : ℝ) * tInf f t * 1 := by
        calc (Nat.choose n t : ℝ) * tInf f t * (zmodFourierTailWeight f k / ε)
            = (Nat.choose n t : ℝ) * x * zmodFourierTailWeight f k := by
              dsimp [x]; ring
          _ ≤ (Nat.choose n t : ℝ) * tInf f t := htail_bound
          _ = (Nat.choose n t : ℝ) * tInf f t * 1 := (mul_one _).symm
      have htail_div : zmodFourierTailWeight f k / ε ≤ 1 := le_of_mul_le_mul_left hdiv_le hpos_prod
      exact (div_le_one hε_pos).mp htail_div

private lemma exists_concThreshold (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ Fintype.card ι) {ε : ℝ} (hε : tInf f t ≤ ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      (t : ℝ) - 1 + ((Fintype.card ι : ℝ) - t + 1) *
        (1 - (1 - tInf f t / ε) ^ ((t : ℝ)⁻¹)) ≤ (k : ℝ) := by
  let n := Fintype.card ι
  refine ⟨n, ht₁.trans ht₂, ?_⟩
  have hnt : 0 ≤ (n : ℝ) - (t : ℝ) + 1 := by
    have ht_real : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht₂
    linarith
  have hone_sub_le : 1 - (1 - tInf f t / ε) ^ ((t : ℝ)⁻¹) ≤ 1 := by
    have hrpow_nn : 0 ≤ (1 - tInf f t / ε) ^ ((t : ℝ)⁻¹) := by
      rcases (tInf_nonneg f t).eq_or_lt with h0 | hpos
      · rw [← h0, zero_div, sub_zero, Real.one_rpow]
        exact zero_le_one
      · have hε_pos : 0 < ε := hpos.trans_le hε
        exact Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hε_pos).mpr hε)) _
    linarith
  calc (t : ℝ) - 1 + ((n : ℝ) - t + 1) * (1 - (1 - tInf f t / ε) ^ ((t : ℝ)⁻¹))
      ≤ (t : ℝ) - 1 + ((n : ℝ) - t + 1) * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hone_sub_le hnt) _
    _ = (n : ℝ) := by ring

/-- Least-positive-integer (`Nat.find`) formulation of spectral concentration: for
$1 \le t \le |\iota|$ and $t\text{-}\mathrm{inf}(f) \le \varepsilon$, the least integer $k \ge 1$
satisfying $k \ge t - 1 + (|\iota| - t + 1)(1 - (1 - t\text{-}\mathrm{inf}(f)/\varepsilon)^{1/t})$
exists, is minimal, and witnesses `BooleanFunction.IsFourierSpectrumConcentrated f k ε`. -/
theorem isFourierSpectrumConcentrated_natFind (f : (ι → ZMod 2) → ZMod 2) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ Fintype.card ι) {ε : ℝ} (hε : tInf f t ≤ ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((t : ℝ) - 1 + ((Fintype.card ι : ℝ) - t + 1) *
        (1 - (1 - tInf f t / ε) ^ ((t : ℝ)⁻¹)) ≤ (k : ℝ)) ∧
      (∀ m : ℕ, 1 ≤ m →
        (t : ℝ) - 1 + ((Fintype.card ι : ℝ) - t + 1) *
          (1 - (1 - tInf f t / ε) ^ ((t : ℝ)⁻¹)) ≤ (m : ℝ) → k ≤ m) ∧
      IsFourierSpectrumConcentrated f k ε := by
  classical
  have hex := exists_concThreshold f ht₁ ht₂ hε
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_, ?_⟩
  · intro m hm₁ hm₂
    exact Nat.find_min' hex ⟨hm₁, hm₂⟩
  · exact isFourierSpectrumConcentrated_of_bound f ht₁ ht₂ hε (Nat.find_spec hex).1
      (Nat.find_spec hex).2

/-- Specialization of spectral concentration to $t = 1$: for $1 \le |\iota|$,
$1\text{-}\mathrm{inf}(f) \le \varepsilon$, and any $k \ge 1$ with
$|\iota| \cdot 1\text{-}\mathrm{inf}(f) / \varepsilon \le k$, the Fourier spectrum of $f$ is
$\varepsilon$-concentrated below $k$. -/
theorem isFourierSpectrumConcentrated_one (f : (ι → ZMod 2) → ZMod 2)
    (hcard : 1 ≤ Fintype.card ι) {k : ℕ} {ε : ℝ} (hε : tInf f 1 ≤ ε) (hk₁ : 1 ≤ k)
    (hk_bound : (Fintype.card ι : ℝ) * (tInf f 1 / ε) ≤ (k : ℝ)) :
    IsFourierSpectrumConcentrated f k ε := by
  refine isFourierSpectrumConcentrated_of_bound f (t := 1) le_rfl hcard hε hk₁ ?_
  simpa using hk_bound

/-- Total-influence form of the $t = 1$ spectral concentration bound: for $1 \le |\iota|$,
$\mathrm{inf}(f) / |\iota| \le \varepsilon$, and any $k \ge 1$ with
$\mathrm{inf}(f) / \varepsilon \le k$, the Fourier spectrum of $f$ is $\varepsilon$-concentrated
below $k$. -/
theorem isFourierSpectrumConcentrated_one_totalVarInf (f : (ι → ZMod 2) → ZMod 2)
    (hcard : 1 ≤ Fintype.card ι) {k : ℕ} {ε : ℝ}
    (hε : totalVarInf f / (Fintype.card ι : ℝ) ≤ ε) (hk₁ : 1 ≤ k)
    (hk_bound : totalVarInf f / ε ≤ (k : ℝ)) :
    IsFourierSpectrumConcentrated f k ε := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have ht1 : tInf f 1 = totalVarInf f / (Fintype.card ι : ℝ) :=
    tInf_one_eq_totalVarInf_div_card f
  refine isFourierSpectrumConcentrated_one f hcard (ht1 ▸ hε) hk₁ ?_
  rw [ht1]
  calc (Fintype.card ι : ℝ) * (totalVarInf f / (Fintype.card ι : ℝ) / ε)
      = totalVarInf f / ε := by field_simp [hn_pos.ne']
    _ ≤ (k : ℝ) := hk_bound

end Concentration

/-! ### Non-Vacuity and Separation Witnesses on `Fin 2 → ZMod 2` -/

section Witnesses

private lemma sum_fin2_zmod2_cube (g : (Fin 2 → ZMod 2) → ℝ) :
    (@Finset.univ (Fin 2 → ZMod 2) instFintypeZModCube).sum g =
      ∑ a : ZMod 2, ∑ b : ZMod 2, g ((finTwoArrowEquiv (ZMod 2)).symm (a, b)) := by
  rw [Subsingleton.elim (instFintypeZModCube (κ := Fin 2)) Pi.instFintype,
    ← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]

private lemma zmodWalshTransform_xorTwoZMod (u : Fin 2 → ZMod 2) :
    zmodWalshTransform xorTwoZMod u = if u = 1 then 1 else 0 := by
  have h1 : zmodWalshTransform xorTwoZMod (1 : Fin 2 → ZMod 2) = 1 := by
    rw [zmodWalshTransform_apply, zmodFourier_apply, sum_fin2_zmod2_cube]
    simp_rw [xorTwoZMod_def, dotProduct, Fin.sum_univ_two, finTwoArrowEquiv_symm_apply,
      Pi.one_apply, mul_one, ← zmod2Sign_add]
    have hself : ∀ a b : ZMod 2, (a + b) + (a + b) = 0 := fun a b ↦ by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
    simp_rw [hself, zmod2Sign_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    norm_num
  split_ifs with hu
  · subst hu; exact h1
  · have hsum := sum_zmodWalshTransform_sq xorTwoZMod
    rw [Subsingleton.elim (instFintypeZModCube (κ := Fin 2)) Pi.instFintype] at hsum
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 2 → ZMod 2))
      (fun v ↦ zmodWalshTransform xorTwoZMod v ^ 2) (Finset.mem_univ (1 : Fin 2 → ZMod 2))
    rw [h1, one_pow, hsum] at hsplit
    have herase : ∑ v ∈ Finset.univ.erase (1 : Fin 2 → ZMod 2),
        zmodWalshTransform xorTwoZMod v ^ 2 = 0 := by linarith
    have hu_sq : zmodWalshTransform xorTwoZMod u ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp herase u
        (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)
    exact sq_eq_zero_iff.mp hu_sq

/-- `BooleanFunction.xorTwoZMod` attains maximum $1$-influence: `tInf xorTwoZMod 1 = 1`. -/
theorem tInf_xorTwoZMod_one : tInf xorTwoZMod 1 = 1 := by
  rw [tInf_eq_one_iff_isResilient xorTwoZMod (by norm_num : 1 ≤ Fintype.card (Fin 2)),
    Fintype.card_fin]
  exact isResilient_one_xorTwoZMod

/-- `BooleanFunction.xorTwoZMod` attains maximum $2$-influence: `tInf xorTwoZMod 2 = 1`. -/
theorem tInf_xorTwoZMod_two : tInf xorTwoZMod 2 = 1 := by
  rw [tInf_eq_one_iff_isResilient xorTwoZMod (by norm_num : 2 ≤ Fintype.card (Fin 2)),
    Fintype.card_fin, Nat.sub_self]
  exact isResilient_one_xorTwoZMod.mono (by decide)

/-- Uniform variance of `BooleanFunction.xorTwoZMod` equals $1/4$. -/
theorem zmodVar_xorTwoZMod : zmodVar xorTwoZMod = 1 / 4 := by
  have hw0 : zmodWalshTransform xorTwoZMod 0 = 0 := by
    rw [zmodWalshTransform_xorTwoZMod, ite_eq_right]
    intro h0
    exact absurd (congrFun h0 0) (by decide)
  have h4 := four_mul_zmodVar_eq xorTwoZMod
  rw [hw0, zero_pow (by norm_num), sub_zero] at h4
  linarith

private lemma zmodWalshTransform_sq_andTwoZMod (u : Fin 2 → ZMod 2) :
    zmodWalshTransform andTwoZMod u ^ 2 = 1 / 4 := by
  have hbent := isZModBent_iff.mp isZModBent_andTwoZMod u
  rw [Fintype.card_fin] at hbent
  have hrpow : (2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = 1 / 2 := by
    rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  rw [← sq_abs, hbent, hrpow]
  norm_num

private lemma zmodFourierLevelWeight_andTwoZMod (k : ℕ) :
    zmodFourierLevelWeight andTwoZMod k = (Nat.choose 2 k : ℝ) / 4 := by
  rw [zmodFourierLevelWeight_eq_sum_powersetCard]
  simp_rw [zmodWalshTransform_sq_andTwoZMod]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Uniform variance of `BooleanFunction.andTwoZMod` equals $3/16$. -/
theorem zmodVar_andTwoZMod : zmodVar andTwoZMod = 3 / 16 := by
  have hw0 : zmodFourierLevelWeight andTwoZMod 0 = 1 / 4 := by
    rw [zmodFourierLevelWeight_andTwoZMod, Nat.choose_zero_right]
    norm_num
  linarith [one_sub_zmodFourierLevelWeight_zero andTwoZMod]

/-- Exact $1$-influence of `BooleanFunction.andTwoZMod`: `tInf andTwoZMod 1 = 1 / 2`. -/
theorem tInf_andTwoZMod_one : tInf andTwoZMod 1 = 1 / 2 := by
  rw [tInf_eq_sum_zmodFourierLevelWeight, Fintype.card_fin,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    combIntersectCount_one (by decide), combIntersectCount_one (by decide),
    zmodFourierLevelWeight_andTwoZMod 1, zmodFourierLevelWeight_andTwoZMod 2]
  norm_num

/-- Exact $2$-influence of `BooleanFunction.andTwoZMod`: `tInf andTwoZMod 2 = 3 / 4`. -/
theorem tInf_andTwoZMod_two : tInf andTwoZMod 2 = 3 / 4 := by
  have h := tInf_card_eq_four_mul_zmodVar andTwoZMod
  rw [Fintype.card_fin, zmodVar_andTwoZMod] at h
  linarith

/-- `BooleanFunction.andTwoZMod` exhibits a strict gap in the generalized Poincaré inequality at
$t = 1$: $\frac{4 \cdot 1}{2}\,\mathrm{Var}(\mathrm{andTwoZMod}) = 3/8 < 1/2 =
1\text{-}\mathrm{inf}(\mathrm{andTwoZMod})$. -/
theorem poincare_tInf_andTwoZMod_strict :
    4 * (1 : ℝ) / (Fintype.card (Fin 2) : ℝ) * zmodVar andTwoZMod < tInf andTwoZMod 1 := by
  rw [Fintype.card_fin, zmodVar_andTwoZMod, tInf_andTwoZMod_one]
  norm_num

/-- `BooleanFunction.andTwoZMod` exhibits strict monotonicity of $t$-influence from $t = 1$ to
$t = 2$: $1\text{-}\mathrm{inf}(\mathrm{andTwoZMod}) = 1/2 < 3/4 =
2\text{-}\mathrm{inf}(\mathrm{andTwoZMod})$. -/
theorem tInf_andTwoZMod_one_lt_two : tInf andTwoZMod 1 < tInf andTwoZMod 2 := by
  rw [tInf_andTwoZMod_one, tInf_andTwoZMod_two]
  norm_num

/-- `BooleanFunction.andTwoZMod` satisfies the nontrivial spectral concentration hypothesis at
$t = 1$, $\varepsilon = 3/4$, and threshold $k = 2$, witnessing
`BooleanFunction.isFourierSpectrumConcentrated_of_bound` with $\varepsilon < 1$ and
$0 < 1\text{-}\mathrm{inf}(f) < \varepsilon$. -/
theorem isFourierSpectrumConcentrated_andTwoZMod_witness :
    IsFourierSpectrumConcentrated andTwoZMod 2 (3 / 4 : ℝ) := by
  refine isFourierSpectrumConcentrated_of_bound andTwoZMod (t := 1) le_rfl
    (by norm_num : 1 ≤ Fintype.card (Fin 2)) ?_ (by norm_num : 1 ≤ 2) ?_
  · rw [tInf_andTwoZMod_one]
    norm_num
  · rw [Fintype.card_fin, tInf_andTwoZMod_one]
    norm_num

/-- Sharpness of the spectral concentration cutoff on `BooleanFunction.andTwoZMod` at
$\varepsilon = 1/2$: `k = 2` achieves $(1/2)$-concentration while `k = 1` does not. -/
theorem isFourierSpectrumConcentrated_andTwoZMod_sharp :
    IsFourierSpectrumConcentrated andTwoZMod 2 (1 / 2 : ℝ) ∧
      ¬ IsFourierSpectrumConcentrated andTwoZMod 1 (1 / 2 : ℝ) := by
  have h2 : zmodFourierTailWeight andTwoZMod 2 = 1 / 4 := by
    rw [zmodFourierTailWeight_def, Fintype.card_fin, Finset.Icc_self, Finset.sum_singleton,
      zmodFourierLevelWeight_andTwoZMod 2]
    norm_num
  have h1 : zmodFourierTailWeight andTwoZMod 1 = 3 / 4 := by
    rw [zmodFourierTailWeight_def, Fintype.card_fin, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), zmodFourierLevelWeight_andTwoZMod 1,
      zmodFourierLevelWeight_andTwoZMod 2]
    norm_num
  rw [isFourierSpectrumConcentrated_iff, isFourierSpectrumConcentrated_iff, h2, h1]
  constructor <;> norm_num

/-- Constant zero function on $\mathrm{Fin}\,2 \to \mathrm{ZMod}\,2$ has vanishing $1$-influence,
witnessing `BooleanFunction.tInf_eq_zero_iff_const`. -/
theorem tInf_const_zero_one : tInf (fun _ : Fin 2 → ZMod 2 ↦ 0) 1 = 0 :=
  (tInf_eq_zero_iff_const _ le_rfl (by norm_num : 1 ≤ Fintype.card (Fin 2))).mpr ⟨0, fun _ ↦ rfl⟩

end Witnesses

end Papers.arxiv_2107_08676
