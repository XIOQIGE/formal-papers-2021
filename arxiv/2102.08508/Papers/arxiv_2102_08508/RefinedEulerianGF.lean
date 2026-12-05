module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.EulerianEGF
import TauCeti.RingTheory.MvPowerSeries.Derivative

/-!
# Generating Functions for Refined and Symmetrized Eulerian Numbers

This module formalizes Section 2 of Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian
numbers and ballot permutations* (`arXiv:2102.08508v1`) under standard Lean axioms: Lemma 2.1
(`\label{BWlem}`), Equations (2.2)–(2.3) (`\label{ditui2}`, `\label{zuocha}`), Theorem 2.2
(`\label{yinliv2}`), Corollary 2.4 (`\label{utxy2}`), and Proposition 2.5 (`\label{utxy3}`).

## Main declarations

* `Papers.«arxiv-2102.08508».refinedEulerian_rec`,
  `Papers.«arxiv-2102.08508».refinedEulerian_rec_nat`,
  `Papers.«arxiv-2102.08508».refinedEulerian_rec_succ`,
  `Papers.«arxiv-2102.08508».refinedEulerian_succ_third`: Lemma 2.1 and Equations (2.2)–(2.3).
* `Papers.«arxiv-2102.08508».expTSubOneXY`, `Papers.«arxiv-2102.08508».expTSubOneXAddXY`,
  `Papers.«arxiv-2102.08508».subst_substTXAddXY_expTSubOneX`,
  `Papers.«arxiv-2102.08508».refinedEulerianGF_eq_subst`,
  `Papers.«arxiv-2102.08508».t_sub_exp_mul_refinedEulerianGF`,
  `Papers.«arxiv-2102.08508».refinedEulerianGF_eq_div`: Theorem 2.2 (`\label{yinliv2}`).
* `Papers.«arxiv-2102.08508».hatSymmRefinedGF_eq_add_shiftFlipTX`,
  `Papers.«arxiv-2102.08508».hatSymmRefinedGF_eq_subst`,
  `Papers.«arxiv-2102.08508».t_sub_exp_mul_hatSymmRefinedGF`,
  `Papers.«arxiv-2102.08508».hatSymmRefinedGF_eq_div`: Corollary 2.4 (`\label{utxy2}`).
* `Papers.«arxiv-2102.08508».two_mul_oddSymmRefinedGF_add_flipTX`,
  `Papers.«arxiv-2102.08508».oddSymmRefinedGF_add_flipTX`,
  `Papers.«arxiv-2102.08508».denom_mul_hatSymmRefinedGF_sub_neg`,
  `Papers.«arxiv-2102.08508».oddSymmRefinedGF_eq_diagonalUpperOp`,
  `Papers.«arxiv-2102.08508».constantCoeff_printed_bracketed_denom_eq_zero`,
  `Papers.«arxiv-2102.08508».printed_bracketed_denom_mul_ne`,
  `Papers.«arxiv-2102.08508».oddSymmRefinedGF_ne_printed_literal_denom`: Proposition 2.5
  (`\label{utxy3}`) and denominator counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 2, lines 283–433).

## Formalization notes

* In Section 2, Proposition 2.5 (`\label{utxy3}`, `main.tex` lines 412–413 and 423–424), the
  denominator of $(\hat{U}(t, x, y) - \hat{U}(t, -x, y)) / 2$ is typeset as
  `2\brk1{e^{(t-1)x(y+1)}}-1\brk1{t-e^{(t-1)x(y+1)}}`. Under the bracketed reading
  $2 (e^{(t-1) x (y+1)} - 1) (t - e^{(t-1) x (y+1)})$, the missing factor $t$ makes the constant
  term vanish (`constantCoeff_printed_bracketed_denom_eq_zero`) and falsifies the cleared
  relation at $t^0 x^1 y^1$ (`printed_bracketed_denom_mul_ne`). Under the literal brace expansion
  $3 e^{(t-1) x (y+1)} - t$, the $t^0 x^1 y^1$ coefficient is $2 / 3 \ne U(1, 0, 1) = 1$
  (`oddSymmRefinedGF_ne_printed_literal_denom`). Restoring $t$ yields
  $2 (t e^{(t-1) x (y+1)} - 1) (t - e^{(t-1) x (y+1)})$ (`oddSymmRefinedGF_eq_diagonalUpperOp`).
-/

public section
namespace Papers.arxiv_2102_08508
open MvPowerSeries Equiv Equiv.Perm

/-! ### 1. Second-letter recurrence for $A(n, d, j)$ (Lemma 2.1 & Equations (2.2)–(2.3)) -/

private lemma succAbove_lt_self_iff {m : ℕ} (p : Fin (m + 2)) (x : Fin (m + 1)) :
    p.succAbove x < p ↔ (x : ℕ) < (p : ℕ) := by
  by_cases hlt : x.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt p x hlt]; exact ⟨fun _ ↦ hlt, fun _ ↦ hlt⟩
  · have hle : p ≤ x.castSucc := not_lt.mp hlt; rw [Fin.succAbove_of_le_castSucc p x hle]
    exact ⟨fun h ↦ (lt_asymm h (lt_of_le_of_lt hle x.castSucc_lt_succ)).elim, fun h ↦ (hlt h).elim⟩

private noncomputable def insertFirstPerm {m : ℕ} (p : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    Perm (Fin (m + 2)) :=
  Equiv.ofBijective (Fin.cases p (fun i ↦ p.succAbove (τ i))) <|
    Finite.injective_iff_bijective.mp fun a b ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
      · exact fun _ ↦ rfl
      · exact fun hj ↦ (Fin.succAbove_ne p (τ j) hj.symm).elim
      · exact fun hj ↦ (Fin.succAbove_ne p (τ i) hj).elim
      · exact fun hij ↦ congrArg Fin.succ (τ.injective (@Fin.succAbove_right_injective _ p _ _ hij))

private lemma insertFirstPerm_injective {m : ℕ} (p : Fin (m + 2)) :
    Function.Injective (insertFirstPerm p) := fun _ _ h ↦ Equiv.ext fun i ↦
  @Fin.succAbove_right_injective _ p _ _ (Equiv.congr_fun h i.succ)

private lemma exists_insertFirstPerm {m : ℕ} (p : Fin (m + 2)) (σ : Perm (Fin (m + 2)))
    (h0 : σ 0 = p) : ∃ τ : Perm (Fin (m + 1)), insertFirstPerm p τ = σ := by
  have hex : ∀ i : Fin (m + 1), ∃ y : Fin (m + 1), p.succAbove y = σ i.succ := fun i ↦
    Fin.exists_succAbove_eq fun h ↦ Fin.succ_ne_zero i (σ.injective (h.trans h0.symm))
  let g : Fin (m + 1) → Fin (m + 1) := fun i ↦ (hex i).choose
  have hg : ∀ i, p.succAbove (g i) = σ i.succ := fun i ↦ (hex i).choose_spec
  have hginj : Function.Injective g := fun i j hij ↦
    Fin.succ_injective _ (σ.injective ((hg i).symm.trans (by rw [hij, hg j])))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
    Equiv.ext fun k ↦ Fin.cases h0.symm hg k⟩

private lemma descentCount_insertFirstPerm {m : ℕ} (p : Fin (m + 2)) (τ : Perm (Fin (m + 1))) :
    (insertFirstPerm p τ).descentCount = τ.descentCount + if (τ 0 : ℕ) < (p : ℕ) then 1 else 0 := by
  let σ : Perm (Fin (m + 2)) := insertFirstPerm p τ
  rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦ σ k.succ < σ k.castSucc
  let T : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ τ r.succ < τ r.castSucc
  have hsucc : ∀ r : Fin m, r.succ ∈ S ↔ r ∈ T := fun r ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Fin.strictMono_succAbove p).lt_iff_lt
  have hzero : (0 : Fin (m + 1)) ∈ S ↔ (τ 0 : ℕ) < (p : ℕ) := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact succAbove_lt_self_iff p (τ 0)
  by_cases h0 : (τ 0 : ℕ) < (p : ℕ)
  · have hS : S = insert 0 (T.map (Fin.succEmb m)) := by
      ext k; refine Fin.cases (by simp [hzero.mpr h0]) (fun r ↦ by simp [hsucc r]) k
    simp only [h0, ↓reduceIte]; change S.card = T.card + 1
    rw [hS, Finset.card_insert_of_notMem (by simp), Finset.card_map]
  · have hS : S = T.map (Fin.succEmb m) := by
      ext k; refine Fin.cases (by simp [mt hzero.mp h0]) (fun r ↦ by simp [hsucc r]) k
    simp only [h0, ↓reduceIte, add_zero]; change S.card = T.card; rw [hS, Finset.card_map]

/-- Second-letter descent recurrence for $A(n, d, j)$ in `ℕ` coordinates ($n \ge 2$,
$1 \le j \le n$, $d \le n - 1$):
$A(n, d, j) = \sum_{i=1}^{j-1} A(n - 1, d - 1, i) + \sum_{i=j+1}^{n} A(n - 1, d, i - 1)$. -/
theorem refinedEulerian_rec_nat {n d j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hdn : d ≤ n - 1) : refinedEulerian n d j =
      (∑ i ∈ Finset.Icc 1 (j - 1), refinedEulerian (n - 1 : ℕ) ((d : ℤ) - 1) i) +
        (∑ i ∈ Finset.Icc (j + 1) n, refinedEulerian (n - 1 : ℕ) d (i - 1 : ℕ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [refinedEulerian_natCast (by omega) d hj1 hjn, show m + 2 - 1 = m + 1 by omega]
  let p : Fin (m + 2) := ⟨j - 1, by omega⟩
  let A : Finset (Perm (Fin (m + 2))) :=
    Finset.univ.filter fun σ : Perm (Fin (m + 2)) ↦ σ.descentCount = d ∧ (σ 0 : ℕ) + 1 = j
  let B : Finset (Perm (Fin (m + 1))) := Finset.univ.filter fun τ : Perm (Fin (m + 1)) ↦
    τ.descentCount + (if (τ 0 : ℕ) < j - 1 then 1 else 0) = d
  have hAB : A.card = B.card := by
    symm; refine Finset.card_bij (fun τ _ ↦ insertFirstPerm p τ) (fun τ hτ ↦ ?_)
      (fun _ _ _ _ h ↦ insertFirstPerm_injective p h) (fun σ hσ ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [descentCount_insertFirstPerm]; simpa [p] using (Finset.mem_filter.mp hτ).2,
        by change (p : ℕ) + 1 = j; simp [p]; omega⟩
    · obtain ⟨hdes, h0⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨τ, rfl⟩ := exists_insertFirstPerm p σ (Fin.ext (by simp [p]; omega))
      rw [descentCount_insertFirstPerm] at hdes
      exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [p] using hdes⟩, rfl⟩
  change A.card = _
  rw [hAB, Finset.card_eq_sum_card_fiberwise (fun τ _ ↦ Finset.mem_range.mpr (τ 0).isLt)]
  have hrange : Finset.range (m + 1) = Finset.range (j - 1) ∪ Finset.Ico (j - 1) (m + 1) := by
    rw [Finset.range_eq_Ico (m + 1), Finset.range_eq_Ico (j - 1)]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)).symm
  have hdisj : Disjoint (Finset.range (j - 1)) (Finset.Ico (j - 1) (m + 1)) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hrange, Finset.sum_union hdisj]; congr 1
  · refine Finset.sum_bij (fun q _ ↦ q + 1)
      (fun q hq ↦ by rw [Finset.mem_range] at hq; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩) (fun q hq ↦ ?_)
    have hlt : q < j - 1 := Finset.mem_range.mp hq; rcases d with _ | k
    · rw [Nat.cast_zero, zero_sub, refinedEulerian_eq_zero_of_not_bounds (by omega),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro τ hτ heq; have h := (Finset.mem_filter.mp hτ).2; simp [heq, hlt] at h
    · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, Nat.cast_add, Nat.cast_one]
      change _ = refinedEulerian (m + 1 : ℕ) (k : ℕ) (q + 1 : ℕ)
      rw [refinedEulerian_natCast (Nat.succ_pos m) k (by omega) (by omega)]
      congr 1; ext τ; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hdes, h0⟩ ↦ ⟨by simp [h0, hlt] at hdes; omega, by rw [← h0]; rfl⟩,
        fun ⟨hdes, h0⟩ ↦ ?_⟩
      have h0' : (τ 0 : ℕ) + 1 = q + 1 := h0; have hq0 : (τ 0 : ℕ) = q := by omega
      exact ⟨by simp [hq0, hlt, hdes], hq0⟩
  · refine Finset.sum_bij (fun q _ ↦ q + 2)
      (fun q hq ↦ by rw [Finset.mem_Ico] at hq; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i - 2, Finset.mem_Ico.mpr (by rw [Finset.mem_Icc] at hi; omega),
        by rw [Finset.mem_Icc] at hi; omega⟩) (fun q hq ↦ ?_)
    obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hq; have hnlt : ¬ (q < j - 1) := by omega
    rw [show q + 2 - 1 = q + 1 by omega,
      refinedEulerian_natCast (Nat.succ_pos m) d (by omega) (by omega)]
    congr 1; ext τ; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hdes, h0⟩ ↦ ⟨by simpa [h0, hnlt] using hdes, by rw [← h0]; rfl⟩,
      fun ⟨hdes, h0⟩ ↦ ?_⟩
    have h0' : (τ 0 : ℕ) + 1 = q + 1 := h0; have hq0 : (τ 0 : ℕ) = q := by omega
    exact ⟨by simp [hq0, hnlt, hdes], hq0⟩

/-- Second-letter descent recurrence for $A(n, d, j)$ in `ℤ` coordinates: for $n \ge 2$,
$1 \le j \le n$, and $0 \le d \le n - 1$,
$$A(n, d, j) = \sum_{i=1}^{j-1} A(n - 1, d - 1, i) + \sum_{i=j+1}^{n} A(n - 1, d, i - 1).$$ -/
theorem refinedEulerian_rec {n d j : ℤ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hd0 : 0 ≤ d) (hdn : d ≤ n - 1) : refinedEulerian n d j =
      (∑ i ∈ Finset.Icc 1 (j.toNat - 1), refinedEulerian (n - 1) (d - 1) i) +
        (∑ i ∈ Finset.Icc (j.toNat + 1) n.toNat, refinedEulerian (n - 1) d ((i : ℤ) - 1)) := by
  lift n to ℕ using (by omega); lift d to ℕ using hd0; lift j to ℕ using (by omega)
  simp only [Int.toNat_natCast]
  rw [refinedEulerian_rec_nat (by omega) (by omega) (by omega) (by omega)]
  have hn1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hn1])
    (Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [hn1, show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega])

/-- Shifted second-letter descent recurrence for $A(n, d, j + 1)$ ($n \ge 2$, $1 \le j \le n - 1$,
$0 \le d \le n - 1$):
$A(n, d, j + 1) = \sum_{i=1}^{j} A(n - 1, d - 1, i) + \sum_{i=j+2}^{n} A(n - 1, d, i - 1)$. -/
theorem refinedEulerian_rec_succ {n d j : ℤ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hd0 : 0 ≤ d) (hdn : d ≤ n - 1) : refinedEulerian n d (j + 1) =
      (∑ i ∈ Finset.Icc 1 j.toNat, refinedEulerian (n - 1) (d - 1) i) +
        (∑ i ∈ Finset.Icc (j.toNat + 2) n.toNat, refinedEulerian (n - 1) d ((i : ℤ) - 1)) := by
  have h := refinedEulerian_rec hn (j := j + 1) (by omega) (by omega) hd0 hdn
  rwa [show (j + 1).toNat - 1 = j.toNat by omega,
    show (j + 1).toNat + 1 = j.toNat + 2 by omega] at h

/-- Three-term difference recurrence for $n \ge 2$, $1 \le j \le n - 1$, and $0 \le d \le n - 1$:
$A(n, d, j + 1) = A(n, d, j) + A(n - 1, d - 1, j) - A(n - 1, d, j)$. -/
theorem refinedEulerian_succ_third {n d j : ℤ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hd0 : 0 ≤ d) (hdn : d ≤ n - 1) : (refinedEulerian n d (j + 1) : ℤ) =
      (refinedEulerian n d j : ℤ) + (refinedEulerian (n - 1) (d - 1) j : ℤ) -
        (refinedEulerian (n - 1) d j : ℤ) := by
  have h1 := refinedEulerian_rec hn hj1 (by omega) hd0 hdn
  have h2 := refinedEulerian_rec_succ hn hj1 hjn hd0 hdn
  have hicc1 : Finset.Icc 1 j.toNat = insert j.toNat (Finset.Icc 1 (j.toNat - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hicc2 : Finset.Icc (j.toNat + 1) n.toNat =
      insert (j.toNat + 1) (Finset.Icc (j.toNat + 2) n.toNat) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hicc2, Finset.sum_insert (by simp), show ((j.toNat + 1 : ℕ) : ℤ) - 1 = j by omega] at h1
  rw [hicc1, Finset.sum_insert (by simp; omega), Int.toNat_of_nonneg (by omega : 0 ≤ j)] at h2
  omega

private lemma refinedEulerian_succ_third_all {n j : ℤ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) (d : ℤ) : (refinedEulerian n d (j + 1) : ℤ) =
      (refinedEulerian n d j : ℤ) + (refinedEulerian (n - 1) (d - 1) j : ℤ) -
        (refinedEulerian (n - 1) d j : ℤ) := by
  by_cases hd : 0 ≤ d ∧ d ≤ n - 1
  · exact refinedEulerian_succ_third hn hj1 hjn hd.1 hd.2
  · rw [refinedEulerian_eq_zero_of_not_bounds (by omega),
      refinedEulerian_eq_zero_of_not_bounds (by omega),
      refinedEulerian_eq_zero_of_not_bounds (by omega),
      refinedEulerian_eq_zero_of_not_bounds (by omega)]; simp

/-! ### 2. Trivariate formal exponentials and PDE uniqueness (Theorem 2.2 & Corollary 2.4) -/

section Exponentials3
private lemma cc_tx3 (R : Type*) [CommRing R] :
    constantCoeff (((X 0 - 1) * X 1 : MvPowerSeries (Fin 3) R)) = 0 := by simp
private lemma cc_txy (R : Type*) [CommRing R] :
    constantCoeff (((X 0 - 1) * X 1 * X 2 : MvPowerSeries (Fin 3) R)) = 0 := by simp
private lemma cc_tx1y (R : Type*) [CommRing R] :
    constantCoeff (((X 0 - 1) * X 1 * (1 + X 2) : MvPowerSeries (Fin 3) R)) = 0 := by simp
private lemma cc_2txy (R : Type*) [CommRing R] :
    constantCoeff ((2 * (X 0 - 1) * X 1 * X 2 : MvPowerSeries (Fin 3) R)) = 0 := by simp

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Trivariate formal exponential $e^{(t - 1) x y}$ in `MvPowerSeries (Fin 3) R`. -/
noncomputable def expTSubOneXY : MvPowerSeries (Fin 3) R := formalExp ((X 0 - 1) * X 1 * X 2)
theorem expTSubOneXY_def : expTSubOneXY R = formalExp ((X 0 - 1) * X 1 * X 2) := by rfl

/-- Trivariate formal exponential $e^{(t - 1) x (1 + y)}$ in `MvPowerSeries (Fin 3) R`. -/
noncomputable def expTSubOneXAddXY : MvPowerSeries (Fin 3) R :=
  formalExp ((X 0 - 1) * X 1 * (1 + X 2))
theorem expTSubOneXAddXY_def :
    expTSubOneXAddXY R = formalExp ((X 0 - 1) * X 1 * (1 + X 2)) := by rfl

@[simp] theorem constantCoeff_expTSubOneXY : constantCoeff (expTSubOneXY R) = 1 :=
  constantCoeff_formalExp (cc_txy R)
@[simp] theorem constantCoeff_expTSubOneXAddXY : constantCoeff (expTSubOneXAddXY R) = 1 :=
  constantCoeff_formalExp (cc_tx1y R)

theorem expTSubOneXAddXY_eq_mul :
    expTSubOneXAddXY R = formalExp ((X 0 - 1) * X 1) * expTSubOneXY R := by
  rw [expTSubOneXAddXY_def, expTSubOneXY_def, ← formalExp_add (cc_tx3 R) (cc_txy R)]; congr 1; ring

theorem expTSubOneXY_sq : expTSubOneXY R ^ 2 = formalExp (2 * (X 0 - 1) * X 1 * X 2) := by
  rw [sq, expTSubOneXY_def, ← formalExp_add (cc_txy R) (cc_txy R)]; congr 1; ring

/-- Substituting $(t, x) \mapsto (t, x + x y)$ into $e^{(t - 1) x}$ gives
$e^{(t - 1) x (1 + y)}$. -/
theorem subst_substTXAddXY_expTSubOneX :
    subst (substTXAddXY R) (expTSubOneX R) = expTSubOneXAddXY R := by
  have h := hasSubst_substTXAddXY R
  rw [expTSubOneX_def, expTSubOneXAddXY_def, subst_formalExp h ⟨1, by simp⟩, subst_mul h,
    subst_sub h, ← coe_substAlgHom h, map_one, coe_substAlgHom, subst_X h, subst_X h]
  simp only [substTXAddXY_zero, substTXAddXY_one]; congr 1; ring
end Exponentials3

private lemma cons_fin2_apply_one (d n j : ℕ) : (Finsupp.cons d (fin2 n j)) 1 = n := by
  change (Finsupp.cons d (fin2 n j)) (Fin.succ 0) = n; rw [Finsupp.cons_succ, fin2_apply_zero]

private lemma coeff_X_mul_fin3 {R : Type*} [CommRing R] (s : Fin 3) (m : Fin 3 →₀ ℕ)
    (F : MvPowerSeries (Fin 3) R) :
    coeff m (X s * F) = if 1 ≤ m s then coeff (m - Finsupp.single s 1) F else 0 := by
  rw [mul_comm, X_def, coeff_mul_monomial]
  by_cases hs : 1 ≤ m s
  · have hle : Finsupp.single s 1 ≤ m := fun u ↦ by
      rcases eq_or_ne u s with rfl | hne
      · simpa using hs
      · simp [hne.symm]
    simp [hle, hs]
  · have hnle : ¬ Finsupp.single s 1 ≤ m := fun h ↦ hs (by simpa using h s)
    simp [hnle, hs]

private lemma coeff_X0_mul_fin3 {R : Type*} [CommRing R] (d n j : ℕ) (F : MvPowerSeries (Fin 3) R) :
    coeff (fin3 d n j) (X 0 * F) = if 1 ≤ d then coeff (fin3 (d - 1) n j) F else 0 := by
  rw [coeff_X_mul_fin3, fin3_apply_zero]
  split_ifs with h; · exact congr_arg (coeff · F) (by ext u; fin_cases u <;> simp)
  · rfl

private lemma coeff_X1_mul_fin3 {R : Type*} [CommRing R] (d n j : ℕ) (F : MvPowerSeries (Fin 3) R) :
    coeff (fin3 d n j) (X 1 * F) = if 1 ≤ n then coeff (fin3 d (n - 1) j) F else 0 := by
  rw [coeff_X_mul_fin3, fin3_apply_one]
  split_ifs with h; · exact congr_arg (coeff · F) (by ext u; fin_cases u <;> simp)
  · rfl

private lemma coeff_X2_mul_fin3 {R : Type*} [CommRing R] (d n j : ℕ) (F : MvPowerSeries (Fin 3) R) :
    coeff (fin3 d n j) (X 2 * F) = if 1 ≤ j then coeff (fin3 d n (j - 1)) F else 0 := by
  rw [coeff_X_mul_fin3, fin3_apply_two]
  split_ifs with h; · exact congr_arg (coeff · F) (by ext u; fin_cases u <;> simp)
  · rfl

private lemma coeff_X1_mul_pderiv1_fin3 (d n j : ℕ) (F : MvPowerSeries (Fin 3) ℚ) :
    coeff (fin3 d n j) (X 1 * MvPowerSeries.pderiv 1 F) = (n : ℚ) * coeff (fin3 d n j) F := by
  rw [coeff_X1_mul_fin3]; rcases n with _ | m; · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 m)).elim, Nat.add_sub_cancel,
      coeff_pderiv, show fin3 d m j + Finsupp.single 1 1 = fin3 d (m + 1) j by
        ext s; fin_cases s <;> simp]; simp [mul_comm]

private lemma coeff_X2_mul_pderiv2_fin3 (d n j : ℕ) (F : MvPowerSeries (Fin 3) ℚ) :
    coeff (fin3 d n j) (X 2 * MvPowerSeries.pderiv 2 F) = (j : ℚ) * coeff (fin3 d n j) F := by
  rw [coeff_X2_mul_fin3]; rcases j with _ | k; · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 k)).elim, Nat.add_sub_cancel,
      coeff_pderiv, show fin3 d n k + Finsupp.single 2 1 = fin3 d n (k + 1) by
        ext s; fin_cases s <;> simp]; simp [mul_comm]

private lemma pde_mul_subst_eulerianFullGF {E M : MvPowerSeries (Fin 3) ℚ}
    (hE : (1 + X 2) * MvPowerSeries.pderiv 2 E - X 1 * MvPowerSeries.pderiv 1 E = M * E) :
    let C := X 1 * X 2 * E * subst (substTXAddXY ℚ) (eulerianFullGF ℚ)
    X 2 * MvPowerSeries.pderiv 2 C - C =
      X 1 * X 2 * MvPowerSeries.pderiv 1 C - X 2 ^ 2 * MvPowerSeries.pderiv 2 C + X 2 * M * C := by
  intro C; set G := subst (substTXAddXY ℚ) (eulerianFullGF ℚ); have hsub := hasSubst_substTXAddXY ℚ
  have hp12 : MvPowerSeries.pderiv (1 : Fin 3) (X 2 : MvPowerSeries (Fin 3) ℚ) = 0 := by
    rw [pderiv_X, Pi.single_eq_of_ne (by decide)]
  have hp21 : MvPowerSeries.pderiv (2 : Fin 3) (X 1 : MvPowerSeries (Fin 3) ℚ) = 0 := by
    rw [pderiv_X, Pi.single_eq_of_ne (by decide)]
  have hdG1 : MvPowerSeries.pderiv 1 G =
      subst (substTXAddXY ℚ) (MvPowerSeries.pderiv 1 (eulerianFullGF ℚ)) * (1 + X 2) := by
    rw [MvPowerSeries.pderiv_subst hsub, Fin.sum_univ_two]
    simp only [substTXAddXY_zero, substTXAddXY_one, map_add, Derivation.leibniz, pderiv_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), smul_eq_mul]; ring
  have hdG2 : MvPowerSeries.pderiv 2 G =
      subst (substTXAddXY ℚ) (MvPowerSeries.pderiv 1 (eulerianFullGF ℚ)) * X 1 := by
    rw [MvPowerSeries.pderiv_subst hsub, Fin.sum_univ_two]
    simp only [substTXAddXY_zero, substTXAddXY_one, map_add, Derivation.leibniz, pderiv_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), smul_eq_mul]; ring
  have hdC1 : MvPowerSeries.pderiv 1 C = X 2 * E * G + X 1 * X 2 * MvPowerSeries.pderiv 1 E * G +
      X 1 * X 2 * E * MvPowerSeries.pderiv 1 G := by
    simp only [C, Derivation.leibniz, pderiv_X_self, hp12, smul_eq_mul]; ring
  have hdC2 : MvPowerSeries.pderiv 2 C = X 1 * E * G + X 1 * X 2 * MvPowerSeries.pderiv 2 E * G +
      X 1 * X 2 * E * MvPowerSeries.pderiv 2 G := by
    simp only [C, Derivation.leibniz, pderiv_X_self, hp21, smul_eq_mul]; ring
  rw [hdC1, hdC2, hdG1, hdG2]; simp only [C]; linear_combination X 1 * X 2 ^ 2 * G * hE

private lemma eq_of_refined_pde {F₁ F₂ M : MvPowerSeries (Fin 3) ℚ}
    (h₁ : X 2 * MvPowerSeries.pderiv 2 F₁ - F₁ =
      X 1 * X 2 * MvPowerSeries.pderiv 1 F₁ - X 2 ^ 2 * MvPowerSeries.pderiv 2 F₁ + X 2 * M * F₁)
    (h₂ : X 2 * MvPowerSeries.pderiv 2 F₂ - F₂ =
      X 1 * X 2 * MvPowerSeries.pderiv 1 F₂ - X 2 ^ 2 * MvPowerSeries.pderiv 2 F₂ + X 2 * M * F₂)
    (h0 : ∀ d n : ℕ, coeff (fin3 d n 0) F₁ = coeff (fin3 d n 0) F₂)
    (h1 : ∀ d n : ℕ, coeff (fin3 d n 1) F₁ = coeff (fin3 d n 1) F₂) : F₁ = F₂ := by
  set Δ := F₁ - F₂
  have hpde : X 2 * MvPowerSeries.pderiv 2 Δ - Δ =
      X 2 * (X 1 * MvPowerSeries.pderiv 1 Δ - X 2 * MvPowerSeries.pderiv 2 Δ + M * Δ) := by
    simp only [Δ, map_sub]; linear_combination h₁ - h₂
  have hall : ∀ j d n : ℕ, coeff (fin3 d n j) Δ = 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | k
      · intro d n; simp [Δ, h0 d n]
      · intro d n; simp [Δ, h1 d n]
      · intro d n; have hc := congr_arg (coeff (fin3 d n (k + 2))) hpde
        rw [map_sub (coeff (fin3 d n (k + 2))), coeff_X2_mul_pderiv2_fin3, coeff_X2_mul_fin3,
          ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, show k + 2 - 1 = k + 1 by omega,
          map_add (coeff (fin3 d n (k + 1))), map_sub (coeff (fin3 d n (k + 1))),
          coeff_X1_mul_pderiv1_fin3, coeff_X2_mul_pderiv2_fin3,
          ih (k + 1) (by omega) d n, mul_zero, mul_zero, sub_zero, zero_add] at hc
        have hmul0 : coeff (fin3 d n (k + 1)) (M * Δ) = 0 := by
          rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp2 : p.2 2 ≤ k + 1 := by
            have := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 2; simp at this; omega
          rw [eq_fin3 p.2, ih (p.2 2) (by omega), mul_zero]
        rw [hmul0] at hc
        have hc' : ((k : ℚ) + 1) * coeff (fin3 d n (k + 2)) Δ = 0 := by push_cast at hc; linarith
        exact (mul_eq_zero.mp hc').resolve_left (by positivity)
  exact sub_eq_zero.mp <| MvPowerSeries.ext fun m ↦ by
    rw [eq_fin3 m, hall (m 2) (m 0) (m 1), map_zero]

private noncomputable def substSetYZero : Fin 3 → MvPowerSeries (Fin 2) ℚ := ![X 0, X 1, 0]
private lemma hasSubst_substSetYZero : HasSubst substSetYZero :=
  ⟨fun s ↦ by fin_cases s <;> simp [substSetYZero], fun _ ↦ Set.toFinite _⟩

private lemma coeff_substSetYZero (d m : ℕ) (H : MvPowerSeries (Fin 3) ℚ) :
    coeff (fin2 d m) (subst substSetYZero H) = coeff (fin3 d m 0) H := by
  rw [coeff_subst hasSubst_substSetYZero, finsum_eq_single _ (fin3 d m 0)]
  · have hprod : ((fin3 d m 0).prod fun s e ↦ substSetYZero s ^ e) = monomial (fin2 d m) 1 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]; simp [substSetYZero, X_pow_eq, monomial_mul_monomial, fin2_def]
    rw [hprod, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro e he
    have hprod : coeff (fin2 d m) (e.prod fun s k ↦ substSetYZero s ^ k) = 0 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp only [substSetYZero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rcases eq_or_ne (e 2) 0 with he2 | he2
      · rw [he2, pow_zero, mul_one, X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one,
          coeff_monomial_ne]; intro hfin; apply he; rw [← fin2_def] at hfin
        rw [eq_fin3 e, he2, (fin2_inj.mp hfin).1, (fin2_inj.mp hfin).2]
      · rw [zero_pow he2, mul_zero, map_zero]
    rw [hprod, smul_zero]

private lemma substSetYZero_subst_substTXAddXY :
    subst substSetYZero (subst (substTXAddXY ℚ) (eulerianFullGF ℚ)) = eulerianFullGF ℚ := by
  rw [subst_comp_subst_apply (hasSubst_substTXAddXY ℚ) hasSubst_substSetYZero]
  have hcomp : (fun s ↦ subst substSetYZero (substTXAddXY ℚ s)) = X := by
    funext s; fin_cases s
    · simp only [Fin.zero_eta, substTXAddXY_zero, subst_X hasSubst_substSetYZero]; rfl
    · simp only [Fin.mk_one, substTXAddXY_one, subst_add hasSubst_substSetYZero,
        subst_mul hasSubst_substSetYZero, subst_X hasSubst_substSetYZero]; simp [substSetYZero]
  rw [hcomp, MvPowerSeries.subst_self, id_eq]

private lemma pde_of_seq_rec {F : MvPowerSeries (Fin 3) ℚ} {a : ℕ → ℕ → ℕ → ℕ} {c : ℚ}
    (hF : ∀ d n j, coeff (fin3 d n j) F = if 1 ≤ j ∧ j ≤ n then
      (a d n j : ℚ) / (((j - 1).factorial * (n - j).factorial : ℕ) : ℚ) else 0)
    (hrec : ∀ n r d : ℕ, r + 2 ≤ n → (a d n (r + 2) : ℚ) = (a d n (r + 1) : ℚ) +
      c * ((if 1 ≤ d then (a (d - 1) (n - 1) (r + 1) : ℚ) else 0) -
        (a d (n - 1) (r + 1) : ℚ))) :
    X 2 * MvPowerSeries.pderiv 2 F - F =
      X 1 * X 2 * MvPowerSeries.pderiv 1 F - X 2 ^ 2 * MvPowerSeries.pderiv 2 F +
        X 2 * (C c * ((X 0 - 1) * X 1)) * F := by
  ext m; rw [eq_fin3 m]; generalize m 0 = d, m 1 = n, m 2 = j
  have hrhs : X 1 * X 2 * MvPowerSeries.pderiv 1 F - X 2 ^ 2 * MvPowerSeries.pderiv 2 F +
      X 2 * (C c * ((X 0 - 1) * X 1)) * F =
      X 2 * (X 1 * MvPowerSeries.pderiv 1 F - X 2 * MvPowerSeries.pderiv 2 F +
        C c * (X 1 * (X 0 * F - F))) := by ring
  rw [map_sub (coeff _), coeff_X2_mul_pderiv2_fin3, hrhs, coeff_X2_mul_fin3]
  rcases j with _ | k; · simp [hF]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 k)).elim, Nat.add_sub_cancel,
      map_add (coeff _), map_sub (coeff _), coeff_X1_mul_pderiv1_fin3, coeff_X2_mul_pderiv2_fin3,
      coeff_C_mul, coeff_X1_mul_fin3]; rcases k with _ | r
    · rcases n with _ | u; · simp [hF]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 u)).elim, Nat.add_sub_cancel,
          map_sub (coeff _), coeff_X0_mul_fin3]; rcases d with _ | s <;> simp [hF]
    · change ((r + 2 : ℕ) : ℚ) * coeff (fin3 d n (r + 2)) F - coeff (fin3 d n (r + 2)) F =
        (n : ℚ) * coeff (fin3 d n (r + 1)) F - ((r + 1 : ℕ) : ℚ) * coeff (fin3 d n (r + 1)) F +
          c * if 1 ≤ n then coeff (fin3 d (n - 1) (r + 1)) (X 0 * F - F) else 0
      by_cases hgt : r + 2 ≤ n
      · have hn1 : 1 ≤ n := by omega
        have hb1 : 1 ≤ r + 2 ∧ r + 2 ≤ n := by omega
        have hb2 : 1 ≤ r + 1 ∧ r + 1 ≤ n := by omega
        have hb3 : 1 ≤ r + 1 ∧ r + 1 ≤ n - 1 := by omega
        have hr := hrec n r d hgt
        rw [ite_eq_left_iff.mpr fun h ↦ (h hn1).elim, map_sub (coeff _), coeff_X0_mul_fin3,
          hF d n (r + 2), ite_eq_left_iff.mpr fun h ↦ (h hb1).elim,
          hF d n (r + 1), ite_eq_left_iff.mpr fun h ↦ (h hb2).elim,
          hF d (n - 1) (r + 1), ite_eq_left_iff.mpr fun h ↦ (h hb3).elim]
        simp only [show r + 2 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega,
          show n - 1 - (r + 1) = n - (r + 2) by omega]
        have hfr : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfn : ((n - (r + 2)).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnr : (n : ℚ) - ((r : ℚ) + 1) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ r + 1))
        have hfr1 : ((r + 1).factorial : ℚ) = ((r : ℚ) + 1) * (r.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfn1 : ((n - (r + 1)).factorial : ℚ) =
            ((n : ℚ) - ((r : ℚ) + 1)) * ((n - (r + 2)).factorial : ℚ) := by
          rw [show n - (r + 1) = (n - (r + 2)) + 1 by omega, Nat.factorial_succ]
          push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
        rcases d with _ | s
        · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte] at hr ⊢
          push_cast at hr ⊢; rw [hfr1, hfn1, hr]; field_simp; ring
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 s)).elim, Nat.add_sub_cancel,
            hF s (n - 1) (r + 1), ite_eq_left_iff.mpr fun h ↦ (h hb3).elim]
          simp only [Nat.le_add_left 1 s, ↓reduceIte, Nat.add_sub_cancel,
            show r + 1 - 1 = r by omega, show n - 1 - (r + 1) = n - (r + 2) by omega] at hr ⊢
          push_cast at hr ⊢; rw [hfr1, hfn1, hr]; field_simp; ring
      · have hz : ∀ a b, b ≤ r → coeff (fin3 a b (r + 1)) F = 0 := fun a b hb ↦ by
          rw [hF, ite_eq_right_iff.mpr fun h ↦ by omega]
        have hsub0 : (n : ℚ) * coeff (fin3 d n (r + 1)) F -
            ((r + 1 : ℕ) : ℚ) * coeff (fin3 d n (r + 1)) F = 0 := by
          rcases eq_or_ne n (r + 1) with rfl | hne; · ring
          · rw [hz d n (by omega), mul_zero, mul_zero, sub_self]
        rw [hF d n (r + 2), ite_eq_right_iff.mpr fun h ↦ by omega, hsub0, zero_add]
        rcases n with _ | u; · simp
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 u)).elim, Nat.add_sub_cancel,
            map_sub (coeff _), coeff_X0_mul_fin3, hz d u (by omega)]
          rcases d with _ | s; · simp
          · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 s)).elim, Nat.add_sub_cancel,
              hz s u (by omega)]; simp

private lemma refinedEulerianGF_eq_subst_rat : refinedEulerianGF ℚ =
      X 1 * X 2 * expTSubOneXY ℚ * subst (substTXAddXY ℚ) (eulerianFullGF ℚ) := by
  have hpdeA : X 2 * MvPowerSeries.pderiv 2 (refinedEulerianGF ℚ) - refinedEulerianGF ℚ =
      X 1 * X 2 * MvPowerSeries.pderiv 1 (refinedEulerianGF ℚ) -
        X 2 ^ 2 * MvPowerSeries.pderiv 2 (refinedEulerianGF ℚ) +
        X 2 * ((X 0 - 1) * X 1) * refinedEulerianGF ℚ := by
    have h := pde_of_seq_rec (F := refinedEulerianGF ℚ)
      (a := fun d n j ↦ refinedEulerian n d j) (c := 1)
      (fun d n j ↦ by rw [coeff_refinedEulerianGF]; rfl) fun n r d hle ↦ by
        have hz := refinedEulerian_succ_third_all (n := (n : ℤ)) (j := ((r + 1 : ℕ) : ℤ))
          (by omega) (by omega) (by omega) (d : ℤ)
        rw [show ((r + 1 : ℕ) : ℤ) + 1 = ((r + 2 : ℕ) : ℤ) by omega,
          show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega] at hz
        have hrec := congr_arg (Int.cast (R := ℚ)) hz
        simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hrec; rcases d with _ | s
        · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte]
          rw [Nat.cast_zero, zero_sub, refinedEulerian_eq_zero_of_not_bounds
            (n := (n - 1 : ℕ)) (d := -1) (j := (r + 1 : ℕ)) (by omega),
            Nat.cast_zero, add_zero] at hrec; simp only [Nat.cast_zero]; linarith
        · simp only [Nat.le_add_left 1 s, ↓reduceIte, Nat.add_sub_cancel]
          rw [show ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) by omega] at hrec; linarith
    simpa using h
  have hE : (1 + X 2) * MvPowerSeries.pderiv 2 (expTSubOneXY ℚ) -
      X 1 * MvPowerSeries.pderiv 1 (expTSubOneXY ℚ) = ((X 0 - 1) * X 1) * expTSubOneXY ℚ := by
    rw [expTSubOneXY_def, pderiv_formalExp (cc_txy ℚ), pderiv_formalExp (cc_txy ℚ)]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), smul_eq_mul]; ring
  refine eq_of_refined_pde hpdeA (pde_mul_subst_eulerianFullGF hE) (fun d n ↦ ?_) (fun d n ↦ ?_)
  · rw [show X 1 * X 2 * expTSubOneXY ℚ * subst (substTXAddXY ℚ) (eulerianFullGF ℚ) =
      X 2 * (X 1 * expTSubOneXY ℚ * subst (substTXAddXY ℚ) (eulerianFullGF ℚ)) by ring,
      coeff_X2_mul_fin3]; simp
  · rw [show X 1 * X 2 * expTSubOneXY ℚ * subst (substTXAddXY ℚ) (eulerianFullGF ℚ) =
      X 2 * (X 1 * (expTSubOneXY ℚ * subst (substTXAddXY ℚ) (eulerianFullGF ℚ))) by ring,
      coeff_X2_mul_fin3, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.sub_self,
      coeff_X1_mul_fin3]; rcases n with _ | m; · simp
    · have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      rw [ite_eq_left_iff.mpr fun h ↦ (h hm1).elim, Nat.add_sub_cancel, ← coeff_substSetYZero,
        subst_mul hasSubst_substSetYZero, substSetYZero_subst_substTXAddXY]
      have hexp0 : subst substSetYZero (expTSubOneXY ℚ) = 1 := by
        rw [expTSubOneXY_def, subst_formalExp hasSubst_substSetYZero ⟨1, by simp⟩,
          subst_mul hasSubst_substSetYZero, subst_X hasSubst_substSetYZero]; simp [substSetYZero]
      have h1 : refinedEulerian ((m + 1 : ℕ) : ℤ) (d : ℤ) ((1 : ℕ) : ℤ) = eulerianSeq m d := by
        rw [Nat.cast_one, refinedEulerian_one_right (by omega),
          show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
      rw [hexp0, one_mul, coeff_eulerianFullGF, coeff_refinedEulerianGF,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, hm1⟩).elim, h1]; simp

private lemma coeff_shiftFlipTX_refinedEulerianGF_rat (d n j : ℕ) :
    coeff (fin3 d n j) (shiftFlipTX (refinedEulerianGF ℚ)) = if 1 ≤ j ∧ j ≤ n then
      (refinedEulerian n ((n : ℤ) - 1 - (d : ℤ)) j : ℚ) /
        (((j - 1).factorial * (n - j).factorial : ℕ) : ℚ) else 0 := by
  rw [← cons_fin2_eq_fin3, coeff_shiftFlipTX, Finsupp.cons_zero, Finsupp.tail_cons,
    cons_fin2_apply_one]; by_cases hdn : d + 1 ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hdn).elim, cons_fin2_eq_fin3, coeff_refinedEulerianGF,
      show ((n - 1 - d : ℕ) : ℤ) = (n : ℤ) - 1 - (d : ℤ) by omega]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn]; split_ifs with hj
    · rw [refinedEulerian_eq_zero_of_not_bounds (by omega), Nat.cast_zero, zero_div]
    · rfl

private lemma shiftFlipTX_refinedEulerianGF_eq_subst_rat : shiftFlipTX (refinedEulerianGF ℚ) =
      X 1 * X 2 * formalExp ((X 0 - 1) * X 1) * subst (substTXAddXY ℚ) (eulerianFullGF ℚ) := by
  let E0 : MvPowerSeries (Fin 3) ℚ := formalExp ((X 0 - 1) * X 1)
  have hpdeB : X 2 * MvPowerSeries.pderiv 2 (shiftFlipTX (refinedEulerianGF ℚ)) -
      shiftFlipTX (refinedEulerianGF ℚ) =
      X 1 * X 2 * MvPowerSeries.pderiv 1 (shiftFlipTX (refinedEulerianGF ℚ)) -
        X 2 ^ 2 * MvPowerSeries.pderiv 2 (shiftFlipTX (refinedEulerianGF ℚ)) +
        X 2 * ((1 - X 0) * X 1) * shiftFlipTX (refinedEulerianGF ℚ) := by
    have h := pde_of_seq_rec (F := shiftFlipTX (refinedEulerianGF ℚ))
      (a := fun d n j ↦ refinedEulerian n ((n : ℤ) - 1 - (d : ℤ)) j) (c := -1)
      coeff_shiftFlipTX_refinedEulerianGF_rat fun n r d hle ↦ by
        have hz := refinedEulerian_succ_third_all (n := (n : ℤ)) (j := ((r + 1 : ℕ) : ℤ))
          (by omega) (by omega) (by omega) ((n : ℤ) - 1 - (d : ℤ))
        rw [show ((r + 1 : ℕ) : ℤ) + 1 = ((r + 2 : ℕ) : ℤ) by omega,
          show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega] at hz
        have hrec := congr_arg (Int.cast (R := ℚ)) hz
        simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hrec; rcases d with _ | s
        · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte]; rw [Nat.cast_zero, sub_zero]
          rw [Nat.cast_zero, sub_zero, show ((n - 1 : ℕ) : ℤ) - 1 = (n : ℤ) - 2 by omega,
            refinedEulerian_eq_zero_of_not_bounds
              (n := (n - 1 : ℕ)) (d := (n - 1 : ℕ)) (j := (r + 1 : ℕ)) (by omega),
            Nat.cast_zero, sub_zero] at hrec
          rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
            show ((n - 1 : ℕ) : ℤ) - 1 - (0 : ℤ) = (n : ℤ) - 2 by omega]; linarith
        · simp only [Nat.le_add_left 1 s, ↓reduceIte, Nat.add_sub_cancel]
          rw [show ((n - 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) - 1 =
              ((n - 1 : ℕ) : ℤ) - 1 - ((s + 1 : ℕ) : ℤ) by omega,
            show ((n - 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) =
              ((n - 1 : ℕ) : ℤ) - 1 - (s : ℤ) by omega] at hrec
          rw [show (n : ℤ) - 1 - ((s + 1 : ℕ) : ℤ) =
            ((n - 1 : ℕ) : ℤ) - 1 - (s : ℤ) by omega]; linarith
    rwa [show C (-1 : ℚ) * ((X 0 - 1) * X 1 : MvPowerSeries (Fin 3) ℚ) = (1 - X 0) * X 1 by
      rw [map_neg, map_one]; ring] at h
  have hE0 : (1 + X 2) * MvPowerSeries.pderiv 2 E0 - X 1 * MvPowerSeries.pderiv 1 E0 =
      ((1 - X 0) * X 1) * E0 := by
    simp only [E0]; rw [pderiv_formalExp (cc_tx3 ℚ), pderiv_formalExp (cc_tx3 ℚ)]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), smul_eq_mul]; ring
  refine eq_of_refined_pde hpdeB (pde_mul_subst_eulerianFullGF hE0) (fun d n ↦ ?_) (fun d n ↦ ?_)
  · rw [show X 1 * X 2 * E0 * subst (substTXAddXY ℚ) (eulerianFullGF ℚ) =
      X 2 * (X 1 * E0 * subst (substTXAddXY ℚ) (eulerianFullGF ℚ)) by ring,
      coeff_X2_mul_fin3, coeff_shiftFlipTX_refinedEulerianGF_rat]; simp
  · rw [show X 1 * X 2 * E0 * subst (substTXAddXY ℚ) (eulerianFullGF ℚ) =
      X 2 * (X 1 * (E0 * subst (substTXAddXY ℚ) (eulerianFullGF ℚ))) by ring,
      coeff_X2_mul_fin3, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.sub_self,
      coeff_X1_mul_fin3, coeff_shiftFlipTX_refinedEulerianGF_rat]; rcases n with _ | m; · simp
    · have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      rw [ite_eq_left_iff.mpr fun h ↦ (h hm1).elim, Nat.add_sub_cancel,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, hm1⟩).elim,
        ← coeff_substSetYZero, subst_mul hasSubst_substSetYZero, substSetYZero_subst_substTXAddXY]
      have hexp : subst substSetYZero E0 = expTSubOneX ℚ := by
        simp only [E0, expTSubOneX_def]
        rw [subst_formalExp hasSubst_substSetYZero ⟨1, by simp⟩,
          subst_mul hasSubst_substSetYZero, subst_sub hasSubst_substSetYZero,
          ← coe_substAlgHom hasSubst_substSetYZero, map_one, coe_substAlgHom,
          subst_X hasSubst_substSetYZero, subst_X hasSubst_substSetYZero]; rfl
      have hexpF : expTSubOneX ℚ * eulerianFullGF ℚ = X 0 * eulerianFullGF ℚ - X 0 + 1 := by
        linear_combination -(t_sub_exp_mul_eulerianFullGF ℚ)
      have h1 : refinedEulerian ((m + 1 : ℕ) : ℤ) (((m + 1 : ℕ) : ℤ) - 1 - (d : ℤ))
          ((1 : ℕ) : ℤ) = eulerianSeq m ((m : ℤ) - (d : ℤ)) := by
        rw [Nat.cast_one, show ((m + 1 : ℕ) : ℤ) - 1 - (d : ℤ) = (m : ℤ) - (d : ℤ) by omega,
          refinedEulerian_one_right (by omega), show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
      have hx0 : coeff (fin2 d m) (X 0 * eulerianFullGF ℚ) =
          if 1 ≤ d then coeff (fin2 (d - 1) m) (eulerianFullGF ℚ) else 0 := by
        rw [mul_comm, X_def, coeff_mul_monomial]; rcases d with _ | s
        · simp [show ¬ Finsupp.single (0 : Fin 2) 1 ≤ fin2 0 m from fun h ↦ by simpa using h 0]
        · have hle : Finsupp.single (0 : Fin 2) 1 ≤ fin2 (s + 1) m := fun u ↦ by
            fin_cases u <;> simp
          rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
            show fin2 (s + 1) m - Finsupp.single 0 1 = fin2 s m by ext u; fin_cases u <;> simp]
          simp
      have hs0 : (fin2 d m = Finsupp.single 0 1) ↔ (d = 1 ∧ m = 0) := by
        rw [show (Finsupp.single (0 : Fin 2) 1) = fin2 1 0 by ext s; fin_cases s <;> simp, fin2_inj]
      rw [hexp, hexpF, map_add (coeff _), map_sub (coeff _), hx0, coeff_X, coeff_one,
        h1, Nat.sub_self, Nat.factorial_zero, one_mul]; rcases m with _ | r
      · rcases d with _ | _ | s
        · rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by rw [hs0]; omega)]
          simp [eulerianSeq_zero_zero]
        · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
            ite_eq_left_iff.mpr fun h ↦ (h (hs0.mpr ⟨rfl, rfl⟩)).elim,
            ite_eq_right_iff.mpr (by rw [fin2_eq_zero_iff]; omega), Nat.sub_self,
            coeff_eulerianFullGF]
          simp [eulerianSeq_zero_zero, eulerianSeq_eq_zero_of_lt_zero_right]
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
            ite_eq_right_iff.mpr (by rw [hs0]; omega),
            ite_eq_right_iff.mpr (by rw [fin2_eq_zero_iff]; omega)]
          simp only [Nat.add_sub_cancel, coeff_eulerianFullGF,
            Nat.factorial_zero, Nat.cast_one, div_one, sub_zero, add_zero]
          rw [eulerianSeq_eq_zero_of_lt_zero_right _ (by omega), Nat.cast_zero, Nat.cast_zero,
            eulerianSeq_zero_of_ne_zero (by omega)]; simp
      · rcases d with _ | s
        · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr (by rw [hs0]; omega),
            ite_eq_right_iff.mpr (by rw [fin2_eq_zero_iff]; omega),
            Nat.cast_zero, sub_zero, eulerianSeq_eq_zero_of_le (by omega) le_rfl]; simp
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 s)).elim, Nat.add_sub_cancel,
            ite_eq_right_iff.mpr (by rw [hs0]; omega),
            ite_eq_right_iff.mpr (by rw [fin2_eq_zero_iff]; omega), coeff_eulerianFullGF]
          simp only [sub_zero, add_zero]
          rw [show ((r + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) =
            ((r + 1 : ℕ) : ℤ) - 1 - (s : ℤ) by omega, eulerianSeq_sub (by omega) s]; simp

/-! ### 3. Closed-form generating functions $A(t, x, y)$ and $\hat{U}(t, x, y)$ -/

section Theorem22AndCor24
variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma map_algebraMap_refinedEulerianGF :
    MvPowerSeries.map (algebraMap ℚ R) (refinedEulerianGF ℚ) = refinedEulerianGF R := by
  ext m; rw [eq_fin3 m, coeff_map, coeff_refinedEulerianGF, coeff_refinedEulerianGF]
  split_ifs <;> simp

private lemma map_algebraMap_expTSubOneXY :
    MvPowerSeries.map (algebraMap ℚ R) (expTSubOneXY ℚ) = expTSubOneXY R := by
  rw [expTSubOneXY_def, expTSubOneXY_def, map_formalExp ⟨1, by simp⟩ (algebraMap ℚ R)]; simp

private lemma map_algebraMap_subst_eulerianFullGF :
    MvPowerSeries.map (algebraMap ℚ R) (subst (substTXAddXY ℚ) (eulerianFullGF ℚ)) =
      subst (substTXAddXY R) (eulerianFullGF R) := by
  rw [MvPowerSeries.map_subst (hasSubst_substTXAddXY ℚ)]
  have h1 : (eulerianFullGF ℚ).map (algebraMap ℚ R) = eulerianFullGF R := by
    ext m; rw [eq_fin2 m, coeff_map, coeff_eulerianFullGF, coeff_eulerianFullGF]; simp
  have h2 : (fun i ↦ (substTXAddXY ℚ i).map (algebraMap ℚ R)) = substTXAddXY R := by
    ext i; fin_cases i <;> simp
  rw [h1, h2]

/-- Substitution formula for the refined Eulerian generating function over any $\mathbb{Q}$-algebra:
$A(t, x, y) = x y e^{(t - 1) x y} (A(t, x + x y) + 1)$. -/
theorem refinedEulerianGF_eq_subst : refinedEulerianGF R =
      X 1 * X 2 * expTSubOneXY R * subst (substTXAddXY R) (eulerianFullGF R) := by
  simpa [map_mul, map_algebraMap_refinedEulerianGF, map_algebraMap_expTSubOneXY,
    map_algebraMap_subst_eulerianFullGF] using
    congr_arg (MvPowerSeries.map (algebraMap ℚ R)) refinedEulerianGF_eq_subst_rat

theorem t_sub_expTSubOneXAddXY_mul_subst_eulerianFullGF :
    (X 0 - expTSubOneXAddXY R) * subst (substTXAddXY R) (eulerianFullGF R) = X 0 - 1 := by
  have hsub := hasSubst_substTXAddXY R
  have h := congr_arg (subst (substTXAddXY R)) (t_sub_exp_mul_eulerianFullGF R)
  rw [subst_mul hsub, subst_sub hsub, subst_sub hsub, ← coe_substAlgHom hsub, map_one,
    coe_substAlgHom, subst_X hsub, subst_substTXAddXY_expTSubOneX] at h; simpa using h

/-- Cleared-denominator closed form for $A(t, x, y)$ over any $\mathbb{Q}$-algebra:
$(t - e^{(t - 1) x (1 + y)}) A(t, x, y) = (t - 1) x y e^{(t - 1) x y}$. -/
theorem t_sub_exp_mul_refinedEulerianGF :
    (X 0 - expTSubOneXAddXY R) * refinedEulerianGF R = (X 0 - 1) * X 1 * X 2 * expTSubOneXY R := by
  rw [refinedEulerianGF_eq_subst]
  calc (X 0 - expTSubOneXAddXY R) *
        (X 1 * X 2 * expTSubOneXY R * subst (substTXAddXY R) (eulerianFullGF R))
      = ((X 0 - expTSubOneXAddXY R) * subst (substTXAddXY R) (eulerianFullGF R)) *
          X 1 * X 2 * expTSubOneXY R := by ring
    _ = _ := by rw [t_sub_expTSubOneXAddXY_mul_subst_eulerianFullGF]

/-- Closed-form substitution identity for $(1 / t) A(1 / t, x t, y)$. -/
theorem shiftFlipTX_refinedEulerianGF_eq_subst : shiftFlipTX (refinedEulerianGF R) =
      X 1 * X 2 * formalExp ((X 0 - 1) * X 1) * subst (substTXAddXY R) (eulerianFullGF R) := by
  have hmap : MvPowerSeries.map (algebraMap ℚ R) (shiftFlipTX (refinedEulerianGF ℚ)) =
      shiftFlipTX (refinedEulerianGF R) := by
    ext m; rw [coeff_map, coeff_shiftFlipTX, coeff_shiftFlipTX]; split_ifs
    · rw [← coeff_map, map_algebraMap_refinedEulerianGF]
    · simp
  have hexp : MvPowerSeries.map (algebraMap ℚ R)
      (formalExp (((X 0 - 1) * X 1 : MvPowerSeries (Fin 3) ℚ))) =
      formalExp ((X 0 - 1) * X 1) := by rw [map_formalExp ⟨1, by simp⟩ (algebraMap ℚ R)]; simp
  simpa [map_mul, hmap, hexp, map_algebraMap_subst_eulerianFullGF] using
    congr_arg (MvPowerSeries.map (algebraMap ℚ R)) shiftFlipTX_refinedEulerianGF_eq_subst_rat

/-- Reflection decomposition for $\hat{U}(t, x, y)$ over any $\mathbb{Q}$-algebra:
$\hat{U}(t, x, y) = t A(t, x, y) + \frac{1}{t} A(1 / t, x t, y)$. -/
theorem hatSymmRefinedGF_eq_add_shiftFlipTX :
    hatSymmRefinedGF R = X 0 * refinedEulerianGF R + shiftFlipTX (refinedEulerianGF R) := by
  ext m; rw [eq_fin3 m]; set d := m 0; set n := m 1; set j := m 2
  rw [coeff_hatSymmRefinedGF, map_add (coeff _), coeff_X0_mul_fin3, ← cons_fin2_eq_fin3 d n j,
    coeff_shiftFlipTX, Finsupp.cons_zero, Finsupp.tail_cons, cons_fin2_apply_one]
  by_cases hj : 1 ≤ j ∧ j ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, symmRefinedEulerian_def]
    have h1 : (if 1 ≤ d then coeff (fin3 (d - 1) n j) (refinedEulerianGF R) else 0) =
        algebraMap ℚ R ((refinedEulerian n ((d : ℤ) - 1) j : ℚ) /
          (((j - 1).factorial * (n - j).factorial : ℕ) : ℚ)) := by
      rcases d with _ | k
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega, Nat.cast_zero, zero_sub,
          refinedEulerian_eq_zero_of_not_bounds (by omega :
            ¬(1 ≤ (n : ℤ) ∧ 0 ≤ (-1 : ℤ) ∧ -1 ≤ (n : ℤ) - 1 ∧ 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ n))]; simp
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (Nat.le_add_left 1 k)).elim, Nat.add_sub_cancel,
          coeff_refinedEulerianGF, ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
          show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
    have h2 : (if d + 1 ≤ n then
        coeff (Finsupp.cons (n - 1 - d) (fin2 n j)) (refinedEulerianGF R) else 0) =
        algebraMap ℚ R ((refinedEulerian n ((n : ℤ) - (d : ℤ) - 1) j : ℚ) /
          (((j - 1).factorial * (n - j).factorial : ℕ) : ℚ)) := by
      by_cases hdn : d + 1 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hdn).elim, cons_fin2_eq_fin3, coeff_refinedEulerianGF,
          ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
          show ((n - 1 - d : ℕ) : ℤ) = (n : ℤ) - (d : ℤ) - 1 by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn, refinedEulerian_eq_zero_of_not_bounds
          (by omega : ¬(1 ≤ (n : ℤ) ∧ 0 ≤ (n : ℤ) - (d : ℤ) - 1 ∧
            (n : ℤ) - (d : ℤ) - 1 ≤ (n : ℤ) - 1 ∧ 1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ n))]; simp
    rw [h1, h2, ← map_add, ← add_div, Nat.cast_add, add_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have hA0 : ∀ k, coeff (fin3 k n j) (refinedEulerianGF R) = 0 := fun k ↦ by
      rw [coeff_refinedEulerianGF, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    split_ifs <;> simp [cons_fin2_eq_fin3, hA0]

/-- Substitution decomposition
$\hat{U}(t, x, y) = x y (t e^{(t - 1) x y} + e^{(t - 1) x}) (A(t, x + x y) + 1)$. -/
theorem hatSymmRefinedGF_eq_subst : hatSymmRefinedGF R =
      X 1 * X 2 * (X 0 * expTSubOneXY R + formalExp ((X 0 - 1) * X 1)) *
        subst (substTXAddXY R) (eulerianFullGF R) := by
  rw [hatSymmRefinedGF_eq_add_shiftFlipTX, shiftFlipTX_refinedEulerianGF_eq_subst,
    refinedEulerianGF_eq_subst]; ring

/-- Cleared-denominator closed form for $\hat{U}(t, x, y)$ over any $\mathbb{Q}$-algebra:
$(t - e^{(t - 1) x (1 + y)}) \hat{U}(t, x, y) =
(t - 1) x y (t e^{(t - 1) x y} + e^{(t - 1) x})$. -/
theorem t_sub_exp_mul_hatSymmRefinedGF : (X 0 - expTSubOneXAddXY R) * hatSymmRefinedGF R =
      (X 0 - 1) * X 1 * X 2 * (X 0 * expTSubOneXY R + formalExp ((X 0 - 1) * X 1)) := by
  rw [hatSymmRefinedGF_eq_subst]
  calc (X 0 - expTSubOneXAddXY R) *
        (X 1 * X 2 * (X 0 * expTSubOneXY R + formalExp ((X 0 - 1) * X 1)) *
          subst (substTXAddXY R) (eulerianFullGF R))
      = ((X 0 - expTSubOneXAddXY R) * subst (substTXAddXY R) (eulerianFullGF R)) *
          X 1 * X 2 * (X 0 * expTSubOneXY R + formalExp ((X 0 - 1) * X 1)) := by ring
    _ = _ := by rw [t_sub_expTSubOneXAddXY_mul_subst_eulerianFullGF]
end Theorem22AndCor24

section FieldTheorem22AndCor24
variable (K : Type*) [Field K] [CharZero K]

theorem t_sub_expTSubOneXAddXY_ne_zero : (X 0 - expTSubOneXAddXY K) ≠ 0 := fun h ↦ by
  have hc := congr_arg constantCoeff h; simp at hc

/-- Closed-form rational expression for $A(t, x, y)$ over any characteristic-zero field:
$A(t, x, y) = (t - 1) x y e^{(t - 1) x y} (t - e^{(t - 1) x (1 + y)})^{-1}$. -/
theorem refinedEulerianGF_eq_div : refinedEulerianGF K =
      (X 0 - 1) * X 1 * X 2 * expTSubOneXY K * (X 0 - expTSubOneXAddXY K)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact t_sub_exp_mul_refinedEulerianGF K

/-- Closed-form rational expression for $\hat{U}(t, x, y)$ over any characteristic-zero field:
$\hat{U}(t, x, y) = (t - 1) x y (t e^{(t - 1) x y} + e^{(t - 1) x})
(t - e^{(t - 1) x (1 + y)})^{-1}$. -/
theorem hatSymmRefinedGF_eq_div : hatSymmRefinedGF K =
      (X 0 - 1) * X 1 * X 2 * (X 0 * expTSubOneXY K + formalExp ((X 0 - 1) * X 1)) *
        (X 0 - expTSubOneXAddXY K)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact t_sub_exp_mul_hatSymmRefinedGF K
end FieldTheorem22AndCor24

/-! ### 4. Proposition 2.5 (`\label{utxy3}`) and Source Discrepancy Counterexamples -/

section Proposition25
private lemma coeff_subst_substTNegXY {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 3) R)
    (d n j : ℕ) :
    coeff (fin3 d n j) (subst (substTNegXY R) F) = (-1 : R) ^ n * coeff (fin3 d n j) F := by
  have hmon : ∀ a b c : ℕ, (X 0 : MvPowerSeries (Fin 3) R) ^ a * (-X 1) ^ b * X 2 ^ c =
      C ((-1 : R) ^ b) * monomial (fin3 a b c) 1 := fun a b c ↦ by
    rw [show (-X 1 : MvPowerSeries (Fin 3) R) = C (-1 : R) * X 1 by simp, mul_pow,
      ← map_pow, X_pow_eq, X_pow_eq, X_pow_eq]
    calc monomial (Finsupp.single (0 : Fin 3) a) (1 : R) * (C ((-1 : R) ^ b) *
            monomial (Finsupp.single 1 b) 1) * monomial (Finsupp.single 2 c) 1
        = C ((-1 : R) ^ b) * (monomial (Finsupp.single 0 a) 1 *
            monomial (Finsupp.single 1 b) 1 * monomial (Finsupp.single 2 c) 1) := by ring
      _ = C ((-1 : R) ^ b) * monomial (fin3 a b c) 1 := by
            rw [monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, ← fin3_def]
  rw [coeff_subst (hasSubst_substTNegXY R), finsum_eq_single _ (fin3 d n j)]
  · have hprod : ((fin3 d n j).prod fun s e ↦ substTNegXY R s ^ e) =
        C ((-1 : R) ^ n) * monomial (fin3 d n j) (1 : R) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]; simp only [substTNegXY_zero, substTNegXY_one, substTNegXY_two,
        fin3_apply_zero, fin3_apply_one, fin3_apply_two]; exact hmon d n j
    rw [hprod, coeff_C_mul, coeff_monomial_same, smul_eq_mul, mul_one, mul_comm]
  · intro e he
    have hprod : coeff (fin3 d n j) (e.prod fun s k ↦ substTNegXY R s ^ k) = 0 := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three]; simp only [substTNegXY_zero, substTNegXY_one, substTNegXY_two]
      rw [hmon, coeff_C_mul, coeff_monomial_ne (fun h ↦ he (by rw [eq_fin3 e, h])), mul_zero]
    rw [hprod, smul_zero]

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Cleared-denominator reflection relation for $U(t, x, y)$ over any $\mathbb{Q}$-algebra:
$2 (U(t, x, y) + U(1 / t, t x, y)) = \hat{U}(t, x, y) - \hat{U}(t, -x, y)$. -/
theorem two_mul_oddSymmRefinedGF_add_flipTX :
    2 * (oddSymmRefinedGF R + flipTX (oddSymmRefinedGF R)) =
      hatSymmRefinedGF R - subst (substTNegXY R) (hatSymmRefinedGF R) := by
  ext m; rw [eq_fin3 m]; set d := m 0; set n := m 1; set j := m 2
  rw [show (2 : MvPowerSeries (Fin 3) R) * (oddSymmRefinedGF R + flipTX (oddSymmRefinedGF R)) =
      (oddSymmRefinedGF R + flipTX (oddSymmRefinedGF R)) +
        (oddSymmRefinedGF R + flipTX (oddSymmRefinedGF R)) by ring,
    map_add (coeff _), map_add (coeff _), map_sub (coeff _), coeff_subst_substTNegXY,
    coeff_hatSymmRefinedGF, coeff_oddSymmRefinedGF, ← cons_fin2_eq_fin3 d n j, coeff_flipTX,
    Finsupp.cons_zero, Finsupp.tail_cons, cons_fin2_apply_one]
  by_cases hodd : Odd n
  · rw [hodd.neg_one_pow]; have ⟨k, hk⟩ := hodd; by_cases hj : 1 ≤ j ∧ j ≤ n
    · by_cases hdn : d ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hdn).elim, cons_fin2_eq_fin3, coeff_oddSymmRefinedGF,
          ite_eq_left_iff.mpr fun h ↦ (h hj).elim]; by_cases h2d : 2 * d < n
        · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hodd, hj.1, hj.2, h2d⟩).elim,
            ite_eq_right_iff.mpr fun h ↦ by have := h.2.2.2; omega]; ring
        · have hsym : symmRefinedEulerian (n : ℤ) ((n - d : ℕ) : ℤ) (j : ℤ) =
              symmRefinedEulerian n d j := by
            rw [Nat.cast_sub hdn]; exact symmRefinedEulerian_sub n d j
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 h2d,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨hodd, hj.1, hj.2, by omega⟩).elim, hsym]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn,
          ite_eq_right_iff.mpr fun h ↦ by have := h.2.2.2; omega,
          ite_eq_left_iff.mpr fun h ↦ (h hj).elim, symmRefinedEulerian_eq_zero_of_not_bounds
            (by omega : ¬(1 ≤ (n : ℤ) ∧ 0 ≤ (d : ℤ) ∧ (d : ℤ) ≤ (n : ℤ) ∧
              1 ≤ (j : ℤ) ∧ (j : ℤ) ≤ n))]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj ⟨h.2.1, h.2.2.1⟩).elim,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj]; by_cases hdn : d ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hdn).elim, cons_fin2_eq_fin3, coeff_oddSymmRefinedGF,
          ite_eq_right_iff.mpr fun h ↦ (hj ⟨h.2.1, h.2.2.1⟩).elim]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn]; ring
  · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hodd]
    by_cases hdn : d ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hdn).elim, cons_fin2_eq_fin3, coeff_oddSymmRefinedGF,
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hodd]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn]; ring

/-- Reflection relation for $U(t, x, y)$ over any $\mathbb{Q}$-algebra:
$U(t, x, y) + U(1 / t, t x, y) = \frac{1}{2} (\hat{U}(t, x, y) - \hat{U}(t, -x, y))$. -/
theorem oddSymmRefinedGF_add_flipTX : oddSymmRefinedGF R + flipTX (oddSymmRefinedGF R) =
      (1 / 2 : ℚ) • (hatSymmRefinedGF R - subst (substTNegXY R) (hatSymmRefinedGF R)) := by
  rw [← two_mul_oddSymmRefinedGF_add_flipTX]
  calc oddSymmRefinedGF R + flipTX (oddSymmRefinedGF R)
      = ((1 / 2 : ℚ) * 2) • (oddSymmRefinedGF R + flipTX (oddSymmRefinedGF R)) := by norm_num
    _ = _ := by rw [mul_smul, Algebra.smul_def (2 : ℚ), map_ofNat]

@[simp] theorem diagonalUpperOp_flipTX_oddSymmRefinedGF :
    diagonalUpperOp R (flipTX (oddSymmRefinedGF R)) = 0 := by
  ext m; rw [eq_fin3 m, coeff_diagonalUpperOp, ← cons_fin2_eq_fin3, coeff_flipTX,
    Finsupp.cons_zero, Finsupp.tail_cons, cons_fin2_apply_one, map_zero (coeff _)]
  split_ifs with hlt hle
  · rw [cons_fin2_eq_fin3, coeff_oddSymmRefinedGF, ite_eq_right_iff.mpr fun h ↦ by omega]
  · rfl
  · rfl

/-- Cleared-denominator closed form for $\hat{U}(t, x, y) - \hat{U}(t, -x, y)$. -/
theorem denom_mul_hatSymmRefinedGF_sub_neg :
    ((X 0 * expTSubOneXAddXY R - 1) * (X 0 - expTSubOneXAddXY R)) *
        (hatSymmRefinedGF R - subst (substTNegXY R) (hatSymmRefinedGF R)) =
      X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1) := by
  set E0 : MvPowerSeries (Fin 3) R := formalExp ((X 0 - 1) * X 1)
  set Ey : MvPowerSeries (Fin 3) R := expTSubOneXY R
  let E0i : MvPowerSeries (Fin 3) R := formalExp (-((X 0 - 1) * X 1))
  let Eyi : MvPowerSeries (Fin 3) R := formalExp (-((X 0 - 1) * X 1 * X 2))
  have hE0_inv : E0 * E0i = 1 := formalExp_mul_neg_self (cc_tx3 R)
  have hEy_inv : Ey * Eyi = 1 := formalExp_mul_neg_self (cc_txy R)
  have hsub := hasSubst_substTNegXY R
  have hneg := congr_arg (subst (substTNegXY R)) (t_sub_exp_mul_hatSymmRefinedGF R)
  have hsE0 : subst (substTNegXY R) E0 = E0i := by
    simp only [E0, E0i]; rw [subst_formalExp hsub ⟨1, by simp⟩, subst_mul hsub, subst_sub hsub,
      ← coe_substAlgHom hsub, map_one, coe_substAlgHom, subst_X hsub, subst_X hsub]
    simp only [substTNegXY_zero, substTNegXY_one]; congr 1; ring
  have hsEy : subst (substTNegXY R) Ey = Eyi := by
    simp only [Ey, expTSubOneXY_def, Eyi]; rw [subst_formalExp hsub ⟨1, by simp⟩, subst_mul hsub,
      subst_mul hsub, subst_sub hsub, ← coe_substAlgHom hsub, map_one, coe_substAlgHom,
      subst_X hsub, subst_X hsub, subst_X hsub]
    simp only [substTNegXY_zero, substTNegXY_one, substTNegXY_two]; congr 1; ring
  have hsE1 : subst (substTNegXY R) (expTSubOneXAddXY R) = E0i * Eyi := by
    rw [expTSubOneXAddXY_eq_mul, subst_mul hsub, hsE0, hsEy]
  rw [subst_mul hsub, subst_sub hsub, subst_X hsub, hsE1, subst_mul hsub, subst_mul hsub,
    subst_mul hsub, subst_sub hsub, ← coe_substAlgHom hsub, map_one, coe_substAlgHom,
    subst_add hsub, subst_mul hsub, subst_X hsub, subst_X hsub, subst_X hsub, hsEy, hsE0] at hneg
  simp only [substTNegXY_zero, substTNegXY_one, substTNegXY_two] at hneg
  have hneg_mul : (X 0 * (E0 * Ey) - 1) * subst (substTNegXY R) (hatSymmRefinedGF R) =
      -(X 0 - 1) * X 1 * X 2 * (X 0 * E0 + Ey) := by
    have hm := congr_arg ((E0 * Ey) * ·) hneg
    have hlhs : (E0 * Ey) * ((X 0 - E0i * Eyi) * subst (substTNegXY R) (hatSymmRefinedGF R)) =
        (X 0 * (E0 * Ey) - 1) * subst (substTNegXY R) (hatSymmRefinedGF R) := by
      linear_combination (-(E0 * E0i * hEy_inv) - hE0_inv) *
        subst (substTNegXY R) (hatSymmRefinedGF R)
    have hrhs : (E0 * Ey) * ((X 0 - 1) * -X 1 * X 2 * (X 0 * Eyi + E0i)) =
        -(X 0 - 1) * X 1 * X 2 * (X 0 * E0 + Ey) := by
      linear_combination -(X 0 - 1) * X 1 * X 2 * (X 0 * E0 * hEy_inv + Ey * hE0_inv)
    rwa [hlhs, hrhs] at hm
  have hpos := t_sub_exp_mul_hatSymmRefinedGF R
  rw [expTSubOneXAddXY_eq_mul, ← expTSubOneXY_sq]; rw [expTSubOneXAddXY_eq_mul] at hpos
  change ((X 0 * (E0 * Ey) - 1) * (X 0 - E0 * Ey)) *
      (hatSymmRefinedGF R - subst (substTNegXY R) (hatSymmRefinedGF R)) =
    X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * E0 * (Ey ^ 2 + 1)
  linear_combination (X 0 * (E0 * Ey) - 1) * hpos - (X 0 - E0 * Ey) * hneg_mul
end Proposition25

section FieldProposition25
variable (K : Type*) [Field K] [CharZero K]

/-- Closed-form upper-diagonal expression for $U(t, x, y)$ over any characteristic-zero field:
$U(t, x, y) = \mathrm{D}^{t, x}\!\left(\frac{x y (t + 1) (t - 1)^2 e^{(t - 1) x}
(e^{2 (t - 1) x y} + 1)}{2 (t e^{(t - 1) x (y + 1)} - 1) (t - e^{(t - 1) x (y + 1)})}\right)$. -/
theorem oddSymmRefinedGF_eq_diagonalUpperOp : oddSymmRefinedGF K = diagonalUpperOp K
      ((X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) *
        (2 * (X 0 * expTSubOneXAddXY K - 1) * (X 0 - expTSubOneXAddXY K))⁻¹) := by
  let Num := X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 *
    formalExp (((X 0 - 1) * X 1 : MvPowerSeries (Fin 3) K)) *
    (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)
  let Den := 2 * (X 0 * expTSubOneXAddXY K - 1) * (X 0 - expTSubOneXAddXY K)
  have hmul : Den * (oddSymmRefinedGF K + flipTX (oddSymmRefinedGF K)) = Num := by
    calc Den * (oddSymmRefinedGF K + flipTX (oddSymmRefinedGF K))
        = ((X 0 * expTSubOneXAddXY K - 1) * (X 0 - expTSubOneXAddXY K)) *
            (2 * (oddSymmRefinedGF K + flipTX (oddSymmRefinedGF K))) := by simp only [Den]; ring
      _ = Num := by rw [two_mul_oddSymmRefinedGF_add_flipTX, denom_mul_hatSymmRefinedGF_sub_neg]
  have hdiv : oddSymmRefinedGF K + flipTX (oddSymmRefinedGF K) = Num * Den⁻¹ := by
    rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp [Den, map_ofNat]), mul_comm]; exact hmul
  have hd := congr_arg (diagonalUpperOp K) hdiv
  rwa [map_add, diagonalUpperOp_oddSymmRefinedGF, diagonalUpperOp_flipTX_oddSymmRefinedGF,
    add_zero] at hd
end FieldProposition25

section Errata2
private lemma coeff_zero_one_one_X1_X2_mul {R : Type*} [CommRing R] (G : MvPowerSeries (Fin 3) R) :
    coeff (fin3 0 1 1) (X 1 * X 2 * G) = constantCoeff G := by
  rw [mul_assoc, coeff_X1_mul_fin3, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.sub_self,
    coeff_X2_mul_fin3, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Nat.sub_self, fin3_zero,
    coeff_zero_eq_constantCoeff_apply]

/-- Non-invertibility check for the denominator omitting $t$ in the first factor:
$2 (e^{(t - 1) x (y + 1)} - 1) (t - e^{(t - 1) x (y + 1)})$ has zero constant term. -/
theorem constantCoeff_printed_bracketed_denom_eq_zero :
    constantCoeff (2 * (expTSubOneXAddXY ℚ - 1) * (X 0 - expTSubOneXAddXY ℚ)) = 0 := by simp

/-- Cleared-denominator discrepancy when omitting the factor $t$ in the first denominator
factor: the product fails to match the numerator at the $t^0 x^1 y^1$ coefficient ($0 \ne 2$). -/
theorem printed_bracketed_denom_mul_ne :
    2 * (expTSubOneXAddXY ℚ - 1) * (X 0 - expTSubOneXAddXY ℚ) *
        (oddSymmRefinedGF ℚ + flipTX (oddSymmRefinedGF ℚ)) ≠
      X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1) := by
  intro h; have hc := congr_arg (coeff (fin3 0 1 1)) (congr_arg (2 * ·) h)
  have hsub := hasSubst_substTNegXY ℚ
  set P := (X 0 * expTSubOneXY ℚ + formalExp ((X 0 - 1) * X 1)) *
    subst (substTXAddXY ℚ) (eulerianFullGF ℚ)
  set D := 2 * (expTSubOneXAddXY ℚ - 1) * (X 0 - expTSubOneXAddXY ℚ)
  set N := (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp (((X 0 - 1) * X 1 : MvPowerSeries (Fin 3) ℚ)) *
    (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)
  have hU : 2 * (oddSymmRefinedGF ℚ + flipTX (oddSymmRefinedGF ℚ)) =
      X 1 * X 2 * (P + subst (substTNegXY ℚ) P) := by
    rw [two_mul_oddSymmRefinedGF_add_flipTX, hatSymmRefinedGF_eq_subst ℚ,
      subst_mul hsub, subst_mul hsub, subst_mul hsub, subst_X hsub, subst_X hsub]
    simp only [P, subst_mul hsub, substTNegXY_one, substTNegXY_two]; ring
  have hlhs : coeff (fin3 0 1 1)
      (2 * (D * (oddSymmRefinedGF ℚ + flipTX (oddSymmRefinedGF ℚ)))) = 0 := by
    rw [show 2 * (D * (oddSymmRefinedGF ℚ + flipTX (oddSymmRefinedGF ℚ))) =
        D * (2 * (oddSymmRefinedGF ℚ + flipTX (oddSymmRefinedGF ℚ))) by ring, hU,
      show D * (X 1 * X 2 * (P + subst (substTNegXY ℚ) P)) =
        X 1 * X 2 * (D * (P + subst (substTNegXY ℚ) P)) by ring,
      coeff_zero_one_one_X1_X2_mul, map_mul, constantCoeff_printed_bracketed_denom_eq_zero,
      zero_mul]
  have hrhs : coeff (fin3 0 1 1)
      (2 * (X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1) : MvPowerSeries (Fin 3) ℚ)) = 4 := by
    rw [show (2 * (X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) : MvPowerSeries (Fin 3) ℚ) =
      X 1 * X 2 * (2 * N) by simp only [N]; ring, coeff_zero_one_one_X1_X2_mul]
    simp only [N, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, constantCoeff_X,
      constantCoeff_formalExp (cc_tx3 ℚ), constantCoeff_formalExp (cc_2txy ℚ)]; norm_num
  linarith

/-- Coefficient discrepancy under the literal brace expansion
$3 e^{(t - 1) x (y + 1)} - t$ of the denominator without $t$: the $t^0 x^1 y^1$ coefficient is
$2 / 3 \ne 1$. -/
theorem oddSymmRefinedGF_ne_printed_literal_denom : oddSymmRefinedGF ℚ ≠ diagonalUpperOp ℚ
      ((X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) * (3 * expTSubOneXAddXY ℚ - X 0)⁻¹) := by
  intro h; have hc := congr_arg (coeff (fin3 0 1 1)) h
  set N := (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp (((X 0 - 1) * X 1 : MvPowerSeries (Fin 3) ℚ)) *
    (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)
  have hlhs : coeff (fin3 0 1 1) (oddSymmRefinedGF ℚ) = 1 := by
    have hb : Odd 1 ∧ 1 ≤ 1 ∧ 1 ≤ 1 ∧ 2 * 0 < 1 := ⟨odd_one, le_rfl, le_rfl, by omega⟩
    rw [coeff_oddSymmRefinedGF, ite_eq_left_iff.mpr fun hn ↦ (hn hb).elim]; simp
  have hrhs : coeff (fin3 0 1 1) (diagonalUpperOp ℚ
      ((X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) *
        (3 * expTSubOneXAddXY ℚ - X 0)⁻¹)) = 2 / 3 := by
    have hlt : 2 * (fin3 0 1 1) 0 < (fin3 0 1 1) 1 := by simp
    rw [coeff_diagonalUpperOp, ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim,
      show (X 1 * X 2 * (X 0 + 1) * (X 0 - 1) ^ 2 * formalExp ((X 0 - 1) * X 1) *
        (formalExp (2 * (X 0 - 1) * X 1 * X 2) + 1)) * (3 * expTSubOneXAddXY ℚ - X 0)⁻¹ =
        X 1 * X 2 * (N * (3 * expTSubOneXAddXY ℚ - X 0)⁻¹) by simp only [N]; ring,
      coeff_zero_one_one_X1_X2_mul]
    have hinv : constantCoeff ((3 * expTSubOneXAddXY ℚ - X 0)⁻¹) = (3 : ℚ)⁻¹ := by
      have hcu := congr_arg constantCoeff
        (MvPowerSeries.mul_inv_cancel (3 * expTSubOneXAddXY ℚ - X 0) (by simp [map_ofNat]))
      simp only [map_mul, map_sub, map_ofNat, map_one, constantCoeff_expTSubOneXAddXY,
        constantCoeff_X, mul_one, sub_zero] at hcu
      exact eq_inv_of_mul_eq_one_right hcu
    simp only [N, map_mul, map_add, map_sub, map_pow, map_one, constantCoeff_X, hinv,
      constantCoeff_formalExp (cc_tx3 ℚ), constantCoeff_formalExp (cc_2txy ℚ)]; norm_num
  linarith
end Errata2

end Papers.arxiv_2102_08508
end
