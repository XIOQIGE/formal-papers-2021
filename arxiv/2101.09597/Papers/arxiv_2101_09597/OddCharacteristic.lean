module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09597.BilinearStructure
public import Papers.arxiv_2101_09597.CharacterBound
public import Papers.arxiv_2101_09597.Defs
public import Papers.arxiv_2101_09597.Examples
public import Papers.arxiv_2101_09597.Preparations

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_09597.GraphTheory

/-!
# Odd-Characteristic Upper Bound and Exact Values of $\mathcal{S}_{3, 2}$

This module formalizes Section 4 and Theorem 2.1 (``) of `arXiv:2101.09597`
(Ali Mohammadi and Giorgis Petridis, *Almost orthogonal subsets of vector spaces over finite
fields*), establishing the sharp upper bound and exact value of $\mathcal{S}_{3, 2}(q, n, B)$
for all $n \ge 0$ and odd prime powers $q \ge 7$, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_09597.oddBound`: the piecewise target bound of Theorem 2.1.
* `Papers.arxiv_2101_09597.card_le_of_forall_selfOrth_ortho_finrank`,
  `Papers.arxiv_2101_09597.card_le_of_forall_selfOrth_ortho_pi`, and
  `Papers.arxiv_2101_09597.card_le_oddBound_of_forall_selfOrth_ortho_finrank`: Lemma 4.1
  (``).
* `Papers.arxiv_2101_09597.card_le_odd_bound_or_exists_pair`: Proposition 4.2
  (``), including the non-orthogonality condition `B v w ≠ 0`.
* `Papers.arxiv_2101_09597.lem_vz_source_counterexample` and
  `Papers.arxiv_2101_09597.card_selfOrthNeigh_pairOrth_le`: 5-dimensional counterexample to
  Lemma 4.3 (``) as stated in the source and the repaired neighbourhood bound.
* `Papers.arxiv_2101_09597.card_le_of_odd_card_finrank`,
  `Papers.arxiv_2101_09597.card_le_of_odd_card`,
  `Papers.arxiv_2101_09597.maxKLOrthogonalCard_three_two_le_of_odd_card`,
  `Papers.arxiv_2101_09597.maxKLOrthogonalCard_three_two_eq_of_odd_card`, and
  `Papers.arxiv_2101_09597.maxKLOrthogonalCard_three_two_eq_of_even_epsilon_eq_one_all_odd`:
  Theorem 2.1 and the exact values of $\mathcal{S}_{3, 2}(q, n, B)$.

## Source correspondence

* Section 2, Theorem 2.1 `` and displays (`main.tex` lines 260–278).
* Section 4, Lemma 4.1 ``, Proposition 4.2 ``,
  Lemma 4.3 ``, and completion of Theorem 2.1 (`main.tex` lines 587–761).

## Formalization Notes

* Lemma 4.3 `` (`main.tex` lines 662–668): the inequality
  $|R_{\bm{z}}| \le 3 q^{d_n - 1} - 3$ does not hold unconditionally for all
  $\bm{z} \in S_{\bm{v}\bm{w}}$, even under all hypotheses of ``,
  $\bm{z} \in S_{\bm{v}\bm{w}}^*$, and an edge from $\bm{z}$ to $R_{\bm{v}}$, when
  $\bm{z} \perp V_{\bm{w}}$ (`lem_vz_source_counterexample`). Adding the disjunction that
  $\bm{z}$ is non-orthogonal to both $V_{\bm{v}}$ and $V_{\bm{w}}$ or orthogonal to both
  repairs the bound (`card_selfOrthNeigh_pairOrth_le`), and splitting the Case 1 / Case 2
  dichotomy of Theorem 2.1 along this condition completes the proof cleanly.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)

universe u v

/-! ### Target bound and dimension helpers -/

/-- Upper-bound target function of Theorem 2.1 (``, `main.tex` lines
264–267) on an $n$-dimensional vector space over a field of cardinality $q$, where `epsOne`
records whether $\varepsilon(\mathcal{B}) = 1$. -/
noncomputable def oddBound (q n : ℕ) (epsOne : Prop) : ℕ := by
  classical
  exact if Odd n then 2 * q ^ ((n - 1) / 2) + 1
    else if epsOne then 2 * q ^ (n / 2) - 2
    else if n = 2 then 4
    else 2 * q ^ (n / 2 - 1) + 4

lemma oddBound_def (q n : ℕ) (epsOne : Prop) : oddBound q n epsOne = by
    classical exact if Odd n then 2 * q ^ ((n - 1) / 2) + 1
      else if epsOne then 2 * q ^ (n / 2) - 2
      else if n = 2 then 4 else 2 * q ^ (n / 2 - 1) + 4 := by rfl

@[simp] lemma oddBound_apply (q n : ℕ) (epsOne : Prop) [Decidable epsOne] :
    oddBound q n epsOne = if Odd n then 2 * q ^ ((n - 1) / 2) + 1
      else if epsOne then 2 * q ^ (n / 2) - 2
      else if n = 2 then 4 else 2 * q ^ (n / 2 - 1) + 4 := by
  rw [oddBound_def]; split_ifs <;> rfl

private lemma odd_card_of_not_isSquare_loc {F : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) : Odd (Fintype.card F) := Nat.odd_iff.mpr
  (FiniteField.odd_card_of_char_ne_two fun hc ↦ hγ (FiniteField.isSquare_of_char_two hc γ))

private lemma card_filter_mem_erase_zero {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] [DecidableEq V] (W : Submodule F V) [DecidablePred (· ∈ W)] :
    ((Finset.univ.filter (· ∈ W)).erase 0).card = Fintype.card F ^ Module.finrank F W - 1 := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [Finset.card_erase_of_mem (by simp [W.zero_mem] : (0 : V) ∈ Finset.univ.filter (· ∈ W)),
    (Fintype.card_subtype (· ∈ W)).symm, Module.card_eq_pow_finrank (K := F)]

private lemma seven_mul_pow_pred_le {q k : ℕ} (hq7 : 7 ≤ q) (hk : 1 ≤ k) :
    7 * q ^ (k - 1) ≤ q ^ k := by
  rw [show q ^ k = q * q ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
  exact Nat.mul_le_mul_right _ hq7

private lemma eq_zero_or_eq_zero_of_isKL_three_two {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {r a b : V} (hr : r ∈ S) (ha : a ∈ S)
    (hb : b ∈ S) (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b) (hBab : B a b ≠ 0) :
    B r a = 0 ∨ B r b = 0 := by
  classical
  let T : Finset V := {r, a, b}
  have hTS : (T : Set V) ⊆ (S : Set V) := fun z hz ↦ by
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  obtain ⟨U, hUT, hUcard, hUpair⟩ := (isKLOrthogonal_iff.mp hS).2 T hTS
    (by rw [Finset.card_insert_of_notMem (by simp [hra, hrb]), Finset.card_pair hab])
  obtain ⟨x, y, hxy, hUeq⟩ := Finset.card_eq_two.mp hUcard
  have hxT : x ∈ T := hUT (by simp [hUeq]); have hyT : y ∈ T := hUT (by simp [hUeq])
  have hBxy : B x y = 0 := hUpair (by simp [hUeq]) (by simp [hUeq]) hxy
  simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT hyT
  rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl
  exacts [(hxy rfl).elim, Or.inl hBxy, Or.inr hBxy, Or.inl ((hBsymm.eq _ _).trans hBxy),
    (hxy rfl).elim, (hBab hBxy).elim, Or.inr ((hBsymm.eq _ _).trans hBxy),
    (hBab ((hBsymm.eq _ _).trans hBxy)).elim, (hxy rfl).elim]

private lemma anisotropic_of_finrank_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBnd : B.Nondegenerate)
    (hn1 : Module.finrank F V = 1) {x : V} (hx0 : x ≠ 0) : B x x ≠ 0 := fun hxx ↦ by
  have htop : (F ∙ x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hn1, finrank_span_singleton hx0])
  have hker : x ∈ LinearMap.ker B := LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : y ∈ F ∙ x)
    rw [← hc]; simp [hxx]
  rw [BilinForm.nondegenerate_iff_ker_eq_bot.mp hBnd, Submodule.mem_bot] at hker; exact hx0 hker

private lemma linearIndependent_pair_of_ne_zero_of_self_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {x y : V}
    (hxy : B x y ≠ 0) (hself : B x x = 0 ∨ B y y = 0) : LinearIndependent F ![x, y] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have h1 : c 0 * B x x + c 1 * B y x = 0 := by
    simpa [BilinForm.smul_left] using congr_arg (B · x) hc
  have h2 : c 0 * B x y + c 1 * B y y = 0 := by
    simpa [BilinForm.smul_left] using congr_arg (B · y) hc
  have hyx : B y x ≠ 0 := fun h ↦ hxy ((hBsymm.eq x y).trans h)
  rcases hself with hxx | hyy
  · have hc1 : c 1 = 0 := (mul_eq_zero.mp (by simpa [hxx] using h1)).resolve_right hyx
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa [hc1] using h2)).resolve_right hxy
    fin_cases i <;> assumption
  · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa [hyy] using h2)).resolve_right hxy
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by simpa [hc0] using h1)).resolve_right hyx
    fin_cases i <;> assumption

private lemma exists_selfOrthNeigh_not_perp {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} {S : Finset V} {s z : V}
    (hz : ¬ ∀ x ∈ selfOrthSpan B S s, B z x = 0) :
    ∃ r ∈ selfOrthNeigh B S s, B z r ≠ 0 := by
  by_contra hno; push Not at hno; apply hz; intro x hx; rw [selfOrthSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem r hr => exact hno r hr | zero => simp
  | add _ _ _ _ ih1 ih2 => simp [ih1, ih2] | smul _ _ _ ih => simp [ih]

private lemma quadratic_tail_le_seven_pow : ∀ m : ℕ, 2 ≤ m → (2 * m + 3) * (m + 2) ≤ 7 ^ m
  | 0, hm | 1, hm => by omega
  | 2, _ => by norm_num
  | m + 3, _ => by
    have := quadratic_tail_le_seven_pow (m + 2) (by omega)
    have : 7 ^ (m + 3) = 7 * 7 ^ (m + 2) := pow_succ' 7 (m + 2); nlinarith

private lemma two_mul_add_two_le_seven_pow_pred : ∀ t : ℕ, 2 ≤ t → 2 * t + 2 ≤ 2 * 7 ^ (t - 1)
  | 0, ht | 1, ht => by omega
  | 2, _ => by norm_num
  | t + 3, _ => by
    have := two_mul_add_two_le_seven_pow_pred (t + 2) (by omega)
    rw [show t + 3 - 1 = (t + 2 - 1) + 1 by omega, pow_succ']; omega

private lemma maxOrthogonalDim_finrank_eq {F V : Type*} [Field F] [Finite F] {γ : F}
    (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn2 : 2 ≤ Module.finrank F V) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) :
    maxOrthogonalDim B = by classical
      exact if Odd (Module.finrank F V) then (Module.finrank F V - 1) / 2
        else if subspaceEpsilon γ B = 1 then Module.finrank F V / 2
        else Module.finrank F V / 2 - 1 := by
  classical
  obtain ⟨B', ⟨e⟩, hB'symm, hB'nd, heps'⟩ := exists_isometryEquiv_pi_of_finrank_eq rfl B
  rw [maxOrthogonalDim_eq_of_isometryEquiv e,
    maxOrthogonalDim_eq hγ hn2 (hB'symm hBsymm) (hB'nd hBnd), heps' γ]

private lemma half_triangular_le_pow_maxOrthogonalDim {F V : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn5 : 5 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    Module.finrank F V * (Module.finrank F V + 1) / 2 ≤ Fintype.card F ^ maxOrthogonalDim B := by
  classical
  rw [maxOrthogonalDim_finrank_eq hγ (by omega) hBsymm hBnd]
  by_cases hn5_eq : Module.finrank F V = 5
  · rw [hn5_eq, ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Odd 5) h]
    have : 7 ^ 2 ≤ Fintype.card F ^ 2 := Nat.pow_le_pow_left hq7 2; norm_num at *; omega
  · let m := Module.finrank F V / 2 - 1
    have hquad := quadratic_tail_le_seven_pow m (by omega)
    have hpow7 := Nat.pow_le_pow_left hq7 m
    have hdiv : Module.finrank F V * (Module.finrank F V + 1) / 2 ≤ (2 * m + 3) * (m + 2) :=
      Nat.div_le_of_le_mul (by nlinarith [show Module.finrank F V ≤ 2 * m + 3 by omega])
    have hd_ge : m ≤ if Odd (Module.finrank F V) then (Module.finrank F V - 1) / 2
        else if subspaceEpsilon γ B = 1 then Module.finrank F V / 2
        else m := by split_ifs <;> omega
    exact hdiv.trans (hquad.trans (hpow7.trans (Nat.pow_le_pow_right (by omega) hd_ge)))

private lemma maxKLOrthogonalCard_two_two_finrank_eq {F V : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn2 : 2 ≤ Module.finrank F V) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) :
    maxKLOrthogonalCard B 2 2 = by classical
      exact if Odd (Module.finrank F V) then Fintype.card F ^ ((Module.finrank F V - 1) / 2)
        else if subspaceEpsilon γ B = 1 then Fintype.card F ^ (Module.finrank F V / 2) - 1
        else Fintype.card F ^ (Module.finrank F V / 2 - 1) + 1 := by
  classical
  obtain ⟨B', ⟨e⟩, hB'symm, hB'nd, heps'⟩ := exists_isometryEquiv_pi_of_finrank_eq rfl B
  rw [maxKLOrthogonalCard_eq_of_isometryEquiv e 2 2,
    maxKLOrthogonalCard_two_two_eq hγ hn2 (hB'symm hBsymm) (hB'nd hBnd), heps' γ]

private lemma maxOrthogonalDim_restrict_pair {F V : Type*} [Field F] [Finite F] {γ : F}
    (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn4 : 4 ≤ Module.finrank F V) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {v w : V} (hvw_li : LinearIndependent F ![v, w])
    (hBvw : B v w ≠ 0) (hBww : B w w = 0) :
    maxOrthogonalDim (B.restrict (subsetOrthogonal B ({v, w} : Set V))) =
      maxOrthogonalDim B - 1 := by
  classical
  let U := subsetOrthogonal B ({v, w} : Set V)
  have hdimU := finrank_subsetOrthogonal_pair hBsymm hBnd hvw_li
  have hdet : B v w ^ 2 ≠ B v v * B w w := by rw [hBww, mul_zero]; exact pow_ne_zero 2 hBvw
  obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hvw_li hdet
  have hepsU := (subspaceEpsilon_restrict_subsetOrthogonal_pair hBsymm hBnd hvw_li hBvw hBww γ).2
  rw [maxOrthogonalDim_finrank_eq hγ (by omega) hsymmU hndU,
    maxOrthogonalDim_finrank_eq hγ (by omega) hBsymm hBnd, hepsU,
    show Module.finrank F U = Module.finrank F V - 2 by dsimp [U]; omega]
  rcases Nat.even_or_odd (Module.finrank F V) with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp only [show ¬ Odd (Module.finrank F V) from Nat.not_odd_iff_even.mpr ⟨k, hk⟩,
      show ¬ Odd (Module.finrank F V - 2) from Nat.not_odd_iff_even.mpr ⟨k - 1, by omega⟩,
      ↓reduceIte]; split_ifs <;> omega
  · simp only [show Odd (Module.finrank F V) from ⟨k, hk⟩,
      show Odd (Module.finrank F V - 2) from ⟨k - 1, by omega⟩, ↓reduceIte]; omega

private lemma two_mul_maxOrthogonalDim_le_finrank {F V : Type*} [Field F] [Finite F]
    {γ : F} (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn2 : 2 ≤ Module.finrank F V) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) :
    2 * maxOrthogonalDim B ≤ Module.finrank F V ∧
      Module.finrank F V - 2 * maxOrthogonalDim B ≤ 2 := by
  classical
  rw [maxOrthogonalDim_finrank_eq hγ hn2 hBsymm hBnd]
  rcases Nat.even_or_odd (Module.finrank F V) with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp only [Nat.not_odd_iff_even.mpr ⟨k, hk⟩, ↓reduceIte]; split_ifs <;> omega
  · simp only [show Odd (Module.finrank F V) from ⟨k, hk⟩, ↓reduceIte]; omega

private lemma one_le_maxOrthogonalDim_of_self_eq_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V} {v : V}
    (hv0 : v ≠ 0) (hvv : B v v = 0) : 1 ≤ maxOrthogonalDim B := by
  have hW : IsOrthogonalSubspace B (F ∙ v) := isOrthogonalSubspace_iff.mpr fun x hx y hy _ ↦ by
    obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hx.1
    obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hy.1; simp [hvv]
  simpa [finrank_span_singleton hv0] using finrank_le_maxOrthogonalDim hW

/-! ### Lemma 4.1 (``) -/

section LemmaSelfOrth

/-- Lemma 4.1 (``): if every linearly independent pair of self-orthogonal
vectors in a $(3, 2)$-orthogonal set $S$ is mutually orthogonal, then $S \setminus D$ is an
orthogonal set and $|S| \le \mathcal{S}_{2,2}(B) + |D|_{\mathrm{Ramsey}}$. -/
theorem card_le_of_forall_selfOrth_ortho_finrank {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V}
    (hBsymm : B.IsSymm) {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V))
    (horth : ∀ x ∈ S, ∀ y ∈ S,
      LinearIndependent F ![x, y] → B x x = 0 → B y y = 0 → B x y = 0) :
    S.card ≤ maxKLOrthogonalCard B 2 2 +
      (if Module.finrank F V ≤ 4 then 2 * Module.finrank F V
      else Module.finrank F V * (Module.finrank F V + 1) / 2 - 1) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  let D : Finset V := nonSelfOrthSubset B S; have hne0 := (isKLOrthogonal_iff.mp hS).1
  have hSD_orth : IsOrthogonalSet B ((S \ D : Finset V) : Set V) := by
    refine isOrthogonalSet_iff.mpr
      ⟨fun x hx ↦ hne0 x (Finset.sdiff_subset hx), fun x hx y hy _ ↦ ?_⟩
    have hxS := (Finset.mem_sdiff.mp hx).1; have hyS := (Finset.mem_sdiff.mp hy).1
    have h0 : ∀ {z : V}, z ∈ S \ D → B z z = 0 := fun hz ↦ not_not.mp fun h ↦
      (Finset.mem_sdiff.mp hz).2 (mem_nonSelfOrthSubset_iff.mpr ⟨(Finset.mem_sdiff.mp hz).1, h⟩)
    by_cases hli : LinearIndependent F ![x, y]
    · exact horth x hxS y hyS hli (h0 hx) (h0 hy)
    · rw [Fintype.linearIndependent_iff] at hli; push Not at hli; obtain ⟨g, hg, i, hgi⟩ := hli
      rw [Fin.sum_univ_two] at hg; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hg1 : g 1 = 0
      · have hg0 : g 0 ≠ 0 := by fin_cases i <;> [exact hgi; exact absurd hg1 hgi]
        rw [hg1, zero_smul, add_zero] at hg
        exact absurd ((smul_eq_zero.mp hg).resolve_left hg0) (hne0 x hxS)
      · dsimp only; rw [show y = (-(g 1)⁻¹ * g 0) • x by rw [← inv_smul_smul₀ hg1 y,
          eq_neg_of_add_eq_zero_right hg, smul_neg, smul_smul, neg_mul, neg_smul],
          BilinForm.smul_right, h0 hx, mul_zero]
  have hSD_le := card_le_maxKLOrthogonalCard (isKLOrthogonal_two_two_iff.mpr hSD_orth)
  have hD_le := card_nonSelfOrthSubset_le_piecewise hBsymm hS
  have hsum := Finset.card_sdiff_add_card_eq_card
    (fun _ hx ↦ (mem_nonSelfOrthSubset_iff.mp hx).1 : D ⊆ S)
  dsimp only [D] at hSD_le hsum; omega

/-- Coordinate specialization of `card_le_of_forall_selfOrth_ortho_finrank` to $F^n$. -/
theorem card_le_of_forall_selfOrth_ortho_pi {F : Type*} [Field F] [Finite F] {n : ℕ}
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F)))
    (horth : ∀ x ∈ S, ∀ y ∈ S,
      LinearIndependent F ![x, y] → B x x = 0 → B y y = 0 → B x y = 0) :
    S.card ≤ maxKLOrthogonalCard B 2 2 +
      (if n ≤ 4 then 2 * n else n * (n + 1) / 2 - 1) := by
  simpa [Module.finrank_fin_fun] using card_le_of_forall_selfOrth_ortho_finrank hBsymm hS horth

/-- Quantitative Lemma 4.1 (``): for $q \ge 7$ odd and $n \ge 3$, if every
linearly independent self-orthogonal pair in $S$ is mutually orthogonal, then $|S| \le
\text{oddBound}$. -/
theorem card_le_oddBound_of_forall_selfOrth_ortho_finrank {F V : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn3 : 3 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V))
    (horth : ∀ x ∈ S, ∀ y ∈ S,
      LinearIndependent F ![x, y] → B x x = 0 → B y y = 0 → B x y = 0) :
    S.card ≤ oddBound (Fintype.card F) (Module.finrank F V) (subspaceEpsilon γ B = 1) := by
  classical
  have hbase := card_le_of_forall_selfOrth_ortho_finrank hBsymm hS horth
  have hS22 := maxKLOrthogonalCard_two_two_finrank_eq hγ (by omega) hBsymm hBnd
  have hd := maxOrthogonalDim_finrank_eq hγ (by omega) hBsymm hBnd
  rw [oddBound_apply]
  by_cases hn4 : Module.finrank F V ≤ 4
  · simp only [hn4, ↓reduceIte] at hbase
    rcases Nat.even_or_odd (Module.finrank F V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show Module.finrank F V = 4 by omega] at hbase hS22 ⊢
      simp only [show ¬ Odd 4 by decide, ↓reduceIte] at hS22 ⊢
      have hq2 : 49 ≤ Fintype.card F ^ 2 := by nlinarith
      by_cases heps : subspaceEpsilon γ B = 1
      · simp only [heps, ↓reduceIte] at hS22 ⊢; norm_num at hS22 ⊢; omega
      · simp only [heps, ↓reduceIte] at hS22 ⊢; norm_num at hS22 ⊢; omega
    · rw [show Module.finrank F V = 3 by omega] at hbase hS22 ⊢
      simp only [show Odd 3 by decide, ↓reduceIte] at hS22 ⊢; norm_num at hS22 ⊢; omega
  · simp only [hn4, ↓reduceIte] at hbase
    have htri := half_triangular_le_pow_maxOrthogonalDim hγ hq7 (by omega) hBsymm hBnd
    rw [hd] at htri
    rcases Nat.even_or_odd (Module.finrank F V) with hev | hod
    · simp only [Nat.not_odd_iff_even.mpr hev, show Module.finrank F V ≠ 2 by omega, ↓reduceIte]
        at hS22 htri ⊢
      by_cases heps : subspaceEpsilon γ B = 1
      · simp only [heps, ↓reduceIte] at hS22 htri ⊢
        have := Nat.one_le_pow (Module.finrank F V / 2) (Fintype.card F) (by omega); omega
      · simp only [heps, ↓reduceIte] at hS22 htri ⊢
        have := Nat.one_le_pow (Module.finrank F V / 2 - 1) (Fintype.card F) (by omega); omega
    · simp only [hod, ↓reduceIte] at hS22 htri ⊢
      have := Nat.one_le_pow ((Module.finrank F V - 1) / 2) (Fintype.card F) (by omega); omega

/-- Coordinate specialization of `card_le_oddBound_of_forall_selfOrth_ortho_finrank` to $F^n$. -/
theorem card_le_oddBound_of_forall_selfOrth_ortho_pi {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) {n : ℕ}
    (hn3 : 3 ≤ n) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset (Fin n → F)} (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F)))
    (horth : ∀ x ∈ S, ∀ y ∈ S,
      LinearIndependent F ![x, y] → B x x = 0 → B y y = 0 → B x y = 0) :
    S.card ≤ oddBound (Fintype.card F) n (epsilon γ B = 1) := by
  classical
  simpa [Module.finrank_fin_fun] using card_le_oddBound_of_forall_selfOrth_ortho_finrank hγ hq7
    (by simpa [Module.finrank_fin_fun] using hn3) hBsymm hBnd hS horth

end LemmaSelfOrth

/-! ### Proposition 4.2 (``) -/

section PropSummary

private lemma card_nonOrthNeigh_le_of_dim_lt {F V : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) (hq3 : 3 ≤ Fintype.card F) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn2 : 2 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {s : V} (hs : s ∈ S)
    (hlt : Module.finrank F (selfOrthSpan B S s) < maxOrthogonalDim B) :
    (nonOrthNeigh B S s).card ≤
      Fintype.card F ^ (maxOrthogonalDim B - 1) +
        (Module.finrank F V - 2 * maxOrthogonalDim B) + 1 := by
  classical
  have _ : Finite V := Module.finite_of_finite F; let _ : Fintype V := Fintype.ofFinite V
  have h2d := two_mul_maxOrthogonalDim_le_finrank hγ hn2 hBsymm hBnd
  obtain ⟨-, -, -, -, -, h2dim⟩ := nonOrthNeigh_structure hBsymm hBnd hS hs
  have hR_le := (Finset.card_le_card (fun r hr ↦ Finset.mem_erase.mpr
    ⟨(isKLOrthogonal_iff.mp hS).1 r (mem_selfOrthNeigh_iff.mp hr).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, selfOrthSpan_def B S s ▸
        Submodule.subset_span hr⟩⟩ : selfOrthNeigh B S s ⊆
      (Finset.univ.filter (· ∈ selfOrthSpan B S s)).erase 0)).trans_eq
    (card_filter_mem_erase_zero (selfOrthSpan B S s))
  have hadd := card_nonOrthNeigh_eq_add B S s
  have hmono : ∀ d k : ℕ, d + k ≤ maxOrthogonalDim B - 1 →
      (Fintype.card F ^ d - 1) + (Module.finrank F V - 2 * d) ≤
        (Fintype.card F ^ (d + k) - 1) + (Module.finrank F V - 2 * (d + k)) := fun d k hk ↦ by
    induction k with
    | zero => simp | succ k ih =>
      have := ih (by omega); have := Nat.one_le_pow (d + k) (Fintype.card F) (by omega)
      have : 3 * Fintype.card F ^ (d + k) ≤ Fintype.card F ^ (d + (k + 1)) := by
        rw [← add_assoc, pow_succ']; exact Nat.mul_le_mul_right _ hq3
      omega
  have hstep := hmono (Module.finrank F (selfOrthSpan B S s))
    (maxOrthogonalDim B - 1 - Module.finrank F (selfOrthSpan B S s)) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at hstep
  have := Nat.one_le_pow (maxOrthogonalDim B - 1) (Fintype.card F) (by omega); omega

private lemma mem_subsetOrthogonal_selfOrthNeigh_of_ne_zero {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} (hBsymm : B.IsSymm) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v w : V} (hvS : v ∈ S) (hwS : w ∈ S)
    (hvw_ne : v ≠ w) (hBvw : B v w ≠ 0) (hww : B w w = 0) :
    w ∈ subsetOrthogonal B (selfOrthNeigh B S v : Set V) := by
  rw [mem_subsetOrthogonal_iff]; intro r hr
  rcases eq_or_ne r w with rfl | hrw
  · exact hww
  · obtain ⟨hrS, hrv, hBrv, _⟩ := mem_selfOrthNeigh_iff.mp hr
    rcases eq_zero_or_eq_zero_of_isKL_three_two hBsymm hS hrS hvS hwS hrv hrw hvw_ne hBvw with
      h0 | h0
    exacts [(hBrv h0).elim, (hBsymm.eq w r).trans h0]

private lemma add_three_le_oddBound {q n d c1 c2 c3 : ℕ} {epsOne : Prop} (hq7 : 7 ≤ q)
    (hn3 : 3 ≤ n) (hd_pos : 1 ≤ d)
    (hd : d = by classical
      exact if Odd n then (n - 1) / 2 else if epsOne then n / 2 else n / 2 - 1)
    {S22 : ℕ} (hS22 : S22 = by classical
      exact if Odd n then q ^ ((n - 1) / 2)
        else if epsOne then q ^ (n / 2) - 1 else q ^ (n / 2 - 1) + 1)
    (hc1 : c1 ≤ if d = 1 then n else 5 * q ^ (d - 1) - 1)
    (hc2 : c2 ≤ S22) (hc3 : c3 ≤ oddBound q (n - 2) epsOne) :
    c1 + c2 + c3 ≤ oddBound q n epsOne := by
  classical
  have hpow_max := seven_mul_pow_pred_le hq7 hd_pos
  have hpow_d1 : 1 ≤ q ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
  rw [oddBound_apply] at hc3 ⊢
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp only [show ¬ Odd n from Nat.not_odd_iff_even.mpr ⟨k, hk⟩,
      show ¬ Odd (n - 2) from Nat.not_odd_iff_even.mpr ⟨k - 1, by omega⟩,
      show n ≠ 2 by omega, ↓reduceIte] at hd hS22 hc3 ⊢
    by_cases heps : epsOne
    · simp only [heps, ↓reduceIte] at hd hS22 hc3 ⊢
      simp only [show d ≠ 1 by omega, ↓reduceIte] at hc1
      rw [show (n - 2) / 2 = d - 1 by omega] at hc3
      rw [show n / 2 = d by omega] at hS22 ⊢; omega
    · simp only [heps, ↓reduceIte] at hd hS22 hc3 ⊢
      by_cases hn4 : n = 4
      · subst hn4; norm_num at hd hS22 hc3 ⊢; rw [hd] at hc1; norm_num at hc1; omega
      · simp only [show n - 2 ≠ 2 by omega, show d ≠ 1 by omega, ↓reduceIte] at hc1 hc3
        rw [show (n - 2) / 2 - 1 = d - 1 by omega] at hc3
        rw [show n / 2 - 1 = d by omega] at hS22 ⊢; omega
  · simp only [show Odd n from ⟨k, hk⟩, show Odd (n - 2) from ⟨k - 1, by omega⟩, ↓reduceIte]
      at hd hS22 hc3 ⊢
    by_cases hd1 : d = 1
    · simp only [hd1, ↓reduceIte] at hc1; rw [hd1] at hd; have hn3' : n = 3 := by omega
      subst hn3'; norm_num at *; omega
    · simp only [hd1, ↓reduceIte] at hc1
      rw [show (n - 2 - 1) / 2 = d - 1 by omega] at hc3
      rw [show (n - 1) / 2 = d by omega] at hS22 ⊢; omega

private lemma card_le_odd_bound_or_exists_pair_of_ih {F V : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn3 : 3 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V))
    (hIH : ∀ ⦃v w : V⦄, v ∈ S → w ∈ S → LinearIndependent F ![v, w] →
      B v v = 0 → B w w = 0 → B v w ≠ 0 →
      (pairOrthSubset B S v w).card ≤
        oddBound (Fintype.card F) (Module.finrank F V - 2) (subspaceEpsilon γ B = 1)) :
    S.card ≤ oddBound (Fintype.card F) (Module.finrank F V) (subspaceEpsilon γ B = 1) ∨
      ∃ v ∈ S, ∃ w ∈ S, LinearIndependent F ![v, w] ∧ B v v = 0 ∧ B w w = 0 ∧ B v w ≠ 0 ∧
        Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B ∧
        Module.finrank F (selfOrthSpan B S w) = maxOrthogonalDim B ∧
        v ∈ selfOrthSpan B S w ∧ w ∈ selfOrthSpan B S v ∧
        (pairOrthSubset B S v w).card ≤
          oddBound (Fintype.card F) (Module.finrank F V - 2) (subspaceEpsilon γ B = 1) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  by_cases horth : ∀ x ∈ S, ∀ y ∈ S,
      LinearIndependent F ![x, y] → B x x = 0 → B y y = 0 → B x y = 0
  · exact Or.inl (card_le_oddBound_of_forall_selfOrth_ortho_finrank hγ hq7 hn3 hBsymm hBnd hS horth)
  · push Not at horth
    obtain ⟨v, hvS, w, hwS, hvw_li, hvv, hww, hBvw⟩ := horth
    have hvw_ne : v ≠ w := fun h ↦ one_ne_zero
      (Fintype.linearIndependent_iff.mp hvw_li ![1, -1] (by rw [Fin.sum_univ_two]; simp [h]) 0)
    have hSvw := hIH hvS hwS hvw_li hvv hww hBvw
    have hd_eq := maxOrthogonalDim_finrank_eq hγ (by omega) hBsymm hBnd
    have hS22 := maxKLOrthogonalCard_two_two_finrank_eq hγ (by omega) hBsymm hBnd
    have hd_pos := one_le_maxOrthogonalDim_of_self_eq_zero ((isKLOrthogonal_iff.mp hS).1 v hvS) hvv
    have hfinish_sub : ∀ {s t : V}, s ∈ S → t ∈ S →
        Module.finrank F (selfOrthSpan B S s) < maxOrthogonalDim B →
        (nonOrthNeigh B S s).card + (nonOrthNeigh B S t).card +
          (pairOrthSubset B S v w).card ≤
            oddBound (Fintype.card F) (Module.finrank F V) (subspaceEpsilon γ B = 1) :=
      fun {s t} hs ht hlt ↦ by
      have hSs := card_nonOrthNeigh_le_of_dim_lt hγ (by omega : 3 ≤ Fintype.card F)
        (by omega) hBsymm hBnd hS hs hlt
      have hSt := card_le_maxKLOrthogonalCard
        (isKLOrthogonal_two_two_iff.mpr (isOrthogonalSet_nonOrthNeigh hBsymm hS ht))
      have h2d := two_mul_maxOrthogonalDim_le_finrank hγ (by omega) hBsymm hBnd
      have hc1 : (nonOrthNeigh B S s).card ≤ if maxOrthogonalDim B = 1 then Module.finrank F V
          else 5 * Fintype.card F ^ (maxOrthogonalDim B - 1) - 1 := by
        split_ifs with hd1
        · rw [hd1] at hSs; norm_num at hSs; omega
        · have : 7 ≤ Fintype.card F ^ (maxOrthogonalDim B - 1) :=
            hq7.trans (Nat.le_self_pow (by omega) _)
          omega
      exact add_three_le_oddBound hq7 hn3 hd_pos hd_eq hS22 hc1 hSt hSvw
    have hdec := card_le_firstDecomp_of_ne_zero hBsymm hvS hwS hvw_ne hBvw
    have h_in_span : ∀ {a b : V}, a ∈ S → b ∈ S → a ≠ b → B a b ≠ 0 → B b b = 0 →
        Module.finrank F (selfOrthSpan B S a) = maxOrthogonalDim B →
        b ∈ selfOrthSpan B S a := fun {a b} ha hb hab hBab hbb hdim_a ↦
      by_contra fun hb_not ↦ not_mem_subsetOrthogonal_of_self_eq_zero_of_maxOrthogonalDim hBsymm
        (isOrthogonalSubspace_selfOrthSpan hBsymm hS ha).1
        (fun _ hx ↦ selfOrthSpan_self_eq_zero hBsymm hS ha hx) hdim_a (selfOrthSpan_def B S a)
        hb_not (isSelfOrthogonal_iff.mpr ⟨(isKLOrthogonal_iff.mp hS).1 b hb, hbb⟩)
        (mem_subsetOrthogonal_selfOrthNeigh_of_ne_zero hBsymm hS ha hb hab hBab hbb)
    by_cases hv_dim : Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B
    · by_cases hw_dim : Module.finrank F (selfOrthSpan B S w) = maxOrthogonalDim B
      · exact Or.inr ⟨v, hvS, w, hwS, hvw_li, hvv, hww, hBvw, hv_dim, hw_dim,
          h_in_span hwS hvS hvw_ne.symm (fun h ↦ hBvw ((hBsymm.eq v w).trans h)) hvv hw_dim,
          h_in_span hvS hwS hvw_ne hBvw hww hv_dim, hSvw⟩
      · exact Or.inl (by have := hfinish_sub hwS hvS (lt_of_le_of_ne (finrank_le_maxOrthogonalDim
          (isOrthogonalSubspace_selfOrthSpan hBsymm hS hwS).1) hw_dim); omega)
    · exact Or.inl (hdec.trans (hfinish_sub hvS hwS (lt_of_le_of_ne (finrank_le_maxOrthogonalDim
        (isOrthogonalSubspace_selfOrthSpan hBsymm hS hvS).1) hv_dim)))

end PropSummary

/-! ### Lemma 4.3 (``): counterexample and repaired lemma -/

section LemmaVZ

private def ceVec (s : ZMod 7) (p : ZMod 7 × ZMod 7) : Fin 5 → ZMod 7 :=
  ![p.1, s * p.1, p.2, s * p.2, 0]

private lemma ceVec_inj (s : ZMod 7) : Function.Injective (ceVec s) := fun _ _ h ↦ Prod.ext
  (by simpa [ceVec] using congr_fun h 0) (by simpa [ceVec] using congr_fun h 2)

private lemma oddNormalForm_ce_apply (x y : Fin 5 → ZMod 7) :
    oddNormalForm 5 (1 : ZMod 7) x y =
      x 0 * y 0 - x 1 * y 1 + x 2 * y 2 - x 3 * y 3 + x 4 * y 4 := by
  rw [oddNormalForm_apply, Fin.sum_univ_five]; simp; ring

private lemma oddNormalForm_ceVec (s a b : ZMod 7) (y : Fin 5 → ZMod 7) :
    oddNormalForm 5 (1 : ZMod 7) (ceVec s (a, b)) y =
      a * (y 0 - s * y 1) + b * (y 2 - s * y 3) := by
  rw [oddNormalForm_ce_apply]; dsimp [ceVec]; ring

/-- Genuine-carrier counterexample over $\mathbb{F}_7^5$ certifying that Lemma 4.3
(``, `main.tex` lines 662–668) fails as stated even under all standing hypotheses
of Proposition 4.2 (``), $\bm{z} \in S_{\bm{v}\bm{w}}^*$, and an edge
from $\bm{z}$ to $R_{\bm{v}}$ when $\bm{z} \perp V_{\bm{w}}$: here $|R_{\bm{z}}| = 36 > 18 =
3 \cdot 7^{d_5 - 1} - 3$. -/
theorem lem_vz_source_counterexample :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let B : BilinForm (ZMod 7) (Fin 5 → ZMod 7) := oddNormalForm 5 1
    let v : Fin 5 → ZMod 7 := ![1, 1, 0, 0, 0]; let w : Fin 5 → ZMod 7 := ![1, -1, 0, 0, 0]
    let z : Fin 5 → ZMod 7 := ![0, 0, 1, 1, 1]; let u : Fin 5 → ZMod 7 := ![1, -1, 1, -1, 0]
    let nz : Finset (ZMod 7) := (Finset.univ : Finset (ZMod 7)).erase 0
    let Rv0 := (nz ×ˢ Finset.univ).image fun p : ZMod 7 × ZMod 7 ↦ ![p.1, -p.1, p.2, -p.2, 0]
    let Rw0 := (nz ×ˢ Finset.univ).image fun p : ZMod 7 × ZMod 7 ↦ ![p.1, p.1, p.2, p.2, 0]
    let S : Finset (Fin 5 → ZMod 7) := Rv0 ∪ Rw0 ∪ {z}
    Fintype.card (ZMod 7) = 7 ∧ Odd (Fintype.card (ZMod 7)) ∧ B.IsSymm ∧ B.Nondegenerate ∧
      IsKLOrthogonal B 3 2 (S : Set (Fin 5 → ZMod 7)) ∧ v ∈ S ∧ w ∈ S ∧
      LinearIndependent (ZMod 7) ![v, w] ∧ B v v = 0 ∧ B w w = 0 ∧ B v w ≠ 0 ∧
      Module.finrank (ZMod 7) (selfOrthSpan B S v) = maxOrthogonalDim B ∧
      Module.finrank (ZMod 7) (selfOrthSpan B S w) = maxOrthogonalDim B ∧
      v ∈ selfOrthSpan B S w ∧ w ∈ selfOrthSpan B S v ∧ z ∈ pairOrthSubset B S v w ∧
      (pairOrthSubset B S v w).card ≤
        2 * Fintype.card (ZMod 7) ^ (maxOrthogonalDim B - 1) + 1 ∧
      z ∉ selfOrthSpan B S v ∧ z ∉ selfOrthSpan B S w ∧
      u ∈ selfOrthNeigh B S v ∧ B z u ≠ 0 ∧
      (selfOrthNeigh B S z).card = 36 ∧
      3 * Fintype.card (ZMod 7) ^ (maxOrthogonalDim B - 1) - 3 = 18 ∧
      ¬ ((selfOrthNeigh B S z).card ≤
        3 * Fintype.card (ZMod 7) ^ (maxOrthogonalDim B - 1) - 3) := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩; dsimp only
  let B : BilinForm (ZMod 7) (Fin 5 → ZMod 7) := oddNormalForm 5 1
  let v : Fin 5 → ZMod 7 := ![1, 1, 0, 0, 0]; let w : Fin 5 → ZMod 7 := ![1, -1, 0, 0, 0]
  let z : Fin 5 → ZMod 7 := ![0, 0, 1, 1, 1]; let nz := (Finset.univ : Finset (ZMod 7)).erase 0
  let Rv0 : Finset (Fin 5 → ZMod 7) := (nz ×ˢ Finset.univ).image (ceVec (-1))
  let Rw0 : Finset (Fin 5 → ZMod 7) := (nz ×ˢ Finset.univ).image (ceVec 1)
  rw [show (nz ×ˢ Finset.univ).image (fun p : ZMod 7 × ZMod 7 ↦ ![p.1, -p.1, p.2, -p.2, 0]) = Rv0
      from Finset.image_congr fun p _ ↦ by ext i; fin_cases i <;> simp [ceVec],
    show (nz ×ˢ Finset.univ).image (fun p : ZMod 7 × ZMod 7 ↦ ![p.1, p.1, p.2, p.2, 0]) = Rw0
      from Finset.image_congr fun p _ ↦ by ext i; fin_cases i <;> simp [ceVec]]
  let S : Finset (Fin 5 → ZMod 7) := Rv0 ∪ Rw0 ∪ {z}
  have hcard7 : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hd_eq : maxOrthogonalDim B = 2 := by
    simpa using maxOrthogonalDim_of_odd (by decide : ¬ IsSquare (3 : ZMod 7)) (by omega)
      (by decide) (isSymm_oddNormalForm 5 1) (nondegenerate_oddNormalForm 5 one_ne_zero)
  have hce_orth : ∀ {s : ZMod 7}, s * s = 1 →
      IsOrthogonalSet B (((nz ×ˢ Finset.univ).image (ceVec s) : Finset _) : Set _) := fun hs ↦
    isOrthogonalSet_iff.mpr ⟨fun _ hx hx0 ↦ let ⟨_, hab, h⟩ := Finset.mem_image.mp hx
      (Finset.mem_erase.mp (Finset.mem_product.mp hab).1).1
        (by simpa [ceVec, ← h] using congr_fun hx0 0), fun _ hx _ hy _ ↦ by
      obtain ⟨⟨a₁, b₁⟩, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨a₂, b₂⟩, _, rfl⟩ := Finset.mem_image.mp hy
      rw [oddNormalForm_ceVec]; simp [ceVec]; linear_combination -(a₁ * a₂ + b₁ * b₂) * hs⟩
  have hS_kl : IsKLOrthogonal B 3 2 (S : Set (Fin 5 → ZMod 7)) := by
    refine isKLOrthogonal_iff.mpr ⟨fun x hx ↦ ?_, fun T hTS hT ↦ ?_⟩
    · rcases Finset.mem_union.mp hx with h | hz'
      · exact (Finset.mem_union.mp h).elim
          ((isOrthogonalSet_iff.mp (hce_orth (s := -1) (by decide))).1 x)
          ((isOrthogonalSet_iff.mp (hce_orth (s := 1) (by decide))).1 x)
      · rw [Finset.mem_singleton.mp hz']; exact fun h0 ↦ one_ne_zero (congr_fun h0 4)
    · let T₁ := T.filter (· ∈ Rv0); let T₂ := T.filter (· ∈ Rw0)
      have htwo : ∀ {s : ZMod 7}, s * s = 1 →
          2 ≤ (T.filter (· ∈ (nz ×ˢ Finset.univ).image (ceVec s))).card →
          ∃ U ⊆ T, U.card = 2 ∧ (U : Set _).Pairwise fun x y ↦ B x y = 0 := fun hs hc ↦
        let ⟨U, hUA, hUc⟩ := Finset.exists_subset_card_eq hc
        ⟨U, hUA.trans (Finset.filter_subset _ T), hUc,
          (isOrthogonalSet_iff.mp (hce_orth hs)).2.mono fun _ hx ↦
            (Finset.mem_filter.mp (hUA hx)).2⟩
      by_cases hc₁ : 2 ≤ T₁.card
      · exact htwo (by decide) hc₁
      · by_cases hc₂ : 2 ≤ T₂.card
        · exact htwo (by decide) hc₂
        · let Tz := T.filter (· = z)
          have hsubT : T ⊆ T₁ ∪ T₂ ∪ Tz := fun x hx ↦ by
            simp only [T₁, T₂, Tz, Finset.mem_union, Finset.mem_filter]
            rcases Finset.mem_union.mp (hTS hx) with h | hz'
            · rcases Finset.mem_union.mp h with h1 | h2
              exacts [Or.inl (Or.inl ⟨hx, h1⟩), Or.inl (Or.inr ⟨hx, h2⟩)]
            · exact Or.inr ⟨hx, Finset.mem_singleton.mp hz'⟩
          have hTz1 : Tz.card ≤ 1 := Finset.card_le_one.mpr fun _ ha _ hb ↦
            (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
          have := (Finset.card_le_card hsubT).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le T₁ T₂) _))
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < T₂.card)
          obtain ⟨z', hz'⟩ := Finset.card_pos.mp (by omega : 0 < Tz.card)
          have hzT : z ∈ T := (Finset.mem_filter.mp hz').2 ▸ (Finset.mem_filter.mp hz').1
          obtain ⟨⟨a', b'⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).2
          have hbz : B (ceVec 1 (a', b')) z = 0 := by rw [oddNormalForm_ceVec]; simp [z]
          refine ⟨{ceVec 1 (a', b'), z}, fun _ hx ↦ (Finset.mem_insert.mp hx).elim
            (· ▸ (Finset.mem_filter.mp hb).1) (Finset.mem_singleton.mp · ▸ hzT),
            Finset.card_pair fun h ↦ one_ne_zero (congr_fun h 4).symm, fun x hx y hy hxy ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          exacts [(hxy rfl).elim, Finset.mem_singleton.mp hy' ▸ hbz,
            Finset.mem_singleton.mp hx' ▸ ((isSymm_oddNormalForm 5 1).eq _ _).trans hbz,
            (hxy (by rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'])).elim]
  have hmem_ce : ∀ (s a b : ZMod 7), a ≠ 0 →
      ceVec s (a, b) ∈ (nz ×ˢ Finset.univ).image (ceVec s) := fun s a b ha ↦
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, Finset.mem_univ _⟩, rfl⟩
  have hv_eq : v = ceVec 1 (1, 0) := by ext i; fin_cases i <;> rfl
  have hw_eq : w = ceVec (-1) (1, 0) := by ext i; fin_cases i <;> rfl
  have hv_Rw0 : v ∈ Rw0 := hv_eq ▸ hmem_ce 1 1 0 one_ne_zero
  have hw_Rv0 : w ∈ Rv0 := hw_eq ▸ hmem_ce (-1) 1 0 one_ne_zero
  have hvS : v ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _ hv_Rw0)
  have hwS : w ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ hw_Rv0)
  have hvw_li := linearIndependent_pair_of_ne_zero_of_self_zero (B := B) (x := v) (y := w)
    (isSymm_oddNormalForm 5 1) (by rw [oddNormalForm_ce_apply]; decide)
    (Or.inl (by rw [oddNormalForm_ce_apply]; decide))
  have hRt_eq : ∀ {t : Fin 5 → ZMod 7} {s : ZMod 7}, (s = -1 ∨ s = 1) → t = ceVec (-s) (1, 0) →
      selfOrthNeigh B S t = (nz ×ˢ Finset.univ).image (ceVec s) := fun {t s} hs ht ↦ by
    subst ht
    ext x; rw [mem_selfOrthNeigh_iff]; simp only [S, Finset.mem_union, Finset.mem_singleton]
    refine ⟨fun ⟨hx, _, hBxt, _⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with (hxRv | hxRw) | rfl
      · rcases hs with rfl | rfl
        exacts [hxRv, let ⟨_, _, h⟩ := Finset.mem_image.mp hxRv
          absurd (by rw [← h, oddNormalForm_ceVec]; simp [ceVec]) hBxt]
      · rcases hs with rfl | rfl
        exacts [let ⟨_, _, h⟩ := Finset.mem_image.mp hxRw
          absurd (by rw [← h, oddNormalForm_ceVec]; simp [ceVec]) hBxt, hxRw]
      · exact absurd (by rw [oddNormalForm_ce_apply]; simp [ceVec, z]) hBxt
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hab).1).1
      have hB2a : B (ceVec s (a, b)) (ceVec (-s) (1, 0)) = 2 * a := by
        rw [oddNormalForm_ceVec]; rcases hs with rfl | rfl <;> (dsimp [ceVec]; ring)
      have h2a0 : 2 * a ≠ 0 := fun h ↦ ha0 ((mul_eq_zero.mp h).resolve_left (by decide))
      refine ⟨Or.inl (by rcases hs with rfl | rfl <;> [exact Or.inl hx; exact Or.inr hx]),
        fun heq ↦ h2a0 (by rw [← hB2a, heq, oddNormalForm_ceVec]
                           rcases hs with rfl | rfl <;> (dsimp [ceVec]; ring)),
        fun h0 ↦ h2a0 (hB2a ▸ h0),
        by rw [oddNormalForm_ceVec]; rcases hs with rfl | rfl <;> (dsimp [ceVec]; ring)⟩
  have hRv_eq : selfOrthNeigh B S v = Rv0 := hRt_eq (Or.inl rfl) (by simpa using hv_eq)
  have hRw_eq : selfOrthNeigh B S w = Rw0 := hRt_eq (Or.inr rfl) hw_eq
  have hspan_4 : ∀ {t : Fin 5 → ZMod 7} {s : ZMod 7},
      selfOrthNeigh B S t = (nz ×ˢ Finset.univ).image (ceVec s) →
      ∀ x ∈ selfOrthSpan B S t, x 4 = 0 := fun hR x hx ↦ by
    rw [selfOrthSpan_def, hR] at hx; induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; rfl
    | zero => rfl | add _ _ _ _ ih1 ih2 => simp [ih1, ih2] | smul _ _ _ ih => simp [ih]
  have hdim_ce : ∀ {t : Fin 5 → ZMod 7} {s : ZMod 7}, t ∈ S →
      selfOrthNeigh B S t = (nz ×ˢ Finset.univ).image (ceVec s) →
      Module.finrank (ZMod 7) (selfOrthSpan B S t) = 2 := fun {t s} ht hR ↦ by
    refine le_antisymm (hd_eq ▸ finrank_le_maxOrthogonalDim
      (isOrthogonalSubspace_selfOrthSpan (isSymm_oddNormalForm 5 1) hS_kl ht).1) ?_
    have hli : LinearIndependent (ZMod 7) ![ceVec s (1, 0), ceVec s (1, 1)] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
      have hc1 : c 1 = 0 := by simpa [ceVec] using congr_fun hc 2
      have hc0 : c 0 = 0 := by simpa [ceVec, hc1] using congr_fun hc 0
      fin_cases i <;> assumption
    simpa using (finrank_span_eq_card hli).symm.trans_le (Submodule.finrank_mono
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ (selfOrthSpan_def B S t ▸
        Submodule.subset_span (hR.symm ▸ by fin_cases i <;> exact hmem_ce s 1 _ one_ne_zero))))
  have hSvw_eq : pairOrthSubset B S v w = {z} := by
    ext x; rw [mem_pairOrthSubset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hxS, hxv, hxw⟩ ↦ ?_, fun h ↦ h ▸ ⟨Finset.mem_union_right _
      (Finset.mem_singleton_self z), by rw [oddNormalForm_ce_apply]; simp [z, v],
      by rw [oddNormalForm_ce_apply]; simp [z, w]⟩⟩
    rcases Finset.mem_union.mp hxS with hx | hz'
    exacts [(Finset.mem_union.mp hx).elim
      (fun h ↦ absurd hxv (mem_selfOrthNeigh_iff.mp (hRv_eq ▸ h)).2.2.1)
      (fun h ↦ absurd hxw (mem_selfOrthNeigh_iff.mp (hRw_eq ▸ h)).2.2.1),
      Finset.mem_singleton.mp hz']
  have hRz_eq : selfOrthNeigh B S z = (nz ×ˢ nz).image (ceVec (-1)) := by
    ext x; rw [mem_selfOrthNeigh_iff, Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨hxS, hxz, hBxz, -⟩; simp only [S, Finset.mem_union, Finset.mem_singleton] at hxS
      rcases hxS with (hxRv | hxRw) | rfl
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hxRv
        exact ⟨(a, b), Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab).1,
          Finset.mem_erase.mpr ⟨fun (hb : b = 0) ↦
            hBxz (by rw [oddNormalForm_ceVec]; simp [z, hb]), Finset.mem_univ _⟩⟩, rfl⟩
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxRw
        exact absurd (by rw [oddNormalForm_ceVec]; simp [z]) hBxz
      · exact (hxz rfl).elim
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (hmem_ce (-1) a b (Finset.mem_erase.mp (Finset.mem_product.mp hab).1).1)),
        fun heq ↦ one_ne_zero (congr_fun heq 4).symm, fun h0 ↦
          (Finset.mem_erase.mp (Finset.mem_product.mp hab).2).1 ((mul_eq_zero.mp (by
            rw [oddNormalForm_ceVec] at h0; simpa [z] using h0)).resolve_right (by decide)),
        by rw [oddNormalForm_ceVec]; dsimp [ceVec]; ring⟩
  have hRz_card : (selfOrthNeigh B S z).card = 36 := by
    rw [hRz_eq, Finset.card_image_of_injective _ (ceVec_inj (-1)), Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard7]
  refine ⟨hcard7, by rw [hcard7]; decide, isSymm_oddNormalForm 5 1,
    nondegenerate_oddNormalForm 5 one_ne_zero, hS_kl, hvS, hwS, hvw_li,
    by rw [oddNormalForm_ce_apply]; decide, by rw [oddNormalForm_ce_apply]; decide,
    by rw [oddNormalForm_ce_apply]; decide, (hdim_ce hvS hRv_eq).trans hd_eq.symm,
    (hdim_ce hwS hRw_eq).trans hd_eq.symm,
    by rw [selfOrthSpan_def, hRw_eq]; exact Submodule.subset_span hv_Rw0,
    by rw [selfOrthSpan_def, hRv_eq]; exact Submodule.subset_span hw_Rv0,
    by rw [hSvw_eq]; exact Finset.mem_singleton_self z,
    by rw [hSvw_eq, Finset.card_singleton, hd_eq, hcard7]; norm_num,
    fun h ↦ one_ne_zero (hspan_4 hRv_eq z h), fun h ↦ one_ne_zero (hspan_4 hRw_eq z h),
    by rw [hRv_eq]; convert hmem_ce (-1) 1 1 one_ne_zero; ext i; fin_cases i <;> rfl,
    by rw [oddNormalForm_ce_apply]; decide, hRz_card, by rw [hd_eq, hcard7]; norm_num,
    by rw [hRz_card, hd_eq, hcard7]; norm_num⟩

/-- Repaired Lemma 4.3 (``): if $z \in S_{vw}$ satisfies either
$(z \not\perp V_v \land z \not\perp V_w)$ or $(z \perp V_v \land z \perp V_w)$ under the
hypotheses of Proposition 4.2, then $|R_z| \le 3 q^{d_n - 1} - 3$. -/
theorem card_selfOrthNeigh_pairOrth_le {F V : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v w z : V} (hvS : v ∈ S) (hwS : w ∈ S)
    (hvw_li : LinearIndependent F ![v, w]) (hvv : B v v = 0) (hww : B w w = 0)
    (hvw : B v w ≠ 0) (hz : z ∈ pairOrthSubset B S v w)
    (hdim_v : Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B)
    (hdim_w : Module.finrank F (selfOrthSpan B S w) = maxOrthogonalDim B)
    (hv_w : v ∈ selfOrthSpan B S w) (hw_v : w ∈ selfOrthSpan B S v)
    (hperp : ((¬ ∀ x ∈ selfOrthSpan B S v, B z x = 0) ∧
        (¬ ∀ x ∈ selfOrthSpan B S w, B z x = 0)) ∨
      ((∀ x ∈ selfOrthSpan B S v, B z x = 0) ∧
        (∀ x ∈ selfOrthSpan B S w, B z x = 0))) :
    (selfOrthNeigh B S z).card ≤ 3 * Fintype.card F ^ (maxOrthogonalDim B - 1) - 3 := by
  classical
  have _ : Finite V := Module.finite_of_finite F; let _ : Fintype V := Fintype.ofFinite V
  have h1d : 1 ≤ maxOrthogonalDim B :=
    one_le_maxOrthogonalDim_of_self_eq_zero ((isKLOrthogonal_iff.mp hS).1 v hvS) hvv
  have hz_mem := mem_pairOrthSubset_iff.mp hz
  have hinter : (selfOrthNeigh B S z ∩ pairOrthSubset B S v w).card ≤
      Fintype.card F ^ (maxOrthogonalDim B - 1) - 1 := by
    have hchar : ringChar F ≠ 2 := fun hc ↦ by
      have := FiniteField.even_card_of_char_two hc; obtain ⟨k, hk⟩ := hq; omega
    obtain ⟨γ, hγ⟩ := FiniteField.exists_nonsquare hchar
    let U := subsetOrthogonal B ({v, w} : Set V)
    have hdet : B v w ^ 2 ≠ B v v * B w w := by rw [hww, mul_zero]; exact pow_ne_zero 2 hvw
    obtain ⟨hndU, _⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hvw_li hdet
    have hdimU := finrank_subsetOrthogonal_pair hBsymm hBnd hvw_li
    let I := selfOrthNeigh B S z ∩ pairOrthSubset B S v w
    have hmemU : ∀ x ∈ I, x ∈ U := fun x hx ↦ mem_subsetOrthogonal_iff.mpr fun y hy ↦ by
      have hp := (mem_pairOrthSubset_iff.mp (Finset.mem_inter.mp hx).2).2
      rcases hy with rfl | rfl <;> [exact hp.1; exact hp.2]
    by_cases hn4 : Module.finrank F V < 4
    · suffices I = ∅ by simp [I, this]
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hxR := (Finset.mem_inter.mp hx).1
      have hxU0 : (⟨x, hmemU x hx⟩ : U) ≠ 0 := fun h ↦
        (isKLOrthogonal_iff.mp hS).1 x (mem_selfOrthNeigh_iff.mp hxR).1 (congr_arg Subtype.val h)
      have hle_U : 1 ≤ Module.finrank F ↥U := by
        simpa [finrank_span_singleton hxU0] using Submodule.finrank_le (F ∙ (⟨x, hmemU x hx⟩ : U))
      have hdimU' : Module.finrank F ↥U + 2 = Module.finrank F V := hdimU
      exact anisotropic_of_finrank_one hndU (by omega) hxU0
        (by simpa [BilinForm.restrict_apply] using (mem_selfOrthNeigh_iff.mp hxR).2.2.2)
    · push Not at hn4
      let emb : ↥I ↪ U := ⟨fun x ↦ ⟨x.1, hmemU x.1 x.2⟩,
        fun _ _ h ↦ Subtype.ext (congr_arg (fun u : U ↦ (u : V)) h)⟩
      let I' : Finset U := I.attach.map emb
      let toN (x : ↥I) : x.1 ∈ nonOrthNeigh B S z :=
        mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl (Finset.mem_inter.mp x.2).1)
      have hI'_orth : IsOrthogonalSet (B.restrict U) (I' : Set U) := isOrthogonalSet_iff.mpr
        ⟨fun u hu hu0 ↦ by
          obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hu
          exact (isKLOrthogonal_iff.mp hS).1 x.1
            (mem_selfOrthNeigh_iff.mp (Finset.mem_inter.mp x.2).1).1 (congr_arg Subtype.val hu0),
        fun a ha b hb hab ↦ by
          obtain ⟨xa, -, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨xb, -, rfl⟩ := Finset.mem_map.mp hb
          exact (isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS hz_mem.1)).2
            (toN xa) (toN xb) (fun h ↦ hab (Subtype.ext h))⟩
      obtain ⟨W, hW_orth, _, hW_sub, _, _⟩ := orthogonalSet_structure hndU hI'_orth
      have hT_empty : nonSelfOrthSubset (B.restrict U) I' = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
          obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp (mem_nonSelfOrthSubset_iff.mp hu).1
          exact (mem_nonSelfOrthSubset_iff.mp hu).2
            (mem_selfOrthNeigh_iff.mp (Finset.mem_inter.mp x.2).1).2.2.2
      rw [hT_empty, Finset.coe_empty, Set.union_empty] at hW_sub
      let _ : Fintype U := Fintype.ofFinite U
      have h1 := finrank_le_maxOrthogonalDim hW_orth
      have h2 := maxOrthogonalDim_restrict_pair hγ hn4 hBsymm hBnd hvw_li hvw hww
      have h3 := Nat.pow_le_pow_right (Fintype.card_pos (α := F))
        (by omega : Module.finrank F W ≤ maxOrthogonalDim B - 1)
      have h4 := (Finset.card_le_card (fun u hu ↦ Finset.mem_erase.mpr
        ⟨(isOrthogonalSet_iff.mp hI'_orth).1 u hu, Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, hW_sub hu⟩⟩ : I' ⊆ (Finset.univ.filter (· ∈ W)).erase 0)).trans_eq
        (card_filter_mem_erase_zero W)
      simp only [I', Finset.card_map, Finset.card_attach] at h4; dsimp only [I] at h4; omega
  have hvw_ne : v ≠ w := fun h ↦ one_ne_zero
    (Fintype.linearIndependent_iff.mp hvw_li ![1, -1] (by rw [Fin.sum_univ_two]; simp [h]) 0)
  have hde : ∀ r ∈ selfOrthNeigh B S z,
      r ∈ selfOrthNeigh B S v ∨ r ∈ selfOrthNeigh B S w ∨ r ∈ pairOrthSubset B S v w :=
    fun r hr ↦ by
      obtain ⟨hrS, _, _, hrr⟩ := mem_selfOrthNeigh_iff.mp hr
      have ofN : ∀ {s : V}, r ∈ nonOrthNeigh B S s → r ∈ selfOrthNeigh B S s := fun h ↦
        (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mp h).elim id
          fun hT ↦ absurd hrr (mem_nonSelfOrthNeigh_iff.mp hT).2.2.2
      rcases (mem_firstDecomp_of_ne_zero_iff hBsymm hvS hwS hvw_ne hvw r).mp hrS with h | h | h
      exacts [Or.inl (ofN h), Or.inr (Or.inl (ofN h)), Or.inr (Or.inr h)]
  rcases hperp with ⟨hnv, hnw⟩ | ⟨hv_perp, hw_perp⟩
  · let N : V → Finset V := fun s ↦
      (Finset.univ.filter fun x ↦ x ∈ selfOrthSpan B S s ⊓ selfOrthSpan B S z).erase 0
    have hproper : ∀ {s t : V}, t ∈ S → B z s = 0 → s ∈ selfOrthSpan B S t →
        Module.finrank F (selfOrthSpan B S t) = maxOrthogonalDim B →
        (¬ ∀ x ∈ selfOrthSpan B S s, B z x = 0) →
        (N t).card ≤ Fintype.card F ^ (maxOrthogonalDim B - 1) - 1 :=
      fun {s t} ht hBzs hs_t hdim_t hns ↦ by
        obtain ⟨r, hrRs, hBzr⟩ := exists_selfOrthNeigh_not_perp hns
        have hr_mem := mem_selfOrthNeigh_iff.mp hrRs
        have hr_Vz : r ∈ selfOrthSpan B S z := selfOrthSpan_def B S z ▸ Submodule.subset_span
          (mem_selfOrthNeigh_iff.mpr ⟨hr_mem.1, fun heq ↦ hr_mem.2.2.1 (heq ▸ hBzs),
            fun h0 ↦ hBzr ((hBsymm.eq z r).trans h0), hr_mem.2.2.2⟩)
        have hlt_sub : selfOrthSpan B S t ⊓ selfOrthSpan B S z < selfOrthSpan B S z :=
          lt_of_le_of_ne inf_le_right fun heq ↦ hr_mem.2.2.1
            ((isOrthogonalSubspace_selfOrthSpan hBsymm hS ht).2 r (heq ▸ hr_Vz).1 s hs_t)
        have hVz_dim := finrank_le_maxOrthogonalDim
          (isOrthogonalSubspace_selfOrthSpan hBsymm hS hz_mem.1).1
        have := Submodule.finrank_lt_finrank_of_lt hlt_sub
        dsimp only [N]; rw [card_filter_mem_erase_zero]
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)) 1
    have hNv := hproper hvS hz_mem.2.2 hw_v hdim_v hnw
    have hNw := hproper hwS hz_mem.2.1 hv_w hdim_w hnv
    have hsub_R : selfOrthNeigh B S z ⊆
        N v ∪ N w ∪ (selfOrthNeigh B S z ∩ pairOrthSubset B S v w) := fun r hr ↦ by
      have mkN : ∀ {s : V}, r ∈ selfOrthNeigh B S s → r ∈ N s := fun hR ↦
        Finset.mem_erase.mpr ⟨(isKLOrthogonal_iff.mp hS).1 r (mem_selfOrthNeigh_iff.mp hr).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ r,
            ⟨selfOrthSpan_def B S _ ▸ Submodule.subset_span hR,
              selfOrthSpan_def B S z ▸ Submodule.subset_span hr⟩⟩⟩
      rcases hde r hr with h | h | h
      exacts [Finset.mem_union_left _ (Finset.mem_union_left _ (mkN h)),
        Finset.mem_union_left _ (Finset.mem_union_right _ (mkN h)),
        Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hr, h⟩)]
    have := (Finset.card_le_card hsub_R).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le (N v) (N w)) _))
    omega
  · have hsub_I : selfOrthNeigh B S z ⊆ selfOrthNeigh B S z ∩ pairOrthSubset B S v w :=
      fun r hr ↦ Finset.mem_inter.mpr ⟨hr, by
        have hBrz := (mem_selfOrthNeigh_iff.mp hr).2.2.1
        rcases hde r hr with h | h | h
        exacts [absurd ((hBsymm.eq r z).trans
            (hv_perp r (selfOrthSpan_def B S v ▸ Submodule.subset_span h))) hBrz,
          absurd ((hBsymm.eq r z).trans
            (hw_perp r (selfOrthSpan_def B S w ▸ Submodule.subset_span h))) hBrz, h]⟩
    exact (Finset.card_le_card hsub_I).trans (hinter.trans (by omega))

end LemmaVZ

/-! ### Theorem 2.1 (``) and exact values of $\mathcal{S}_{3, 2}$ -/

section MainOddTheorem

private lemma pairOrthSubset_card_le_of_IH {F : Type u} {V : Type v} [Field F] [Fintype F]
    {γ : F} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ}
    (hn : Module.finrank F V = n) {B : BilinForm F V} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) {x y : V}
    (hxy_li : LinearIndependent F ![x, y]) (hBxy : B x y ≠ 0) (hself : B x x = 0 ∨ B y y = 0)
    (hIH : ∀ {V' : Type v} [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'],
      Module.finrank F V' = n - 2 → ∀ {B' : BilinForm F V'}, B'.IsSymm → B'.Nondegenerate →
      ∀ {S' : Finset V'}, IsKLOrthogonal B' 3 2 (S' : Set V') →
      S'.card ≤ oddBound (Fintype.card F) (n - 2) (subspaceEpsilon γ B' = 1)) :
    (pairOrthSubset B S x y).card ≤
      oddBound (Fintype.card F) (Module.finrank F V - 2) (subspaceEpsilon γ B = 1) := by
  classical
  have hstep : ∀ {a b : V}, LinearIndependent F ![a, b] → B a b ≠ 0 → B b b = 0 →
      (pairOrthSubset B S a b).card ≤
        oddBound (Fintype.card F) (n - 2) (subspaceEpsilon γ B = 1) :=
    fun {a b} hab hBab hbb ↦ by
    let U := subsetOrthogonal B ({a, b} : Set V)
    have hdet : B a b ^ 2 ≠ B a a * B b b := by rw [hbb, mul_zero]; exact pow_ne_zero 2 hBab
    obtain ⟨hndU, hsymmU⟩ := nondegenerate_restrict_subsetOrthogonal_pair hBsymm hBnd hab hdet
    have hepsU := (subspaceEpsilon_restrict_subsetOrthogonal_pair hBsymm hBnd hab hBab hbb γ).2
    have hdimU : Module.finrank F U = n - 2 := by
      have := finrank_subsetOrthogonal_pair hBsymm hBnd hab; dsimp only [U]; omega
    obtain ⟨S', hS'_card, -, hS'_kl⟩ := exists_finset_subsetOrthogonal_of_pairOrthSubset B S a b
    simpa [← hS'_card, hepsU] using hIH hdimU hsymmU hndU (hS'_kl hS)
  rw [hn]; rcases hself with hxx | hyy
  · have hByx : B y x ≠ 0 := fun h ↦ hBxy ((hBsymm.eq x y).trans h)
    exact (show pairOrthSubset B S x y = pairOrthSubset B S y x by
      ext z; simp [mem_pairOrthSubset_iff, and_comm]) ▸
      hstep (linearIndependent_pair_of_ne_zero_of_self_zero hBsymm hByx (Or.inr hxx)) hByx hxx
  · exact hstep hxy_li hBxy hyy

private lemma card_le_two_of_finrank_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (hn1 : Module.finrank F V = 1) {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ 2 := by
  have hle := card_le_piecewise_of_anisotropic hBsymm hS fun x hx ↦
    anisotropic_of_finrank_one hBnd hn1 ((isKLOrthogonal_iff.mp hS).1 x hx)
  rw [hn1] at hle; norm_num at hle; exact hle

private lemma card_le_codim_of_isOrthogonalSet_subset_ortho {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S U : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v : V} (hvS : v ∈ S)
    (hdim_v : Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B)
    (hUS : U ⊆ S) (hUani : ∀ u ∈ U, B u u ≠ 0)
    (hUperp : ∀ u ∈ U, ∀ x ∈ selfOrthSpan B S v, B u x = 0)
    (hUorth : IsOrthogonalSet B (U : Set V)) :
    U.card ≤ Module.finrank F V - 2 * maxOrthogonalDim B := by
  classical
  let RU : Finset V := selfOrthNeigh B S v ∪ U
  have hRU_orth : IsOrthogonalSet B (RU : Set V) := isOrthogonalSet_iff.mpr
    ⟨fun z hz ↦ (Finset.mem_union.mp hz).elim
      (fun h ↦ (isKLOrthogonal_iff.mp hS).1 z (mem_selfOrthNeigh_iff.mp h).1)
      (fun h ↦ (isKLOrthogonal_iff.mp hS).1 z (hUS h)),
    fun x hx y hy hxy ↦ by
      rcases Finset.mem_union.mp hx with hxR | hxU <;>
        rcases Finset.mem_union.mp hy with hyR | hyU
      exacts [(isOrthogonalSet_iff.mp (isOrthogonalSet_nonOrthNeigh hBsymm hS hvS)).2
          (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl hxR))
          (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mpr (Or.inl hyR)) hxy,
        (hBsymm.eq x y).trans
          (hUperp y hyU x (selfOrthSpan_def B S v ▸ Submodule.subset_span hxR)),
        hUperp x hxU y (selfOrthSpan_def B S v ▸ Submodule.subset_span hyR),
        (isOrthogonalSet_iff.mp hUorth).2 hxU hyU hxy]⟩
  have hstruct := orthogonalSet_span_structure hBnd hRU_orth
  have hT_eq : nonSelfOrthSubset B RU = U := by
    ext z; simp only [mem_nonSelfOrthSubset_iff, RU, Finset.mem_union]
    exact ⟨fun ⟨h, hzz⟩ ↦ h.elim (fun hr ↦ absurd (mem_selfOrthNeigh_iff.mp hr).2.2.2 hzz) id,
      fun hzU ↦ ⟨Or.inr hzU, hUani z hzU⟩⟩
  have hself_eq : {z : V | z ∈ RU ∧ B z z = 0} = (selfOrthNeigh B S v : Set V) := by
    ext z; simp only [Set.mem_ofPred_eq, RU, Finset.mem_coe, Finset.mem_union]
    exact ⟨by rintro ⟨hzR | hzU, hzz⟩; exacts [hzR, absurd hzz (hUani z hzU)],
      fun hzR ↦ ⟨Or.inl hzR, (mem_selfOrthNeigh_iff.mp hzR).2.2.2⟩⟩
  dsimp only at hstruct; rw [hT_eq, hself_eq, ← selfOrthSpan_def] at hstruct
  have := hstruct.2.2.2.2.2.2; omega

private lemma card_selfOrthNeigh_le_two_mul_pow_sub_one_of_non_orth_pair {F V : Type*} [Field F]
    [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : BilinForm F V}
    (hBsymm : B.IsSymm) {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v p₁ p₂ : V}
    (hdim_v : Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B)
    (h1d : 1 ≤ maxOrthogonalDim B) (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp12 : p₁ ≠ p₂)
    (hBp12 : B p₁ p₂ ≠ 0) (hp11 : B p₁ p₁ ≠ 0) (hp22 : B p₂ p₂ ≠ 0)
    (hnv1 : ¬ ∀ x ∈ selfOrthSpan B S v, B p₁ x = 0)
    (hnv2 : ¬ ∀ x ∈ selfOrthSpan B S v, B p₂ x = 0) :
    (selfOrthNeigh B S v).card ≤ 2 * (Fintype.card F ^ (maxOrthogonalDim B - 1) - 1) := by
  classical
  have _ : Finite V := Module.finite_of_finite F; let _ : Fintype V := Fintype.ofFinite V
  let M : V → Finset V := fun p ↦
    (Finset.univ.filter fun x ↦ x ∈ selfOrthSpan B S v ⊓ subsetOrthogonal B ({p} : Set V)).erase 0
  have hM_card : ∀ p : V, (¬ ∀ x ∈ selfOrthSpan B S v, B p x = 0) →
      (M p).card ≤ Fintype.card F ^ (maxOrthogonalDim B - 1) - 1 := fun p hnp ↦ by
    push Not at hnp; obtain ⟨x₀, hx₀Vv, hBpx₀⟩ := hnp
    have hlt : selfOrthSpan B S v ⊓ subsetOrthogonal B ({p} : Set V) < selfOrthSpan B S v :=
      lt_of_le_of_ne inf_le_left fun heq ↦ hBpx₀
        ((hBsymm.eq p x₀).trans (mem_subsetOrthogonal_iff.mp (heq ▸ hx₀Vv).2 p rfl))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    dsimp only [M]; rw [card_filter_mem_erase_zero]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (Fintype.card_pos (α := F)) (by omega)) 1
  have hsub : selfOrthNeigh B S v ⊆ M p₁ ∪ M p₂ := fun r hr ↦ by
    have hr_mem := mem_selfOrthNeigh_iff.mp hr
    have mkM : ∀ {p : V}, B r p = 0 → r ∈ M p := fun h ↦ Finset.mem_erase.mpr
      ⟨(isKLOrthogonal_iff.mp hS).1 r hr_mem.1, Finset.mem_filter.mpr ⟨Finset.mem_univ r,
        ⟨selfOrthSpan_def B S v ▸ Submodule.subset_span hr,
          mem_subsetOrthogonal_iff.mpr fun _ e ↦ e ▸ h⟩⟩⟩
    rcases eq_zero_or_eq_zero_of_isKL_three_two hBsymm hS hr_mem.1 hp₁S hp₂S
        (fun h ↦ hp11 (h ▸ hr_mem.2.2.2)) (fun h ↦ hp22 (h ▸ hr_mem.2.2.2)) hp12 hBp12 with h | h
    exacts [Finset.mem_union_left _ (mkM h), Finset.mem_union_right _ (mkM h)]
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le (M p₁) (M p₂))
  have := hM_card p₁ hnv1; have := hM_card p₂ hnv2; omega

private lemma card_subset_ortho_le_four_of_even_eps_ne_one {F V : Type*} [Field F] [Finite F]
    {γ : F} (hγ : ¬ IsSquare γ) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hev : Even (Module.finrank F V)) (hn4 : 4 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (heps : subspaceEpsilon γ B ≠ 1)
    {S Z : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v : V} (hvS : v ∈ S)
    (hdim_v : Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B)
    (hZS : Z ⊆ S) (hZani : ∀ z ∈ Z, B z z ≠ 0)
    (hZperp : ∀ z ∈ Z, ∀ x ∈ selfOrthSpan B S v, B z x = 0) :
    Z.card ≤ 4 := by
  classical
  obtain ⟨m, hm⟩ := hev
  have hd := maxOrthogonalDim_finrank_eq hγ (by omega) hBsymm hBnd
  simp only [Nat.not_odd_iff_even.mpr ⟨m, hm⟩, heps, ↓reduceIte] at hd
  refine (iso_cycleGraph_five_or_card_le_four (nonOrthGraph B Z)
    (cliqueFree_nonOrthGraph_of_isKLOrthogonal hBsymm (hS.mono (Finset.coe_subset.mpr hZS)))
    ((cliqueFree_compl_nonOrthGraph_iff_isOrthogonalSet hBsymm
        fun z hz ↦ (isKLOrthogonal_iff.mp hS).1 z (hZS hz)).mpr fun U hUZ hUorth ↦ by
      have hcod := card_le_codim_of_isOrthogonalSet_subset_ortho hBsymm hBnd hS hvS hdim_v
        (fun u hu ↦ hZS (hUZ hu)) (fun u hu ↦ hZani u (hUZ hu))
        (fun u hu ↦ hZperp u (hUZ hu)) hUorth
      rw [hd] at hcod; omega)).elim (fun ⟨e⟩ ↦ False.elim (by
    let Vv := selfOrthSpan B S v; let M : Submodule F V := B.orthogonal Vv
    let V₀ : Submodule F M := Vv.comap M.subtype
    obtain ⟨K, hcompl⟩ := Submodule.exists_isCompl V₀
    have hdimV₀ : Module.finrank F V₀ = Module.finrank F Vv := by
      rw [← (Submodule.map_comap_subtype M Vv).trans (inf_of_le_right fun x hx y hy ↦
        (isOrthogonalSubspace_selfOrthSpan hBsymm hS hvS).2 y hy x hx)]
      exact (Submodule.equivMapOfInjective M.subtype Subtype.val_injective V₀).finrank_eq
    have hdimK : Module.finrank F K = 2 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V₀ K
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimV₀,
        B.finrank_orthogonal hBnd Vv, hdim_v, hd] at hsup; omega
    let c : Fin 5 → V := fun i ↦ (e.symm i).1
    have hc_M : ∀ i : Fin 5, c i ∈ M := fun i y hy ↦
      (hBsymm.eq y (c i)).trans (hZperp (c i) (e.symm i).2 y hy)
    have hsplit : ∀ i : Fin 5, ∃ kᵢ : K, c i - (kᵢ : M).1 ∈ Vv := fun i ↦ by
      obtain ⟨_, hvᵢ, kᵢ, hkᵢ, hsum⟩ := Submodule.mem_sup.mp
        (hcompl.sup_eq_top ▸ Submodule.mem_top : (⟨c i, hc_M i⟩ : M) ∈ V₀ ⊔ K)
      exact ⟨⟨kᵢ, hkᵢ⟩, (sub_eq_of_eq_add (congr_arg Subtype.val hsum.symm)).symm ▸ hvᵢ⟩
    let k : Fin 5 → K := fun i ↦ (hsplit i).choose; let kV : Fin 5 → V := fun i ↦ ((k i : K) : M).1
    have hk_eq : ∀ i j : Fin 5, B (kV i) (kV j) = B (c i) (c j) := fun i j ↦ by
      have hi0 := sub_eq_zero.mp (by simpa [map_sub] using hc_M j _ (hsplit i).choose_spec)
      have hj0 := sub_eq_zero.mp (by
        simpa [map_sub] using (hBsymm.eq _ _).trans ((k i).1.2 _ (hsplit j).choose_spec))
      exact (hi0.trans hj0).symm
    have hBkk_ne : ∀ i : Fin 5, B (kV i) (kV i) ≠ 0 :=
      fun i ↦ (hk_eq i i).symm ▸ hZani (c i) (e.symm i).2
    have hz_sc : ∀ {i : Fin 5} {x : F}, x * B (kV i) (kV i) = 0 → x = 0 :=
      fun h ↦ (mul_eq_zero.mp h).resolve_right (hBkk_ne _)
    have hna : ∀ i j : Fin 5, i ≠ j → ¬ (SimpleGraph.cycleGraph 5).Adj i j →
        B (kV i) (kV j) = 0 := fun i j hij hnadj ↦ by
      rw [hk_eq i j]; have h' : ¬ (nonOrthGraph B Z).Adj (e.symm i) (e.symm j) :=
        fun h ↦ hnadj (e.symm.map_adj_iff.mp h)
      rw [nonOrthGraph_adj_iff hBsymm] at h'; push Not at h'; exact h' (e.symm.injective.ne hij)
    have ⟨h02, h03, h24, h13, h14⟩ : B (kV 0) (kV 2) = 0 ∧ B (kV 0) (kV 3) = 0 ∧
        B (kV 2) (kV 4) = 0 ∧ B (kV 1) (kV 3) = 0 ∧ B (kV 1) (kV 4) = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        exact hna _ _ (by decide) (by rw [SimpleGraph.cycleGraph_adj]; decide)
    have h20 : B (kV 2) (kV 0) = 0 := (hBsymm.eq (kV 2) (kV 0)).trans h02
    have hli02 : LinearIndependent F ![k 0, k 2] := by
      rw [Fintype.linearIndependent_iff]; intro g hg m'; rw [Fin.sum_univ_two] at hg
      have hgV : g 0 • kV 0 + g 1 • kV 2 = 0 := by
        simpa [kV] using congr_arg (fun x : K ↦ ((x : M) : V)) hg
      fin_cases m'
      · exact hz_sc (by simpa [BilinForm.smul_left, h20] using congr_arg (B · (kV 0)) hgV)
      · exact hz_sc (by simpa [BilinForm.smul_left, h02] using congr_arg (B · (kV 2)) hgV)
    have hex_comb : ∀ m' : Fin 5, ∃ a b : F, kV m' = a • kV 0 + b • kV 2 := fun m' ↦ by
      have htop : Submodule.span F (Set.range ![k 0, k 2]) = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli02, Fintype.card_fin, hdimK])
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
        (htop.symm ▸ Submodule.mem_top : k m' ∈ Submodule.span F (Set.range ![k 0, k 2]))
      rw [Fin.sum_univ_two] at hg
      exact ⟨g 0, g 1, by simpa [kV] using (congr_arg (fun x : K ↦ ((x : M) : V)) hg).symm⟩
    have h_proj : ∀ {m' : Fin 5} {a b : F}, kV m' = a • kV 0 + b • kV 2 →
        B (kV 0) (kV m') = a * B (kV 0) (kV 0) ∧
          B (kV 2) (kV m') = b * B (kV 2) (kV 2) := fun hmeq ↦
      ⟨by rw [hmeq, map_add, BilinForm.smul_right, BilinForm.smul_right, h02, mul_zero, add_zero],
       by rw [hmeq, map_add, BilinForm.smul_right, BilinForm.smul_right, h20, mul_zero, zero_add]⟩
    obtain ⟨a₃, b₃, hk3⟩ := hex_comb 3; obtain ⟨a₄, b₄, hk4⟩ := hex_comb 4
    obtain ⟨a₁, b₁, hk1⟩ := hex_comb 1
    have ha3 : a₃ = 0 := hz_sc ((h_proj hk3).1.symm.trans h03)
    have hb3 : b₃ ≠ 0 := fun h0 ↦ hBkk_ne 3 (by simp [hk3, ha3, h0])
    have hb4 : b₄ = 0 := hz_sc ((h_proj hk4).2.symm.trans h24)
    have ha4 : a₄ ≠ 0 := fun h0 ↦ hBkk_ne 4 (by simp [hk4, hb4, h0])
    have hb1 : b₁ = 0 := by
      rw [← show b₃ • kV 2 = kV 3 by rw [hk3, ha3, zero_smul, zero_add], BilinForm.smul_right,
        hBsymm.eq (kV 1) (kV 2), (h_proj hk1).2] at h13
      exact hz_sc ((mul_eq_zero.mp h13).resolve_left hb3)
    have ha1 : a₁ = 0 := by
      rw [← show a₄ • kV 0 = kV 4 by rw [hk4, hb4, zero_smul, add_zero], BilinForm.smul_right,
        hBsymm.eq (kV 1) (kV 0), (h_proj hk1).1] at h14
      exact hz_sc ((mul_eq_zero.mp h14).resolve_left ha4)
    exact hBkk_ne 1 (by simp [hk1, ha1, hb1]))) (by simpa using ·)

private lemma odd_card_subcaseA {F V : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n) (hn3 : 3 ≤ n)
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v w z : V} (hvS : v ∈ S) (hwS : w ∈ S)
    (hvw_li : LinearIndependent F ![v, w]) (hvv : B v v = 0) (hww : B w w = 0)
    (hBvw : B v w ≠ 0) (hdim_v : Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B)
    (hdim_w : Module.finrank F (selfOrthSpan B S w) = maxOrthogonalDim B)
    (hv_w : v ∈ selfOrthSpan B S w) (hw_v : w ∈ selfOrthSpan B S v)
    (hz_Svw : z ∈ pairOrthSubset B S v w) (hznv : ¬ ∀ x ∈ selfOrthSpan B S v, B z x = 0)
    (hznw : ¬ ∀ x ∈ selfOrthSpan B S w, B z x = 0)
    (hIH : ∀ {a b : V}, a ∈ S → b ∈ S → LinearIndependent F ![a, b] →
      (B a a = 0 ∨ B b b = 0) → B a b ≠ 0 → (pairOrthSubset B S a b).card ≤
        oddBound (Fintype.card F) (Module.finrank F V - 2) (subspaceEpsilon γ B = 1)) :
    S.card ≤ oddBound (Fintype.card F) n (subspaceEpsilon γ B = 1) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  have hq := odd_card_of_not_isSquare_loc hγ; have hzS := (mem_pairOrthSubset_iff.mp hz_Svw).1
  obtain ⟨u₁, hu₁R, hBzu1⟩ := exists_selfOrthNeigh_not_perp hznv
  obtain ⟨hu₁S, -, -, hu₁_self⟩ := mem_selfOrthNeigh_iff.mp hu₁R
  have hBu1z : B u₁ z ≠ 0 := fun h ↦ hBzu1 ((hBsymm.eq z u₁).trans h)
  have hu1z : u₁ ≠ z := fun h ↦ absurd hu₁_self (by rwa [← h] at hBu1z)
  have hdec := card_le_firstDecomp_of_ne_zero hBsymm hu₁S hzS hu1z hBu1z
  have hSu1 := card_le_maxKLOrthogonalCard
    (isKLOrthogonal_two_two_iff.mpr (isOrthogonalSet_nonOrthNeigh hBsymm hS hu₁S))
  have hSu1z := hIH hu₁S hzS (linearIndependent_pair_of_ne_zero_of_self_zero hBsymm
    hBu1z (Or.inl hu₁_self)) (Or.inl hu₁_self) hBu1z
  have hRz := card_selfOrthNeigh_pairOrth_le hq hBsymm hBnd hS hvS hwS hvw_li hvv hww hBvw
    hz_Svw hdim_v hdim_w hv_w hw_v (Or.inl ⟨hznv, hznw⟩)
  obtain ⟨-, -, -, -, -, h2dim_z⟩ := nonOrthNeigh_structure hBsymm hBnd hS hzS
  have hSz_add := card_nonOrthNeigh_eq_add B S z
  have h1d := one_le_maxOrthogonalDim_of_self_eq_zero ((isKLOrthogonal_iff.mp hS).1 v hvS) hvv
  have hS22 := maxKLOrthogonalCard_two_two_finrank_eq hγ (by omega) hBsymm hBnd
  have hd_eq := maxOrthogonalDim_finrank_eq hγ (by omega) hBsymm hBnd
  have h2d := two_mul_maxOrthogonalDim_le_finrank hγ (by omega) hBsymm hBnd
  have hc1 : (nonOrthNeigh B S z).card ≤ if maxOrthogonalDim B = 1 then Module.finrank F V
      else 5 * Fintype.card F ^ (maxOrthogonalDim B - 1) - 1 := by
    split_ifs with hd1
    · rw [hd1] at hRz; simp only [Nat.sub_self, pow_zero, mul_one] at hRz; omega
    · have := two_mul_add_two_le_seven_pow_pred (maxOrthogonalDim B) (by omega)
      have := Nat.pow_le_pow_left hq7 (maxOrthogonalDim B - 1)
      have := Nat.one_le_pow (maxOrthogonalDim B - 1) (Fintype.card F) (by omega); omega
  exact hn ▸ (by omega : S.card ≤ (nonOrthNeigh B S z).card + (nonOrthNeigh B S u₁).card +
      (pairOrthSubset B S u₁ z).card).trans
    (add_three_le_oddBound hq7 (hn ▸ hn3) h1d hd_eq hS22 hc1 hSu1 hSu1z)

private lemma odd_card_subcaseB {F V : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n) (hn3 : 3 ≤ n)
    {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) {v w : V} (hvS : v ∈ S) (hwS : w ∈ S)
    (hvw_li : LinearIndependent F ![v, w]) (hvv : B v v = 0)
    (hBvw : B v w ≠ 0) (hdim_v : Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B)
    (hdim_w : Module.finrank F (selfOrthSpan B S w) = maxOrthogonalDim B)
    (hw_v : w ∈ selfOrthSpan B S v)
    (hSvw : (pairOrthSubset B S v w).card ≤
      oddBound (Fintype.card F) (Module.finrank F V - 2) (subspaceEpsilon γ B = 1))
    (hnoA : ∀ z ∈ pairOrthSubset B S v w, z ∉ selfOrthSpan B S v → z ∉ selfOrthSpan B S w →
      (∀ x ∈ selfOrthSpan B S v, B z x = 0) ∨ (∀ x ∈ selfOrthSpan B S w, B z x = 0))
    (h_ev_eps : ¬ (Even n ∧ subspaceEpsilon γ B = 1)) :
    S.card ≤ oddBound (Fintype.card F) n (subspaceEpsilon γ B = 1) := by
  classical
  have _ : Finite V := Module.finite_of_finite F; let _ : Fintype V := Fintype.ofFinite V
  have hvw_ne : v ≠ w := fun h ↦ one_ne_zero
    (Fintype.linearIndependent_iff.mp hvw_li ![1, -1] (by rw [Fin.sum_univ_two]; simp [h]) 0)
  have h1d := one_le_maxOrthogonalDim_of_self_eq_zero ((isKLOrthogonal_iff.mp hS).1 v hvS) hvv
  let Vv := selfOrthSpan B S v; let Vw := selfOrthSpan B S w
  let Svw_star := (pairOrthSubset B S v w).filter fun z ↦ z ∉ Vv ∧ z ∉ Vw
  let P : V → Finset V := fun s ↦ Svw_star.filter fun z ↦ ∀ x ∈ selfOrthSpan B S s, B z x = 0
  let Xv := nonSelfOrthNeigh B S v ∪ P v; let Xw := nonSelfOrthNeigh B S w ∪ P w
  have hX_prop : ∀ {s : V}, s ∈ S → Module.finrank F (selfOrthSpan B S s) = maxOrthogonalDim B →
      (∀ z ∈ Svw_star, z ∉ selfOrthSpan B S s) → (nonSelfOrthNeigh B S s ∪ P s) ⊆ S ∧
        (∀ z ∈ nonSelfOrthNeigh B S s ∪ P s, B z z ≠ 0) ∧
        (∀ z ∈ nonSelfOrthNeigh B S s ∪ P s, ∀ x ∈ selfOrthSpan B S s, B z x = 0) :=
    fun {s} hs hdim_s hs_not ↦
      have hXS : nonSelfOrthNeigh B S s ∪ P s ⊆ S := fun z hz ↦ (Finset.mem_union.mp hz).elim
        (fun h ↦ (mem_nonSelfOrthNeigh_iff.mp h).1) fun h ↦
          (mem_pairOrthSubset_iff.mp (Finset.mem_filter.mp (Finset.filter_subset _ _ h)).1).1
      ⟨hXS, fun z hz hzz ↦ (Finset.mem_union.mp hz).elim
        (fun h ↦ (mem_nonSelfOrthNeigh_iff.mp h).2.2.2 hzz) fun h ↦
          not_mem_subsetOrthogonal_of_self_eq_zero_of_maxOrthogonalDim hBsymm
            (isOrthogonalSubspace_selfOrthSpan hBsymm hS hs).1
            (fun _ hx ↦ selfOrthSpan_self_eq_zero hBsymm hS hs hx) hdim_s (selfOrthSpan_def B S s)
            (hs_not z (Finset.filter_subset _ _ h))
            (isSelfOrthogonal_iff.mpr ⟨(isKLOrthogonal_iff.mp hS).1 z (hXS hz), hzz⟩)
            (mem_subsetOrthogonal_iff.mpr fun r hr ↦ (Finset.mem_filter.mp h).2 r
              (selfOrthSpan_def B S s ▸ Submodule.subset_span hr)),
       fun z hz x hx ↦ (Finset.mem_union.mp hz).elim
        (fun h ↦ (nonOrthNeigh_structure hBsymm hBnd hS hs).2.2.2.1 z h x hx)
        (fun h ↦ (Finset.mem_filter.mp h).2 x hx)⟩
  obtain ⟨hXv_S, hXv_ani, hXv_perp⟩ := hX_prop hvS hdim_v fun z hz ↦ (Finset.mem_filter.mp hz).2.1
  obtain ⟨hXw_S, hXw_ani, hXw_perp⟩ := hX_prop hwS hdim_w fun z hz ↦ (Finset.mem_filter.mp hz).2.2
  have hcov : S.card ≤ (Fintype.card F ^ maxOrthogonalDim B - 1) +
      (Fintype.card F ^ maxOrthogonalDim B - 1) + (Xv.card + (Xw \ Xv).card) := by
    let Vvnz := (Finset.univ.filter (· ∈ Vv)).erase 0
    let Vwnz := (Finset.univ.filter (· ∈ Vw)).erase 0
    have hsub : S ⊆ Vvnz ∪ Vwnz ∪ (Xv ∪ Xw) := fun z hz ↦ by
      have mkV : ∀ {s : V}, z ∈ selfOrthSpan B S s →
          z ∈ (Finset.univ.filter (· ∈ selfOrthSpan B S s)).erase 0 := fun h ↦
        Finset.mem_erase.mpr ⟨(isKLOrthogonal_iff.mp hS).1 z hz, Finset.mem_filter.mpr ⟨by simp, h⟩⟩
      simp only [Finset.mem_union]
      rcases (mem_firstDecomp_of_ne_zero_iff hBsymm hvS hwS hvw_ne hBvw z).mp hz with h | h | h
      · exact (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mp h).elim
          (fun hr ↦ Or.inl (Or.inl (mkV (selfOrthSpan_def B S v ▸ Submodule.subset_span hr))))
          fun hr ↦ Or.inr (Or.inl (Finset.mem_union_left _ hr))
      · exact (mem_nonOrthNeigh_iff_selfOrth_or_nonSelfOrth.mp h).elim
          (fun hr ↦ Or.inl (Or.inr (mkV (selfOrthSpan_def B S w ▸ Submodule.subset_span hr))))
          fun hr ↦ Or.inr (Or.inr (Finset.mem_union_left _ hr))
      · exact if hzv : z ∈ Vv then Or.inl (Or.inl (mkV hzv))
        else if hzw : z ∈ Vw then Or.inl (Or.inr (mkV hzw))
        else (hnoA z h hzv hzw).elim
          (fun hAv ↦ Or.inr (Or.inl (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h, hzv, hzw⟩, hAv⟩))))
          fun hBw ↦ Or.inr (Or.inr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h, hzv, hzw⟩, hBw⟩)))
    have hVvc := card_filter_mem_erase_zero Vv; change Vvnz.card = _ at hVvc; rw [hdim_v] at hVvc
    have hVwc := card_filter_mem_erase_zero Vw; change Vwnz.card = _ at hVwc; rw [hdim_w] at hVwc
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le Vvnz Vwnz)
        ((show Xv ∪ Xw = Xv ∪ (Xw \ Xv) by ext x; simp) ▸ Finset.card_union_le Xv (Xw \ Xv))))
    omega
  have hd_eq := maxOrthogonalDim_finrank_eq hγ (by omega) hBsymm hBnd
  have hdone : n - 2 * maxOrthogonalDim B < (Xw \ Xv).card →
      S.card ≤ oddBound (Fintype.card F) n (subspaceEpsilon γ B = 1) := fun hgt ↦ by
    have hnot_orth : ¬ IsOrthogonalSet B ((Xw \ Xv : Finset V) : Set V) := fun horth ↦ by
      have hcod := card_le_codim_of_isOrthogonalSet_subset_ortho hBsymm hBnd hS hwS hdim_w
        (Finset.sdiff_subset.trans hXw_S) (fun u hu ↦ hXw_ani u (Finset.sdiff_subset hu))
        (fun u hu ↦ hXw_perp u (Finset.sdiff_subset hu)) horth
      change (Xw \ Xv).card ≤ Module.finrank F V - 2 * maxOrthogonalDim B at hcod; omega
    rw [isOrthogonalSet_iff, Set.Pairwise] at hnot_orth; push Not at hnot_orth
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12, hBp12⟩ := hnot_orth fun z hz ↦
      (isKLOrthogonal_iff.mp hS).1 z (hXw_S (Finset.sdiff_subset hz))
    have hnot_perp_v : ∀ p ∈ Xw \ Xv, ¬ ∀ x ∈ Vv, B p x = 0 := fun p hp hperp ↦ by
      obtain ⟨hpXw, hpXv⟩ := Finset.mem_sdiff.mp hp
      rcases Finset.mem_union.mp hpXw with hpTw | hpB'
      · exact (mem_nonSelfOrthNeigh_iff.mp hpTw).2.2.1 (hperp w hw_v)
      · exact hpXv (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpB').1, hperp⟩))
    have hRv := card_selfOrthNeigh_le_two_mul_pow_sub_one_of_non_orth_pair hBsymm hS hdim_v h1d
      (hXw_S (Finset.sdiff_subset hp₁)) (hXw_S (Finset.sdiff_subset hp₂)) hp12 hBp12
      (hXw_ani p₁ (Finset.sdiff_subset hp₁)) (hXw_ani p₂ (Finset.sdiff_subset hp₂))
      (hnot_perp_v p₁ hp₁) (hnot_perp_v p₂ hp₂)
    have hadd_v := card_nonOrthNeigh_eq_add B S v
    have hdec := card_le_firstDecomp_of_ne_zero hBsymm hvS hwS hvw_ne hBvw
    have hSw := card_le_maxKLOrthogonalCard
      (isKLOrthogonal_two_two_iff.mpr (isOrthogonalSet_nonOrthNeigh hBsymm hS hwS))
    obtain ⟨-, -, -, -, -, h2dim_v⟩ := nonOrthNeigh_structure hBsymm hBnd hS hvS
    have hS22 := maxKLOrthogonalCard_two_two_finrank_eq hγ (by omega) hBsymm hBnd
    have h2d := two_mul_maxOrthogonalDim_le_finrank hγ (by omega) hBsymm hBnd
    have hpow_d1 : 1 ≤ Fintype.card F ^ (maxOrthogonalDim B - 1) := Nat.one_le_pow _ _ (by omega)
    have hc1 : (nonOrthNeigh B S v).card ≤ if maxOrthogonalDim B = 1 then Module.finrank F V
        else 5 * Fintype.card F ^ (maxOrthogonalDim B - 1) - 1 := by
      split_ifs with hd1
      · rw [hd1] at hRv; simp only [Nat.sub_self, pow_zero] at hRv; omega
      · omega
    exact hn ▸ hdec.trans (add_three_le_oddBound hq7 (hn ▸ hn3) h1d hd_eq hS22 hc1 hSw hSvw)
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨k, hk⟩
  · have hev : Even n := ⟨m, hm⟩; have heps : subspaceEpsilon γ B ≠ 1 := fun h ↦ h_ev_eps ⟨hev, h⟩
    have hd_ev : maxOrthogonalDim B = n / 2 - 1 := by
      rw [hd_eq, hn]; simp [Nat.not_odd_iff_even.mpr hev, heps]
    have hXv_le4 : Xv.card ≤ 4 := card_subset_ortho_le_four_of_even_eps_ne_one hγ (hn ▸ hev)
      (by omega) hBsymm hBnd heps hS hvS hdim_v hXv_S hXv_ani hXv_perp
    by_cases hZ2 : (Xw \ Xv).card ≤ 2
    · rw [oddBound_apply]; simp only [Nat.not_odd_iff_even.mpr hev, heps, show n ≠ 2 by omega,
        ↓reduceIte]
      rw [hd_ev] at hcov; have := Nat.one_le_pow (n / 2 - 1) (Fintype.card F) (by omega); omega
    · exact hdone (by rw [hd_ev]; omega)
  · have hod : Odd n := ⟨k, hk⟩
    have hd_od : maxOrthogonalDim B = (n - 1) / 2 := by rw [hd_eq, hn]; simp [hod]
    have hX_le2 : ∀ {s : V} {X : Finset V}, s ∈ S →
        Module.finrank F (selfOrthSpan B S s) = maxOrthogonalDim B → X ⊆ S →
        (∀ z ∈ X, B z z ≠ 0) → (∀ z ∈ X, ∀ x ∈ selfOrthSpan B S s, B z x = 0) →
        X.card ≤ 2 := fun {s X} hs hdim_s hXS hXani hXperp ↦ by
      by_contra! hgt2
      obtain ⟨T, hTX, hTc⟩ := Finset.exists_subset_card_eq (show 3 ≤ X.card by omega)
      obtain ⟨U, hUT, hU2, hUpair⟩ := (isKLOrthogonal_iff.mp hS).2 T (fun _ hz ↦ hXS (hTX hz)) hTc
      have hUle := card_le_codim_of_isOrthogonalSet_subset_ortho hBsymm hBnd hS hs hdim_s
        (fun _ hz ↦ hXS (hTX (hUT hz))) (fun _ hz ↦ hXani _ (hTX (hUT hz)))
        (fun _ hz ↦ hXperp _ (hTX (hUT hz))) (isOrthogonalSet_iff.mpr
          ⟨fun z hz ↦ (isKLOrthogonal_iff.mp hS).1 z (hXS (hTX (hUT hz))), hUpair⟩)
      rw [hd_od] at hUle; omega
    have hXv_le2 : Xv.card ≤ 2 := hX_le2 hvS hdim_v hXv_S hXv_ani hXv_perp
    have hXw_le2 : Xw.card ≤ 2 := hX_le2 hwS hdim_w hXw_S hXw_ani hXw_perp
    by_cases hU3 : Xv.card + (Xw \ Xv).card ≤ 3
    · rw [oddBound_apply]; simp only [hod, ↓reduceIte]; rw [hd_od] at hcov
      have := Nat.one_le_pow ((n - 1) / 2) (Fintype.card F) (by omega); omega
    · have := Finset.card_le_card (Finset.sdiff_subset : Xw \ Xv ⊆ Xw)
      exact hdone (by rw [hd_od]; omega)

private lemma card_le_of_odd_card_aux {F : Type u} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) :
    ∀ (n : ℕ) {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n → ∀ {B : BilinForm F V}, B.IsSymm → B.Nondegenerate →
      ∀ {S : Finset V}, IsKLOrthogonal B 3 2 (S : Set V) →
      S.card ≤ oddBound (Fintype.card F) n (subspaceEpsilon γ B = 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hn B hBsymm hBnd S hS; classical
    by_cases hn3 : n < 3
    · match n with
      | 0 =>
        have _ : Subsingleton V := Module.finrank_zero_iff.mp hn
        simp [Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          (isKLOrthogonal_iff.mp hS).1 x hx (Subsingleton.elim x 0)]
      | 1 =>
        have := card_le_two_of_finrank_one hBsymm hBnd hn hS
        rw [oddBound_apply]; simp [show Odd 1 by decide]; omega
      | 2 =>
        rw [oddBound_apply]; by_cases heps : subspaceEpsilon γ B = 1
        · have hle := card_le_of_even_subspaceEpsilon_eq_one hγ (hn ▸ ⟨1, rfl⟩) hBsymm hBnd heps hS
          rw [hn] at hle; simpa [show ¬ Odd 2 by decide, heps] using hle
        · have hd0 : maxOrthogonalDim B = 0 := by
            rw [maxOrthogonalDim_finrank_eq hγ (by omega) hBsymm hBnd, hn]
            simp [show ¬ Odd 2 by decide, heps]
          have hle := card_le_piecewise_of_anisotropic hBsymm hS fun x hx hxx ↦
            absurd (one_le_maxOrthogonalDim_of_self_eq_zero
              ((isKLOrthogonal_iff.mp hS).1 x hx) hxx) (by omega)
          rw [hn] at hle; norm_num at hle; simpa [show ¬ Odd 2 by decide, heps] using hle
    · push Not at hn3
      by_cases hev_eps : Even n ∧ subspaceEpsilon γ B = 1
      · have hle := card_le_of_even_subspaceEpsilon_eq_one hγ (hn ▸ hev_eps.1) hBsymm hBnd
          hev_eps.2 hS
        rw [oddBound_apply]; rw [hn] at hle
        simpa [Nat.not_odd_iff_even.mpr hev_eps.1, hev_eps.2] using hle
      · have hpair_ih : ∀ {a b : V}, a ∈ S → b ∈ S → LinearIndependent F ![a, b] →
            (B a a = 0 ∨ B b b = 0) → B a b ≠ 0 → (pairOrthSubset B S a b).card ≤
              oddBound (Fintype.card F) (Module.finrank F V - 2)
                (subspaceEpsilon γ B = 1) := fun _ _ hab_li hself hBab ↦
          pairOrthSubset_card_le_of_IH hn hBsymm hBnd hS hab_li hBab hself
            (fun {_ _ _ _} hdim {_} hsymm hnd {_} hS' ↦ ih (n - 2) (by omega) hdim hsymm hnd hS')
        rcases card_le_odd_bound_or_exists_pair_of_ih hγ hq7 (by omega) hBsymm hBnd hS
            (fun v w hv hw hli hvv _ hBw ↦ hpair_ih hv hw hli (Or.inl hvv) hBw) with hle |
            ⟨v, hvS, w, hwS, hvw_li, hvv, hww, hBvw, hdim_v, hdim_w, hv_w, hw_v, hSvw⟩
        · exact hn ▸ hle
        · by_cases hA : ∃ z ∈ pairOrthSubset B S v w, z ∉ selfOrthSpan B S v ∧
              z ∉ selfOrthSpan B S w ∧ (¬ ∀ x ∈ selfOrthSpan B S v, B z x = 0) ∧
              (¬ ∀ x ∈ selfOrthSpan B S w, B z x = 0)
          · obtain ⟨z, hz, -, -, hznv, hznw⟩ := hA
            exact odd_card_subcaseA hγ hq7 hn hn3 hBsymm hBnd hS hvS hwS hvw_li hvv hww hBvw
              hdim_v hdim_w hv_w hw_v hz hznv hznw hpair_ih
          · push Not at hA
            exact odd_card_subcaseB hγ hq7 hn hn3 hBsymm hBnd hS hvS hwS hvw_li hvv hBvw
              hdim_v hdim_w hw_v hSvw (fun z hz hzv hzw ↦
                or_iff_not_imp_left.mpr fun hvz ↦ hA z hz hzv hzw (by simpa using hvz)) hev_eps

/-- Theorem 2.1 (``) on an arbitrary finite-dimensional vector space $V$ over
a finite field $F$ of odd cardinality $q \ge 7$: every $(3, 2)$-orthogonal subset $S \subseteq V$
for a non-degenerate symmetric bilinear form $B$ has $|S| \le \text{oddBound}(q, \dim V,
\varepsilon)$. -/
theorem card_le_of_odd_card_finrank {F : Type u} {V : Type v} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : BilinForm F V} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    {S : Finset V} (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ oddBound (Fintype.card F) (Module.finrank F V) (subspaceEpsilon γ B = 1) :=
  card_le_of_odd_card_aux hγ hq7 (Module.finrank F V) rfl hBsymm hBnd hS

/-- Proposition 4.2 (``, `main.tex` lines 655–658): for odd $q \ge 7$ and
$n \ge 3$, either $|S| \le \text{oddBound}$ or there exist linearly independent self-orthogonal
$v, w \in S$ with $B(v, w) \neq 0$, $\dim(V_v) = \dim(V_w) = d_n$, $v \in V_w$, $w \in V_v$, and
$|S_{vw}| \le \text{oddBound}(q, n - 2, \varepsilon)$. -/
theorem card_le_odd_bound_or_exists_pair {F : Type u} {V : Type v} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hn3 : 3 ≤ Module.finrank F V) {B : BilinForm F V}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset V}
    (hS : IsKLOrthogonal B 3 2 (S : Set V)) :
    S.card ≤ oddBound (Fintype.card F) (Module.finrank F V) (subspaceEpsilon γ B = 1) ∨
      ∃ v ∈ S, ∃ w ∈ S, LinearIndependent F ![v, w] ∧ B v v = 0 ∧ B w w = 0 ∧ B v w ≠ 0 ∧
        Module.finrank F (selfOrthSpan B S v) = maxOrthogonalDim B ∧
        Module.finrank F (selfOrthSpan B S w) = maxOrthogonalDim B ∧
        v ∈ selfOrthSpan B S w ∧ w ∈ selfOrthSpan B S v ∧
        (pairOrthSubset B S v w).card ≤
          oddBound (Fintype.card F) (Module.finrank F V - 2) (subspaceEpsilon γ B = 1) := by
  classical
  exact card_le_odd_bound_or_exists_pair_of_ih hγ hq7 hn3 hBsymm hBnd hS
    fun {_ _} _ _ hvw hvv _ hBvw ↦ pairOrthSubset_card_le_of_IH rfl hBsymm hBnd hS hvw hBvw
      (Or.inl hvv) fun {_ _ _ _} hdim {_} hsymm hnd {_} hS' ↦
        hdim ▸ card_le_of_odd_card_finrank hγ hq7 hsymm hnd hS'

/-- Theorem 2.1 (``) on $F^n$ for all $n \ge 0$ and odd prime powers
$q = |F| \ge 7$. -/
theorem card_le_of_odd_card {F : Type*} [Field F] [Fintype F] {γ : F}
    (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) {n : ℕ} {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B 3 2 (S : Set (Fin n → F))) :
    S.card ≤ by classical
      exact if Odd n then 2 * Fintype.card F ^ ((n - 1) / 2) + 1
        else if epsilon γ B = 1 then 2 * Fintype.card F ^ (n / 2) - 2
        else if n = 2 then 4
        else 2 * Fintype.card F ^ (n / 2 - 1) + 4 := by
  classical
  simpa [oddBound_apply, Module.finrank_fin_fun] using
    card_le_of_odd_card_finrank hγ hq7 hBsymm hBnd hS

/-- Extremal upper bound on $\mathcal{S}_{3,2}(q, n, B)$ from Theorem 2.1 (``)
for all $n \ge 0$ and odd prime powers $q = |F| \ge 7$. -/
theorem maxKLOrthogonalCard_three_two_le_of_odd_card {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) {n : ℕ}
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    maxKLOrthogonalCard B 3 2 ≤ by classical
      exact if Odd n then 2 * Fintype.card F ^ ((n - 1) / 2) + 1
        else if epsilon γ B = 1 then 2 * Fintype.card F ^ (n / 2) - 2
        else if n = 2 then 4
        else 2 * Fintype.card F ^ (n / 2 - 1) + 4 := by
  classical
  rw [maxKLOrthogonalCard_le_iff (by omega)]
  exact fun _ hS ↦ card_le_of_odd_card hγ hq7 hBsymm hBnd hS

/-- Exact value of $\mathcal{S}_{3,2}(q, n, B)$ for all $n \ge 0$ and all odd prime powers
$q = |F| \ge 7$ (with $\mathcal{S}_{3,2}(q, 0, B) = 0$ and $\mathcal{S}_{3,2}(q, 1, B) = 2$, and
matching the four-branch display after Theorem 2.1 for $n \ge 2$ and odd $n \ge 3$). -/
theorem maxKLOrthogonalCard_three_two_eq_of_odd_card {F : Type*} [Field F] [Fintype F]
    {γ : F} (hγ : ¬ IsSquare γ) (hq7 : 7 ≤ Fintype.card F) {n : ℕ}
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    maxKLOrthogonalCard B 3 2 = by classical
      exact if n = 1 then 2
        else if Odd n then 2 * Fintype.card F ^ ((n - 1) / 2) + 1
        else if epsilon γ B = 1 then 2 * Fintype.card F ^ (n / 2) - 2
        else if n = 2 then 4
        else 2 * Fintype.card F ^ (n / 2 - 1) + 4 := by
  classical
  have hchar : ringChar F ≠ 2 := fun hc ↦ hγ (FiniteField.isSquare_of_char_two hc γ)
  by_cases hn1 : n = 1
  · subst hn1; simp only [↓reduceIte]
    refine le_antisymm ((maxKLOrthogonalCard_le_iff (by omega)).mpr fun _ hS ↦
      card_le_two_of_finrank_one hBsymm hBnd (Module.finrank_fin_fun F) hS) ?_
    let e₀ : Fin 1 → F := fun _ ↦ 1; have h20 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    have hne : e₀ ≠ (2 : F) • e₀ := fun h ↦
      one_ne_zero (by linear_combination -(by simpa [e₀] using congr_fun h 0 : (1 : F) = 2))
    refine (Finset.card_pair hne).symm.trans_le (card_le_maxKLOrthogonalCard
      (isKLOrthogonal_iff.mpr ⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim
        (fun h ↦ h ▸ fun h0 ↦ one_ne_zero (congr_fun h0 0))
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ fun h0 ↦ h20 (by simpa [e₀] using congr_fun h0 0)),
        fun T hTS hTc ↦ by
          have := Finset.card_le_card (Finset.coe_subset.mp hTS)
          rw [Finset.card_pair hne, hTc] at this; omega⟩))
  · simp only [hn1, ↓reduceIte]
    refine le_antisymm (maxKLOrthogonalCard_three_two_le_of_odd_card hγ hq7 hBsymm hBnd) ?_
    rcases Nat.even_or_odd n with hev | hod
    · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
      rcases epsilon_eq_one_or_gamma γ hBnd with heps | heps
      · simp only [heps, ↓reduceIte]
        exact le_maxKLOrthogonalCard_three_two_of_even_epsilon_eq_one hγ hev hBsymm hBnd heps
      · have hγ1 : γ ≠ 1 := fun h1 ↦ hγ (h1 ▸ IsSquare.one)
        simp only [heps, hγ1, ↓reduceIte]
        by_cases hn0 : n = 0
        · subst hn0; exact False.elim
            ((epsilon_eq_gamma_iff hγ1 hBnd).mp heps (by simp [Matrix.det_isEmpty]))
        · by_cases hn2 : n = 2
          · subst hn2; simp only [↓reduceIte]
            exact le_maxKLOrthogonalCard_three_two_dim_two hchar hBsymm hBnd
          · simp only [hn2, ↓reduceIte]
            exact le_maxKLOrthogonalCard_three_two_of_even_epsilon_eq_gamma hγ hev
              (by obtain ⟨k, hk⟩ := hev; omega) hBsymm hBnd heps
    · simp only [hod, ↓reduceIte]
      exact le_maxKLOrthogonalCard_three_two_of_odd hchar hod
        (by obtain ⟨k, rfl⟩ := hod; omega) hBsymm hBnd

/-- Exact value $\mathcal{S}_{3,2}(q, n, B) = 2 q^{n/2} - 2$ for all even $n \ge 0$ and all odd
prime powers $q = |F| \ge 3$ whenever $\varepsilon(B) = 1$, combining the character-sum upper
bound of Section 5 with Example 2. -/
theorem maxKLOrthogonalCard_three_two_eq_of_even_epsilon_eq_one_all_odd {F : Type*} [Field F]
    [Fintype F] {γ : F} (hγ : ¬ IsSquare γ) {n : ℕ} (hev : Even n)
    {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (heps : epsilon γ B = 1) :
    maxKLOrthogonalCard B 3 2 = 2 * Fintype.card F ^ (n / 2) - 2 :=
  le_antisymm (maxKLOrthogonalCard_three_two_even_epsilon_one_le hγ hev hBsymm hBnd heps)
    (le_maxKLOrthogonalCard_three_two_of_even_epsilon_eq_one hγ hev hBsymm hBnd heps)

end MainOddTheorem

end Papers.arxiv_2101_09597
