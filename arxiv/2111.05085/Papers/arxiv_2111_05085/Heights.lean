module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Heintze, "$ S $-unit values of $
   G_n + G_m $ in function fields", arXiv:2111.05085 (v1), https://arxiv.org/abs/2111.05085v1,
   DOI: https://doi.org/10.5486/PMD.2023.9439. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.BrownawellMasser
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2111_05085.Defs

/-!
# Preliminaries: Function-Field Height Properties, Brownawell–Masser, and Independent Powers

Formalizes Section 3 of Sebastian Heintze, *"$S$-unit values of $G_n + G_m$ in function fields"*,
`arXiv:2111.05085v1` (*Publ. Math. Debrecen* 102 (2023), 429–437) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers, entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_05085.height_eq_neg_sum_min_ord` and
  `Papers.arxiv_2111_05085.height_eq_sum_max_ord`: valuation-sum characterizations of
  $\mathcal{H}(f)$.
- `Papers.arxiv_2111_05085.height_properties`: Lemma 4 (`\label{lemma:heightproperties}`),
  parts (a)–(f) for the function-field height `TauCeti.Divisor.globalHeight` (and extended height
  `TauCeti.Divisor.extGlobalHeight`), with explicit nonvanishing guards in parts (b) and (f).
- `Papers.arxiv_2111_05085.height_add_upper_bound_counterexample` and
  `Papers.arxiv_2111_05085.height_aeval_counterexample`: concrete counterexamples on `RatFunc ℂ`
  showing that under the convention $\mathcal{H}(0) = \infty$, the upper bound in Lemma 4(b)
  requires $f + g \neq 0$ and Lemma 4(f) requires $A(f) \neq 0$.
- `Papers.arxiv_2111_05085.brownawellMasserBound`,
  `Papers.arxiv_2111_05085.brownawellMasser_sUnitSet`, and
  `Papers.arxiv_2111_05085.globalHeight_div_le_of_minimalVanishingSubsum`: Theorem 5
  (Brownawell–Masser, `\label{thm:brownawellmasser}`) and its minimal vanishing subsum ratio
  corollary.
- `Papers.arxiv_2111_05085.quotOfIndepBound`,
  `Papers.arxiv_2111_05085.max_le_quotOfIndepBound`, and
  `Papers.arxiv_2111_05085.exists_bound_of_mulIndep_height_div_le`: Lemma 6
  (`\label{lemma:quotofindep}`), bounding $\max(n, m)$ from $\mathcal{H}(\gamma^n / \delta^m) \le L$
  for multiplicatively independent $\gamma, \delta \in F \setminus k$, proved unconditionally via
  Cramer's rule on two places with nonvanishing valuation determinant.

## Source correspondence

- `main.tex`, Section 3 (ll. 191–197): height definition
  $\mathcal{H}(f) = -\sum_\nu \min(0, \nu(f)) = \sum_\nu \max(0, \nu(f))$ and
  $\mathcal{H}(0) = \infty$.
- `main.tex`, Section 3, Lemma 4 (`\label{lemma:heightproperties}`,
  ll. 198–209): height properties (a)–(f).
- `main.tex`, Section 3, Theorem 5 (`\label{thm:brownawellmasser}`,
  ll. 213–223): Brownawell–Masser $S$-unit height bound.
- `main.tex`, Section 3, Lemma 6 (`\label{lemma:quotofindep}`,
  ll. 227–237): height bound on $\gamma^n / \delta^m$ for multiplicatively independent
  $\gamma, \delta \in F \setminus \mathbb{C}$.

## Formalization notes

- In Lemma 4 (`\label{lemma:heightproperties}`, `main.tex`, ll. 198–209), under the paper's
  explicit convention $\mathcal{H}(0) = \infty$ (l. 195), part (b) omits the condition
  $f + g \neq 0$ for the upper bound $\mathcal{H}(f + g) \le \mathcal{H}(f) + \mathcal{H}(g)$, and
  part (f) omits the condition $A(f) \neq 0$ (which can fail when $f \in \mathbb{C}^*$ is a root of
  $A$). Both counterexamples on `RatFunc ℂ` and the repaired statements are proved below.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2111_05085

open TauCeti

/-! ### 1. Height properties (Lemma 4) and `RatFunc ℂ` counterexamples -/

section HeightProperties

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Over an algebraically closed constant field `k`, the global height matches the paper's
negative-minimum valuation sum $\mathcal{H}(f) = -\sum_\nu \min(0, \nu(f))$. -/
theorem height_eq_neg_sum_min_ord [IsAlgClosed k] (hF : IsFunctionField k F) (u : Fˣ) :
    (Divisor.globalHeight hF u : ℤ) =
      - ∑ P ∈ (Divisor.principal hF u).support, min 0 (P.ord (u : F)) :=
  Divisor.natCast_globalHeight_eq_neg_sum_min_ord_of_isAlgClosed hF u

/-- Over an algebraically closed constant field `k`, the global height matches the paper's
positive-maximum valuation sum $\mathcal{H}(f) = \sum_\nu \max(0, \nu(f))$. -/
theorem height_eq_sum_max_ord [IsAlgClosed k] (hF : IsFunctionField k F) (u : Fˣ) :
    (Divisor.globalHeight hF u : ℤ) =
      ∑ P ∈ (Divisor.principal hF u).support, max 0 (P.ord (u : F)) :=
  Divisor.natCast_globalHeight_eq_sum_max_ord_of_isAlgClosed hF u

/-- Basic height properties (a)–(f) for a function field `F / k` over an algebraically closed
constant field `k`, with the necessary nonvanishing guards `(u : F) + v ≠ 0` in part (b) and
`Polynomial.aeval (u : F) A ≠ 0` in part (f). -/
theorem height_properties [IsAlgClosed k] (hF : IsFunctionField k F) (u v : Fˣ) :
    (0 ≤ Divisor.globalHeight hF u ∧ Divisor.globalHeight hF u = Divisor.globalHeight hF u⁻¹) ∧
    (∀ huv : (u : F) + v ≠ 0,
      (Divisor.globalHeight hF u : ℤ) - Divisor.globalHeight hF v ≤
          Divisor.globalHeight hF (Units.mk0 ((u : F) + v) huv) ∧
        Divisor.globalHeight hF (Units.mk0 ((u : F) + v) huv) ≤
          Divisor.globalHeight hF u + Divisor.globalHeight hF v) ∧
    ((Divisor.globalHeight hF u : ℤ) - Divisor.globalHeight hF v ≤
        Divisor.globalHeight hF (u * v) ∧
      Divisor.globalHeight hF (u * v) ≤
        Divisor.globalHeight hF u + Divisor.globalHeight hF v) ∧
    (∀ n : ℤ, Divisor.globalHeight hF (u ^ n) = n.natAbs * Divisor.globalHeight hF u) ∧
    (Divisor.globalHeight hF u = 0 ↔ (u : F) ∈ Set.range (algebraMap k F)) ∧
    (∀ A : k[X], A ≠ 0 → ∀ hAu : Polynomial.aeval (u : F) A ≠ 0,
      Divisor.globalHeight hF (Units.mk0 (Polynomial.aeval (u : F) A) hAu) =
        A.natDegree * Divisor.globalHeight hF u) := by
  refine ⟨⟨Nat.zero_le _, (Divisor.globalHeight_inv hF u).symm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro huv
    exact ⟨Divisor.globalHeight_sub_le_add hF huv, Divisor.globalHeight_add_le hF huv⟩
  · exact ⟨Divisor.globalHeight_sub_le_mul hF u v, Divisor.globalHeight_mul_le hF u v⟩
  · intro n
    exact Divisor.globalHeight_zpow hF u n
  · exact Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF
      (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)) u
  · intro A hA hAu
    exact Divisor.globalHeight_aeval hF u hA hAu

/-- When `(u : F)` is non-constant over an algebraically closed field `k`, `A(u) ≠ 0` holds
automatically for every nonzero polynomial `A : k[X]`, so polynomial composition multiplies the
height by `A.natDegree` without an extra nonvanishing guard. -/
theorem height_aeval_of_notMem_range [IsAlgClosed k] (hF : IsFunctionField k F) {u : Fˣ}
    (hu : (u : F) ∉ Set.range (algebraMap k F)) {A : k[X]} (hA : A ≠ 0) :
    ∃ hAu : Polynomial.aeval (u : F) A ≠ 0,
      Divisor.globalHeight hF (Units.mk0 (Polynomial.aeval (u : F) A) hAu) =
        A.natDegree * Divisor.globalHeight hF u := by
  have htrans : Transcendental k (u : F) := by
    intro halg
    exact hu ((hF.isAlgebraic_iff_mem_range_algebraMap hF
      (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F))).mp halg)
  have hAu : Polynomial.aeval (u : F) A ≠ 0 := Divisor.aeval_ne_zero_of_transcendental htrans hA
  exact ⟨hAu, Divisor.globalHeight_aeval hF u hA hAu⟩

/-- Extended-height lower bound for sums: `extGlobalHeight hF f ≤ extGlobalHeight hF (f + g) +
extGlobalHeight hF g` holds unconditionally on nonzero `f, g : F` even when `f + g = 0` (since
`extGlobalHeight hF 0 = ⊤`). -/
theorem extGlobalHeight_le_add_right (hF : IsFunctionField k F) {f g : F} (hf : f ≠ 0)
    (hg : g ≠ 0) :
    Divisor.extGlobalHeight hF f ≤
      Divisor.extGlobalHeight hF (f + g) + Divisor.extGlobalHeight hF g := by
  rcases eq_or_ne (f + g) 0 with hfg | hfg
  · rw [hfg, Divisor.extGlobalHeight_zero]
    simp
  · rw [Divisor.extGlobalHeight_of_ne_zero hF hf, Divisor.extGlobalHeight_of_ne_zero hF hfg,
      Divisor.extGlobalHeight_of_ne_zero hF hg]
    have hsub := Divisor.globalHeight_sub_le_add hF (u := Units.mk0 f hf) (v := Units.mk0 g hg) hfg
    have heq : Units.mk0 ((Units.mk0 f hf : F) + (Units.mk0 g hg : F)) hfg =
        Units.mk0 (f + g) hfg := Units.ext (by simp)
    rw [heq] at hsub
    exact_mod_cast (show Divisor.globalHeight hF (Units.mk0 f hf) ≤
        Divisor.globalHeight hF (Units.mk0 (f + g) hfg) + Divisor.globalHeight hF (Units.mk0 g hg)
      by omega)

/-- Counterexample to the unguarded sum height upper bound under $\mathcal{H}(0) = \infty$: in
`RatFunc ℂ` (`extGlobalHeight _ 0 = ⊤`), taking $f = X$ and $g = -X$ gives $f, g \neq 0$ with
$f + g = 0$, so $\mathcal{H}(f + g) = \infty \not\le \mathcal{H}(f) + \mathcal{H}(g)$. -/
theorem height_add_upper_bound_counterexample :
    ∃ f g : RatFunc ℂ, f ≠ 0 ∧ g ≠ 0 ∧
      ¬ (Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) (f + g) ≤
        Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) f +
          Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) g) := by
  refine ⟨RatFunc.X, -RatFunc.X, RatFunc.X_ne_zero, neg_ne_zero.mpr RatFunc.X_ne_zero, ?_⟩
  rw [add_neg_cancel, Divisor.extGlobalHeight_zero, Divisor.extGlobalHeight_neg,
    Divisor.extGlobalHeight_of_ne_zero (IsFunctionField.ratFunc ℂ) RatFunc.X_ne_zero]
  intro hle
  exact absurd (top_le_iff.mp hle) (by simp)

/-- Counterexample to the unguarded polynomial height formula under $\mathcal{H}(0) = \infty$: in
`RatFunc ℂ`, taking $f = 1 \in \mathbb{C}(X)^*$ and $A(T) = T - 1 \in \mathbb{C}[T] \setminus \{0\}$
gives $A(f) = 0$, so $\mathcal{H}(A(f)) = \infty \neq 0 = \deg A \cdot \mathcal{H}(f)$. -/
theorem height_aeval_counterexample :
    ∃ (f : RatFunc ℂ) (A : ℂ[X]), f ≠ 0 ∧ A ≠ 0 ∧
      Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) (Polynomial.aeval f A) ≠
        A.natDegree * Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) f := by
  refine ⟨(1 : RatFunc ℂ), Polynomial.X - 1, one_ne_zero, Polynomial.X_sub_C_ne_zero 1, ?_⟩
  have h1 : Divisor.extGlobalHeight (IsFunctionField.ratFunc ℂ) (1 : RatFunc ℂ) = 0 := by
    rw [Divisor.extGlobalHeight_eq_zero_iff_mem_range_algebraMap (IsFunctionField.ratFunc ℂ)
      (isIntegrallyClosedIn_of_isAlgClosed (k := ℂ) (A := RatFunc ℂ)) one_ne_zero]
    exact ⟨1, map_one _⟩
  have haeval : Polynomial.aeval (1 : RatFunc ℂ) (Polynomial.X - 1 : ℂ[X]) = 0 := by
    simp
  rw [haeval, Divisor.extGlobalHeight_zero, h1, mul_zero]
  exact WithTop.top_ne_zero

end HeightProperties

/-! ### 2. Minimal vanishing subsums and Brownawell–Masser (Theorem 5) -/

section BrownawellMasser

/-- A finite subset `M : Finset ι` is a **minimal vanishing subsum** of `t : ι → F` if `M` is
nonempty, `∑ x ∈ M, t x = 0`, and no nonempty proper subset `N ⊂ M` sums to `0`. -/
def IsMinimalVanishingSubsum {ι F : Type*} [AddCommMonoid F] (t : ι → F) (M : Finset ι) : Prop :=
  M.Nonempty ∧ ∑ x ∈ M, t x = 0 ∧ ∀ N : Finset ι, N ⊂ M → N.Nonempty → ∑ x ∈ N, t x ≠ 0

/-- Definitional formula for `IsMinimalVanishingSubsum`. -/
theorem isMinimalVanishingSubsum_def {ι F : Type*} [AddCommMonoid F] (t : ι → F) (M : Finset ι) :
    IsMinimalVanishingSubsum t M =
      (M.Nonempty ∧ ∑ x ∈ M, t x = 0 ∧ ∀ N : Finset ι, N ⊂ M → N.Nonempty → ∑ x ∈ N, t x ≠ 0) := by
  rw [IsMinimalVanishingSubsum]

@[simp, grind =]
theorem isMinimalVanishingSubsum_iff {ι F : Type*} [AddCommMonoid F] {t : ι → F} {M : Finset ι} :
    IsMinimalVanishingSubsum t M ↔
      M.Nonempty ∧ ∑ x ∈ M, t x = 0 ∧ ∀ N : Finset ι, N ⊂ M → N.Nonempty → ∑ x ∈ N, t x ≠ 0 := by
  rw [isMinimalVanishingSubsum_def]

/-- Every minimal vanishing subsum of nonzero terms has cardinality at least `2`. -/
theorem two_le_card_of_isMinimalVanishingSubsum {ι F : Type*} [AddCommMonoid F] {t : ι → F}
    {M : Finset ι} (hM : IsMinimalVanishingSubsum t M) (hne : ∀ x ∈ M, t x ≠ 0) :
    2 ≤ M.card := by
  obtain ⟨⟨a, ha⟩, hsum, _⟩ := isMinimalVanishingSubsum_iff.mp hM
  by_contra hlt
  have hcard : M.card = 1 := by
    have hpos : 0 < M.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  simp only [Finset.sum_singleton] at hsum
  exact hne x (Finset.mem_singleton_self x) hsum

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The Brownawell–Masser bound $\binom{m}{2}\left(|S| + \max(0, 2\mathfrak{g} - 2)\right)$ as a
natural number. -/
def brownawellMasserBound (S : Finset (Place k F)) (m : ℕ) : ℕ :=
  m.choose 2 * (S.card + (max 0 (2 * (genus k F : ℤ) - 2)).toNat)

/-- Definitional formula for `brownawellMasserBound`. -/
theorem brownawellMasserBound_def (S : Finset (Place k F)) (m : ℕ) :
    brownawellMasserBound S m =
      m.choose 2 * (S.card + (max 0 (2 * (genus k F : ℤ) - 2)).toNat) := by
  rw [brownawellMasserBound]

/-- Coerced to `ℤ`, `brownawellMasserBound S m` equals the paper's exact expression
$\binom{m}{2}(|S| + \max(0, 2\mathfrak{g} - 2))$. -/
theorem natCast_brownawellMasserBound (S : Finset (Place k F)) (m : ℕ) :
    (brownawellMasserBound S m : ℤ) =
      (m.choose 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k F : ℤ) - 2)) := by
  rw [brownawellMasserBound_def]
  have hnonneg : (0 : ℤ) ≤ max 0 (2 * (genus k F : ℤ) - 2) := le_max_left _ _
  push_cast
  rw [Int.toNat_of_nonneg hnonneg]

/-- Monotonicity of `brownawellMasserBound` in the number of summands `m`. -/
theorem brownawellMasserBound_mono (S : Finset (Place k F)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    brownawellMasserBound S m₁ ≤ brownawellMasserBound S m₂ := by
  rw [brownawellMasserBound_def, brownawellMasserBound_def]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 h)

/-- Brownawell–Masser $S$-unit height bound over any algebraically closed field `k` of
characteristic zero: if `u₁, ..., u_m ∈ sUnitSet S` satisfy `1 + u₁ + ⋯ + u_m = 0` with no
vanishing nonempty proper subsum of the left-hand side, then for every `i`,
`globalHeight hF u_i ≤ (m.choose 2) * (|S| + max 0 (2 * genus k F - 2))`. -/
theorem brownawellMasser_sUnitSet [CharZero k] [IsAlgClosed k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) {m : ℕ} {u : Fin m → F}
    (huS : ∀ i : Fin m, u i ∈ sUnitSet S)
    (hsum : 1 + ∑ i : Fin m, u i = 0)
    (hsub : ∀ I : Finset (Option (Fin m)), I.Nonempty → I ≠ Finset.univ →
      ∑ o ∈ I, Option.elim o (1 : F) u ≠ 0)
    (i : Fin m) :
    (Divisor.globalHeight hF (Units.mk0 (u i) (ne_zero_of_mem_sUnitSet (huS i))) : ℤ) ≤
      (m.choose 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k F : ℤ) - 2)) := by
  let u' : Fin m → Fˣ := fun j ↦ Units.mk0 (u j) (ne_zero_of_mem_sUnitSet (huS j))
  have hu'S : ∀ j : Fin m, u' j ∈ Place.sUnits S := fun j ↦
    unitsMk0_mem_sUnits_of_mem_sUnitSet (huS j)
  have hsum' : 1 + ∑ j : Fin m, (u' j : F) = 0 := by simpa [u'] using hsum
  have hsub' : ∀ J : Finset (Fin m), J.Nonempty → ∑ j ∈ J, (u' j : F) ≠ 0 := by
    have hiff := (Divisor.forall_option_sum_ne_zero_iff_forall_fin_sum_ne_zero hsum').mp
    exact hiff fun I hI hIu ↦ by simpa [u'] using hsub I hI hIu
  exact Divisor.brownawell_masser_isAlgClosed hF S hu'S hsum' hsub' i

/-- Maximum-over-indices form of the Brownawell–Masser $S$-unit height bound, matching
$\max_{i=1,\dots,m} \mathcal{H}(u_i) \le \binom{m}{2}(|S| + \max(0, 2\mathfrak{g}-2))$
(note that `hsum` automatically forces `1 ≤ m`). -/
theorem sup_height_le_brownawellMasserBound [CharZero k] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) {m : ℕ} {u : Fin m → F}
    (huS : ∀ i : Fin m, u i ∈ sUnitSet S)
    (hsum : 1 + ∑ i : Fin m, u i = 0)
    (hsub : ∀ I : Finset (Option (Fin m)), I.Nonempty → I ≠ Finset.univ →
      ∑ o ∈ I, Option.elim o (1 : F) u ≠ 0) :
    Finset.univ.sup
        (fun i ↦ Divisor.globalHeight hF (Units.mk0 (u i) (ne_zero_of_mem_sUnitSet (huS i)))) ≤
      brownawellMasserBound S m := by
  refine Finset.sup_le fun i _ ↦ ?_
  have hbm := brownawellMasser_sUnitSet hF S huS hsum hsub i
  rw [← natCast_brownawellMasserBound] at hbm
  exact_mod_cast hbm

/-- Minimal-vanishing-subsum ratio corollary of the Brownawell–Masser bound: if `M` is a minimal
vanishing subsum of $S$-units `T : ι → Fˣ`, then for any `a, b ∈ M`,
`globalHeight hF (T a / T b) ≤ brownawellMasserBound S (M.card - 1)`. -/
theorem globalHeight_div_le_of_minimalVanishingSubsum [CharZero k] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) {ι : Type*} {T : ι → Fˣ} {M : Finset ι}
    (hTS : ∀ x ∈ M, T x ∈ Place.sUnits S)
    (hmin : IsMinimalVanishingSubsum (fun x ↦ (T x : F)) M)
    {a b : ι} (ha : a ∈ M) (hb : b ∈ M) :
    Divisor.globalHeight hF (T a / T b) ≤ brownawellMasserBound S (M.card - 1) := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · rw [div_self']
    have h0 : Divisor.globalHeight hF (1 : Fˣ) = 0 :=
      (Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF
        (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)) 1).mpr ⟨1, map_one _⟩
    rw [h0]
    exact Nat.zero_le _
  · obtain ⟨_, hsumM, hproper⟩ := isMinimalVanishingSubsum_iff.mp hmin
    set M' : Finset ι := M.erase b
    have hcard : M'.card = M.card - 1 := Finset.card_erase_of_mem hb
    let e : Fin M'.card ≃ M' := M'.equivFin.symm
    let u : Fin M'.card → Fˣ := fun r ↦ T (e r) / T b
    have huS : ∀ r : Fin M'.card, u r ∈ Place.sUnits S := fun r ↦ by
      have hmem : (e r : ι) ∈ M := Finset.mem_of_mem_erase (e r).2
      exact div_mem (hTS _ hmem) (hTS _ hb)
    have hsum_u : 1 + ∑ r : Fin M'.card, (u r : F) = 0 := by
      have hsum_e : ∑ r : Fin M'.card, (u r : F) =
          (∑ x ∈ M', (T x : F)) / (T b : F) := by
        rw [Finset.sum_div]
        have h1 : ∑ r : Fin M'.card, (u r : F) = ∑ x : M', (T x : F) / (T b : F) :=
          Fintype.sum_equiv e _ _ fun r ↦ by simp [u]
        rw [h1, Finset.sum_coe_sort M' (fun x ↦ (T x : F) / (T b : F))]
      rw [hsum_e]
      have hTb : (T b : F) ≠ 0 := (T b).ne_zero
      have hsplit : (T b : F) + ∑ x ∈ M', (T x : F) = 0 := by
        simpa [M'] using (Finset.add_sum_erase M (fun x ↦ (T x : F)) hb).trans hsumM
      field_simp [hTb]
      rw [mul_zero]
      exact hsplit
    have hsub_u : ∀ J : Finset (Fin M'.card), J.Nonempty → ∑ r ∈ J, (u r : F) ≠ 0 := by
      intro J hJ hJ0
      let f : Fin M'.card ↪ ι := ⟨fun r ↦ (e r : ι), fun r₁ r₂ h ↦ e.injective (Subtype.ext h)⟩
      let N : Finset ι := J.map f
      have hNsub : N ⊆ M' := by
        intro x hx
        obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx
        exact (e r).2
      have hNssub : N ⊂ M := hNsub.trans_ssubset (Finset.erase_ssubset hb)
      have hNne : N.Nonempty := hJ.map
      have hNsum : ∑ x ∈ N, (T x : F) = 0 := by
        have hmul : (∑ x ∈ N, (T x : F)) / (T b : F) = 0 := by
          rw [Finset.sum_div, Finset.sum_map]
          have heq : ∑ x ∈ J, (T (f x) : F) / (T b : F) = ∑ x ∈ J, (u x : F) :=
            Finset.sum_congr rfl fun x _ ↦ (Units.val_div_eq_div_val (T (e x)) (T b)).symm
          exact heq.trans hJ0
        exact (div_eq_zero_iff.mp hmul).resolve_right (T b).ne_zero
      exact hproper N hNssub hNne hNsum
    have haM' : a ∈ M' := Finset.mem_erase.mpr ⟨hab, ha⟩
    let r₀ : Fin M'.card := e.symm ⟨a, haM'⟩
    have hbm := Divisor.brownawell_masser_isAlgClosed hF S huS hsum_u hsub_u r₀
    have hur₀ : u r₀ = T a / T b := by
      simp [u, r₀]
    rw [hur₀, hcard, ← natCast_brownawellMasserBound] at hbm
    exact_mod_cast hbm

end BrownawellMasser

/-! ### 3. Multiplicatively independent powers (Lemma 6) -/

section QuotOfIndep

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Every discrete valuation order `|P.ord u|` of `u : Fˣ` is bounded above by `globalHeight hF u`.
-/
theorem abs_ord_le_globalHeight (hF : IsFunctionField k F) (u : Fˣ) (P : Place k F) :
    |P.ord (u : F)| ≤ (Divisor.globalHeight hF u : ℤ) := by
  have hz := Divisor.coeff_le_degree hF (Divisor.zeros_nonneg hF u) P
  have hp := Divisor.coeff_le_degree hF (Divisor.poles_nonneg hF u) P
  rw [Divisor.coeff_zeros, ← Divisor.natCast_globalHeight_eq_degree_zeros] at hz
  rw [Divisor.coeff_poles, ← Divisor.natCast_globalHeight_eq_degree_poles] at hp
  rw [abs_le]
  constructor
  · have : -P.ord (u : F) ≤ (Divisor.globalHeight hF u : ℤ) := le_trans le_sup_left hp
    linarith
  · exact le_trans le_sup_left hz

/-- Two units `u, v : Fˣ` that are multiplicatively independent modulo an exact constant field `k`
admit two places `P₁, P₂` whose $2 \times 2$ valuation matrix has nonzero determinant. -/
theorem exists_places_ord_det_ne_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {u v : Fˣ} (hind : IsMulIndepModConstants k F u v) :
    ∃ P₁ P₂ : Place k F,
      P₁.ord (u : F) * P₂.ord (v : F) - P₂.ord (u : F) * P₁.ord (v : F) ≠ 0 := by
  by_contra h
  push Not at h
  have hu_ne : Divisor.globalHeight hF u ≠ 0 := by
    rw [ne_eq, Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF hex]
    exact hind.left_notMem_range
  have hexP₀ : ∃ P₀ : Place k F, P₀.ord (u : F) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpoles : Divisor.poles hF u = 0 := AlgebraicGeometry.WeilDivisor.ext fun P ↦ by
      simp [Divisor.coeff_poles, hall P]
    apply hu_ne
    rw [Divisor.globalHeight_def, hpoles, Divisor.degree_zero]
    rfl
  obtain ⟨P₀, hP₀⟩ := hexP₀
  let r : ℤ := P₀.ord (v : F)
  let s : ℤ := -P₀.ord (u : F)
  have hord_zero : ∀ P : Place k F, P.ord ((u ^ r * v ^ s : Fˣ) : F) = 0 := fun P ↦ by
    rw [Units.val_mul, P.ord_mul (u ^ r).ne_zero (v ^ s).ne_zero, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, P.ord_zpow, P.ord_zpow]
    have hdet := h P₀ P
    dsimp [r, s]
    linarith
  have hpoles_uv : Divisor.poles hF (u ^ r * v ^ s) = 0 :=
    AlgebraicGeometry.WeilDivisor.ext fun P ↦ by
      rw [Divisor.coeff_poles, hord_zero P]
      simp
  have hgh_uv : Divisor.globalHeight hF (u ^ r * v ^ s) = 0 := by
    rw [Divisor.globalHeight_def, hpoles_uv, Divisor.degree_zero]
    rfl
  have hmem := (Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF hex _).mp hgh_uv
  have hrs := (isMulIndepModConstants_iff.mp hind) r s hmem
  have hs0 : -P₀.ord (u : F) = 0 := hrs.2
  exact hP₀ (neg_eq_zero.mp hs0)

/-- Effective upper bound constant $2 \max(\mathcal{H}(u), \mathcal{H}(v)) \cdot L$ for bounding
exponents of multiplicatively independent units with bounded quotient height. -/
def quotOfIndepBound (hF : IsFunctionField k F) (u v : Fˣ) (L : ℕ) : ℕ :=
  2 * max (Divisor.globalHeight hF u) (Divisor.globalHeight hF v) * L

/-- Definitional formula for `quotOfIndepBound`. -/
theorem quotOfIndepBound_def (hF : IsFunctionField k F) (u v : Fˣ) (L : ℕ) :
    quotOfIndepBound hF u v L =
      2 * max (Divisor.globalHeight hF u) (Divisor.globalHeight hF v) * L := by
  rw [quotOfIndepBound]

/-- Effective unit-level bound on exponents of multiplicatively independent powers: if `u, v : Fˣ`
are multiplicatively independent modulo an exact constant field `k` and
`globalHeight hF (u ^ n / v ^ m) ≤ L`, then `max n m ≤ 2 * max (h(u)) (h(v)) * L`. -/
theorem max_le_quotOfIndepBound (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {u v : Fˣ} (hind : IsMulIndepModConstants k F u v) {L n m : ℕ}
    (hH : Divisor.globalHeight hF (u ^ n / v ^ m) ≤ L) :
    max n m ≤ quotOfIndepBound hF u v L := by
  obtain ⟨P₁, P₂, hD⟩ := exists_places_ord_det_ne_zero hF hex hind
  set D : ℤ := P₁.ord (u : F) * P₂.ord (v : F) - P₂.ord (u : F) * P₁.ord (v : F)
  set a₁ : ℤ := P₁.ord ((u ^ n / v ^ m : Fˣ) : F)
  set a₂ : ℤ := P₂.ord ((u ^ n / v ^ m : Fˣ) : F)
  have ha₁_eq : a₁ = (n : ℤ) * P₁.ord (u : F) - (m : ℤ) * P₁.ord (v : F) := by
    simp only [a₁, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    rw [P₁.ord_div (pow_ne_zero n u.ne_zero) (pow_ne_zero m v.ne_zero), P₁.ord_pow, P₁.ord_pow]
  have ha₂_eq : a₂ = (n : ℤ) * P₂.ord (u : F) - (m : ℤ) * P₂.ord (v : F) := by
    simp only [a₂, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    rw [P₂.ord_div (pow_ne_zero n u.ne_zero) (pow_ne_zero m v.ne_zero), P₂.ord_pow, P₂.ord_pow]
  have ha₁_le : |a₁| ≤ (L : ℤ) :=
    (abs_ord_le_globalHeight hF (u ^ n / v ^ m) P₁).trans (by exact_mod_cast hH)
  have ha₂_le : |a₂| ≤ (L : ℤ) :=
    (abs_ord_le_globalHeight hF (u ^ n / v ^ m) P₂).trans (by exact_mod_cast hH)
  have hP₁u := abs_ord_le_globalHeight hF u P₁
  have hP₂u := abs_ord_le_globalHeight hF u P₂
  have hP₁v := abs_ord_le_globalHeight hF v P₁
  have hP₂v := abs_ord_le_globalHeight hF v P₂
  have hD_ge : (1 : ℤ) ≤ |D| := Int.one_le_abs hD
  have hDn : D * (n : ℤ) = P₂.ord (v : F) * a₁ - P₁.ord (v : F) * a₂ := by
    rw [ha₁_eq, ha₂_eq]; dsimp [D]; ring
  have hDm : D * (m : ℤ) = P₂.ord (u : F) * a₁ - P₁.ord (u : F) * a₂ := by
    rw [ha₁_eq, ha₂_eq]; dsimp [D]; ring
  have hn_le : (n : ℤ) ≤ 2 * (Divisor.globalHeight hF v : ℤ) * (L : ℤ) := by
    calc (n : ℤ) = 1 * (n : ℤ) := (one_mul _).symm
      _ ≤ |D| * (n : ℤ) := mul_le_mul_of_nonneg_right hD_ge (Nat.cast_nonneg n)
      _ = |D * (n : ℤ)| := by rw [abs_mul, Nat.abs_cast]
      _ = |P₂.ord (v : F) * a₁ - P₁.ord (v : F) * a₂| := by rw [hDn]
      _ ≤ |P₂.ord (v : F) * a₁| + |P₁.ord (v : F) * a₂| := abs_sub _ _
      _ = |P₂.ord (v : F)| * |a₁| + |P₁.ord (v : F)| * |a₂| := by rw [abs_mul, abs_mul]
      _ ≤ (Divisor.globalHeight hF v : ℤ) * (L : ℤ) +
            (Divisor.globalHeight hF v : ℤ) * (L : ℤ) := by
          gcongr
      _ = 2 * (Divisor.globalHeight hF v : ℤ) * (L : ℤ) := by ring
  have hm_le : (m : ℤ) ≤ 2 * (Divisor.globalHeight hF u : ℤ) * (L : ℤ) := by
    calc (m : ℤ) = 1 * (m : ℤ) := (one_mul _).symm
      _ ≤ |D| * (m : ℤ) := mul_le_mul_of_nonneg_right hD_ge (Nat.cast_nonneg m)
      _ = |D * (m : ℤ)| := by rw [abs_mul, Nat.abs_cast]
      _ = |P₂.ord (u : F) * a₁ - P₁.ord (u : F) * a₂| := by rw [hDm]
      _ ≤ |P₂.ord (u : F) * a₁| + |P₁.ord (u : F) * a₂| := abs_sub _ _
      _ = |P₂.ord (u : F)| * |a₁| + |P₁.ord (u : F)| * |a₂| := by rw [abs_mul, abs_mul]
      _ ≤ (Divisor.globalHeight hF u : ℤ) * (L : ℤ) +
            (Divisor.globalHeight hF u : ℤ) * (L : ℤ) := by
          gcongr
      _ = 2 * (Divisor.globalHeight hF u : ℤ) * (L : ℤ) := by ring
  have hn_nat : n ≤ 2 * Divisor.globalHeight hF v * L := by exact_mod_cast hn_le
  have hm_nat : m ≤ 2 * Divisor.globalHeight hF u * L := by exact_mod_cast hm_le
  rw [quotOfIndepBound_def]
  exact max_le
    (hn_nat.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 (le_max_right _ _))))
    (hm_nat.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 (le_max_left _ _))))

/-- Existential bound on exponents of multiplicatively independent powers: for multiplicatively
independent $\gamma, \delta \in F \setminus k$ over an algebraically closed constant field `k` and
any $L \in \mathbb{N}$, there exists an effectively computable constant `C` (given explicitly by
`quotOfIndepBound`) such that $\mathcal{H}(\gamma^n / \delta^m) \le L$ implies $\max(n, m) \le C$.
-/
theorem exists_bound_of_mulIndep_height_div_le [IsAlgClosed k] (hF : IsFunctionField k F)
    {γ δ : F} (hγ : γ ∉ Set.range (algebraMap k F)) (hδ : δ ∉ Set.range (algebraMap k F))
    (hind : AreMulIndepModConstants k γ δ) (L : ℕ) :
    ∃ C : ℕ, ∀ n m : ℕ,
      Divisor.extGlobalHeight hF (γ ^ n / δ ^ m) ≤ (L : WithTop ℕ) → max n m ≤ C := by
  have hγ0 : γ ≠ 0 := fun h ↦ hγ ⟨0, by simp [h]⟩
  have hδ0 : δ ≠ 0 := fun h ↦ hδ ⟨0, by simp [h]⟩
  let u : Fˣ := Units.mk0 γ hγ0
  let v : Fˣ := Units.mk0 δ hδ0
  have hind' : IsMulIndepModConstants k F u v := by
    rw [← areMulIndepModConstants_coe_units]
    simpa [u, v] using hind
  refine ⟨quotOfIndepBound hF u v L, fun n m hH ↦ ?_⟩
  have hval : ((u ^ n / v ^ m : Fˣ) : F) = γ ^ n / δ ^ m := by
    simp [u, v]
  rw [← hval, Divisor.extGlobalHeight_coe_units] at hH
  have hH_nat : Divisor.globalHeight hF (u ^ n / v ^ m) ≤ L := by exact_mod_cast hH
  exact max_le_quotOfIndepBound hF
    (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)) hind' hH_nat

end QuotOfIndep

end Papers.arxiv_2111_05085
