module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.FormalTransseries

/-!
# Formal Linearization of Hyperbolic Complex Dulac Series

Unconditional proof of Lemma 4.2 (`lem:formal dulac linearization`) of *Linearization of complex
hyperbolic Dulac germs* (`arXiv:2109.00284`) under standard Lean axioms, constructing the unique
formal parabolic Dulac linearization $\widehat{\varphi}$ of any hyperbolic complex Dulac series
and proving preservation of real coefficients.

## Source correspondence

* Section 4.1 (`main.tex`, lines 1051–1170).
-/

public section

noncomputable section

open Complex Finset HahnSeries PowerSeries
open scoped Pointwise

namespace Papers.arxiv_2109_00284

/-! ### 4. Lemma 4.2: Formal Dulac Linearization -/

private def solvePolyShiftAux (lam β : ℂ) : ℕ → Polynomial ℂ → Polynomial ℂ
  | 0, R => Polynomial.C (R.coeff 0 / (1 - lam))
  | n + 1, R =>
    let T := Polynomial.C (R.coeff (n + 1) / (1 - lam)) * Polynomial.X ^ (n + 1)
    T + solvePolyShiftAux lam β n (R - (T - lam • T.comp (Polynomial.X + Polynomial.C β)))

/-- Unique polynomial solution $Q \in \mathbb{C}[\zeta]$ to
$Q(\zeta) - \lambda Q(\zeta + \beta) = R(\zeta)$ when $\lambda \ne 1$. -/
def solvePolyShift (lam β : ℂ) (R : Polynomial ℂ) : Polynomial ℂ :=
  solvePolyShiftAux lam β R.natDegree R

private lemma coeff_C_mul_X_pow_comp (c β : ℂ) (m k : ℕ) :
    ((Polynomial.C c * Polynomial.X ^ m).comp (Polynomial.X + Polynomial.C β)).coeff k =
      c * (β ^ (m - k) * ↑(m.choose k)) := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]

private lemma solvePolyShiftAux_spec {lam : ℂ} (hlam : lam ≠ 1) (β : ℂ) :
    ∀ (n : ℕ) (R : Polynomial ℂ), (∀ k, n < k → R.coeff k = 0) →
      solvePolyShiftAux lam β n R -
        lam • (solvePolyShiftAux lam β n R).comp (Polynomial.X + Polynomial.C β) = R
  | 0, R, hR => by
    have h1l : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
    ext k; cases k with
    | zero =>
      simp only [solvePolyShiftAux, Polynomial.coeff_sub, Polynomial.smul_eq_C_mul,
        Polynomial.coeff_C_mul, Polynomial.C_comp, Polynomial.coeff_C, ↓reduceIte]
      rw [← one_sub_mul, mul_div_cancel₀ _ h1l]
    | succ k =>
      simp only [solvePolyShiftAux, Polynomial.coeff_sub, Polynomial.smul_eq_C_mul,
        Polynomial.coeff_C_mul, Polynomial.C_comp, Polynomial.coeff_C, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, mul_zero, sub_self, hR (k + 1) (Nat.succ_pos k)]
  | n + 1, R, hR => by
    have h1l : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
    let T := Polynomial.C (R.coeff (n + 1) / (1 - lam)) * Polynomial.X ^ (n + 1)
    let R' := R - (T - lam • T.comp (Polynomial.X + Polynomial.C β))
    have hR' : ∀ k, n < k → R'.coeff k = 0 := fun k hk ↦ by
      simp only [R', Polynomial.coeff_sub, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
      simp only [T, Polynomial.coeff_C_mul_X_pow, coeff_C_mul_X_pow_comp]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · simp only [↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
        rw [← one_sub_mul, mul_div_cancel₀ _ h1l, sub_self]
      · simp only [hlt.ne', ↓reduceIte, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero,
          sub_zero, hR k hlt]
    have ih := solvePolyShiftAux_spec hlam β n R' hR'
    change T + solvePolyShiftAux lam β n R' -
      lam • (T + solvePolyShiftAux lam β n R').comp (Polynomial.X + Polynomial.C β) = R
    rw [Polynomial.add_comp, smul_add, show T + solvePolyShiftAux lam β n R' -
      (lam • T.comp (Polynomial.X + Polynomial.C β) +
        lam • (solvePolyShiftAux lam β n R').comp (Polynomial.X + Polynomial.C β)) =
      (T - lam • T.comp (Polynomial.X + Polynomial.C β)) +
        (solvePolyShiftAux lam β n R' -
          lam • (solvePolyShiftAux lam β n R').comp (Polynomial.X + Polynomial.C β)) by abel, ih]
    simp [R']

theorem solvePolyShift_spec {lam : ℂ} (hlam : lam ≠ 1) (β : ℂ) (R : Polynomial ℂ) :
    solvePolyShift lam β R -
      lam • (solvePolyShift lam β R).comp (Polynomial.X + Polynomial.C β) = R :=
  solvePolyShiftAux_spec hlam β R.natDegree R fun _ hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt hk

private lemma coeff_comp_X_add_C_natDegree (D : Polynomial ℂ) (β : ℂ) :
    (D.comp (Polynomial.X + Polynomial.C β)).coeff D.natDegree = D.coeff D.natDegree := by
  have hc : D.comp (Polynomial.X + Polynomial.C β) = ∑ i ∈ Finset.range (D.natDegree + 1),
      (Polynomial.C (D.coeff i) * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C β) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow D]
    exact map_sum (Polynomial.compRingHom (Polynomial.X + Polynomial.C β)) _ _
  rw [hc, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow_comp]
  rw [Finset.sum_eq_single D.natDegree (fun i hi hne ↦ by
    simp [Nat.choose_eq_zero_of_lt
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne)])
    (fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hn)]
  simp

theorem eq_solvePolyShift_of_sub_smul_comp {lam : ℂ} (hlam : lam ≠ 1) (β : ℂ)
    {Q R : Polynomial ℂ} (hQ : Q - lam • Q.comp (Polynomial.X + Polynomial.C β) = R) :
    Q = solvePolyShift lam β R := by
  let D := Q - solvePolyShift lam β R
  have hD : D - lam • D.comp (Polynomial.X + Polynomial.C β) = 0 := by
    simp only [D, Polynomial.sub_comp, smul_sub]
    rw [show Q - solvePolyShift lam β R - (lam • Q.comp (Polynomial.X + Polynomial.C β) -
        lam • (solvePolyShift lam β R).comp (Polynomial.X + Polynomial.C β)) =
      (Q - lam • Q.comp (Polynomial.X + Polynomial.C β)) -
        (solvePolyShift lam β R -
          lam • (solvePolyShift lam β R).comp (Polynomial.X + Polynomial.C β)) by abel,
      hQ, solvePolyShift_spec hlam β R, sub_self]
  have hlead : (1 - lam) * D.coeff D.natDegree = 0 := by
    have := congrArg (fun P : Polynomial ℂ ↦ P.coeff D.natDegree) hD
    simp only [Polynomial.coeff_sub, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      coeff_comp_X_add_C_natDegree, Polynomial.coeff_zero] at this; linear_combination this
  exact sub_eq_zero.mp (by_contra fun hne ↦ D.leadingCoeff_ne_zero.mpr hne
    ((mul_eq_zero.mp hlead).resolve_left (sub_ne_zero.mpr hlam.symm)))

private lemma im_pow_zero {z : ℂ} (hz : z.im = 0) (n : ℕ) : (z ^ n).im = 0 := by
  induction n with | zero => simp | succ n ih => simp [pow_succ, ih, hz]

private lemma solvePolyShiftAux_real {lam β : ℂ} (hlam : lam.im = 0) (hβ : β.im = 0) :
    ∀ (n : ℕ) (R : Polynomial ℂ), (∀ k, (R.coeff k).im = 0) →
      ∀ k, ((solvePolyShiftAux lam β n R).coeff k).im = 0
  | 0, R, hR, 0 => by simp [solvePolyShiftAux, Complex.div_im, hR 0, hlam]
  | 0, _, _, _ + 1 => by simp [solvePolyShiftAux]
  | n + 1, R, hR, k => by
    have hc : (R.coeff (n + 1) / (1 - lam)).im = 0 := by simp [Complex.div_im, hR (n + 1), hlam]
    let T := Polynomial.C (R.coeff (n + 1) / (1 - lam)) * Polynomial.X ^ (n + 1)
    have hT : ∀ j, (T.coeff j).im = 0 := fun j ↦ by
      simp only [T, Polynomial.coeff_C_mul_X_pow]; split_ifs <;> simp [hc]
    have hTc : ∀ j, ((T.comp (Polynomial.X + Polynomial.C β)).coeff j).im = 0 := fun j ↦ by
      rw [coeff_C_mul_X_pow_comp]; simp [Complex.mul_im, hc, im_pow_zero hβ]
    have hR' : ∀ j, ((R - (T - lam • T.comp (Polynomial.X + Polynomial.C β))).coeff j).im = 0 :=
      fun j ↦ by simp [hR j, hT j, hTc j, hlam]
    have ih := solvePolyShiftAux_real hlam hβ n _ hR' k
    dsimp only [solvePolyShiftAux]; rw [Polynomial.coeff_add, Complex.add_im, hT k, ih, zero_add]

theorem solvePolyShift_real {lam β : ℂ} (hlam : lam.im = 0) (hβ : β.im = 0) {R : Polynomial ℂ}
    (hR : ∀ k, (R.coeff k).im = 0) (k : ℕ) : ((solvePolyShift lam β R).coeff k).im = 0 :=
  solvePolyShiftAux_real hlam hβ R.natDegree R hR k

private def gensFinset (s : ComplexDulacSeries) : Finset ℝ := Classical.choose s.exists_finset_gens
private lemma gensFinset_pos (s : ComplexDulacSeries) : ∀ g ∈ gensFinset s, 0 < g :=
  (Classical.choose_spec s.exists_finset_gens).1
private lemma mem_closure_gensFinset (s : ComplexDulacSeries) {α : ℝ} (hα : s.polyCoeff α ≠ 0) :
    α ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ) :=
  (Classical.choose_spec s.exists_finset_gens).2 α hα

private def gMin (s : ComplexDulacSeries) : ℝ :=
  if h : (gensFinset s).Nonempty then (gensFinset s).inf' h id else 1

private lemma gMin_pos (s : ComplexDulacSeries) : 0 < gMin s := by
  dsimp [gMin]; split_ifs with h
  · rcases Finset.exists_mem_eq_inf' h id with ⟨g, hg, heq⟩; exact heq ▸ gensFinset_pos s g hg
  · exact one_pos

private lemma gMin_le_of_mem_closure (s : ComplexDulacSeries) {γ : ℝ}
    (hγ : γ ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ)) : gMin s ≤ γ := by
  induction hγ using AddSubsemigroup.closure_induction with
  | mem x hx =>
    dsimp [gMin]; split_ifs with h
    · exact Finset.inf'_le id hx
    · exact absurd ⟨x, hx⟩ h
  | add _ _ _ _ hx hy => exact le_add_of_le_of_nonneg hx ((gMin_pos s).le.trans hy)

private def semigroupLevel (s : ComplexDulacSeries) (γ : ℝ) : ℕ := Nat.floor (γ / gMin s)

private lemma semigroupLevel_lt_add (s : ComplexDulacSeries) {γ α : ℝ} (hγ : 0 ≤ γ)
    (hα : α ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ)) :
    semigroupLevel s γ < semigroupLevel s (γ + α) := by
  have hm := gMin_pos s
  have hle : γ / gMin s + 1 ≤ (γ + α) / gMin s := by
    rw [add_div]; linarith [(one_le_div hm).mpr (gMin_le_of_mem_closure s hα)]
  have hm2 := Nat.floor_mono hle
  rwa [Nat.floor_add_one (div_nonneg hγ hm.le)] at hm2

private def levelFinset (s : ComplexDulacSeries) (n : ℕ) : Finset ℝ := by
  classical
  exact ((ComplexDulacSeries.finite_closure_le (gensFinset_pos s) (n * gMin s)).toFinset).filter
    (fun δ ↦ semigroupLevel s δ < n)

private lemma mem_levelFinset_iff {s : ComplexDulacSeries} {n : ℕ} {δ : ℝ} :
    δ ∈ levelFinset s n ↔
      δ ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ) ∧ semigroupLevel s δ < n := by
  classical
  dsimp [levelFinset]; rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hG, hlt⟩ ↦
    ⟨⟨hG, ((div_lt_iff₀ (gMin_pos s)).mp (Nat.lt_of_floor_lt hlt)).le⟩, hlt⟩⟩

private def linTailSum (P : ℝ → Polynomial ℂ) (S : Finset ℝ) : LogTransseries := by
  classical
  exact ∑ δ ∈ S, if 0 ≤ δ then zMonomial δ.toNNReal * Polynomial.aeval zetaMonomial (P δ) else 0

private lemma linTailSum_congr {P Q : ℝ → Polynomial ℂ} {S : Finset ℝ}
    (h : ∀ δ ∈ S, P δ = Q δ) : linTailSum P S = linTailSum Q S := by
  classical refine Finset.sum_congr rfl fun δ hδ ↦ ?_; split_ifs <;> simp [h δ hδ]

private lemma hasPolyBlocks_linTailSum (P : ℝ → Polynomial ℂ) (S : Finset ℝ) :
    HasPolyBlocks (linTailSum P S) := by
  classical induction S using Finset.induction_on with
  | empty => simp [linTailSum, hasPolyBlocks_zero]
  | @insert δ S hδ ih =>
    dsimp only [linTailSum]; rw [Finset.sum_insert hδ]; refine hasPolyBlocks_add ?_ ih
    split_ifs
    · exact hasPolyBlocks_mul (hasPolyBlocks_zMonomial _) (hasPolyBlocks_aeval_zetaMonomial _)
    · exact hasPolyBlocks_zero

private lemma blockPoly_linTailSum (P : ℝ → Polynomial ℂ) (S : Finset ℝ) (α : NNReal) :
    blockPoly (linTailSum P S) α = if (α : ℝ) ∈ S then P α else 0 := by
  classical rw [linTailSum, blockPoly_sum]
  by_cases hα : (α : ℝ) ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα h), Finset.sum_eq_single (α : ℝ)]
    · split_ifs with h0
      · simp [Real.toNNReal_coe]
      · exact absurd α.2 h0
    · intro δ _ hne; split_ifs with h0
      · rw [blockPoly_zMonomial_mul_aeval, ite_eq_right_iff.mpr fun h ↦ False.elim (hne
          (by simpa [Real.coe_toNNReal δ h0] using (congrArg NNReal.toReal h).symm))]
      · ext d; simp
    · exact fun h ↦ absurd hα h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα), Finset.sum_eq_zero]; intro δ hδ
    split_ifs with h0
    · rw [blockPoly_zMonomial_mul_aeval, ite_eq_right_iff.mpr fun h ↦
        False.elim (hα (((congrArg NNReal.toReal h).trans (Real.coe_toNNReal δ h0)) ▸ hδ))]
    · ext d; simp

private def linPolyAux (s : ComplexDulacSeries) : ℕ → ℝ → Polynomial ℂ
  | 0, _ => 0
  | n + 1, γ => by
    classical
    exact if semigroupLevel s γ = n ∧ γ ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ) then
      solvePolyShift (Complex.exp (-(γ : ℂ) * s.constCoeff)) s.constCoeff
        (blockPoly (expTail s.toLogTransseries +
          compExp (linTailSum (linPolyAux s n) (levelFinset s n)) s.toLogTransseries)
          γ.toNNReal)
    else linPolyAux s n γ

private lemma linPolyAux_eq_zero_of_le (s : ComplexDulacSeries) {γ : ℝ} :
    ∀ n : ℕ, (n ≤ semigroupLevel s γ ∨ γ ∉ AddSubsemigroup.closure (gensFinset s : Set ℝ)) →
      linPolyAux s n γ = 0
  | 0, _ => rfl
  | n + 1, h => by
    classical conv_lhs => dsimp [linPolyAux]
    split_ifs with hc
    · exact False.elim (h.elim (fun hle ↦ by omega) (fun hn ↦ hn hc.2))
    · exact linPolyAux_eq_zero_of_le s n (h.imp Nat.le_of_succ_le id)

private lemma linPolyAux_eq_of_lt (s : ComplexDulacSeries) {γ : ℝ} :
    ∀ n : ℕ, semigroupLevel s γ < n →
      linPolyAux s n γ = linPolyAux s (semigroupLevel s γ + 1) γ
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    classical rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
    · conv_lhs => dsimp [linPolyAux]
      split_ifs with hc
      · exact absurd hc.1 hlt.ne
      · exact linPolyAux_eq_of_lt s n hlt
    · rw [heq]

/-- The formal parabolic Dulac linearization $\widehat{\varphi} = \zeta +
\sum_{\gamma} Q_\gamma(\zeta) \exp(-\gamma\zeta)$ of a hyperbolic Dulac series `s`. -/
def formalDulacLinearization (s : ComplexDulacSeries) (_hs : s.IsHyperbolicPos) :
    ComplexDulacSeries where
  linCoeff := 1
  linCoeff_pos := one_pos
  constCoeff := 0
  polyCoeff γ := linPolyAux s (semigroupLevel s γ + 1) γ
  exists_finset_gens := ⟨gensFinset s, gensFinset_pos s, fun γ hγ ↦ by
    by_contra hnotin; exact hγ (linPolyAux_eq_zero_of_le s _ (Or.inr hnotin))⟩

@[simp] theorem formalDulacLinearization_linCoeff (s : ComplexDulacSeries)
    (hs : s.IsHyperbolicPos) : (formalDulacLinearization s hs).linCoeff = 1 := by
  unfold formalDulacLinearization; rfl
@[simp] theorem formalDulacLinearization_constCoeff (s : ComplexDulacSeries)
    (hs : s.IsHyperbolicPos) : (formalDulacLinearization s hs).constCoeff = 0 := by
  unfold formalDulacLinearization; rfl
theorem formalDulacLinearization_isParabolic (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos) :
    (formalDulacLinearization s hs).IsParabolic :=
  ComplexDulacSeries.isParabolic_iff.mpr ⟨formalDulacLinearization_linCoeff s hs,
    formalDulacLinearization_constCoeff s hs⟩
private lemma formalDulacLinearization_polyCoeff (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos)
    (γ : ℝ) : (formalDulacLinearization s hs).polyCoeff γ =
      linPolyAux s (semigroupLevel s γ + 1) γ := by unfold formalDulacLinearization; rfl

private def SupportInG (s : ComplexDulacSeries) (x : LogTransseries) : Prop :=
  ∀ idx ∈ x.support, ((ofLex idx).1 : ℝ) ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ)
private def SupportInG0 (s : ComplexDulacSeries) (x : LogTransseries) : Prop :=
  ∀ idx ∈ x.support, ((ofLex idx).1 : ℝ) ∈ AddSubmonoid.closure (gensFinset s : Set ℝ)

private lemma mem_G_or_zero_of_G0 {S : Set ℝ} {x : ℝ} (hx : x ∈ AddSubmonoid.closure S) :
    x = 0 ∨ x ∈ AddSubsemigroup.closure S := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact Or.inr (AddSubsemigroup.subset_closure hy)
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl (zero_add 0)
    · exact Or.inr (by simpa using hy)
    · exact Or.inr (by simpa using hx)
    · exact Or.inr (AddSubsemigroup.add_mem _ hx hy)

private lemma add_mem_G_of_G0 {S : Set ℝ} {a b : ℝ} (ha : a ∈ AddSubsemigroup.closure S)
    (hb : b ∈ AddSubmonoid.closure S) : a + b ∈ AddSubsemigroup.closure S :=
  (mem_G_or_zero_of_G0 hb).elim (fun h ↦ by simpa [h] using ha) (AddSubsemigroup.add_mem _ ha)

private lemma mem_G0_of_G {S : Set ℝ} {x : ℝ} (hx : x ∈ AddSubsemigroup.closure S) :
    x ∈ AddSubmonoid.closure S := by
  induction hx using AddSubsemigroup.closure_induction with
  | mem y hy => exact AddSubmonoid.subset_closure hy
  | add _ _ _ _ hx hy => exact AddSubmonoid.add_mem _ hx hy

private lemma supportInG_add {s : ComplexDulacSeries} {x y : LogTransseries}
    (hx : SupportInG s x) (hy : SupportInG s y) : SupportInG s (x + y) := fun idx h ↦
  (HahnSeries.support_add_subset _ _ h).elim (hx idx) (hy idx)
private lemma supportInG_smul {s : ComplexDulacSeries} (c : ℂ) {x : LogTransseries}
    (hx : SupportInG s x) : SupportInG s (c • x) := fun idx h ↦
  hx idx (HahnSeries.support_smul_subset _ _ h)
private lemma supportInG_mul_G0 {s : ComplexDulacSeries} {x y : LogTransseries}
    (hx : SupportInG s x) (hy : SupportInG0 s y) : SupportInG s (x * y) := by
  intro idx h; obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset h
  exact add_mem_G_of_G0 (hx a ha) (hy b hb)
private lemma supportInG0_mul {s : ComplexDulacSeries} {x y : LogTransseries}
    (hx : SupportInG0 s x) (hy : SupportInG0 s y) : SupportInG0 s (x * y) := by
  intro idx h; obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset h
  exact AddSubmonoid.add_mem _ (hx a ha) (hy b hb)
private lemma supportInG0_pow {s : ComplexDulacSeries} {x : LogTransseries}
    (hx : SupportInG0 s x) (n : ℕ) : SupportInG0 s (x ^ n) := by
  induction n with
  | zero =>
    intro idx h; rw [pow_zero] at h; rw [HahnSeries.eq_of_mem_support_single h]; simp
  | succ n ih => rw [pow_succ]; exact supportInG0_mul ih hx
private lemma supportInG_pow_succ {s : ComplexDulacSeries} {x : LogTransseries}
    (hx : SupportInG s x) (n : ℕ) : SupportInG s (x ^ (n + 1)) := by
  induction n with | zero => simpa using hx | succ n ih =>
  rw [pow_succ]; exact supportInG_mul_G0 ih (fun idx h ↦ mem_G0_of_G (hx idx h))

private lemma supportInG_heval_sub_C {s : ComplexDulacSeries} {x : LogTransseries}
    (hxpos : 0 < x.orderTop) (hx : SupportInG s x) (p : PowerSeries ℂ) :
    SupportInG s (PowerSeries.heval x p - HahnSeries.C p.constantCoeff) := by
  intro idx hidx; rw [HahnSeries.mem_support, HahnSeries.coeff_sub] at hidx
  have hne0 : idx ≠ 0 := fun h0 ↦ hidx (by
    subst h0
    rw [PowerSeries.coeff_heval_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self])
  have hc : (PowerSeries.heval x p).coeff idx ≠ 0 := by
    simpa [HahnSeries.C_apply, HahnSeries.coeff_single, hne0] using hidx
  rw [PowerSeries.coeff_heval] at hc; by_contra hnotin; apply hc
  rw [finsum_eq_zero_of_forall_eq_zero]; intro n
  simp only [SummableFamily.coeff_apply, SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul,
    smul_eq_mul, SummableFamily.powers_of_orderTop_pos hxpos]
  cases n with
  | zero => simp [hne0]
  | succ n =>
    rw [show (x ^ (n + 1)).coeff idx = 0 by
      by_contra hpow; exact hnotin (supportInG_pow_succ hx n idx hpow), mul_zero]

private lemma supportInG_aeval_sub {s : ComplexDulacSeries} {f₀ ε : LogTransseries}
    (hf₀ : SupportInG0 s f₀) (hε : SupportInG s ε) (P : Polynomial ℂ) :
    SupportInG s (Polynomial.aeval (f₀ + ε) P - Polynomial.aeval f₀ P) := by
  have hf : SupportInG0 s (f₀ + ε) := fun idx h ↦
    (HahnSeries.support_add_subset _ _ h).elim (hf₀ idx) (fun h' ↦ mem_G0_of_G (hε idx h'))
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, map_add, show (Polynomial.aeval (f₀ + ε) P + Polynomial.aeval (f₀ + ε) Q) -
      (Polynomial.aeval f₀ P + Polynomial.aeval f₀ Q) =
      (Polynomial.aeval (f₀ + ε) P - Polynomial.aeval f₀ P) +
      (Polynomial.aeval (f₀ + ε) Q - Polynomial.aeval f₀ Q) by abel]
    exact supportInG_add ihP ihQ
  | monomial d c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, HahnSeries.algebraMap_apply]
    rw [← mul_sub, HahnSeries.C_mul_eq_smul]
    refine supportInG_smul _ ?_
    induction d with | zero => intro idx h; simp at h | succ d ihd =>
    rw [pow_succ', pow_succ', show (f₀ + ε) * (f₀ + ε) ^ d - f₀ * f₀ ^ d =
      (f₀ + ε) * ((f₀ + ε) ^ d - f₀ ^ d) + ε * f₀ ^ d by ring]
    exact supportInG_add (by rw [mul_comm]; exact supportInG_mul_G0 ihd hf)
      (supportInG_mul_G0 hε (supportInG0_pow hf₀ d))

private lemma supportInG0_aeval {s : ComplexDulacSeries} {x : LogTransseries}
    (hx : SupportInG0 s x) (P : Polynomial ℂ) : SupportInG0 s (Polynomial.aeval x P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add]; exact fun i hi ↦ (HahnSeries.support_add_subset _ _ hi).elim (ihP i) (ihQ i)
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, HahnSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
    exact fun i hi ↦ supportInG0_pow hx d i (HahnSeries.support_smul_subset _ _ hi)

private lemma expShift_toLogTransseries (s : ComplexDulacSeries) :
    expShift s.toLogTransseries = s.constCoeff := by
  rw [expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
    ComplexDulacSeries.coeff_toLogTransseries]; simp

private lemma orderTop_expTail_toLog (s : ComplexDulacSeries) (hs : s.linCoeff = 1) :
    0 < (expTail s.toLogTransseries).orderTop := by
  rw [expTail_def, expShift_toLogTransseries]; exact orderTop_toLogTransseries_sub_pos hs

private lemma exp_neg_mul_ne_one {ν : ℝ} (hν : 0 < ν) {β : ℂ} (hβ : 0 < β.re) :
    Complex.exp (-(ν : ℂ) * β) ≠ 1 := fun h1 ↦ by
  have hnorm := congrArg norm h1; rw [Complex.norm_exp, norm_one] at hnorm
  have hre := Real.exp_injective (hnorm.trans Real.exp_zero.symm)
  simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, zero_mul, sub_zero] at hre
  linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hν) hβ]

private lemma supportInG_expTail (s : ComplexDulacSeries) (hs : s.linCoeff = 1) :
    SupportInG s (expTail s.toLogTransseries) := by
  intro idx h; rw [HahnSeries.mem_support, expTail_def, expShift_toLogTransseries,
    show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
    HahnSeries.coeff_sub, HahnSeries.coeff_sub, ComplexDulacSeries.coeff_toLogTransseries,
    zetaMonomial_coeff, HahnSeries.C_apply, HahnSeries.coeff_single] at h
  by_cases hα : (ofLex idx).1 = 0
  · simp only [hα, ↓reduceIte, hs, Complex.ofReal_one] at h; split_ifs at h <;> simp_all
  · have hne : toLex ((ofLex idx).1, (ofLex idx).2) ≠ toLex ((0 : NNReal), (-1 : ℤ)) := fun hc ↦
      hα (congrArg (fun x : LogExpIdx ↦ (ofLex x).1) hc)
    have hne0 : toLex ((ofLex idx).1, (ofLex idx).2) ≠ 0 := fun hc ↦
      hα (by simpa [ofLex_zero] using congrArg (fun x : LogExpIdx ↦ (ofLex x).1) hc)
    simp only [hα, hne, hne0, ↓reduceIte, sub_zero] at h
    split_ifs at h with hk
    · exact mem_closure_gensFinset s (fun hP ↦ h (by rw [hP, Polynomial.coeff_zero]))
    · exact absurd rfl h

private lemma evalExpTerm_closure_G0 (s : ComplexDulacSeries) (hs : s.linCoeff = 1)
    {b : LogExpIdx}
    (hb : b ∈ AddSubmonoid.closure ((expTail s.toLogTransseries).support ∪
      (logRecipTail s.toLogTransseries).support)) :
    ((ofLex b).1 : ℝ) ∈ AddSubmonoid.closure (gensFinset s : Set ℝ) := by
  induction hb using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx1 | hx2
    · exact mem_G0_of_G (supportInG_expTail s hs x hx1)
    · rw [logRecipTail_def] at hx2
      obtain ⟨a, ha, c, hc, rfl⟩ := HahnSeries.support_mul_subset hx2
      rw [ellMonomial_def] at ha; rw [HahnSeries.eq_of_mem_support_single ha]
      change (0 : ℝ) + ((ofLex c).1 : ℝ) ∈ _; rw [zero_add]
      rcases HahnSeries.support_add_subset _ _ hc with hC | hε
      · rw [HahnSeries.C_apply] at hC; rw [HahnSeries.eq_of_mem_support_single hC]; simp
      · exact mem_G0_of_G (supportInG_expTail s hs c hε)
  | zero => simp
  | add _ _ _ _ hx hy => exact AddSubmonoid.add_mem _ hx hy

private lemma supportInG_compExp (s : ComplexDulacSeries) (hs : s.linCoeff = 1)
    {φ : LogTransseries} (hφ : SupportInG s φ) :
    SupportInG s (compExp φ s.toLogTransseries) := by
  have hf_pos := orderTop_expTail_toLog s hs
  intro idx hidx; rw [HahnSeries.mem_support, coeff_compExp hf_pos] at hidx
  have hex : ∃ i, φ.coeff i * (evalExpTerm s.toLogTransseries i).coeff idx ≠ 0 := by
    by_contra hall; push Not at hall; exact hidx (finsum_eq_zero_of_forall_eq_zero hall)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨b, hb, rfl⟩ := evalExpTerm_support_subset hf_pos i
    (Function.mem_support.mpr (right_ne_zero_of_mul hi))
  exact add_mem_G_of_G0 (hφ i (Function.mem_support.mpr (left_ne_zero_of_mul hi)))
    (evalExpTerm_closure_G0 s hs hb)

private lemma blockPoly_compExp_single_at_level (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos)
    {δ : ℝ} (hδG : δ ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ)) (P : Polynomial ℂ)
    {α : NNReal} (hlev : semigroupLevel s δ = semigroupLevel s (α : ℝ)) :
    blockPoly (compExp (zMonomial δ.toNNReal * Polynomial.aeval zetaMonomial P)
      s.toLogTransseries) α = if (α : ℝ) = δ then
        Complex.exp (-(δ : ℂ) * s.constCoeff) • P.comp (Polynomial.X + Polynomial.C s.constCoeff)
      else 0 := by
  let f := s.toLogTransseries; have hs1 := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  have hf_pos := orderTop_expTail_toLog s hs1
  have hδ0 : 0 ≤ δ := (gMin_pos s).le.trans (gMin_le_of_mem_closure s hδG)
  let f₀ := zetaMonomial + HahnSeries.C s.constCoeff
  have hf_eq : f = f₀ + expTail f := by
    rw [expTail_def, expShift_toLogTransseries]; dsimp only [f₀]; abel
  have haev0 : Polynomial.aeval f₀ P =
      Polynomial.aeval zetaMonomial (P.comp (Polynomial.X + Polynomial.C s.constCoeff)) := by
    rw [Polynomial.aeval_comp]; congr 1
    simp [f₀, map_add, Polynomial.aeval_X, Polynomial.aeval_C, HahnSeries.algebraMap_apply]
  let rem := (PowerSeries.heval (-(δ : ℂ) • expTail f) (PowerSeries.exp ℂ) - 1) *
    Polynomial.aeval f P + (Polynomial.aeval f P - Polynomial.aeval f₀ P)
  have hsplit : compExp (zMonomial δ.toNNReal * Polynomial.aeval zetaMonomial P) f =
      Complex.exp (-(δ : ℂ) * s.constCoeff) • (zMonomial δ.toNNReal * Polynomial.aeval f₀ P) +
      Complex.exp (-(δ : ℂ) * s.constCoeff) • (zMonomial δ.toNNReal * rem) := by
    have h_eq : zMonomial δ.toNNReal *
          PowerSeries.heval (-(δ : ℂ) • expTail f) (PowerSeries.exp ℂ) * Polynomial.aeval f P =
        zMonomial δ.toNNReal * Polynomial.aeval f₀ P + zMonomial δ.toNNReal * rem := by
      simp only [rem]; ring
    dsimp only [f] at h_eq
    rw [compExp_zMonomial_mul_aeval δ.toNNReal P hf_pos, expShift_toLogTransseries,
      Real.coe_toNNReal δ hδ0, h_eq, smul_add]
  have hf₀_mon : SupportInG0 s f₀ := fun idx h ↦ by
    rcases HahnSeries.support_add_subset _ _ h with hz | hc
    · rw [zetaMonomial_def] at hz; rw [HahnSeries.eq_of_mem_support_single hz]; simp
    · rw [HahnSeries.C_apply] at hc; rw [HahnSeries.eq_of_mem_support_single hc]; simp
  have hε := supportInG_expTail s hs1
  have hf_mon : SupportInG0 s f := by
    rw [hf_eq]; exact fun i hi ↦ (HahnSeries.support_add_subset _ _ hi).elim (hf₀_mon i)
      (fun h' ↦ mem_G0_of_G (hε i h'))
  have hrem_sem : SupportInG s rem := by
    refine supportInG_add (supportInG_mul_G0 ?_ (supportInG0_aeval hf_mon P)) ?_
    · rw [show (1 : LogTransseries) = HahnSeries.C (PowerSeries.exp ℂ).constantCoeff by
        rw [PowerSeries.constantCoeff_exp, map_one]]
      exact supportInG_heval_sub_C (orderTop_smul_pos hf_pos _) (supportInG_smul _ hε) _
    · rw [hf_eq]; exact supportInG_aeval_sub hf₀_mon hε P
  have hrem_zero : blockPoly (zMonomial δ.toNNReal * rem) α = 0 := by
    ext d; rw [coeff_blockPoly, Polynomial.coeff_zero]; by_contra hne
    obtain ⟨a, ha, b, hb, hab⟩ := HahnSeries.support_mul_subset (Function.mem_support.mpr hne)
    rw [zMonomial_def] at ha; rw [HahnSeries.eq_of_mem_support_single ha] at hab
    have hα_eq : (α : ℝ) = δ + ((ofLex b).1 : ℝ) := by
      have := congrArg (fun x : LogExpIdx ↦ ((ofLex x).1 : ℝ)) hab
      simpa [Real.coe_toNNReal δ hδ0] using this.symm
    have hlt := semigroupLevel_lt_add s hδ0 (hrem_sem b hb)
    rw [← hα_eq, hlev] at hlt; exact (lt_irrefl _) hlt
  rw [hsplit, blockPoly_add, blockPoly_smul, blockPoly_smul, hrem_zero, smul_zero, add_zero,
    haev0, blockPoly_zMonomial_mul_aeval]
  by_cases h : (α : ℝ) = δ
  · have h' : α = δ.toNNReal := by rw [← h, Real.toNNReal_coe]
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h' hc), ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]
  · have h' : α ≠ δ.toNNReal := fun e ↦
      h (by simpa [Real.coe_toNNReal δ hδ0] using congrArg NNReal.toReal e)
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h'), ite_eq_right_iff.mpr (fun hc ↦ absurd hc h),
      smul_zero]

private lemma blockPoly_formalDulac_sub_zeta (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos)
    (α : NNReal) :
    blockPoly ((formalDulacLinearization s hs).toLogTransseries - zetaMonomial) α =
      if α = 0 then 0 else (formalDulacLinearization s hs).polyCoeff α := by
  ext d; rw [coeff_blockPoly, HahnSeries.coeff_sub, ComplexDulacSeries.coeff_toLogTransseries,
    zetaMonomial_coeff]
  by_cases h0 : α = 0
  · subst h0; simp [formalDulacLinearization_linCoeff, formalDulacLinearization_constCoeff]
  · have hne : toLex (α, -(d : ℤ)) ≠ toLex ((0 : NNReal), (-1 : ℤ)) := fun h ↦
      h0 (by simpa using congrArg (fun x : LogExpIdx ↦ (ofLex x).1) h)
    simp [h0, hne, Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)]

private lemma compExp_formalDulacLinearization_tail (s : ComplexDulacSeries)
    (hs : s.IsHyperbolicPos) {n : ℕ} {α : NNReal} (hα : semigroupLevel s (α : ℝ) = n) :
    blockPoly (compExp ((formalDulacLinearization s hs).toLogTransseries - zetaMonomial -
      linTailSum (formalDulacLinearization s hs).polyCoeff (levelFinset s (n + 1)))
      s.toLogTransseries) α = 0 := by
  let φ := (formalDulacLinearization s hs).toLogTransseries
  let T := linTailSum (formalDulacLinearization s hs).polyCoeff (levelFinset s (n + 1))
  have hf_pos := orderTop_expTail_toLog s (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  have hdiff_supp : ∀ idx ∈ (φ - zetaMonomial - T).support,
      ((n + 1 : ℕ) : ℝ) * gMin s ≤ ((ofLex idx).1 : ℝ) := by
    intro idx hidx; by_cases hk : 0 < (ofLex idx).2
    · have hpoly : HasPolyBlocks (φ - zetaMonomial - T) := hasPolyBlocks_sub
        (hasPolyBlocks_sub (hasPolyBlocks_toLogTransseries _) hasPolyBlocks_zetaMonomial)
        (hasPolyBlocks_linTailSum _ _)
      exact absurd ((hasPolyBlocks_iff.mp hpoly) (ofLex idx).1 (ofLex idx).2 hk) hidx
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, (ofLex idx).2 = -(d : ℤ) := ⟨(-(ofLex idx).2).toNat, by omega⟩
      have hne0 : (blockPoly (φ - zetaMonomial - T) (ofLex idx).1).coeff d ≠ 0 := by
        rw [coeff_blockPoly, ← hd]; exact hidx
      rw [blockPoly_sub, blockPoly_formalDulac_sub_zeta, blockPoly_linTailSum] at hne0
      by_cases h0 : (ofLex idx).1 = 0
      · have hnot0 : (0 : ℝ) ∉ levelFinset s (n + 1) := fun hm ↦ by
          have := gMin_le_of_mem_closure s (mem_levelFinset_iff.mp hm).1; linarith [gMin_pos s]
        simp [h0, hnot0] at hne0
      · have hnotin : ((ofLex idx).1 : ℝ) ∉ levelFinset s (n + 1) := fun hm ↦
          hne0 (by simp [h0, hm])
        have hG : ((ofLex idx).1 : ℝ) ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ) := by
          by_contra hg; exact hne0 (by
            simp [h0, hnotin, formalDulacLinearization_polyCoeff,
              linPolyAux_eq_zero_of_le s _ (Or.inr hg)])
        have hge : n + 1 ≤ semigroupLevel s ((ofLex idx).1 : ℝ) :=
          not_lt.mp fun hlt ↦ hnotin (mem_levelFinset_iff.mpr ⟨hG, hlt⟩)
        exact (le_div_iff₀ (gMin_pos s)).mp
          ((Nat.cast_le.mpr hge).trans (Nat.floor_le (div_nonneg (ofLex idx).1.2 (gMin_pos s).le)))
  ext d; rw [coeff_blockPoly, Polynomial.coeff_zero, coeff_compExp hf_pos,
    finsum_eq_zero_of_forall_eq_zero]; intro idx
  by_cases h0 : (φ - zetaMonomial - T).coeff idx = 0
  · rw [h0, zero_mul]
  · have hge := hdiff_supp idx h0
    have hfl : semigroupLevel s (α : ℝ) < n + 1 := hα ▸ Nat.lt_succ_self n
    have hα_lt : (α : ℝ) < ((n + 1 : ℕ) : ℝ) * gMin s :=
      (div_lt_iff₀ (gMin_pos s)).mp (Nat.lt_of_floor_lt hfl)
    have hc0 : (evalExpTerm s.toLogTransseries idx).coeff (toLex (α, -(d : ℤ))) = 0 := by
      by_contra hne
      have hle := le_of_mem_evalExpTerm_support hf_pos (Function.mem_support.mpr hne)
      have hle1 : (ofLex idx).1 ≤ α := (Prod.Lex.le_iff.mp hle).elim (·.le) (·.1.le)
      linarith [show ((ofLex idx).1 : ℝ) ≤ (α : ℝ) from hle1]
    rw [hc0, mul_zero]

theorem compExp_formalDulacLinearization (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos) :
    compExp (formalDulacLinearization s hs).toLogTransseries s.toLogTransseries =
      (formalDulacLinearization s hs).toLogTransseries + HahnSeries.C s.constCoeff := by
  let φ := (formalDulacLinearization s hs).toLogTransseries
  let f := s.toLogTransseries; let ψ := φ - zetaMonomial; let ε := expTail f
  have hs1 := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  have hf_pos : 0 < ε.orderTop := orderTop_expTail_toLog s hs1
  have hcomp_eq : compExp φ f = f + compExp ψ f := by
    rw [show φ = zetaMonomial + ψ by dsimp only [ψ]; abel, compExp_add, compExp_zeta hf_pos]
  have hf_eq : f = zetaMonomial + HahnSeries.C s.constCoeff + ε := by
    rw [show ε = expTail f from rfl, expTail_def, expShift_toLogTransseries]; abel
  suffices hdiff : ψ - compExp ψ f = ε by
    rw [hcomp_eq]; nth_rw 1 [hf_eq]
    calc zetaMonomial + HahnSeries.C s.constCoeff + ε + compExp ψ f
        = zetaMonomial + HahnSeries.C s.constCoeff + (ψ - compExp ψ f) + compExp ψ f := by
            rw [hdiff]
      _ = φ + HahnSeries.C s.constCoeff := by dsimp only [ψ]; abel
  have hp_ψ : HasPolyBlocks ψ := hasPolyBlocks_sub (hasPolyBlocks_toLogTransseries _)
    hasPolyBlocks_zetaMonomial
  have hp_f := hasPolyBlocks_toLogTransseries s
  have hp_ε : HasPolyBlocks ε := hasPolyBlocks_expTail hp_f
  refine eq_of_hasPolyBlocks_of_blockPoly_eq (hasPolyBlocks_sub hp_ψ
    (hasPolyBlocks_compExp hp_ψ hp_f hf_pos)) hp_ε fun α ↦ ?_
  rw [blockPoly_sub]
  by_cases hG : (α : ℝ) ∈ AddSubsemigroup.closure (gensFinset s : Set ℝ)
  · let n := semigroupLevel s (α : ℝ); let P := (formalDulacLinearization s hs).polyCoeff
    let Tn := linTailSum P (levelFinset s n); let Tn1 := linTailSum P (levelFinset s (n + 1))
    let F := (levelFinset s (n + 1)).filter (fun δ ↦ semigroupLevel s δ = n)
    have hcomp_split : compExp ψ f = compExp (ψ - Tn1) f + compExp Tn1 f := by
      rw [← compExp_add, sub_add_cancel]
    have htail := compExp_formalDulacLinearization_tail s hs (rfl : semigroupLevel s (α : ℝ) = n)
    have hTn1_eq : Tn1 = Tn + linTailSum P F := by
      have hunion : levelFinset s (n + 1) = levelFinset s n ∪ F := by
        ext δ; simp only [F, Finset.mem_union, Finset.mem_filter, mem_levelFinset_iff]
        constructor
        · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨⟨h1, h2⟩, heq⟩
        · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩) <;> exact ⟨h1, by omega⟩
      have hdisj : Disjoint (levelFinset s n) F := Finset.disjoint_left.mpr fun δ h1 h2 ↦ by
        rw [Finset.mem_filter] at h2; exact (mem_levelFinset_iff.mp h1).2.ne h2.2
      dsimp only [Tn1, Tn, linTailSum]; rw [hunion, Finset.sum_union hdisj]
    have hcomp_Tn1 : blockPoly (compExp Tn1 f) α = blockPoly (compExp Tn f) α +
        Complex.exp (-((α : ℝ) : ℂ) * s.constCoeff) •
          (P α).comp (Polynomial.X + Polynomial.C s.constCoeff) := by
      rw [hTn1_eq, compExp_add, blockPoly_add]; congr 1
      dsimp only [linTailSum]; rw [compExp_sum _ _ hf_pos, blockPoly_sum]
      have hmem_α : (α : ℝ) ∈ F :=
        Finset.mem_filter.mpr ⟨mem_levelFinset_iff.mpr ⟨hG, Nat.lt_succ_self n⟩, rfl⟩
      refine (Finset.sum_eq_single (α : ℝ) (fun δ hδ hne ↦ ?_)
        (fun h ↦ absurd hmem_α h)).trans ?_
      · rw [Finset.mem_filter, mem_levelFinset_iff] at hδ
        split_ifs
        · rw [blockPoly_compExp_single_at_level s hs hδ.1.1 (P δ) hδ.2,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.symm))]
        · ext d; simp [coeff_compExp hf_pos]
      · split_ifs with hc
        · have hblk := blockPoly_compExp_single_at_level s hs hG (P α) rfl
          rw [ite_eq_left_iff.mpr fun hc' ↦ absurd rfl hc'] at hblk
          exact hblk
        · exact absurd α.2 hc
    have hne0 : α ≠ 0 := fun h0 ↦ by
      have := gMin_le_of_mem_closure s hG
      linarith [gMin_pos s, show (α : ℝ) = 0 from congrArg NNReal.toReal h0]
    have hψ_block : blockPoly ψ α = P α := by
      rw [show ψ = φ - zetaMonomial from rfl, blockPoly_formalDulac_sub_zeta,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
    have hTn_eq : Tn = linTailSum (linPolyAux s n) (levelFinset s n) :=
      linTailSum_congr fun δ hδ ↦ by
        simp only [P, formalDulacLinearization_polyCoeff]
        exact (linPolyAux_eq_of_lt s n (mem_levelFinset_iff.mp hδ).2).symm
    have hlam : Complex.exp (-((α : ℝ) : ℂ) * s.constCoeff) ≠ 1 := exp_neg_mul_ne_one
      ((gMin_pos s).trans_le (gMin_le_of_mem_closure s hG))
      (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).2
    have hP_spec : P α - Complex.exp (-((α : ℝ) : ℂ) * s.constCoeff) •
        (P α).comp (Polynomial.X + Polynomial.C s.constCoeff) =
        blockPoly ε α + blockPoly (compExp Tn f) α := by
      have hPA : P α = linPolyAux s (n + 1) (α : ℝ) := formalDulacLinearization_polyCoeff s hs α
      rw [hPA]; conv_lhs => dsimp [linPolyAux]
      classical split_ifs with hcond
      · rw [← hTn_eq, ← blockPoly_add, Real.toNNReal_coe]
        exact solvePolyShift_spec hlam s.constCoeff _
      · exact absurd ⟨rfl, hG⟩ hcond
    rw [hcomp_split, blockPoly_add, htail, zero_add, hcomp_Tn1, hψ_block]
    linear_combination hP_spec
  · have hz : ∀ x : LogTransseries, SupportInG s x → blockPoly x α = 0 := fun x hx ↦ by
      ext d; rw [coeff_blockPoly, Polynomial.coeff_zero]; by_contra hne
      exact hG (hx _ (Function.mem_support.mpr hne))
    have hψ_sem : SupportInG s ψ := fun idx hidx ↦ by
      by_cases hk : 0 < (ofLex idx).2
      · exact absurd ((hasPolyBlocks_iff.mp hp_ψ) (ofLex idx).1 (ofLex idx).2 hk) hidx
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, (ofLex idx).2 = -(d : ℤ) := ⟨(-(ofLex idx).2).toNat, by omega⟩
        have hne0 : (blockPoly ψ (ofLex idx).1).coeff d ≠ 0 := by
          rw [coeff_blockPoly, ← hd]; exact hidx
        rw [show ψ = φ - zetaMonomial from rfl, blockPoly_formalDulac_sub_zeta] at hne0
        by_cases h0 : (ofLex idx).1 = 0
        · simp [h0] at hne0
        · simp only [h0, ↓reduceIte] at hne0
          by_contra hnotin; exact hne0 (by
            simp [formalDulacLinearization_polyCoeff, linPolyAux_eq_zero_of_le s _ (Or.inr hnotin)])
    rw [hz ψ hψ_sem, hz (compExp ψ f) (supportInG_compExp s hs1 hψ_sem),
      hz ε (supportInG_expTail s hs1), sub_zero]

theorem eq_formalDulacLinearization_of_compExp (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos)
    {φ : LogTransseries} (hφ : IsParabolicExpTransseries φ)
    (hcomp : compExp φ s.toLogTransseries = φ + HahnSeries.C s.constCoeff) :
    φ = (formalDulacLinearization s hs).toLogTransseries := by
  let phi0 := (formalDulacLinearization s hs).toLogTransseries
  let f := s.toLogTransseries; let ψ := φ - phi0
  have hphi0_par := isParabolicExpTransseries_toLogTransseries
    (formalDulacLinearization_isParabolic s hs)
  have hf_pos := orderTop_expTail_toLog s (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  have hψ_pos : 0 < ψ.orderTop := by
    rw [show ψ = (φ - zetaMonomial) - (phi0 - zetaMonomial) by dsimp only [ψ]; abel, sub_eq_add_neg]
    exact lt_of_lt_of_le (lt_min (isParabolicExpTransseries_iff.mp hφ)
      (by rw [HahnSeries.orderTop_neg]; exact isParabolicExpTransseries_iff.mp hphi0_par))
      HahnSeries.min_orderTop_le_orderTop_add
  have hψ_comp : compExp ψ f = ψ := by
    rw [show ψ = φ - phi0 by rfl, compExp_sub, hcomp, compExp_formalDulacLinearization s hs]; abel
  by_contra hne0; have hψ_ne : ψ ≠ 0 := sub_ne_zero.mpr hne0
  let idx₀ := ψ.order
  have hord_pos : 0 < idx₀ := by
    rw [← @WithTop.coe_lt_coe LogExpIdx, HahnSeries.order_eq_orderTop_of_ne_zero hψ_ne]
    exact hψ_pos
  have hc0_ne : ψ.coeff idx₀ ≠ 0 := by
    have hlc := HahnSeries.leadingCoeff_ne_zero.mpr hψ_ne
    rw [HahnSeries.leadingCoeff_of_ne_zero hψ_ne,
      (WithTop.untop_eq_iff _).mpr (HahnSeries.order_eq_orderTop_of_ne_zero hψ_ne).symm] at hlc
    exact hlc
  by_cases hν : 0 < (ofLex idx₀).1
  · have heq : ψ.coeff idx₀ = ψ.coeff idx₀ * (evalExpTerm f idx₀).coeff idx₀ := by
      conv_lhs => rw [← hψ_comp, coeff_compExp hf_pos]
      rw [finsum_eq_single _ idx₀]; intro i hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, zero_mul]
      · have : (evalExpTerm f i).coeff idx₀ = 0 := by
          by_contra hne; exact (not_le_of_gt hgt) (le_of_mem_evalExpTerm_support hf_pos hne)
        rw [this, mul_zero]
    rw [coeff_evalExpTerm_self hf_pos idx₀, expShift_toLogTransseries] at heq
    exact exp_neg_mul_ne_one (NNReal.coe_pos.mpr hν)
      (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).2
      (mul_left_cancel₀ hc0_ne (by simpa [mul_one] using heq.symm))
  · have hν0 : (ofLex idx₀).1 = 0 := le_antisymm (not_lt.mp hν) (ofLex idx₀).1.2
    have hk_pos : 0 < (ofLex idx₀).2 := by
      rcases Prod.Lex.lt_iff.mp hord_pos with h1 | ⟨_, h2⟩
      · exact absurd h1 (by simp [hν0, ofLex_zero])
      · simpa [ofLex_zero] using h2
    let k := (ofLex idx₀).2; let idx₁ := toLex ((0 : NNReal), k + 1)
    have hidx01 : idx₀ ≠ idx₁ := fun h ↦ by
      have := congrArg (fun x : LogExpIdx ↦ (ofLex x).2) h; dsimp [idx₁] at this; omega
    have hsupp_sub : Function.support (fun i ↦ ψ.coeff i * (evalExpTerm f i).coeff idx₁) ⊆
        ({idx₀, idx₁} : Finset LogExpIdx) := fun i hi ↦ by
      rw [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hi
      have hle1 := HahnSeries.order_le_of_coeff_ne_zero hi.1
      have hle2 := le_of_mem_evalExpTerm_support hf_pos hi.2
      have hi1 : (ofLex i).1 = 0 := le_antisymm
        ((Prod.Lex.le_iff.mp hle2).elim (·.le) (·.1.le))
        (by rw [← hν0]; exact (Prod.Lex.le_iff.mp hle1).elim (·.le) (·.1.le))
      have hi2_lo : k ≤ (ofLex i).2 := (Prod.Lex.le_iff.mp hle1).elim
        (fun h1 ↦ absurd h1 (by simp [hi1])) (·.2)
      have hi2_hi : (ofLex i).2 ≤ k + 1 := (Prod.Lex.le_iff.mp hle2).elim
        (fun h1 ↦ absurd h1 (by simp [hi1, idx₁])) (·.2)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases (by omega : (ofLex i).2 = k ∨ (ofLex i).2 = k + 1) with hk' | hk'
      · exact Or.inl (ofLex.injective (Prod.ext (hi1.trans hν0.symm) hk'))
      · exact Or.inr (ofLex.injective (Prod.ext hi1 hk'))
    have hsum : ψ.coeff idx₁ = ψ.coeff idx₀ * (evalExpTerm f idx₀).coeff idx₁ +
        ψ.coeff idx₁ * (evalExpTerm f idx₁).coeff idx₁ := by
      conv_lhs => rw [← hψ_comp, coeff_compExp hf_pos]
      rw [finsum_eq_sum_of_support_subset _ hsupp_sub, Finset.sum_pair hidx01]
    have hidx₀_eq : idx₀ = toLex ((0 : NNReal), k) := ofLex.injective (Prod.ext hν0 rfl)
    rw [hidx₀_eq, coeff_evalExpTerm_zero_succ hf_pos k, coeff_evalExpTerm_self hf_pos idx₁,
      expShift_toLogTransseries] at hsum
    simp only [idx₁, ofLex_toLex, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, mul_one, ← hidx₀_eq] at hsum
    have hprod0 : ψ.coeff idx₀ * (-(k : ℂ) * s.constCoeff) = 0 := by linear_combination -hsum
    have hβ_ne : s.constCoeff ≠ 0 := fun h0 ↦ by
      have := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).2; simp [h0] at this
    exact (mul_ne_zero hc0_ne (mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk_pos.ne'))
      hβ_ne)) hprod0

private def IsRealLog (x : LogTransseries) : Prop := ∀ idx, (x.coeff idx).im = 0

private lemma isRealLog_sub {x y : LogTransseries} (hx : IsRealLog x) (hy : IsRealLog y) :
    IsRealLog (x - y) := fun idx ↦ by simp [hx idx, hy idx]
private lemma isRealLog_mul {x y : LogTransseries} (hx : IsRealLog x) (hy : IsRealLog y) :
    IsRealLog (x * y) := fun idx ↦ by
  rw [HahnSeries.coeff_mul, Complex.im_sum]
  exact Finset.sum_eq_zero fun ab _ ↦ by simp [Complex.mul_im, hx ab.1, hy ab.2]
private lemma isRealLog_pow {x : LogTransseries} (hx : IsRealLog x) (n : ℕ) :
    IsRealLog (x ^ n) := by
  induction n with
  | zero => intro idx; rw [pow_zero]; by_cases h : idx = 0 <;> simp [h]
  | succ n ih => rw [pow_succ]; exact isRealLog_mul ih hx
private lemma isRealLog_single {c : ℂ} (hc : c.im = 0) (idx : LogExpIdx) :
    IsRealLog (HahnSeries.single idx c) := fun i ↦ by
  classical rw [HahnSeries.coeff_single]; split_ifs <;> simp [hc]

private lemma isRealLog_heval {x : LogTransseries} (hx_pos : 0 < x.orderTop) (hx : IsRealLog x)
    {p : PowerSeries ℂ} (hp : ∀ n, (p.coeff n).im = 0) : IsRealLog (PowerSeries.heval x p) := by
  intro γ; rw [PowerSeries.coeff_heval]; simp_rw [SummableFamily.coeff_apply]
  rw [finsum_eq_sum _ ((SummableFamily.powerSeriesFamily x p).finite_co_support γ), Complex.im_sum]
  exact Finset.sum_eq_zero fun n _ ↦ by
    simp only [SummableFamily.smulFamily_toFun, HahnSeries.coeff_smul, smul_eq_mul,
      SummableFamily.powers_of_orderTop_pos hx_pos, Complex.mul_im, hp n,
      isRealLog_pow hx n γ, zero_mul, mul_zero, add_zero]

private lemma isRealLog_compExp {φ f : LogTransseries} (hφ : IsRealLog φ) (hf_re : IsRealLog f)
    (hf_pos : 0 < (expTail f).orderTop) (hβ : (expShift f).im = 0) : IsRealLog (compExp φ f) := by
  intro γ; rw [coeff_compExp hf_pos, finsum_eq_sum _ (compExp_finite_co_support φ f hf_pos γ),
    Complex.im_sum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hzeta_re : IsRealLog zetaMonomial := by
    rw [zetaMonomial_def]; exact isRealLog_single (by simp) _
  have hC_re : IsRealLog (HahnSeries.C (expShift f)) := by
    rw [HahnSeries.C_apply]; exact isRealLog_single hβ _
  have htail_re : IsRealLog (expTail f) := by
    rw [expTail_def]; exact isRealLog_sub (isRealLog_sub hf_re hzeta_re) hC_re
  have hlog_re : IsRealLog (logRecipTail f) := by
    rw [logRecipTail_def]; refine isRealLog_mul (by
      rw [ellMonomial_def]; exact isRealLog_single (by simp) _)
      (fun i ↦ by rw [HahnSeries.coeff_add, Complex.add_im, hC_re i, htail_re i, add_zero])
  have hexp_im : (Complex.exp (-((ofLex idx).1 : ℂ) * expShift f)).im = 0 := by
    rw [show -((ofLex idx).1 : ℂ) * expShift f =
      ((-((ofLex idx).1 : ℝ) * (expShift f).re : ℝ) : ℂ) from by apply Complex.ext <;> simp [hβ]]
    exact Complex.exp_ofReal_im _
  have hm : IsRealLog (zMonomial (ofLex idx).1 *
      PowerSeries.heval (-((ofLex idx).1 : ℂ) • expTail f) (PowerSeries.exp ℂ) *
      ellMonomial (ofLex idx).2 *
      PowerSeries.heval (logRecipTail f) (binomialInvSeries (ofLex idx).2)) :=
    isRealLog_mul (isRealLog_mul (isRealLog_mul
      (by rw [zMonomial_def]; exact isRealLog_single (by simp) _)
      (isRealLog_heval (orderTop_smul_pos hf_pos _) (fun i ↦ by simp [htail_re i])
        (fun n ↦ by rw [PowerSeries.coeff_exp]; simp)))
      (by rw [ellMonomial_def]; exact isRealLog_single (by simp) _))
      (isRealLog_heval (orderTop_logRecipTail_pos hf_pos) hlog_re
        (fun n ↦ by
          rw [binomialInvSeries_def, PowerSeries.binomialSeries_coeff, zsmul_eq_mul]; simp))
  have hev : ((evalExpTerm f idx).coeff γ).im = 0 := by
    rw [evalExpTerm_def, HahnSeries.coeff_smul, smul_eq_mul, Complex.mul_im, hexp_im, hm γ,
      zero_mul, mul_zero, add_zero]
  simp [Complex.mul_im, hφ idx, hev]

theorem formalDulacLinearization_isReal (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos)
    (hreal : s.IsReal) : (formalDulacLinearization s hs).IsReal := by
  have hreal' := ComplexDulacSeries.isReal_iff.mp hreal; have hβ : s.constCoeff.im = 0 := hreal'.1
  have hf_re : IsRealLog s.toLogTransseries := fun idx ↦ by
    rw [show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
      ComplexDulacSeries.coeff_toLogTransseries]; split_ifs <;> simp [hβ, hreal'.2.2]
  have hf_pos := orderTop_expTail_toLog s (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  have haux : ∀ n : ℕ, ∀ γ : ℝ, ∀ k : ℕ, ((linPolyAux s n γ).coeff k).im = 0 := by
    classical intro n; induction n with
    | zero => intro γ k; simp [linPolyAux]
    | succ n ih =>
      intro γ k; conv_lhs => dsimp [linPolyAux]
      split_ifs with h
      · have hlam : (Complex.exp (-(γ : ℂ) * s.constCoeff)).im = 0 := by
          rw [show -(γ : ℂ) * s.constCoeff = ((-γ * s.constCoeff.re : ℝ) : ℂ) from by
            apply Complex.ext <;> simp [hβ]]; exact Complex.exp_ofReal_im _
        refine solvePolyShift_real hlam hβ (fun j ↦ ?_) k
        rw [coeff_blockPoly, HahnSeries.coeff_add, Complex.add_im]
        have heps : IsRealLog (expTail s.toLogTransseries) := by
          rw [expTail_def, expShift_toLogTransseries]
          exact isRealLog_sub (isRealLog_sub hf_re
            (by rw [zetaMonomial_def]; exact isRealLog_single (by simp) _))
            (by rw [HahnSeries.C_apply]; exact isRealLog_single hβ 0)
        have hT_re : IsRealLog (linTailSum (linPolyAux s n) (levelFinset s n)) := by
          intro idx; dsimp only [linTailSum]; clear k j
          induction levelFinset s n using Finset.induction_on with
          | empty => simp
          | @insert δ S hδ ihS =>
            rw [Finset.sum_insert hδ, HahnSeries.coeff_add, Complex.add_im, ihS, add_zero]
            split_ifs
            · rw [show idx = toLex ((ofLex idx).1, (ofLex idx).2) from (toLex_ofLex idx).symm,
                coeff_zMonomial_mul_aeval_zetaMonomial]; split_ifs <;> simp [ih]
            · simp
        rw [heps _, isRealLog_compExp hT_re hf_re hf_pos
          (by rw [expShift_toLogTransseries]; exact hβ) _, zero_add]
      · exact ih γ k
  exact ComplexDulacSeries.isReal_iff.mpr ⟨by simp, by simp, fun γ k ↦ by
    rw [formalDulacLinearization_polyCoeff]; exact haux _ γ k⟩

/-- **Lemma 4.2** (`lem:formal dulac linearization`): every hyperbolic complex Dulac series
$\widehat{f} = \zeta + \beta + \mathrm{h.o.t.}$ ($\beta \in \mathbb{C}^+$) admits a unique
parabolic complex exponential transseries linearization $\widehat{\varphi}$ satisfying
$\widehat{\varphi} \circ \widehat{f} = \widehat{\varphi} + \beta$, which is itself a parabolic
complex Dulac series and preserves real coefficients. -/
theorem lemma_4_2_formal_linearization (s : ComplexDulacSeries) (hs : s.IsHyperbolicPos) :
    (formalDulacLinearization s hs).IsParabolic ∧
      compExp (formalDulacLinearization s hs).toLogTransseries s.toLogTransseries =
        (formalDulacLinearization s hs).toLogTransseries + HahnSeries.C s.constCoeff ∧
      (∀ φ : LogTransseries, IsParabolicExpTransseries φ →
        compExp φ s.toLogTransseries = φ + HahnSeries.C s.constCoeff →
        φ = (formalDulacLinearization s hs).toLogTransseries) ∧
      (s.IsReal → (formalDulacLinearization s hs).IsReal) :=
  ⟨formalDulacLinearization_isParabolic s hs, compExp_formalDulacLinearization s hs,
    fun _ hφ hcomp ↦ eq_formalDulacLinearization_of_compExp s hs hφ hcomp,
    formalDulacLinearization_isReal s hs⟩

end Papers.arxiv_2109_00284
