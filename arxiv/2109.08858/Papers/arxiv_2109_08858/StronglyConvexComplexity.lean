module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.StronglyConvexComplexityBase

/-!
# Strongly Convex ARCS: Non-Asymptotic Oracle Complexity (`Corollary 8`)

Formalizes the first-order and zeroth-order oracle complexity bounds (`Corollary 8`,
`main.tex:446-469`) for strongly convex `ARCS` from `arXiv:2109.08858v1` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2109_08858.arcs_coro5_fo`, `Papers.arxiv_2109_08858.arcs_coro5_zo`:
  full first-order and zeroth-order strongly convex oracle complexity corollaries (`Corollary 8`)
  across the warm-up, large-`n`, and small-`n` regimes.

## Source correspondence

* `main.tex:446-469` (`Corollary 8`): `arcs_coro5_fo`, `arcs_coro5_zo`.

## Formalization Notes

* `main.tex:430` (`Theorem 7`, `` zeroth-order case, referenced by `Corollary 8`):
  the zeroth-order bound `arcs_coro5_zo` uses the repaired step size `γ_s = 1 / (5 * L * α_s)` in
  `stronglyConvexZOSchedule` rather than `1 / (12 * d * L * α_s)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

section Helpers

private lemma sc_coro5_param_bounds {n : ℕ} (hn : 0 < n) {k c L τ : ℝ} (hk : 0 < k) (hc : 1 ≤ c)
    (hL : 0 < L) (hτ : 0 < τ) (hς_lt : (n : ℝ) < k * L / (4 * τ)) :
    let α := Real.sqrt ((n : ℝ) * τ / (k * L))
    let r := (1 / (2 * c)) * α
    let ΓT := (1 + τ * (1 / (k * L * α)) / c) ^ (2 ^ (epochThreshold n - 1))
    0 < r ∧ r ≤ 1 / 4 ∧ 1 / r ≤ 2 * c * Real.sqrt (k * L / τ) ∧ 1 + r ≤ ΓT ∧ ΓT ≤ 2 := by
  dsimp only
  set α := Real.sqrt ((n : ℝ) * τ / (k * L)); set r := (1 / (2 * c)) * α
  set γ := 1 / (k * L * α)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc_pos : 0 < c := by linarith
  have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
  have hα_sq : α ^ 2 = (n : ℝ) * τ / (k * L) := Real.sq_sqrt (by positivity)
  have hq : (n : ℝ) * τ / (k * L) ≤ 1 / 4 := by
    have h1 : (n : ℝ) * (4 * τ) < k * L :=
      (lt_div_iff₀ (by positivity : 0 < 4 * τ)).1 hς_lt
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hα_half : α ≤ 1 / 2 := by
    calc α ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hq
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr_pos : 0 < r := mul_pos (by positivity) hα_pos
  have hr_le : r ≤ 1 / 4 := by
    have h1 : 1 / (2 * c) ≤ 1 / 2 := by
      rw [one_div, one_div]; exact inv_anti₀ zero_lt_two (by linarith)
    nlinarith
  have hr_inv : 1 / r ≤ 2 * c * Real.sqrt (k * L / τ) := by
    have hr_eq : 1 / r = 2 * c * Real.sqrt (k * L / ((n : ℝ) * τ)) := by
      dsimp only [r, α]
      rw [one_div, mul_inv, one_div, inv_inv, ← Real.sqrt_inv, inv_div]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hdiv : k * L / ((n : ℝ) * τ) ≤ k * L / τ :=
      div_le_div_of_nonneg_left (by positivity) hτ (by nlinarith)
    rw [hr_eq]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by positivity)
  have hτγ : τ * γ / c = α / (c * (n : ℝ)) := by
    dsimp only [γ]
    calc τ * (1 / (k * L * α)) / c = ((n : ℝ) * τ / (k * L)) / (c * (n : ℝ) * α) := by
          field_simp [hL.ne', hn_pos.ne', hα_pos.ne', hk.ne', hc_pos.ne']
      _ = α ^ 2 / (c * (n : ℝ) * α) := by rw [← hα_sq]
      _ = α / (c * (n : ℝ)) := by field_simp [hn_pos.ne', hα_pos.ne', hc_pos.ne']
  have hΓ_ge : 1 + r ≤ (1 + τ * γ / c) ^ (2 ^ (epochThreshold n - 1)) := by
    have h1 := one_add_mul_le_pow_self (by positivity : 0 ≤ τ * γ / c) (2 ^ (epochThreshold n - 1))
    have hn2 := half_lt_two_pow_epochThreshold_sub_one n
    have h2 : r ≤ ((2 ^ (epochThreshold n - 1) : ℕ) : ℝ) * (τ * γ / c) := by
      rw [hτγ, show r = ((n : ℝ) / 2) * (α / (c * (n : ℝ))) by
        dsimp only [r]; field_simp [hn_pos.ne', hc_pos.ne']]
      exact mul_le_mul_of_nonneg_right (by simpa using hn2.le) (by positivity)
    linarith
  have hΓ_le : (1 + τ * γ / c) ^ (2 ^ (epochThreshold n - 1)) ≤ 2 := by
    have hT0_le : ((2 ^ (epochThreshold n - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast two_pow_epochThreshold_sub_one_le hn
    have hmul_le : τ * γ / c * ((2 ^ (epochThreshold n - 1) : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [hτγ]
      have h1 : α / (c * (n : ℝ)) * ((2 ^ (epochThreshold n - 1) : ℕ) : ℝ) ≤
          α / (c * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hT0_le (by positivity)
      have h2 : α / (c * (n : ℝ)) * (n : ℝ) = α / c := by
        field_simp [hn_pos.ne', hc_pos.ne']
      have h3 : α / c ≤ α := div_le_self hα_pos.le hc
      linarith
    have hpow := one_add_pow_le_one_add_two_mul (by positivity : 0 ≤ τ * γ / c)
      (hmul_le.trans (by norm_num))
    linarith
  exact ⟨hr_pos, hr_le, hr_inv, hΓ_ge, hΓ_le⟩

private lemma sc_coro5_gamma_tau_le {n : ℕ} (hn : 0 < n) {k L τ : ℝ} (hk : 2 ≤ k)
    (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ L) (s : ℕ) :
    (1 / (k * L * scArcsAlpha n (k * L / (4 * τ)) s)) * τ ≤ 1 := by
  set ς := k * L / (4 * τ)
  have hς : 0 < ς := by dsimp only [ς]; positivity
  by_cases hs : s ≤ epochThreshold n ∨ (epochThreshold n < s ∧ ς ≤ (n : ℝ))
  · have hα : scArcsAlpha n ς s = 1 / 2 :=
      hs.elim scArcsAlpha_of_le fun h ↦ scArcsAlpha_of_gt_ge h.1 hς h.2
    rw [hα, mul_comm, mul_one_div, div_le_one (by positivity)]; nlinarith
  · push Not at hs
    have hgt : epochThreshold n < s := hs.1
    have hlt : (n : ℝ) < ς := hs.2 hgt
    rw [scArcsAlpha_of_gt_lt hgt hς hlt]
    have hvar : Real.sqrt ((n : ℝ) / (4 * ς)) = Real.sqrt ((n : ℝ) * τ / (k * L)) := by
      dsimp only [ς]; congr 1; field_simp [hτ.ne', hL.ne', (by linarith : k ≠ 0)]
    rw [hvar]
    set α := Real.sqrt ((n : ℝ) * τ / (k * L))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
    have hα_sq : α ^ 2 = (n : ℝ) * τ / (k * L) := Real.sq_sqrt (by positivity)
    have h1 : 1 / (k * L * α) * τ = α / (n : ℝ) := by
      calc 1 / (k * L * α) * τ = ((n : ℝ) * τ / (k * L)) / ((n : ℝ) * α) := by
            field_simp [hL.ne', hn_pos.ne', hα_pos.ne', (by linarith : k ≠ 0)]
        _ = α ^ 2 / ((n : ℝ) * α) := by rw [← hα_sq]
        _ = α / (n : ℝ) := by field_simp [hn_pos.ne', hα_pos.ne']
    have hq : (n : ℝ) * τ / (k * L) ≤ 1 / 4 := by
      have hlt' : (n : ℝ) * (4 * τ) < k * L :=
        (lt_div_iff₀ (by positivity : 0 < 4 * τ)).1 hlt
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hα_half : α ≤ 1 / 2 := by
      calc α ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hq
        _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h1]; exact (div_le_self hα_pos.le hn1).trans (by linarith)

private lemma div_sqrt_eq_sqrt_div {n : ℕ} (hn : 0 < n) {k L τ : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hτ : 0 < τ) :
    (n : ℝ) / Real.sqrt ((n : ℝ) * τ / (k * L)) = Real.sqrt (k * (n : ℝ) * L / τ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  field_simp [hτ.ne', hL.ne', hk.ne']

end Helpers

section Corollary5

private lemma sc_init_eq_of_d0_eq_zero {E : Type*} [NormedAddCommGroup E] {C : Set E}
    {n : ℕ} {f : Fin n → E → ℝ} {k L : ℝ} (hk : 0 < k) (hL : 0 < L) {x0 xTil0 xStar : E}
    (hxTil0 : xTil0 ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    (hD0 : 4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + k * L * ‖x0 - xStar‖ ^ 2 = 0) :
    x0 = xStar ∧ finiteSumObj f xTil0 = finiteSumObj f xStar := by
  have hf : 0 ≤ finiteSumObj f xTil0 - finiteSumObj f xStar := sub_nonneg.2 (hmin hxTil0)
  have hx_le : k * L * ‖x0 - xStar‖ ^ 2 ≤ 0 := by linarith
  have hx_nn : 0 ≤ k * L * ‖x0 - xStar‖ ^ 2 := by positivity
  have hx0_sq : k * L * ‖x0 - xStar‖ ^ 2 = 0 := le_antisymm hx_le hx_nn
  have hkL : 0 < k * L := mul_pos hk hL
  have hnorm0 : ‖x0 - xStar‖ = 0 := by
    rcases mul_eq_zero.1 hx0_sq with h0 | h0
    · exact absurd h0 hkL.ne'
    · exact sq_eq_zero_iff.1 h0
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 hnorm0), sub_eq_zero.1 (by linarith [hx0_sq])⟩

/-- Non-asymptotic first-order strongly convex oracle complexity: either `D0 = 0` (so
initialization is exact: `x0 = xStar` and `finiteSumObj f xTil0 = finiteSumObj f xStar`), or
`0 < D0` and for any `0 < ε`, gives `S ≥ 1` with strictly positive tolerances `η s t`,
`𝔼[f(x̃^S) - f(x*)] ≤ ε`, and explicit `GQO` and `LO` bounds across the warm-up
(`Õ(n log(D0/ε))`, `Õ(1/ε²)`), large-`n` (`Õ(n log(D0/ε))`, `Õ(1/ε²)`), and small-`n`
(`Õ(n log n + √(nL/τ) log(D0/(nε)))`, `Õ(n² + n/ε)`) regimes. -/
theorem arcs_coro5_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {ε : ℝ} (hε : 0 < ε) :
    let D0 := scFOD0 f L x0 xTil0 xStar; let sched := stronglyConvexFOSchedule n L τ D0
    (D0 = 0 → x0 = xStar ∧ finiteSumObj f xTil0 = finiteSumObj f xStar) ∧
    (0 < D0 →
      let s0 := epochThreshold n; let ς := scVarSigmaFO L τ
      let Kτ := 2 * Real.sqrt (3 * L / τ)
      let R := Real.log (max 1 (6 * D0 / ε))
      let Rlg := Real.log (max 2 (9 * D0 / (2 * ε)))
      let Λlg := Real.log (3 * Rlg + 3 + 32 * (5 * D0 / ((n : ℝ) * ε)) *
        (Real.log (3 * Rlg + 3) + 3.5)) + 2
      let Mlg := Real.log (max 1 (5 * D0 * Λlg / ε))
      let Λsc := Real.log (Real.log n / Real.log 2 + 3 + 4 * (5 * D0 / ((n : ℝ) * ε)) *
        Kτ ^ 2 * (Real.log (Real.log n / Real.log 2 + 2) + 3.5)) + 2
      let Msc := Real.log (max 1 (5 * D0 * Λsc / ((n : ℝ) * ε)))
      (∀ s t : ℕ, 1 ≤ s → 0 < sched.η s t) ∧
      ∃ S : ℕ, 1 ≤ S ∧
        ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
            ∂arcsMeasure sched.T n S ≤ ε ∧
        (3 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) ≤ ε → S ≤ s0 ∧
          (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * R + 5) * (n : ℝ) ∧
          (arcsLOCalls sched τ D S : ℝ) ≤ 16 * (L * D ^ 2 / D0) + 8 +
            (108 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 + 18 * D0 ^ 2 * (R + 2)) / ε ^ 2) ∧
        (ε < 3 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → ς ≤ (n : ℝ) → s0 < S ∧
          (arcsGQOCalls (scArcsT n) n S : ℝ) ≤ (3 * Rlg + 8 + 15 * Mlg) * (n : ℝ) ∧
          (arcsLOCalls sched τ D S : ℝ) ≤
            ((16 * L * D ^ 2 * (3 * Rlg + 1) ^ 2 + 300 * L * D ^ 2 *
                (3 * Rlg + 2 + 5 * Mlg) * Λlg) * (3 * (3 * Rlg + 2) / 2) ^ 2 * D0 +
              (20 * Mlg + 12) * (3 * (3 * Rlg + 2) / 2) ^ 2 * D0 ^ 2) / ε ^ 2) ∧
        (ε < 3 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → (n : ℝ) < ς → s0 < S ∧
          (arcsGQOCalls (scArcsT n) n S : ℝ) ≤
            (Real.log n / Real.log 2 + 8) * (n : ℝ) +
              (15 / 2 : ℝ) * Real.sqrt (3 * (n : ℝ) * L / τ) * Msc ∧
          (arcsLOCalls sched τ D S : ℝ) ≤
            (16 * (L * D ^ 2 / D0) * (Real.log n / Real.log 2 + 1) ^ 2 + 12) * (n : ℝ) ^ 2 +
            (120 * L * D ^ 2 * (Real.log n / Real.log 2 + 2 + 5 / 4 * Kτ * Msc) +
              25 / 2 * D0 * Msc) * Kτ * Λsc * ((n : ℝ) / ε))) := by
  dsimp only; set D0 := scFOD0 f L x0 xTil0 xStar; set sched := stronglyConvexFOSchedule n L τ D0
  refine ⟨fun hD0_eq ↦ sc_init_eq_of_d0_eq_zero (k := 3) (by norm_num) hfs.L_pos hxTil0 hmin
      (by simpa [D0, scFOD0_def] using hD0_eq),
    fun hD0_pos ↦ ?_⟩
  set ς := scVarSigmaFO L τ; set Kτ := 2 * Real.sqrt (3 * L / τ)
  set r : ℝ := (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * τ / (3 * L))
  set ΓT : ℝ := scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * ς)))) τ
    (2 ^ (epochThreshold n - 1))
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hς_eq : ς = 3 * L / (4 * τ) := scVarSigmaFO_apply L τ
  have hα_var : Real.sqrt ((n : ℝ) / (4 * ς)) = Real.sqrt ((n : ℝ) * τ / (3 * L)) := by
    rw [hς_eq]; congr 1; field_simp [hτ.ne', hL.ne']
  have hpar : (n : ℝ) < ς → 0 < r ∧ r ≤ 1 / 4 ∧ 1 / r ≤ Kτ ∧ 1 + r ≤ ΓT ∧ ΓT ≤ 2 := fun hlt ↦ by
    have hp := sc_coro5_param_bounds hn (by norm_num : (0 : ℝ) < 3) le_rfl hL hτ
      (by simpa [hς_eq] using hlt)
    dsimp only at hp
    have hΓ_eq : ΓT = (1 + τ * (1 / (3 * L * Real.sqrt ((n : ℝ) * τ / (3 * L)))) / 1) ^
        (2 ^ (epochThreshold n - 1)) := by
      dsimp only [ΓT]; rw [scGammaSeqFO_apply, hα_var, div_one]
    have hr_eq : r = 1 / (2 * 1) * Real.sqrt ((n : ℝ) * τ / (3 * L)) := by dsimp only [r]; ring
    have hK_eq : Kτ = 2 * 1 * Real.sqrt (3 * L / τ) := by dsimp only [Kτ]; ring
    rw [← hr_eq, ← hK_eq, ← hΓ_eq] at hp; exact hp
  have hτL : τ ≤ L := by
    rcases subsingleton_or_nontrivial E with _ | _
    · have h1 : xTil0 = xStar := Subsingleton.elim xTil0 xStar
      have h2 : x0 = xStar := Subsingleton.elim x0 xStar
      simp [D0, scFOD0_def, h1, h2] at hD0_pos
    · exact hfs.strongConvex_obj.le_of_hasLipschitzGrad hfs.hasLipschitzGrad
  have hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1 := fun s ↦ by
    have hvalid := stronglyConvexFOSchedule_valid hn hL hτ hD0_pos.le s
    refine ⟨hvalid.2.2.2.1.le, ?_⟩
    rw [stronglyConvexFOSchedule_γ, scVarSigmaFO_def]
    exact sc_coro5_gamma_tau_le hn (by norm_num : (2 : ℝ) ≤ 3) hL hτ hτL s
  have hη_pos : ∀ s t : ℕ, 1 ≤ s → 0 < sched.η s t := fun s t hs ↦ by
    have hTs := scArcsT_pos n s
    have hΓ_pos : 0 < scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)))) τ
        (2 ^ (epochThreshold n - 1)) := by
      rw [scGammaSeqFO_apply]; positivity
    rw [stronglyConvexFOSchedule_η, scEta_def]
    split_ifs <;> positivity
  have hcore := sc_coro5_core (D := D) 3 5 (by norm_num) (by norm_num) hn hL hτ hD0_pos hε
    (by positivity) (fun h ↦ (hpar h).1) (fun h ↦ (hpar h).2.1) (fun h ↦ (hpar h).2.2.1)
    (fun h ↦ (hpar h).2.2.2.1) (fun h ↦ (hpar h).2.2.2.2) sched
    (stronglyConvexFOSchedule_T n L τ D0) hγτ (fun s hs t ↦ by
      rw [stronglyConvexFOSchedule_η, scEta_of_le hs])
    (fun hς s hs t ↦ by rw [stronglyConvexFOSchedule_η, scEta_of_gt_ge hs hς])
    (fun hς s hs t ↦ by rw [stronglyConvexFOSchedule_η, scEta_of_gt_lt hs hς])
  dsimp only at hcore
  rw [show 2 * (3 : ℝ) * D0 / ε = 6 * D0 / ε by ring,
    show 3 * (3 : ℝ) * D0 / (2 * ε) = 9 * D0 / (2 * ε) by ring,
    show (12 : ℝ) * 3 ^ 2 = 108 by norm_num, show (2 : ℝ) * 3 ^ 2 = 18 by norm_num,
    show (60 : ℝ) * 5 = 300 by norm_num, show (24 : ℝ) * 5 = 120 by norm_num,
    show (5 / 2 : ℝ) * 5 = 25 / 2 by norm_num] at hcore
  obtain ⟨S, hS1, hbd, h1, h2, h3⟩ := hcore
  refine ⟨hη_pos, S, hS1, ?_, h1, h2, ?_⟩
  · by_cases hle : S ≤ epochThreshold n
    · rw [scObjBound_def, ite_eq_left_iff.2 fun h ↦ (h hle).elim] at hbd
      exact (arcs_theorem2a_fo hC hfs hx0 hxTil0 hxStar hmin hS1 hle).trans hbd
    · have hgt : epochThreshold n < S := not_le.1 hle
      by_cases hς : ς ≤ (n : ℝ)
      · rw [scObjBound_def, ite_eq_right_iff.2 fun h ↦ absurd h hle,
          ite_eq_left_iff.2 fun h ↦ (h hς).elim] at hbd
        exact (arcs_theorem2b_fo hC hfs hx0 hxTil0 hxStar hmin hgt hς).trans hbd
      · rw [scObjBound_def, ite_eq_right_iff.2 fun h ↦ absurd h hle,
          ite_eq_right_iff.2 fun h ↦ absurd h hς] at hbd
        exact (arcs_theorem2c_fo_gamma hC hfs hx0 hxTil0 hxStar hmin hgt
          (not_le.1 hς)).trans hbd
  · intro hth hlt
    obtain ⟨hS_gt, hGQO, hLO⟩ := h3 hth hlt
    have hr_n_eq : (15 / 4 : ℝ) * ((n : ℝ) / r) =
        (15 / 2 : ℝ) * Real.sqrt (3 * (n : ℝ) * L / τ) := by
      dsimp only [r]
      rw [show (15 / 4 : ℝ) * ((n : ℝ) / ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * τ / (3 * L)))) =
          (15 / 2 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * τ / (3 * L))) by ring,
        div_sqrt_eq_sqrt_div hn (by norm_num) hL hτ]
    rw [hr_n_eq] at hGQO
    exact ⟨hS_gt, hGQO, hLO⟩

/-- Non-asymptotic zeroth-order strongly convex oracle complexity: either `D0 = 0` (so
initialization is exact: `x0 = xStar` and `finiteSumObj f xTil0 = finiteSumObj f xStar`), or
`0 < D0` and for any `0 < ε`, gives `S ≥ 1` and threshold `0 < μ0` with strictly positive
tolerances `η s t`, `𝔼[f(x̃^S) - f(x*)] ≤ ε` for all `0 < μ ≤ μ0`, and explicit `FQO` and `LO`
bounds across the warm-up (`Õ(n d log(D0/ε))`, `Õ(1/ε²)`), large-`n` (`Õ(n d log(D0/ε))`,
`Õ(1/ε²)`), and small-`n` (`Õ(n d log n + d √(nL/τ) log(D0/(nε)))`, `Õ(n² + n/ε)`) regimes. -/
theorem arcs_coro5_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar) {ε : ℝ} (hε : 0 < ε) :
    let D0 := scZOD0 f L x0 xTil0 xStar; let sched := stronglyConvexZOSchedule n L τ D0
    (D0 = 0 → x0 = xStar ∧ finiteSumObj f xTil0 = finiteSumObj f xStar) ∧
    (0 < D0 →
      let s0 := epochThreshold n; let ς := scVarSigmaZO L τ
      let Kτ := 4 * Real.sqrt (5 * L / τ)
      let R := Real.log (max 1 (20 * D0 / ε))
      let Rlg := Real.log (max 2 (15 * D0 / ε))
      let Λlg := Real.log (3 * Rlg + 3 + 32 * (16 * D0 / ((n : ℝ) * ε)) *
        (Real.log (3 * Rlg + 3) + 3.5)) + 2
      let Mlg := Real.log (max 1 (16 * D0 * Λlg / ε))
      let Λsc := Real.log (Real.log n / Real.log 2 + 3 + 4 * (16 * D0 / ((n : ℝ) * ε)) *
        Kτ ^ 2 * (Real.log (Real.log n / Real.log 2 + 2) + 3.5)) + 2
      let Msc := Real.log (max 1 (16 * D0 * Λsc / ((n : ℝ) * ε)))
      (∀ s t : ℕ, 1 ≤ s → 0 < sched.η s t) ∧
      ∃ S : ℕ, 1 ≤ S ∧ ∃ μ0 : ℝ, 0 < μ0 ∧
        (∀ μ : ℝ, 0 < μ → μ ≤ μ0 →
          ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
              finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤ ε) ∧
        (5 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) ≤ ε / 2 → S ≤ s0 ∧
          (arcsFQOCalls (scArcsT n) n d S : ℝ) ≤ 2 * (d : ℝ) * ((3 * R + 5) * (n : ℝ)) ∧
          (arcsLOCalls sched τ D S : ℝ) ≤ 16 * (L * D ^ 2 / D0) + 8 +
            (1200 * L * D ^ 2 * D0 * R * (R + 2) ^ 2 + 200 * D0 ^ 2 * (R + 2)) / ε ^ 2) ∧
        (ε / 2 < 5 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → ς ≤ (n : ℝ) → s0 < S ∧
          (arcsFQOCalls (scArcsT n) n d S : ℝ) ≤
            2 * (d : ℝ) * ((3 * Rlg + 8 + 15 * Mlg) * (n : ℝ)) ∧
          (arcsLOCalls sched τ D S : ℝ) ≤
            ((64 * L * D ^ 2 * (3 * Rlg + 1) ^ 2 + 1920 * L * D ^ 2 *
                (3 * Rlg + 2 + 5 * Mlg) * Λlg) * (5 * (3 * Rlg + 2) / 2) ^ 2 * D0 +
              4 * (20 * Mlg + 12) * (5 * (3 * Rlg + 2) / 2) ^ 2 * D0 ^ 2) / ε ^ 2) ∧
        (ε / 2 < 5 * D0 * (Real.log s0 + 2) / (2 : ℝ) ^ (s0 + 1) → (n : ℝ) < ς → s0 < S ∧
          (arcsFQOCalls (scArcsT n) n d S : ℝ) ≤ 2 * (d : ℝ) *
            ((Real.log n / Real.log 2 + 8) * (n : ℝ) +
              15 * Real.sqrt (5 * (n : ℝ) * L / τ) * Msc) ∧
          (arcsLOCalls sched τ D S : ℝ) ≤
            (16 * (L * D ^ 2 / D0) * (Real.log n / Real.log 2 + 1) ^ 2 + 12) * (n : ℝ) ^ 2 +
            (384 * L * D ^ 2 * (Real.log n / Real.log 2 + 2 + 5 / 4 * Kτ * Msc) +
              40 * D0 * Msc) * Kτ * Λsc * ((n : ℝ) / ε))) := by
  dsimp only; set D0 := scZOD0 f L x0 xTil0 xStar; set sched := stronglyConvexZOSchedule n L τ D0
  refine ⟨fun hD0_eq ↦ sc_init_eq_of_d0_eq_zero (k := 5) (by norm_num) hfs.L_pos hxTil0 hmin
      (by simpa [D0, scZOD0_def] using hD0_eq),
    fun hD0_pos ↦ ?_⟩
  set ς := scVarSigmaZO L τ; set Kτ := 4 * Real.sqrt (5 * L / τ)
  set r : ℝ := (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * τ / (5 * L))
  set ΓT : ℝ := scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * ς)))) τ
    (2 ^ (epochThreshold n - 1))
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hς_eq : ς = 5 * L / (4 * τ) := scVarSigmaZO_apply L τ
  have hα_var : Real.sqrt ((n : ℝ) / (4 * ς)) = Real.sqrt ((n : ℝ) * τ / (5 * L)) := by
    rw [hς_eq]; congr 1; field_simp [hτ.ne', hL.ne']
  have hpar : (n : ℝ) < ς → 0 < r ∧ r ≤ 1 / 4 ∧ 1 / r ≤ Kτ ∧ 1 + r ≤ ΓT ∧ ΓT ≤ 2 := fun hlt ↦ by
    have hp := sc_coro5_param_bounds hn (by norm_num : (0 : ℝ) < 5) (by norm_num : (1 : ℝ) ≤ 2) hL
      hτ (by simpa [hς_eq] using hlt)
    dsimp only at hp
    have hΓ_eq : ΓT = (1 + τ * (1 / (5 * L * Real.sqrt ((n : ℝ) * τ / (5 * L)))) / 2) ^
        (2 ^ (epochThreshold n - 1)) := by
      dsimp only [ΓT]; rw [scGammaSeqZO_apply, hα_var]
    have hr_eq : r = 1 / (2 * 2) * Real.sqrt ((n : ℝ) * τ / (5 * L)) := by dsimp only [r]; ring
    have hK_eq : Kτ = 2 * 2 * Real.sqrt (5 * L / τ) := by dsimp only [Kτ]; ring
    rw [← hr_eq, ← hK_eq, ← hΓ_eq] at hp; exact hp
  have hτL : τ ≤ L := by
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin d)) with _ | _
    · have h1 : xTil0 = xStar := Subsingleton.elim xTil0 xStar
      have h2 : x0 = xStar := Subsingleton.elim x0 xStar
      simp [D0, scZOD0_def, h1, h2] at hD0_pos
    · exact hfs.strongConvex_obj.le_of_hasLipschitzGrad hfs.hasLipschitzGrad
  have hγτ : ∀ s, 0 ≤ sched.γ s ∧ sched.γ s * τ ≤ 1 := fun s ↦ by
    have hvalid := stronglyConvexZOSchedule_valid hn hL hτ hD0_pos.le s
    refine ⟨hvalid.2.2.2.1.le, ?_⟩
    rw [stronglyConvexZOSchedule_γ, scVarSigmaZO_def]
    exact sc_coro5_gamma_tau_le hn (by norm_num : (2 : ℝ) ≤ 5) hL hτ hτL s
  have hη_pos : ∀ s t : ℕ, 1 ≤ s → 0 < sched.η s t := fun s t hs ↦ by
    have hTs := scArcsT_pos n s
    have hΓ_pos : 0 < scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
        (2 ^ (epochThreshold n - 1)) := by
      rw [scGammaSeqZO_apply]; positivity
    rw [stronglyConvexZOSchedule_η, scEta_def]
    split_ifs <;> positivity
  have hcore := sc_coro5_core (D := D) 5 8 (by norm_num) (by norm_num) hn hL hτ hD0_pos
    (by positivity : 0 < ε / 2) (by positivity) (fun h ↦ (hpar h).1) (fun h ↦ (hpar h).2.1)
    (fun h ↦ (hpar h).2.2.1) (fun h ↦ (hpar h).2.2.2.1) (fun h ↦ (hpar h).2.2.2.2) sched
    (stronglyConvexZOSchedule_T n L τ D0) hγτ (fun s hs t ↦ by
      rw [stronglyConvexZOSchedule_η, scEta_of_le hs])
    (fun hς s hs t ↦ by rw [stronglyConvexZOSchedule_η, scEta_of_gt_ge hs hς])
    (fun hς s hs t ↦ by rw [stronglyConvexZOSchedule_η, scEta_of_gt_lt hs hς])
  dsimp only at hcore
  have hR_eq : 2 * (5 : ℝ) * D0 / (ε / 2) = 20 * D0 / ε := by ring
  have hRlg_eq : 3 * (5 : ℝ) * D0 / (2 * (ε / 2)) = 15 * D0 / ε := by ring
  have hΛ_den : (8 : ℝ) * D0 / ((n : ℝ) * (ε / 2)) = 16 * D0 / ((n : ℝ) * ε) := by ring
  have hMlg_eq : (8 : ℝ) * D0 * (Real.log (3 * Real.log (max 2 (15 * D0 / ε)) + 3 +
        32 * (16 * D0 / ((n : ℝ) * ε)) * (Real.log (3 * Real.log (max 2 (15 * D0 / ε)) + 3) +
          3.5)) + 2) / (ε / 2) =
      16 * D0 * (Real.log (3 * Real.log (max 2 (15 * D0 / ε)) + 3 +
        32 * (16 * D0 / ((n : ℝ) * ε)) * (Real.log (3 * Real.log (max 2 (15 * D0 / ε)) + 3) +
          3.5)) + 2) / ε := by ring
  have hMsc_eq : (8 : ℝ) * D0 * (Real.log (Real.log n / Real.log 2 + 3 +
        4 * (16 * D0 / ((n : ℝ) * ε)) * Kτ ^ 2 * (Real.log (Real.log n / Real.log 2 + 2) + 3.5)) +
          2) / ((n : ℝ) * (ε / 2)) =
      16 * D0 * (Real.log (Real.log n / Real.log 2 + 3 +
        4 * (16 * D0 / ((n : ℝ) * ε)) * Kτ ^ 2 * (Real.log (Real.log n / Real.log 2 + 2) + 3.5)) +
          2) / ((n : ℝ) * ε) := by ring
  rw [hR_eq, hRlg_eq, hΛ_den, hMlg_eq, hMsc_eq] at hcore
  obtain ⟨S, hS1, hbd, h1, h2, h3⟩ := hcore
  set coeff : ℝ := 5 * L ^ 2 * (d : ℝ) / τ +
    3 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) + 1
  have hcoeff_pos : 0 < coeff := by positivity
  set μ0 : ℝ := Real.sqrt ((ε / 2) / coeff)
  refine ⟨hη_pos, S, hS1, μ0, Real.sqrt_pos.2 (div_pos (by positivity) hcoeff_pos),
    fun μ hμ hμ_le ↦ ?_, fun hth ↦ ?_, fun hth hς ↦ ?_, fun hth hlt ↦ ?_⟩
  · have hμ2 : μ ^ 2 * coeff ≤ ε / 2 := by
      have hsq : μ ^ 2 ≤ μ0 ^ 2 := pow_le_pow_left₀ hμ.le hμ_le 2
      rw [Real.sq_sqrt (div_pos (by positivity) hcoeff_pos).le] at hsq
      exact (mul_le_mul_of_nonneg_right hsq hcoeff_pos.le).trans_eq
        (div_mul_cancel₀ _ hcoeff_pos.ne')
    by_cases hle : S ≤ epochThreshold n
    · rw [scObjBound_def, ite_eq_left_iff.2 fun h ↦ (h hle).elim] at hbd
      have ht := obj_le_of_lyap (by positivity)
        (arcs_theorem2a_zo_lyapunov_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hS1 hle)
      have herr1 : μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) ≤ μ ^ 2 * (5 * L ^ 2 * (d : ℝ) / τ) := by
        rw [show μ ^ 2 * (5 * L ^ 2 * (d : ℝ) / τ) = 20 * (μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ)) by
          field_simp [hτ.ne']; ring]
        linarith [show 0 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) by positivity]
      have herr2 : μ ^ 2 * L * (d : ℝ) / 2 ≤
          μ ^ 2 * (3 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)))) := by
        have hs : 0 ≤ Real.sqrt (5 * L / ((n : ℝ) * τ)) := Real.sqrt_nonneg _
        nlinarith [show 0 ≤ μ ^ 2 * L * (d : ℝ) by positivity]
      have hcoeff_exp : μ ^ 2 * coeff = μ ^ 2 * (5 * L ^ 2 * (d : ℝ) / τ) +
          μ ^ 2 * (3 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)))) +
          μ ^ 2 := by dsimp only [coeff]; ring
      linarith only [ht, hbd, herr1, herr2, hμ2, hcoeff_exp, sq_nonneg μ]
    · have hgt : epochThreshold n < S := not_le.1 hle
      by_cases hς : ς ≤ (n : ℝ)
      · rw [scObjBound_def, ite_eq_right_iff.2 fun h ↦ absurd h hle,
          ite_eq_left_iff.2 fun h ↦ (h hς).elim] at hbd
        have ht := arcs_theorem2b_zo_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hgt hς
        dsimp only at ht
        have herr : 5 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 3 * μ ^ 2 * L * (d : ℝ) ≤ μ ^ 2 * coeff := by
          have hs : 0 ≤ Real.sqrt (5 * L / ((n : ℝ) * τ)) := Real.sqrt_nonneg _
          have h1' : 3 * μ ^ 2 * L * (d : ℝ) ≤
              μ ^ 2 * (3 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)))) := by
            nlinarith [show 0 ≤ μ ^ 2 * L * (d : ℝ) by positivity]
          have hcoeff_exp : μ ^ 2 * coeff = 5 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ +
              μ ^ 2 * (3 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)))) +
              μ ^ 2 := by dsimp only [coeff]; ring
          linarith only [h1', hcoeff_exp, sq_nonneg μ]
        linarith
      · rw [scObjBound_def, ite_eq_right_iff.2 fun h ↦ absurd h hle,
          ite_eq_right_iff.2 fun h ↦ absurd h hς] at hbd
        have ht := arcs_theorem2c_zo_sharp_gamma hC hfs hμ hx0 hxTil0 hxStar hmin hgt (not_le.1 hς)
        have herr : 5 / 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ +
            μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) ≤ μ ^ 2 * coeff := by
          have h1' : 5 / 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ ≤ μ ^ 2 * (5 * L ^ 2 * (d : ℝ) / τ) := by
            have : 0 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) / τ := by positivity
            linarith [show 5 / 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ =
              (5 / 2) * (μ ^ 2 * L ^ 2 * (d : ℝ) / τ) by ring,
              show μ ^ 2 * (5 * L ^ 2 * (d : ℝ) / τ) = 5 * (μ ^ 2 * L ^ 2 * (d : ℝ) / τ) by ring]
          have h2' : μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) ≤
              μ ^ 2 * (3 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)))) := by
            have hnn : 0 ≤ μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
              positivity
            linarith
          dsimp only [coeff]; nlinarith [sq_nonneg μ]
        linarith
  · obtain ⟨hS_le, hGQO, hLO⟩ := h1 hth
    refine ⟨hS_le, ?_, hLO.trans_eq (by field_simp [hε.ne']; ring)⟩
    rw [sc_arcsFQOCalls_eq]; push_cast; exact mul_le_mul_of_nonneg_left hGQO (by positivity)
  · obtain ⟨hS_gt, hGQO, hLO⟩ := h2 hth hς
    refine ⟨hS_gt, ?_, hLO.trans_eq (by field_simp [hε.ne']; ring)⟩
    rw [sc_arcsFQOCalls_eq]; push_cast; exact mul_le_mul_of_nonneg_left hGQO (by positivity)
  · obtain ⟨hS_gt, hGQO, hLO⟩ := h3 hth hlt
    have hr_n_eq : (15 / 4 : ℝ) * ((n : ℝ) / r) = 15 * Real.sqrt (5 * (n : ℝ) * L / τ) := by
      dsimp only [r]
      rw [show (15 / 4 : ℝ) * ((n : ℝ) / ((1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * τ / (5 * L)))) =
          15 * ((n : ℝ) / Real.sqrt ((n : ℝ) * τ / (5 * L))) by ring,
        div_sqrt_eq_sqrt_div hn (by norm_num) hL hτ]
    rw [hr_n_eq] at hGQO
    refine ⟨hS_gt, ?_, hLO.trans_eq (by field_simp [hε.ne']; ring)⟩
    rw [sc_arcsFQOCalls_eq]; push_cast; exact mul_le_mul_of_nonneg_left hGQO (by positivity)

end Corollary5

end Papers.arxiv_2109_08858
