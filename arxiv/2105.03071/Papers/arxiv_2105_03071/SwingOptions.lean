module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2105_03071.SymmetricOUNTSMoments

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Swing Option Dynamic Programming (`arXiv:2105.03071`, Section 4.4)

Formalization of Section 4.4 (`\label{sec:fin:app:swing}`, lines 938–970)
of Piergiacomo Sabino, *Normal Tempered Stable Processes and the Pricing of Energy Derivatives*
(`arXiv:2105.03071v1`, <https://arxiv.org/abs/2105.03071>); the two-factor $(N_1, N_2)$ Markov
swing instantiation is split into `Papers.arxiv_2105_03071.SwingOptionsTwoFactor`:

1. **Bellman dynamic programming recursion**:
   - `swingValue` decrementing remaining rights $n + 1 \mapsto n$ on exercise, with terminal
     condition $V(n, s, T) = (S(T) - K)^+$ ($n \ge 1$) and $V(0, s, t) = 0$.
   - Structural properties: nonnegativity (`swingValue_nonneg`, `callStripValue_nonneg`),
     monotonicity in remaining rights (`swingValue_mono_rights`), and collapse to the expected
     call-strip `callStripValue` when remaining rights cover all remaining exercise dates
     (`swingValue_full_rights_eq_callStrip`, covering Sabino's `120-120` full-swing contract on
     line 968).
2. **One-factor Markov transition instantiation**:
   - One-factor risk-neutral OU-SNTS spot transition (`ouSNTSSpotNext`, `ouSNTSSpotStepLaw`,
     `hasLaw_ouSNTSSpot_transition`, `integrable_swingValue_ouSNTSSpotStepLaw`,
     `swingValue_ouSNTSSpot_mono_rights`, `swingValue_ouSNTSSpot_full_rights_eq_callStrip`).
     The two-factor `(N₁, N₂)` NTS and NIG Markov instantiations live in
     `SwingOptionsTwoFactor.lean`.
3. **Exercise-right decrement erratum witness (`\label{eq:swing}`, line 952)**:
   - Literal evaluation `swingValueUnDecremented` without decrementing $n$ degenerates to
     `callStripValue` (`swingValueUnDecremented_succ_eq_callStripValue`) and strictly exceeds
     `swingValue` on a concrete 2-date risk-neutral OU-SNTS spot model with one right left
     (`swingValueUnDecremented_gt_swingValue`).

## Main declarations

* `Papers.arxiv_2105_03071.swingValue`, `Papers.arxiv_2105_03071.callStripValue`,
  `Papers.arxiv_2105_03071.swingValue_nonneg`,
  `Papers.arxiv_2105_03071.callStripValue_nonneg`,
  `Papers.arxiv_2105_03071.swingValue_mono_rights`,
  `Papers.arxiv_2105_03071.swingValue_full_rights_eq_callStrip`.
* `Papers.arxiv_2105_03071.ouSNTSSpotNext`, `Papers.arxiv_2105_03071.ouSNTSSpotStepLaw`,
  `Papers.arxiv_2105_03071.hasLaw_ouSNTSSpot_transition`,
  `Papers.arxiv_2105_03071.integrable_swingValue_ouSNTSSpotStepLaw`,
  `Papers.arxiv_2105_03071.swingValue_ouSNTSSpot_mono_rights`,
  `Papers.arxiv_2105_03071.swingValue_ouSNTSSpot_full_rights_eq_callStrip`.
* `Papers.arxiv_2105_03071.swingValueUnDecremented`,
  `Papers.arxiv_2105_03071.swingValueUnDecremented_gt_swingValue`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 4.4 `\label{sec:fin:app:swing}`, lines 938–970): swing option
  dynamic programming, full-swing `120-120`
  collapse, and one-factor OU-SNTS Markov kernel (see `SwingOptionsTwoFactor.lean` for the
  two-factor Markov kernel).

## Formalization Notes

* Line 952: the exercise branch prints
  $\mathbb{E}[V(n, S(t_{m+1}), t_{m+1}) \mid S(t_m) = s] + (s - K)^+$ instead of decrementing
  the remaining exercise rights from $n$ to $n - 1$, allowing the holder to reuse the same right
  at multiple dates (`swingValueUnDecremented_gt_swingValue`); line 954 also prints $n < N$ instead
  of $1 \le n \le N$ and line 957 overlaps at $n = 0, t = T$.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### Section 4.4: Swing Option Dynamic Programming -/

section SwingOptions
section GeneralDP

variable {M_S : ℕ} {S : Type*} [MeasurableSpace S]

private def swingBackward (spotOf : Fin (M_S + 1) → S → ℝ) (stepLaw : Fin M_S → S → Measure S)
    (K : ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, s => max (spotOf (Fin.last M_S) s - K) 0
  | n + 1, k + 1, s =>
      if hk : k < M_S then
        let m : Fin M_S := ⟨M_S - (k + 1), by omega⟩
        max (∫ s', swingBackward spotOf stepLaw K (n + 1) k s' ∂(stepLaw m s))
          ((∫ s', swingBackward spotOf stepLaw K n k s' ∂(stepLaw m s)) +
            max (spotOf m.castSucc s - K) 0)
      else 0

/-- **Swing option Bellman value function** $V(n, s, t_m)$ (repaired `\label{eq:swing}`,
decrementing remaining exercise rights $n + 1 \mapsto n$ upon exercise):
- $V(0, s, t_m) = 0$;
- $V(n + 1, s, t_{M_S}) = (\mathrm{spot}_{M_S}(s) - K)^+$;
- $V(n + 1, s, t_m) = \max\bigl(\mathbb{E}[V(n + 1, S_{m+1}, t_{m+1}) \mid S_m = s],\;
  \mathbb{E}[V(n, S_{m+1}, t_{m+1}) \mid S_m = s] + (\mathrm{spot}_m(s) - K)^+\bigr)$. -/
def swingValue (spotOf : Fin (M_S + 1) → S → ℝ) (stepLaw : Fin M_S → S → Measure S)
    (K : ℝ) (n : ℕ) (s : S) (m : Fin (M_S + 1)) : ℝ :=
  swingBackward spotOf stepLaw K n (M_S - (m : ℕ)) s

/-- At zero remaining rights, `swingValue` vanishes identically (`Sabino_NCTS.tex`, line 957). -/
@[simp, grind =] theorem swingValue_zero_rights (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (s : S) (m : Fin (M_S + 1)) :
    swingValue spotOf stepLaw K 0 s m = 0 := by
  simp [swingValue, swingBackward]

/-- At terminal maturity date `Fin.last M_S`, `swingValue` for `n + 1` rights equals the
immediate call payoff $(\mathrm{spot}_{M_S}(s) - K)^+$ (`Sabino_NCTS.tex`, line 957). -/
@[simp, grind =] theorem swingValue_last (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (n : ℕ) (s : S) :
    swingValue spotOf stepLaw K (n + 1) s (Fin.last M_S) =
      max (spotOf (Fin.last M_S) s - K) 0 := by
  simp [swingValue, swingBackward]

private lemma swingStepIndex_eq {M_S : ℕ} (m : Fin M_S) :
    ∃ k : ℕ, k < M_S ∧ M_S - (m : ℕ) = k + 1 ∧ M_S - (m.succ : ℕ) = k ∧
      (⟨M_S - (k + 1), Nat.sub_lt m.pos (Nat.succ_pos k)⟩ : Fin M_S) = m := by
  have hm_lt : (m : ℕ) < M_S := m.isLt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, M_S - (m : ℕ) = k + 1 := Nat.exists_eq_add_of_le' (by omega)
  refine ⟨k, by omega, hk, by simp only [Fin.val_succ]; omega, ?_⟩
  ext; simp only; omega

/-- Backward Bellman recurrence for `swingValue` at an interior exercise date `m.castSucc`
(`Sabino_NCTS.tex`, `\label{eq:swing}` repaired with exercise-right decrement). -/
theorem swingValue_castSucc (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (n : ℕ) (s : S) (m : Fin M_S) :
    swingValue spotOf stepLaw K (n + 1) s m.castSucc =
      max (∫ s', swingValue spotOf stepLaw K (n + 1) s' m.succ ∂(stepLaw m s))
        ((∫ s', swingValue spotOf stepLaw K n s' m.succ ∂(stepLaw m s)) +
          max (spotOf m.castSucc s - K) 0) := by
  obtain ⟨k, hk_lt, hk, hsucc_sub, hm_fin⟩ := swingStepIndex_eq m
  rw [swingValue, Fin.val_castSucc, hk, swingBackward]
  simp only [hk_lt, ↓reduceDIte, hm_fin, swingValue, hsucc_sub]

private def callStripBackward (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) : ℕ → S → ℝ
  | 0, s => max (spotOf (Fin.last M_S) s - K) 0
  | k + 1, s =>
      if hk : k < M_S then
        let m : Fin M_S := ⟨M_S - (k + 1), by omega⟩
        (∫ s', callStripBackward spotOf stepLaw K k s' ∂(stepLaw m s)) +
          max (spotOf m.castSucc s - K) 0
      else 0

/-- **Expected strip of call options** from exercise date `m` through maturity `M_S`, matching the
full-exercise benchmark $C(K, T) = \sum_{j = m}^{M_S} \mathbb{E}[(S(t_j) - K)^+ \mid S(t_m) = s]$
for the `120-120` swing contract (`Sabino_NCTS.tex`, line 968). -/
def callStripValue (spotOf : Fin (M_S + 1) → S → ℝ) (stepLaw : Fin M_S → S → Measure S)
    (K : ℝ) (s : S) (m : Fin (M_S + 1)) : ℝ :=
  callStripBackward spotOf stepLaw K (M_S - (m : ℕ)) s

/-- At terminal maturity date `Fin.last M_S`, `callStripValue` equals $(S(T) - K)^+$. -/
@[simp, grind =] theorem callStripValue_last (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (s : S) :
    callStripValue spotOf stepLaw K s (Fin.last M_S) =
      max (spotOf (Fin.last M_S) s - K) 0 := by
  simp [callStripValue, callStripBackward]

/-- Backward recursion for `callStripValue` at an interior date `m.castSucc`. -/
theorem callStripValue_castSucc (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (s : S) (m : Fin M_S) :
    callStripValue spotOf stepLaw K s m.castSucc =
      (∫ s', callStripValue spotOf stepLaw K s' m.succ ∂(stepLaw m s)) +
        max (spotOf m.castSucc s - K) 0 := by
  obtain ⟨k, hk_lt, hk, hsucc_sub, hm_fin⟩ := swingStepIndex_eq m
  rw [callStripValue, Fin.val_castSucc, hk, callStripBackward]
  simp only [hk_lt, ↓reduceDIte, hm_fin, callStripValue, hsucc_sub]

private lemma swingBackward_nonneg (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) :
    ∀ (k n : ℕ) (s : S), 0 ≤ swingBackward spotOf stepLaw K n k s
  | 0, 0, _ | 0, _ + 1, _ | _ + 1, 0, _ => by simp [swingBackward]
  | k + 1, n + 1, s => by
      dsimp only [swingBackward]
      split_ifs
      · exact le_max_of_le_left
          (integral_nonneg fun s' ↦ swingBackward_nonneg spotOf stepLaw K k (n + 1) s')
      · exact le_rfl

private lemma callStripBackward_nonneg (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) :
    ∀ (k : ℕ) (s : S), 0 ≤ callStripBackward spotOf stepLaw K k s
  | 0, _ => by simp [callStripBackward]
  | k + 1, s => by
      dsimp only [callStripBackward]
      split_ifs
      · exact add_nonneg (integral_nonneg fun s' ↦ callStripBackward_nonneg spotOf stepLaw K k s')
          (le_max_right _ _)
      · exact le_rfl

/-- **Nonnegativity of `swingValue`** for all dates, states, and exercise rights. -/
theorem swingValue_nonneg (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (n : ℕ) (s : S) (m : Fin (M_S + 1)) :
    0 ≤ swingValue spotOf stepLaw K n s m :=
  swingBackward_nonneg spotOf stepLaw K (M_S - (m : ℕ)) n s

/-- **Nonnegativity of `callStripValue`** for all dates and states. -/
theorem callStripValue_nonneg (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (s : S) (m : Fin (M_S + 1)) :
    0 ≤ callStripValue spotOf stepLaw K s m :=
  callStripBackward_nonneg spotOf stepLaw K (M_S - (m : ℕ)) s

/-- **Monotonicity of `swingValue` in remaining exercise rights**: having `n₁ ≤ n₂` remaining
rights yields at least as high an option value when transition integrals preserve order. -/
theorem swingValue_mono_rights (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ)
    (hint : ∀ (n : ℕ) (m : Fin M_S) (s : S),
      Integrable (fun s' ↦ swingValue spotOf stepLaw K n s' m.succ) (stepLaw m s))
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (s : S) (m : Fin (M_S + 1)) :
    swingValue spotOf stepLaw K n₁ s m ≤ swingValue spotOf stepLaw K n₂ s m := by
  have hint_back : ∀ (n : ℕ) {k : ℕ} (_ : k < M_S) (s : S),
      Integrable (fun s' ↦ swingBackward spotOf stepLaw K n k s')
        (stepLaw ⟨M_S - (k + 1), by omega⟩ s) := fun n k hk s ↦ by
    let mf : Fin M_S := ⟨M_S - (k + 1), by omega⟩
    simpa only [swingValue, show M_S - (mf.succ : ℕ) = k by simp only [mf, Fin.val_succ]; omega]
      using hint n mf s
  have hstep : ∀ (k n : ℕ) (s : S),
      swingBackward spotOf stepLaw K n k s ≤ swingBackward spotOf stepLaw K (n + 1) k s := by
    intro k; induction k with
    | zero => intro n s; cases n <;> simp [swingBackward]
    | succ k ih =>
        intro n s; cases n with
        | zero =>
            rw [swingBackward]; dsimp only [swingBackward]; split_ifs
            · exact le_max_of_le_left
                (integral_nonneg fun s' ↦ swingBackward_nonneg spotOf stepLaw K k 1 s')
            · exact le_rfl
        | succ n =>
            dsimp only [swingBackward]; split_ifs with hk
            · exact max_le_max
                (integral_mono (hint_back (n + 1) hk s) (hint_back (n + 2) hk s) (ih (n + 1)))
                (add_le_add (integral_mono (hint_back n hk s) (hint_back (n + 1) hk s) (ih n))
                  le_rfl)
            · exact le_rfl
  have hmono_back : ∀ (k a b : ℕ), a ≤ b → ∀ (s : S),
      swingBackward spotOf stepLaw K a k s ≤ swingBackward spotOf stepLaw K b k s := by
    intro k a b hab; induction hab with
    | refl => intro _; exact le_rfl
    | step _ ih => intro s; exact (ih s).trans (hstep k _ s)
  exact hmono_back (M_S - (m : ℕ)) n₁ n₂ hn s

/-- **Full-swing call-strip theorem (`Sabino_NCTS.tex`, line 968 `120-120` swing option)**:
whenever remaining exercise rights `n` cover all remaining dates (`M_S + 1 - (m : ℕ) ≤ n`),
exercising at every remaining date is optimal and `swingValue` coincides with `callStripValue`. -/
theorem swingValue_full_rights_eq_callStrip (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ)
    (hint : ∀ (n : ℕ) (m : Fin M_S) (s : S),
      Integrable (fun s' ↦ swingValue spotOf stepLaw K n s' m.succ) (stepLaw m s))
    (hint_strip : ∀ (m : Fin M_S) (s : S),
      Integrable (fun s' ↦ callStripValue spotOf stepLaw K s' m.succ) (stepLaw m s))
    {n : ℕ} {m : Fin (M_S + 1)} (hfull : M_S + 1 - (m : ℕ) ≤ n) (s : S) :
    swingValue spotOf stepLaw K n s m = callStripValue spotOf stepLaw K s m := by
  have hint_b : ∀ (n : ℕ) {k : ℕ} (_ : k < M_S) (s : S),
      Integrable (fun s' ↦ swingBackward spotOf stepLaw K n k s')
        (stepLaw ⟨M_S - (k + 1), by omega⟩ s) := fun n k hk s ↦ by
    let mf : Fin M_S := ⟨M_S - (k + 1), by omega⟩
    simpa only [swingValue, show M_S - (mf.succ : ℕ) = k by simp only [mf, Fin.val_succ]; omega]
      using hint n mf s
  have hint_sb : ∀ {k : ℕ} (_ : k < M_S) (s : S),
      Integrable (fun s' ↦ callStripBackward spotOf stepLaw K k s')
        (stepLaw ⟨M_S - (k + 1), by omega⟩ s) := fun {k} hk s ↦ by
    let mf : Fin M_S := ⟨M_S - (k + 1), by omega⟩
    simpa only [callStripValue, show M_S - (mf.succ : ℕ) = k by simp only [mf, Fin.val_succ]; omega]
      using hint_strip mf s
  have hle_b : ∀ (k n : ℕ) (s : S),
      swingBackward spotOf stepLaw K n k s ≤ callStripBackward spotOf stepLaw K k s := by
    intro k; induction k with
    | zero => intro n s; cases n <;> simp [swingBackward, callStripBackward]
    | succ k ih =>
        intro n s; cases n with
        | zero => rw [swingBackward]; exact callStripBackward_nonneg spotOf stepLaw K (k + 1) s
        | succ n =>
            dsimp only [swingBackward, callStripBackward]; split_ifs with hk
            · exact max_le
                ((integral_mono (hint_b (n + 1) hk s) (hint_sb hk s) (ih (n + 1))).trans
                  (le_add_of_nonneg_right (le_max_right _ _)))
                (add_le_add (integral_mono (hint_b n hk s) (hint_sb hk s) (ih n)) le_rfl)
            · exact le_rfl
  have hge_b : ∀ (k n : ℕ), k + 1 ≤ n → ∀ (s : S),
      callStripBackward spotOf stepLaw K k s ≤ swingBackward spotOf stepLaw K n k s := by
    intro k; induction k with
    | zero => intro n hn s; obtain ⟨n', rfl⟩ :=
      Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp [swingBackward, callStripBackward]
    | succ k ih =>
        intro n hn s; obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        dsimp only [swingBackward, callStripBackward]; split_ifs with hk
        · exact le_max_of_le_right (add_le_add (integral_mono (hint_sb hk s) (hint_b n' hk s)
            (fun s' ↦ ih n' (by omega) s')) le_rfl)
        · exact le_rfl
  exact le_antisymm (hle_b (M_S - (m : ℕ)) n s)
    (hge_b (M_S - (m : ℕ)) n (by have := m.isLt; omega) s)

end GeneralDP

section MarkovInstantiations

/-- **One-factor OU-SNTS spot Markov transition map**: given date step $t_m \le t_{m+1}$, current
spot $s$, forward curve $F_0$, risk-neutral drift $h$, mean reversion $b$, and driving innovation
$z$, the next spot price is
$F_0(m+1) \exp\bigl(h(m+1) + e^{-b(t_{m+1} - t_m)} (\log(s / F_0(m)) - h(m)) + z\bigr)$
when $s > 0$ (and $0$ otherwise). -/
def ouSNTSSpotNext {M_S : ℕ} (t : Fin (M_S + 1) → ℝ) (F₀ h : Fin (M_S + 1) → ℝ) (b : ℝ)
    (m : Fin M_S) (s z : ℝ) : ℝ :=
  if 0 < s then
    F₀ m.succ * Real.exp (h m.succ +
      Real.exp (-b * (t m.succ - t m.castSucc)) * (Real.log (s / F₀ m.castSucc) - h m.castSucc) +
      z)
  else 0

/-- Defining equation for `ouSNTSSpotNext`. -/
theorem ouSNTSSpotNext_def {M_S : ℕ} (t : Fin (M_S + 1) → ℝ) (F₀ h : Fin (M_S + 1) → ℝ)
    (b : ℝ) (m : Fin M_S) (s z : ℝ) :
    ouSNTSSpotNext t F₀ h b m s z =
      if 0 < s then
        F₀ m.succ * Real.exp (h m.succ +
          Real.exp (-b * (t m.succ - t m.castSucc)) *
            (Real.log (s / F₀ m.castSucc) - h m.castSucc) + z)
      else 0 := by rfl

/-- **Canonical one-factor OU-SNTS Markov transition law** on `ℝ`, pushed forward from the
exact innovation `ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc)` under `ntsLaw α ν`. -/
def ouSNTSSpotStepLaw {M_S : ℕ} (t : Fin (M_S + 1) → ℝ) (F₀ h : Fin (M_S + 1) → ℝ)
    (b σ α ν : ℝ) (m : Fin M_S) (s : ℝ) : Measure ℝ :=
  Measure.map
    (fun ω ↦ ouSNTSSpotNext t F₀ h b m s (ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc) ω))
    (ntsLaw α ν)

/-- Defining equation for `ouSNTSSpotStepLaw`. -/
theorem ouSNTSSpotStepLaw_def {M_S : ℕ} (t : Fin (M_S + 1) → ℝ) (F₀ h : Fin (M_S + 1) → ℝ)
    (b σ α ν : ℝ) (m : Fin M_S) (s : ℝ) :
    ouSNTSSpotStepLaw t F₀ h b σ α ν m s =
      Measure.map
        (fun ω ↦ ouSNTSSpotNext t F₀ h b m s
          (ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc) ω))
        (ntsLaw α ν) := by rfl

private lemma measurable_ouSNTSSpotNext_comp {M_S : ℕ} (t F₀ h : Fin (M_S + 1) → ℝ)
    {b σ α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) {m : Fin M_S}
    (ht : t m.castSucc ≤ t m.succ) (s : ℝ) :
    Measurable (fun ω ↦ ouSNTSSpotNext t F₀ h b m s
      (ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc) ω)) := by
  have hmZ : Measurable (ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc)) := by
    rw [ouSNTSIntegral_def]
    exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν)
      (sub_nonneg.mpr ht)
  by_cases hs : 0 < s
  · simp only [ouSNTSSpotNext_def, hs, ↓reduceIte]; fun_prop
  · simp only [ouSNTSSpotNext_def, hs, ↓reduceIte]; exact measurable_const

/-- `ouSNTSSpotStepLaw` is a probability measure for every transition step `m` and state `s`. -/
theorem isProbabilityMeasure_ouSNTSSpotStepLaw {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ) (m : Fin M_S) (s : ℝ) :
    IsProbabilityMeasure (ouSNTSSpotStepLaw t F₀ h b σ α ν m s) := by
  rw [ouSNTSSpotStepLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_ouSNTSSpotNext_comp t F₀ h hα0 hα1 hν (ht m) s).aemeasurable).mpr inferInstance

/-- **Exact transition-law consistency** between `ouSNTSSpotStepLaw` and the global OU-SNTS
spot model $S(t) = F_0(t) e^{h(t) + N(t)}$ conditioned on $S(t_m) = s > 0$. -/
theorem hasLaw_ouSNTSSpot_transition {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (ht0 : 0 ≤ t 0) (ht_mono : Monotone t) (hF₀ : ∀ j, 0 < F₀ j) (m : Fin M_S)
    {n₀ : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ}
    (hm_n0 : Measurable n₀)
    (hind_n0 : IndepFun n₀ (fun ω (u : ℝ≥0) ↦ ntsProcess 0 σ α ν u ω) (ntsLaw α ν))
    {s : ℝ} (hs : 0 < s) :
    let X : Fin (M_S + 1) → (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
      fun j ω ↦ ouSNTSProcess b σ α ν n₀ (t j) ω
    let S : Fin (M_S + 1) → (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ) → ℝ :=
      fun j ω ↦ F₀ j * Real.exp (h j + X j ω)
    Measure.map (fun ω ↦ F₀ m.succ * Real.exp (h m.succ +
      Real.exp (-b * (t m.succ - t m.castSucc)) * (Real.log (s / F₀ m.castSucc) - h m.castSucc) +
      ouIncrement b (ntsProcess 0 σ α ν) (t m.castSucc) (t m.succ) ω)) (ntsLaw α ν) =
      ouSNTSSpotStepLaw t F₀ h b σ α ν m s ∧
    (∀ ω, S m.castSucc ω = s →
      S m.succ ω = F₀ m.succ * Real.exp (h m.succ +
        Real.exp (-b * (t m.succ - t m.castSucc)) *
          (Real.log (s / F₀ m.castSucc) - h m.castSucc) +
        ouIncrement b (ntsProcess 0 σ α ν) (t m.castSucc) (t m.succ) ω)) ∧
    IndepFun (S m.castSucc)
      (ouIncrement b (ntsProcess 0 σ α ν) (t m.castSucc) (t m.succ)) (ntsLaw α ν) := by
  intro X S
  have hlevy := isLevyProcess_ntsProcess 0 σ hα0 hα1 hν
  have hm_cast : 0 ≤ t m.castSucc := ht0.trans (ht_mono (Fin.zero_le _))
  have hcast_succ : t m.castSucc ≤ t m.succ := ht_mono (Fin.castSucc_le_succ m)
  have hm_inc := measurable_ouIncrement b hlevy hm_cast hcast_succ
  let g : ℝ → ℝ := fun z ↦ F₀ m.succ * Real.exp (h m.succ +
    Real.exp (-b * (t m.succ - t m.castSucc)) * (Real.log (s / F₀ m.castSucc) - h m.castSucc) + z)
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · rw [ouSNTSSpotStepLaw_def]
    simp only [ouSNTSSpotNext_def, hs, ↓reduceIte, ouSNTSIntegral_def]
    change Measure.map (g ∘ _) _ = Measure.map (g ∘ _) _
    rw [← Measure.map_map hg_meas hm_inc,
      (identDistrib_ouIncrement b hlevy hm_cast hcast_succ).map_eq,
      Measure.map_map hg_meas (measurable_ouIntegralProcess b hlevy (sub_nonneg.mpr hcast_succ))]
  · intro ω hS_eq
    have hlog_eq : Real.log (s / F₀ m.castSucc) - h m.castSucc = X m.castSucc ω := by
      rw [← hS_eq]; dsimp only [S]
      rw [mul_div_cancel_left₀ _ (hF₀ m.castSucc).ne', Real.log_exp]; ring
    have hX_succ : X m.succ ω = Real.exp (-b * (t m.succ - t m.castSucc)) * X m.castSucc ω +
        ouIncrement b (ntsProcess 0 σ α ν) (t m.castSucc) (t m.succ) ω := by
      dsimp only [X]; rw [ouSNTSProcess_def]
      exact ouProcess_eq_exp_mul_add_ouIncrement b n₀ (hlevy.isCadlag ω) hm_cast hcast_succ
    dsimp only [S]; rw [hlog_eq, hX_succ]; congr 2; ring
  · rw [show S m.castSucc = (fun x : ℝ ↦ F₀ m.castSucc * Real.exp (h m.castSucc + x)) ∘
        (ouProcess b n₀ (ntsProcess 0 σ α ν) (t m.castSucc)) by
      ext ω; dsimp only [S, X, Function.comp_apply]; rw [ouSNTSProcess_def]]
    exact (indepFun_ouProcess_ouIncrement b hlevy hm_n0 hind_n0 hm_cast hcast_succ).comp
      (by fun_prop) measurable_id

/-- **Integrability of linear-growth payoffs under `ouSNTSSpotStepLaw`** when
$\frac{1}{2} \sigma^2 < \frac{1 - \alpha}{\nu}$ (`Sabino_NCTS.tex`, Eq. (4.3)). -/
theorem integrable_of_linearGrowth_ouSNTSSpotStepLaw {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hcrit : σ ^ 2 / 2 < (1 - α) / ν) (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ)
    (hF₀ : ∀ j, 0 < F₀ j) (m : Fin M_S) (s : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → |f x| ≤ C * (1 + x)) :
    Integrable f (ouSNTSSpotStepLaw t F₀ h b σ α ν m s) := by
  obtain ⟨C, hC⟩ := hf_bound
  have hm_map := measurable_ouSNTSSpotNext_comp t F₀ h (b := b) (σ := σ) hα0 hα1 hν (ht m) s
  rw [ouSNTSSpotStepLaw_def,
    integrable_map_measure hf_meas.aestronglyMeasurable hm_map.aemeasurable]
  have hint_exp := integrable_exp_mul_ouSNTSIntegral (s := 1) hb hα0 hα1 hν
    (sub_nonneg.mpr (ht m)) (by simpa using hcrit) (t := t m.succ - t m.castSucc)
  by_cases hs : 0 < s
  · let a := F₀ m.succ * Real.exp (h m.succ +
      Real.exp (-b * (t m.succ - t m.castSucc)) * (Real.log (s / F₀ m.castSucc) - h m.castSucc))
    refine (((integrable_const (1 : ℝ)).add (hint_exp.const_mul a)).const_mul (max C 0)).mono'
      (hf_meas.comp hm_map).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hnext_eq : ouSNTSSpotNext t F₀ h b m s
        (ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc) ω) =
        a * Real.exp (1 * ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc) ω) := by
      simp only [ouSNTSSpotNext_def, hs, ↓reduceIte, a, Real.exp_add, one_mul]; ring
    rw [Function.comp_apply, hnext_eq, Real.norm_eq_abs]
    have ha : 0 ≤ a := mul_nonneg (hF₀ m.succ).le (Real.exp_nonneg _)
    exact (hC _ (mul_nonneg (mul_nonneg (hF₀ m.succ).le (Real.exp_nonneg _))
      (Real.exp_nonneg _))).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  · rw [show (f ∘ fun ω ↦ ouSNTSSpotNext t F₀ h b m s
        (ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc) ω)) = fun _ ↦ f 0 by
      ext ω; simp [Function.comp_apply, ouSNTSSpotNext_def, hs]]
    exact integrable_const _

private lemma measurable_ouSNTSSpotNext_prod {M_S : ℕ} (t F₀ h : Fin (M_S + 1) → ℝ)
    (b : ℝ) (m : Fin M_S) :
    Measurable (fun p : ℝ × ℝ ↦ ouSNTSSpotNext t F₀ h b m p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ ouSNTSSpotNext t F₀ h b m p.1 p.2) = fun p : ℝ × ℝ ↦
      if 0 < p.1 then F₀ m.succ * Real.exp (h m.succ +
        Real.exp (-b * (t m.succ - t m.castSucc)) *
          (Real.log (p.1 / F₀ m.castSucc) - h m.castSucc) + p.2) else 0 from rfl]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop)
    measurable_const

private lemma rpow_le_one_add_of_nonneg {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 ≤ s) :
    s ^ q ≤ 1 + s := by
  rcases le_or_gt s 1 with h1 | h1
  · exact (Real.rpow_le_one hs h1 hq0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le h1.le hq1).trans (by rw [Real.rpow_one]; linarith)

private lemma linearGrowth_integral_ouSNTSSpotStepLaw {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hcrit : σ ^ 2 / 2 < (1 - α) / ν) (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ)
    (hF₀ : ∀ j, 0 < F₀ j) (m : Fin M_S) {f : ℝ → ℝ} (hf_meas : Measurable f)
    {C_f : ℝ} (_ : 0 ≤ C_f) (hC_f : ∀ x, 0 ≤ x → |f x| ≤ C_f * (1 + x)) :
    Measurable (fun s ↦ ∫ s', f s' ∂ouSNTSSpotStepLaw t F₀ h b σ α ν m s) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 ≤ s →
      |∫ s', f s' ∂ouSNTSSpotStepLaw t F₀ h b σ α ν m s| ≤ M * (1 + s) := by
  let Z := ouSNTSIntegral b σ α ν (t m.succ - t m.castSucc)
  have hmZ : Measurable Z := by
    dsimp only [Z]; rw [ouSNTSIntegral_def]
    exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν)
      (sub_nonneg.mpr (ht m))
  have hint_eq : ∀ s : ℝ, (∫ s', f s' ∂ouSNTSSpotStepLaw t F₀ h b σ α ν m s) =
      ∫ ω, f (ouSNTSSpotNext t F₀ h b m s (Z ω)) ∂(ntsLaw α ν) := fun s ↦ by
    rw [ouSNTSSpotStepLaw_def]
    exact integral_map (measurable_ouSNTSSpotNext_comp t F₀ h hα0 hα1 hν (ht m) s).aemeasurable
      hf_meas.aestronglyMeasurable
  have hmeas : Measurable (fun s ↦ ∫ s', f s' ∂ouSNTSSpotStepLaw t F₀ h b σ α ν m s) := by
    rw [show (fun s ↦ ∫ s', f s' ∂ouSNTSSpotStepLaw t F₀ h b σ α ν m s) =
        fun s ↦ ∫ ω, f (ouSNTSSpotNext t F₀ h b m s (Z ω)) ∂(ntsLaw α ν) from funext hint_eq]
    have hsm : StronglyMeasurable
        (Function.uncurry fun s ω ↦ f (ouSNTSSpotNext t F₀ h b m s (Z ω))) :=
      (hf_meas.comp ((measurable_ouSNTSSpotNext_prod t F₀ h b m).comp
        (measurable_fst.prodMk (hmZ.comp measurable_snd)))).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  refine ⟨hmeas, ?_⟩
  have hint_exp := integrable_exp_mul_ouSNTSIntegral (s := 1) hb hα0 hα1 hν
    (sub_nonneg.mpr (ht m)) (by simpa using hcrit)
  let q := Real.exp (-b * (t m.succ - t m.castSucc))
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht m])
  let K₁ := F₀ m.succ * Real.exp (h m.succ - q * h m.castSucc) * (F₀ m.castSucc) ^ (-q)
  let E_Z := ∫ ω, Real.exp (1 * Z ω) ∂(ntsLaw α ν)
  have hK₁0 : 0 ≤ K₁ := mul_nonneg (mul_nonneg (hF₀ m.succ).le (Real.exp_nonneg _))
    (Real.rpow_nonneg (hF₀ m.castSucc).le _)
  have hEZ0 : 0 ≤ E_Z := integral_nonneg fun _ ↦ Real.exp_nonneg _
  let M := max (C_f * (1 + K₁ * E_Z)) (|f 0|)
  refine ⟨M, le_max_of_le_right (abs_nonneg _), fun s hs ↦ ?_⟩
  by_cases hs_pos : 0 < s
  · have hnext_eq (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :
        ouSNTSSpotNext t F₀ h b m s (Z ω) = K₁ * s ^ q * Real.exp (1 * Z ω) := by
      simp only [ouSNTSSpotNext_def, hs_pos, ↓reduceIte, K₁, q]
      rw [Real.log_div hs_pos.ne' (hF₀ m.castSucc).ne',
        show h m.succ + q * (Real.log s - Real.log (F₀ m.castSucc) - h m.castSucc) + Z ω =
          (h m.succ - q * h m.castSucc) + (q * Real.log s) + (-(q * Real.log (F₀ m.castSucc))) +
            1 * Z ω by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, mul_comm q (Real.log s),
        ← Real.rpow_def_of_pos hs_pos,
        show -(q * Real.log (F₀ m.castSucc)) = Real.log (F₀ m.castSucc) * (-q) by ring,
        ← Real.rpow_def_of_pos (hF₀ m.castSucc)]; ring
    have hint_step : Integrable (fun ω ↦ f (ouSNTSSpotNext t F₀ h b m s (Z ω))) (ntsLaw α ν) := by
      have hi := integrable_of_linearGrowth_ouSNTSSpotStepLaw (h := h) hb hα0 hα1 hν hcrit ht hF₀
        m s hf_meas ⟨C_f, hC_f⟩
      rwa [ouSNTSSpotStepLaw_def, integrable_map_measure hf_meas.aestronglyMeasurable
        (measurable_ouSNTSSpotNext_comp t F₀ h hα0 hα1 hν (ht m) s).aemeasurable] at hi
    rw [hint_eq s]
    have habs_le : |∫ ω, f (ouSNTSSpotNext t F₀ h b m s (Z ω)) ∂(ntsLaw α ν)| ≤
        C_f * (1 + K₁ * s ^ q * E_Z) := by
      calc |∫ ω, f (ouSNTSSpotNext t F₀ h b m s (Z ω)) ∂(ntsLaw α ν)|
        _ ≤ ∫ ω, C_f * (1 + K₁ * s ^ q * Real.exp (1 * Z ω)) ∂(ntsLaw α ν) :=
            abs_integral_le_integral_abs.trans
              (integral_mono hint_step.abs
                (((integrable_const (1 : ℝ)).add (hint_exp.const_mul (K₁ * s ^ q))).const_mul C_f)
                fun ω ↦ by rw [hnext_eq ω]; exact hC_f _ (by positivity))
        _ = C_f * (1 + K₁ * s ^ q * E_Z) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hint_exp.const_mul _),
              integral_const, probReal_univ, one_smul, integral_const_mul]
    have hs_pow := rpow_le_one_add_of_nonneg (Real.exp_pos _).le hq1 hs
    have h1_le : 1 ≤ 1 + s := by linarith
    exact habs_le.trans ((by gcongr : C_f * (1 + K₁ * s ^ q * E_Z) ≤
        C_f * ((1 + s) + K₁ * (1 + s) * E_Z)).trans
      ((by ring : C_f * ((1 + s) + K₁ * (1 + s) * E_Z) = C_f * (1 + K₁ * E_Z) * (1 + s)).trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))))
  · rw [hint_eq s, show (fun ω ↦ f (ouSNTSSpotNext t F₀ h b m s (Z ω))) = fun _ ↦ f 0 by
      ext ω; simp [ouSNTSSpotNext_def, hs_pos], integral_const, probReal_univ, one_smul]
    exact (mul_one |f 0|).symm.trans_le
      (mul_le_mul (le_max_right _ _) (by linarith) zero_le_one (le_max_of_le_right (abs_nonneg _)))

private lemma payoff_linear_bound {K x : ℝ} (hx : 0 ≤ x) :
    max (x - K) 0 ≤ max 1 |K| * (1 + x) := by
  refine max_le ?_ (mul_nonneg (le_max_of_le_left zero_le_one) (by linarith))
  have ha : 1 ≤ max 1 |K| := le_max_left 1 |K|
  have hb' : |K| ≤ max 1 |K| := le_max_right 1 |K|
  nlinarith [neg_abs_le K]

private lemma swingBackward_ouSNTSSpot_props {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν K : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hcrit : σ ^ 2 / 2 < (1 - α) / ν) (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ)
    (hF₀ : ∀ j, 0 < F₀ j) :
    ∀ (k n : ℕ),
      Measurable (swingBackward (fun _ s ↦ s) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K n k) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
        |swingBackward (fun _ s ↦ s) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K n k x| ≤ C * (1 + x) := by
  let law := ouSNTSSpotStepLaw t F₀ h b σ α ν
  intro k
  induction k with
  | zero =>
      intro n
      cases n with
      | zero => exact ⟨measurable_const, 0, le_rfl, fun _ _ ↦ by simp [swingBackward]⟩
      | succ n =>
          refine ⟨(measurable_id.sub measurable_const).max measurable_const,
            max 1 |K|, le_max_of_le_left zero_le_one, fun x hx ↦ ?_⟩
          rw [swingBackward, abs_of_nonneg (le_max_right _ _)]; exact payoff_linear_bound hx
  | succ k ih =>
      intro n
      cases n with
      | zero => exact ⟨measurable_const, 0, le_rfl, fun _ _ ↦ by simp [swingBackward]⟩
      | succ n =>
          by_cases hk : k < M_S
          · let mf : Fin M_S := ⟨M_S - (k + 1), by omega⟩
            obtain ⟨hm1, C₁, hC₁0, hC₁⟩ := ih (n + 1)
            obtain ⟨hm0, C₀, hC₀0, hC₀⟩ := ih n
            obtain ⟨hm_int1, M₁, hM₁0, hM₁⟩ := linearGrowth_integral_ouSNTSSpotStepLaw hb hα0 hα1 hν
              hcrit ht hF₀ mf hm1 hC₁0 hC₁
            obtain ⟨hm_int0, M₀, hM₀0, hM₀⟩ := linearGrowth_integral_ouSNTSSpotStepLaw hb hα0 hα1 hν
              hcrit ht hF₀ mf hm0 hC₀0 hC₀
            have hm_tot : Measurable (swingBackward (fun _ s ↦ s) law K (n + 1) (k + 1)) := by
              rw [show swingBackward (fun _ s ↦ s) law K (n + 1) (k + 1) = fun s ↦ max
                  (∫ s', swingBackward (fun _ s ↦ s) law K (n + 1) k s' ∂law mf s)
                  ((∫ s', swingBackward (fun _ s ↦ s) law K n k s' ∂law mf s) + max (s - K) 0) by
                ext s; dsimp only [swingBackward]; simp only [hk, ↓reduceDIte]; rfl]
              exact hm_int1.max
                (hm_int0.add ((measurable_id.sub measurable_const).max measurable_const))
            refine ⟨hm_tot, max M₁ (M₀ + max 1 |K|), le_max_of_le_left hM₁0, fun s hs ↦ ?_⟩
            rw [abs_of_nonneg (swingBackward_nonneg _ _ _ _ _ _)]
            dsimp only [swingBackward]; simp only [hk, ↓reduceDIte]
            refine max_le ((le_abs_self _).trans ((hM₁ s hs).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))) ?_
            calc (∫ s', swingBackward (fun _ (x : ℝ) ↦ x) law K n k s' ∂law mf s) + max (s - K) 0
              _ ≤ M₀ * (1 + s) + max 1 |K| * (1 + s) :=
                  add_le_add ((le_abs_self _).trans (hM₀ s hs)) (payoff_linear_bound hs)
              _ = (M₀ + max 1 |K|) * (1 + s) := by ring
              _ ≤ max M₁ (M₀ + max 1 |K|) * (1 + s) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
          · rw [show swingBackward (fun _ s ↦ s) law K (n + 1) (k + 1) = fun _ ↦ 0 by
              ext s; dsimp only [swingBackward]; simp only [hk, ↓reduceDIte]]
            exact ⟨measurable_const, 0, le_rfl, fun _ _ ↦ by simp⟩

private lemma callStripBackward_ouSNTSSpot_props {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν K : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hcrit : σ ^ 2 / 2 < (1 - α) / ν) (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ)
    (hF₀ : ∀ j, 0 < F₀ j) :
    ∀ (k : ℕ),
      Measurable (callStripBackward (fun _ s ↦ s) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K k) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
        |callStripBackward (fun _ s ↦ s) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K k x| ≤
          C * (1 + x) := by
  let law := ouSNTSSpotStepLaw t F₀ h b σ α ν
  intro k
  induction k with
  | zero =>
      refine ⟨(measurable_id.sub measurable_const).max measurable_const,
        max 1 |K|, le_max_of_le_left zero_le_one, fun x hx ↦ ?_⟩
      rw [callStripBackward, abs_of_nonneg (le_max_right _ _)]; exact payoff_linear_bound hx
  | succ k ih =>
      by_cases hk : k < M_S
      · let mf : Fin M_S := ⟨M_S - (k + 1), by omega⟩
        obtain ⟨hm0, C₀, hC₀0, hC₀⟩ := ih
        obtain ⟨hm_int, M₀, hM₀0, hM₀⟩ := linearGrowth_integral_ouSNTSSpotStepLaw hb hα0 hα1 hν
          hcrit ht hF₀ mf hm0 hC₀0 hC₀
        have hm_tot : Measurable (callStripBackward (fun _ s ↦ s) law K (k + 1)) := by
          rw [show callStripBackward (fun _ s ↦ s) law K (k + 1) = fun s ↦
              (∫ s', callStripBackward (fun _ s ↦ s) law K k s' ∂law mf s) + max (s - K) 0 by
            ext s; dsimp only [callStripBackward]; simp only [hk, ↓reduceDIte]; rfl]
          exact hm_int.add ((measurable_id.sub measurable_const).max measurable_const)
        refine ⟨hm_tot, M₀ + max 1 |K|, by positivity, fun s hs ↦ ?_⟩
        rw [abs_of_nonneg (callStripBackward_nonneg _ _ _ _ _)]
        dsimp only [callStripBackward]; simp only [hk, ↓reduceDIte]
        calc (∫ s', callStripBackward (fun _ (x : ℝ) ↦ x) law K k s' ∂law mf s) + max (s - K) 0
          _ ≤ M₀ * (1 + s) + max 1 |K| * (1 + s) :=
              add_le_add ((le_abs_self _).trans (hM₀ s hs)) (payoff_linear_bound hs)
          _ = (M₀ + max 1 |K|) * (1 + s) := by ring
      · rw [show callStripBackward (fun _ s ↦ s) law K (k + 1) = fun _ ↦ 0 by
            ext s; dsimp only [callStripBackward]; simp only [hk, ↓reduceDIte]]
        exact ⟨measurable_const, 0, le_rfl, fun _ _ ↦ by simp⟩

/-- **Automatic integrability of `swingValue`** under the canonical one-factor OU-SNTS
transition law when $\frac{1}{2}\sigma^2 < \frac{1-\alpha}{\nu}$. -/
theorem integrable_swingValue_ouSNTSSpotStepLaw {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hcrit : σ ^ 2 / 2 < (1 - α) / ν) (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ)
    (hF₀ : ∀ j, 0 < F₀ j) (K : ℝ) (n : ℕ) (m : Fin M_S) (s : ℝ) :
    Integrable (fun s' ↦ swingValue (fun _ x ↦ x) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K n s' m.succ)
      (ouSNTSSpotStepLaw t F₀ h b σ α ν m s) := by
  obtain ⟨hm, C, _, hC⟩ := swingBackward_ouSNTSSpot_props (K := K) hb hα0 hα1 hν hcrit ht hF₀
    (M_S - (m.succ : ℕ)) n
  exact integrable_of_linearGrowth_ouSNTSSpotStepLaw hb hα0 hα1 hν hcrit ht hF₀ m s hm ⟨C, hC⟩

/-- **Monotonicity in remaining rights for the one-factor OU-SNTS swing option**. -/
theorem swingValue_ouSNTSSpot_mono_rights {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hcrit : σ ^ 2 / 2 < (1 - α) / ν) (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ)
    (hF₀ : ∀ j, 0 < F₀ j) (K : ℝ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (s : ℝ) (m : Fin (M_S + 1)) :
    swingValue (fun _ x ↦ x) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K n₁ s m ≤
      swingValue (fun _ x ↦ x) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K n₂ s m :=
  swingValue_mono_rights (fun _ x ↦ x) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K
    (fun n mf sf ↦ integrable_swingValue_ouSNTSSpotStepLaw hb hα0 hα1 hν hcrit ht hF₀ K n mf sf)
    hn s m

/-- **Full-swing call-strip identity (`120-120` swing contract) for the OU-SNTS spot model**. -/
theorem swingValue_ouSNTSSpot_full_rights_eq_callStrip {M_S : ℕ} {t F₀ h : Fin (M_S + 1) → ℝ}
    {b σ α ν : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν)
    (hcrit : σ ^ 2 / 2 < (1 - α) / ν) (ht : ∀ m : Fin M_S, t m.castSucc ≤ t m.succ)
    (hF₀ : ∀ j, 0 < F₀ j) (K : ℝ) {n : ℕ} {m : Fin (M_S + 1)} (hfull : M_S + 1 - (m : ℕ) ≤ n)
    (s : ℝ) :
    swingValue (fun _ x ↦ x) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K n s m =
      callStripValue (fun _ x ↦ x) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K s m := by
  refine swingValue_full_rights_eq_callStrip (fun _ x ↦ x) (ouSNTSSpotStepLaw t F₀ h b σ α ν) K
    (fun n' mf sf ↦ integrable_swingValue_ouSNTSSpotStepLaw hb hα0 hα1 hν hcrit ht hF₀ K n' mf sf)
    (fun mf sf ↦ ?_) hfull s
  obtain ⟨hm, C, _, hC⟩ := callStripBackward_ouSNTSSpot_props (K := K) hb hα0 hα1 hν hcrit ht hF₀
    (M_S - (mf.succ : ℕ))
  exact integrable_of_linearGrowth_ouSNTSSpotStepLaw hb hα0 hα1 hν hcrit ht hF₀ mf sf hm ⟨C, hC⟩

end MarkovInstantiations

section SwingErratum

variable {M_S : ℕ} {S : Type*} [MeasurableSpace S]

private def swingUnDecrementedBackward (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, s => max (spotOf (Fin.last M_S) s - K) 0
  | n + 1, k + 1, s =>
      if hk : k < M_S then
        let m : Fin M_S := ⟨M_S - (k + 1), by omega⟩
        max (∫ s', swingUnDecrementedBackward spotOf stepLaw K (n + 1) k s' ∂(stepLaw m s))
          ((∫ s', swingUnDecrementedBackward spotOf stepLaw K (n + 1) k s' ∂(stepLaw m s)) +
            max (spotOf m.castSucc s - K) 0)
      else 0

/-- **Literal (un-decremented) swing Bellman recursion from `\label{eq:swing}` (line 952)**:
keeps remaining exercise rights at `n + 1` in the exercise branch instead of decrementing to `n`.
-/
def swingValueUnDecremented (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (n : ℕ) (s : S) (m : Fin (M_S + 1)) : ℝ :=
  swingUnDecrementedBackward spotOf stepLaw K n (M_S - (m : ℕ)) s

/-- At zero remaining rights, `swingValueUnDecremented` vanishes identically. -/
@[simp, grind =] theorem swingValueUnDecremented_zero_rights (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (s : S) (m : Fin (M_S + 1)) :
    swingValueUnDecremented spotOf stepLaw K 0 s m = 0 := by
  simp [swingValueUnDecremented, swingUnDecrementedBackward]

/-- At terminal maturity date `Fin.last M_S`, `swingValueUnDecremented` equals $(S(T) - K)^+$. -/
@[simp, grind =] theorem swingValueUnDecremented_last (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (n : ℕ) (s : S) :
    swingValueUnDecremented spotOf stepLaw K (n + 1) s (Fin.last M_S) =
      max (spotOf (Fin.last M_S) s - K) 0 := by
  simp [swingValueUnDecremented, swingUnDecrementedBackward]

/-- Literal backward recursion from `Sabino_NCTS.tex`, `\label{eq:swing}` (line 952) without
decrementing `n + 1`. -/
theorem swingValueUnDecremented_castSucc (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (n : ℕ) (s : S) (m : Fin M_S) :
    swingValueUnDecremented spotOf stepLaw K (n + 1) s m.castSucc =
      max (∫ s', swingValueUnDecremented spotOf stepLaw K (n + 1) s' m.succ ∂(stepLaw m s))
        ((∫ s', swingValueUnDecremented spotOf stepLaw K (n + 1) s' m.succ ∂(stepLaw m s)) +
          max (spotOf m.castSucc s - K) 0) := by
  obtain ⟨k, hk_lt, hk, hsucc_sub, hm_fin⟩ := swingStepIndex_eq m
  rw [swingValueUnDecremented, Fin.val_castSucc, hk, swingUnDecrementedBackward]
  simp only [hk_lt, ↓reduceDIte, hm_fin, swingValueUnDecremented, hsucc_sub]

/-- Because `swingValueUnDecremented` fails to decrement remaining exercise rights on exercise,
even with `n = 1` right left (`n + 1 = 1`) it degenerates to `callStripValue`. -/
theorem swingValueUnDecremented_succ_eq_callStripValue (spotOf : Fin (M_S + 1) → S → ℝ)
    (stepLaw : Fin M_S → S → Measure S) (K : ℝ) (n : ℕ) (s : S) (m : Fin (M_S + 1)) :
    swingValueUnDecremented spotOf stepLaw K (n + 1) s m =
      callStripValue spotOf stepLaw K s m := by
  have hback : ∀ (k : ℕ) (s : S),
      swingUnDecrementedBackward spotOf stepLaw K (n + 1) k s =
        callStripBackward spotOf stepLaw K k s := by
    intro k
    induction k with
    | zero => intro s; simp [swingUnDecrementedBackward, callStripBackward]
    | succ k ih =>
        intro s
        dsimp only [swingUnDecrementedBackward, callStripBackward]
        split_ifs
        · simp_rw [ih]
          exact max_eq_right (le_add_of_nonneg_right (le_max_right _ _))
        · rfl
  exact hback (M_S - (m : ℕ)) s

/-- **Erratum witness (`Sabino_NCTS.tex`, line 952)**: on a concrete 2-date
($M_S = 1$) risk-neutral OU-SNTS spot model ($t = ![0, 1]$, $F_0 = 20$, $K = 23 / 2$, $s_0 = 20$,
$b = 1$, $\sigma = 1 / 5$, $\alpha = 1 / 2$, $\nu = 1 / 2$) with a single exercise right ($n = 1$),
literally evaluating `\label{eq:swing}` without decrementing $n$ strictly overprices the swing
option because it collects both the immediate payoff $(20 - 23/2)^+ = 17/2$ and the continuation
call expectation $\mathbb{E}[(S(t_1) - K)^+ \mid S(t_0) = 20] > 0$. -/
theorem swingValueUnDecremented_gt_swingValue :
    let t : Fin 2 → ℝ := ![0, 1]
    let F₀ : Fin 2 → ℝ := ![20, 20]
    let c₀ : ℝ := cgf (ouSNTSIntegral 1 (1 / 5) (1 / 2) (1 / 2) 1) (ntsLaw (1 / 2) (1 / 2)) 1
    let h : Fin 2 → ℝ := ![0, -c₀]
    let stepLaw := ouSNTSSpotStepLaw t F₀ h 1 (1 / 5) (1 / 2) (1 / 2)
    swingValue (fun _ x ↦ x) stepLaw (23 / 2) 1 20 0 <
      swingValueUnDecremented (fun _ x ↦ x) stepLaw (23 / 2) 1 20 0 := by
  intro t F₀ c₀ h stepLaw
  have hb : (0 : ℝ) < 1 := one_pos
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hν : (0 : ℝ) < 1 / 2 := by norm_num
  have hcrit : (1 / 5 : ℝ) ^ 2 / 2 < (1 - 1 / 2) / (1 / 2) := by norm_num
  have ht_step : ∀ m : Fin 1, t m.castSucc ≤ t m.succ := fun m ↦ by fin_cases m; simp [t]
  have hF₀_pos : ∀ j : Fin 2, 0 < F₀ j := fun j ↦ by fin_cases j <;> simp [F₀]
  let m₀ : Fin 1 := 0
  have := isProbabilityMeasure_ouSNTSSpotStepLaw (t := t) (F₀ := F₀) (h := h)
    (b := 1) (σ := 1 / 5) hα0 hα1 hν ht_step m₀ 20
  have hint_exp := integrable_exp_mul_ouSNTSIntegral (s := 1) hb hα0 hα1 hν zero_le_one
    (by norm_num) (σ := 1 / 5)
  have hev_step : (∫ s', s' ∂stepLaw m₀ 20) = 20 := by
    dsimp only [stepLaw]; rw [ouSNTSSpotStepLaw_def, integral_map (f := fun x : ℝ ↦ x)
      (measurable_ouSNTSSpotNext_comp t F₀ h hα0 hα1 hν (ht_step m₀) 20).aemeasurable
      measurable_id.aestronglyMeasurable]
    have hcongr : (∫ ω, ouSNTSSpotNext t F₀ h 1 m₀ 20
        (ouSNTSIntegral 1 (1 / 5) (1 / 2) (1 / 2) (t m₀.succ - t m₀.castSucc) ω)
        ∂ntsLaw (1 / 2) (1 / 2)) =
        (20 * Real.exp (-c₀)) *
          ∫ ω, Real.exp (1 * ouSNTSIntegral 1 (1 / 5) (1 / 2) (1 / 2) 1 ω)
            ∂ntsLaw (1 / 2) (1 / 2) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [ouSNTSSpotNext_def, show (0 : ℝ) < 20 by norm_num, ↓reduceIte,
        show m₀.castSucc = (0 : Fin 2) from rfl, show m₀.succ = (1 : Fin 2) from rfl, t, F₀, h]
      norm_num; rw [Real.exp_add]; ring
    rw [hcongr, show (∫ ω, Real.exp (1 * ouSNTSIntegral 1 (1 / 5) (1 / 2) (1 / 2) 1 ω)
        ∂ntsLaw (1 / 2) (1 / 2)) = Real.exp c₀ by
      dsimp only [c₀, cgf]; rw [← mgf, Real.exp_log (mgf_pos hint_exp)],
      mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hint_id : Integrable (fun s' : ℝ ↦ s') (stepLaw m₀ 20) :=
    integrable_of_linearGrowth_ouSNTSSpotStepLaw hb hα0 hα1 hν hcrit ht_step hF₀_pos m₀ 20
      measurable_id ⟨1, fun x hx ↦ by rw [abs_of_nonneg hx]; linarith⟩
  have hint_pay : Integrable (fun s' : ℝ ↦ max (s' - 23 / 2) 0) (stepLaw m₀ 20) :=
    integrable_of_linearGrowth_ouSNTSSpotStepLaw hb hα0 hα1 hν hcrit ht_step hF₀_pos m₀ 20
      ((measurable_id.sub measurable_const).max measurable_const)
      ⟨23 / 2 + 1, fun x hx ↦ by
        rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith) (by positivity)⟩
  let C₁ : ℝ := ∫ s', max (s' - 23 / 2) 0 ∂(stepLaw m₀ 20)
  have hC₁_ge : 17 / 2 ≤ C₁ := by
    calc (17 / 2 : ℝ) = ∫ s', (s' - 23 / 2) ∂(stepLaw m₀ 20) := by
          rw [integral_sub hint_id (integrable_const _), integral_const, probReal_univ, one_smul,
            hev_step]; norm_num
      _ ≤ C₁ := integral_mono (hint_id.sub (integrable_const _)) hint_pay fun _ ↦ le_max_left _ _
  have h_swing : swingValue (fun _ x ↦ x) stepLaw (23 / 2) 1 20 0 =
      max C₁ (0 + max ((20 : ℝ) - 23 / 2) 0) := by
    rw [show (0 : Fin 2) = m₀.castSucc from rfl,
      swingValue_castSucc (M_S := 1) (spotOf := fun _ x ↦ x) stepLaw (23 / 2) 0 20 m₀,
      show m₀.succ = Fin.last 1 from rfl]
    simp_rw [swingValue_last (M_S := 1), swingValue_zero_rights, integral_zero]; rfl
  have h_undec : swingValueUnDecremented (fun _ x ↦ x) stepLaw (23 / 2) 1 20 0 =
      max C₁ (C₁ + max ((20 : ℝ) - 23 / 2) 0) := by
    rw [show (0 : Fin 2) = m₀.castSucc from rfl,
      swingValueUnDecremented_castSucc (M_S := 1) (spotOf := fun _ x ↦ x) stepLaw (23 / 2) 0 20 m₀,
      show m₀.succ = Fin.last 1 from rfl]
    simp_rw [swingValueUnDecremented_last (M_S := 1)]; rfl
  rw [h_swing, h_undec, show max ((20 : ℝ) - 23 / 2) 0 = 17 / 2 by norm_num, zero_add,
    max_eq_right (le_add_of_nonneg_right (by norm_num))]
  exact max_lt (by linarith) (by linarith)

end SwingErratum
end SwingOptions
end Papers.arxiv_2105_03071
